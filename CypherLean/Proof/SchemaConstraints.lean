import CypherLean.Proof.WellFormed
import CypherLean.Optimize.OptionalElim
import CypherLean.Proof.EndToEnd

/-!
# SQL DDL Schema Constraints to Verified Graph & Compiler Preconditions

Models declarative SQL DDL integrity constraints (`NOT NULL`, `PRIMARY KEY`,
`UNIQUE`, and composite `FOREIGN KEY`) and bridges them to every relational
precondition required across the verified compiler:

1. **Data model & semantics (`DdlConstraint`, `SqlDdl`, `SatisfiesConstraint`, `SatisfiesDdl`):**
   - `notNull table col`: every row in `db table` has a non-NULL value in `col`.
   - `primaryKey table cols`: every row has non-NULL values across all columns of `cols`
     and the key tuple `cols.map row` is pairwise distinct across `db table`.
   - `unique table cols`: the tuple `cols.map row` is pairwise distinct across `db table`.
   - `foreignKey table cols refTable refCols`: SQL `MATCH SIMPLE` referential integrity —
     whenever all columns in `cols` are non-NULL on a row of `db table`, some row in
     `db refTable` has the exact same tuple on `refCols`.
   - Composite keys (e.g. `["tenant", "id"]`) work uniformly without special cases.

2. **Executable static checkers:**
   - `checkValidDbDdl m ddl`: checks that `ddl` enforces non-NULL + unique keys on every
     mapped node key and edge id.
   - `checkRefIntegrityDdl m ddl`: checks that `ddl` enforces non-NULL composite foreign
     keys for both endpoints of every table-backed edge mapping.
   - `checkMappingDdl m ddl`: combines `validateMapping`, `checkValidDbDdl`, and
     `checkRefIntegrityDdl`.
   - `edgeHasUniqueSourceDdl ddl em`: checks whether `ddl` guarantees at most one edge
     row per source key tuple `em.sourceKey`.

3. **Soundness & end-to-end theorems:**
   - `satisfiesDdl_validDb`: `checkValidDbDdl m ddl = .ok () → SatisfiesDdl db ddl → ValidDb m db`
   - `satisfiesDdl_refIntegrity`: `checkRefIntegrityDdl m ddl = .ok () → SatisfiesDdl db ddl → RefIntegrity m db`
   - `satisfiesDdl_uniqueKeyOn`: a `PRIMARY KEY` or `UNIQUE` constraint implies `Sql.UniqueKeyOn`
   - `satisfiesDdl_cardAtMostOne`: `edgeHasUniqueSourceDdl` + target uniqueness implies the
     at-most-one cardinality bound `Sql.cardAtMostOne_of_uniqueKeys`
   - `ddl_embedGraph_wellFormed`: `checkMappingDdl m ddl = .ok () → SatisfiesDdl db ddl → (embedGraph (graphOf m db)).WellFormed`
   - `ddl_compileOptimized_verified`: discharges both `ValidDb` and `RefIntegrity` in
     `compileOptimized_verified` directly from SQL DDL constraints.
-/

namespace CypherLean

open Sql Elaborate

/-! ## SQL DDL constraints and relational semantics -/

/-- Declarative SQL DDL integrity constraints on physical tables. -/
inductive DdlConstraint where
  /-- Column-level `NOT NULL` constraint. -/
  | notNull (table col : String)
  /-- Table-level (possibly composite) `PRIMARY KEY (cols)`: enforces both non-NULLness
  on all columns in `cols` and tuple uniqueness across rows of `table`. -/
  | primaryKey (table : String) (cols : List String)
  /-- Table-level (possibly composite) `UNIQUE (cols)`: enforces tuple uniqueness across
  rows of `table`. -/
  | unique (table : String) (cols : List String)
  /-- Table-level (possibly composite) `FOREIGN KEY (cols) REFERENCES refTable (refCols)`. -/
  | foreignKey (table : String) (cols : List String) (refTable : String) (refCols : List String)
  /-- A relationship table read as a graph from `source` to `target` columns has no
  directed cycle. SQL cannot state this as a `CHECK`; it is enforced by a trigger or
  by the application, or implied by a `CHECK (source < target)` on an ordered key. -/
  | acyclic (table : String) (source target : List String)
  /-- No row's `target` equals another row's `source`, so no path in the table has
  more than one row. Like `acyclic`, it is enforced outside a single-row `CHECK`. -/
  | unchained (table : String) (source target : List String)
  deriving Repr, DecidableEq

/-- A SQL DDL schema represented as a list of declarative constraints. -/
abbrev SqlDdl := List DdlConstraint

/-- Relational semantics of a single `DdlConstraint` on a database instance `db`. -/
def SatisfiesConstraint {α : Type} (db : Tables α) : DdlConstraint → Prop
  | .notNull table col =>
    ∀ row ∈ db table, (row col).isSome = true
  | .primaryKey table cols =>
    (∀ row ∈ db table, ∀ c ∈ cols, (row c).isSome = true) ∧
    (db table).Pairwise fun r s => cols.map r ≠ cols.map s
  | .unique table cols =>
    (db table).Pairwise fun r s => cols.map r ≠ cols.map s
  | .foreignKey table cols refTable refCols =>
    ∀ row ∈ db table,
      (∀ c ∈ cols, (row c).isSome = true) →
      ∃ refRow ∈ db refTable, refCols.map refRow = cols.map row
  | .acyclic table source target =>
    ∃ rank : List (Option α) → Int, ∀ row ∈ db table, rank (source.map row) < rank (target.map row)
  | .unchained table source target =>
    ∀ r₁ ∈ db table, ∀ r₂ ∈ db table,
      (∀ x ∈ target.map r₁, x.isSome) → target.map r₁ ≠ source.map r₂

/-- A database instance `db` satisfies a DDL schema `ddl` when it satisfies every
constraint declared in `ddl`. -/
def SatisfiesDdl {α : Type} (db : Tables α) (ddl : SqlDdl) : Prop :=
  ∀ c ∈ ddl, SatisfiesConstraint db c

/-! ## Executable static DDL checkers -/

/-- Does `ddl` guarantee that column `col` of `table` is non-NULL (via either `NOT NULL`
or membership in a `PRIMARY KEY`)? -/
def ddlHasNotNull (ddl : SqlDdl) (table col : String) : Bool :=
  ddl.any fun
    | .notNull t c => t == table && c == col
    | .primaryKey t cols => t == table && cols.contains col
    | _ => false

/-- Does `ddl` guarantee that every column in `cols` of `table` is non-NULL? -/
def ddlAllNotNull (ddl : SqlDdl) (table : String) (cols : List String) : Bool :=
  cols.all (ddlHasNotNull ddl table ·)

/-- Does `ddl` declare a `PRIMARY KEY` or `UNIQUE` constraint on `table` whose key columns
are contained in `cols` (so `cols` is a superkey of `table`)? -/
def ddlHasUniqueOn (ddl : SqlDdl) (table : String) (cols : List String) : Bool :=
  ddl.any fun
    | .primaryKey t keyCols => t == table && keyCols.all (cols.contains ·)
    | .unique t keyCols => t == table && keyCols.all (cols.contains ·)
    | _ => false

/-- Does `ddl` enforce full key discipline (every column non-NULL and key tuple unique)
for `(table, cols)`? -/
def ddlHasKey (ddl : SqlDdl) (table : String) (cols : List String) : Bool :=
  ddlAllNotNull ddl table cols && ddlHasUniqueOn ddl table cols

/-- Does `ddl` enforce a non-NULL composite foreign key from `(table, cols)` to
`(refTable, refCols)`? -/
def ddlHasNonNullFk (ddl : SqlDdl) (table : String) (cols : List String)
    (refTable : String) (refCols : List String) : Bool :=
  ddlAllNotNull ddl table cols &&
  ddl.any fun
    | .foreignKey t cs rt rcs => t == table && cs == cols && rt == refTable && rcs == refCols
    | _ => false

/-- Static check that `ddl` enforces primary-key discipline (`ValidDb`) for every node
key and edge id in `m`. -/
def checkValidDbDdl (m : Mapping) (ddl : SqlDdl) : Except String Unit :=
  if !m.nodes.all (fun nm => ddlHasKey ddl nm.table nm.key) then
    .error "missing NOT NULL / UNIQUE (or PRIMARY KEY) DDL constraint for a node mapping key"
  else if !m.edges.all (fun em => ddlHasKey ddl em.table em.id) then
    .error "missing NOT NULL / UNIQUE (or PRIMARY KEY) DDL constraint for an edge mapping id"
  else if !m.edges.all (fun em => !em.acyclic ||
      ddl.contains (.acyclic em.table em.sourceKey em.targetKey)) then
    .error "an edge mapping declared acyclic has no acyclic DDL constraint"
  else if !m.edges.all (fun em => !em.unchained ||
      ddl.contains (.unchained em.table em.sourceKey em.targetKey)) then
    .error "an edge mapping declared unchained has no unchained DDL constraint"
  else .ok ()

/-- Static check that `ddl` enforces non-NULL composite foreign-key referential integrity
(`RefIntegrity`) for both endpoints of every table-backed edge mapping in `m`. -/
def checkRefIntegrityDdl (m : Mapping) (ddl : SqlDdl) : Except String Unit :=
  if !m.edges.all (fun em =>
      (m.nodes.any fun ns =>
        ns.label == em.sourceLabel && ddlHasNonNullFk ddl em.table em.sourceKey ns.table ns.key) &&
      (m.nodes.any fun nt =>
        nt.label == em.targetLabel && ddlHasNonNullFk ddl em.table em.targetKey nt.table nt.key)) then
    .error "missing NOT NULL / FOREIGN KEY DDL constraint for an edge mapping endpoint"
  else .ok ()

/-- Static check that `ddl` enforces every `NOT NULL` column declared in `m.tables`. -/
def checkNotNullDdl (m : Mapping) (ddl : SqlDdl) : Except String Unit :=
  if !m.tables.all (fun tm => tm.columns.all fun cm => cm.nullable || ddlHasNotNull ddl tm.name cm.name) then
    .error "missing NOT NULL DDL constraint for a non-nullable table column"
  else .ok ()

/-- Combined executable static validator checking mapping well-formedness (`validateMapping`),
key discipline (`checkValidDbDdl`), foreign-key referential integrity (`checkRefIntegrityDdl`),
and table-level `NOT NULL` column constraints (`checkNotNullDdl`). -/
def checkMappingDdl (m : Mapping) (ddl : SqlDdl) : Except String Unit := do
  validateMapping m
  checkValidDbDdl m ddl
  checkRefIntegrityDdl m ddl
  checkNotNullDdl m ddl

/-- Does `ddl` enforce uniqueness of an edge mapping's source key tuple `em.sourceKey`
in `em.table` (guaranteeing at most one outgoing edge per source key)? -/
def edgeHasUniqueSourceDdl (ddl : SqlDdl) (em : EdgeMapping) : Bool :=
  ddlHasUniqueOn ddl em.table em.sourceKey

/-! ## Helper lemmas -/

private theorem eq_of_map_eq {β γ : Type} {f g : β → γ} :
    ∀ {xs : List β}, xs.map f = xs.map g → ∀ x ∈ xs, f x = g x
  | [], _, _, hx => by cases hx
  | _ :: rest, h, x, hx => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact h.1
    · exact eq_of_map_eq h.2 x hx

private theorem map_ne_of_subset {β γ : Type} {f g : β → γ} {xs ys : List β}
    (hsub : ∀ x ∈ xs, x ∈ ys) (hne : xs.map f ≠ xs.map g) :
    ys.map f ≠ ys.map g := by
  intro heq
  apply hne
  exact List.map_congr_left fun x hx => eq_of_map_eq heq x (hsub x hx)

theorem checkMappingDdl_validateMapping {m : Mapping} {ddl : SqlDdl}
    (h : checkMappingDdl m ddl = .ok ()) :
    validateMapping m = .ok () := by
  unfold checkMappingDdl at h
  cases hv : validateMapping m with
  | error e => simp [hv, bind, Except.bind] at h
  | ok u => cases u; rfl

theorem checkMappingDdl_validDb {m : Mapping} {ddl : SqlDdl}
    (h : checkMappingDdl m ddl = .ok ()) :
    checkValidDbDdl m ddl = .ok () := by
  have hv := checkMappingDdl_validateMapping h
  unfold checkMappingDdl at h
  rw [hv] at h
  cases hdb : checkValidDbDdl m ddl with
  | error e => simp [hdb, bind, Except.bind] at h
  | ok u => cases u; rfl

theorem checkMappingDdl_refIntegrity {m : Mapping} {ddl : SqlDdl}
    (h : checkMappingDdl m ddl = .ok ()) :
    checkRefIntegrityDdl m ddl = .ok () := by
  have hv := checkMappingDdl_validateMapping h
  have hdb := checkMappingDdl_validDb h
  unfold checkMappingDdl at h
  rw [hv, hdb] at h
  cases href : checkRefIntegrityDdl m ddl with
  | error e => simp [href, bind, Except.bind] at h
  | ok u => cases u; rfl

theorem checkMappingDdl_notNull {m : Mapping} {ddl : SqlDdl}
    (h : checkMappingDdl m ddl = .ok ()) :
    checkNotNullDdl m ddl = .ok () := by
  have hv := checkMappingDdl_validateMapping h
  have hdb := checkMappingDdl_validDb h
  have href := checkMappingDdl_refIntegrity h
  unfold checkMappingDdl at h
  simpa [hv, hdb, href, bind, Except.bind] using h

/-! ## Soundness of DDL checkers -/

theorem satisfiesDdl_notNull_of_ddlHasNotNull {α : Type}
    {ddl : SqlDdl} {db : Tables α} {table col : String}
    (hnn : ddlHasNotNull ddl table col = true) (hsat : SatisfiesDdl db ddl) :
    ∀ row ∈ db table, (row col).isSome = true := by
  unfold ddlHasNotNull at hnn
  rw [List.any_eq_true] at hnn
  obtain ⟨c, hcMem, hcPred⟩ := hnn
  have hsc := hsat c hcMem
  cases c with
  | notNull t col' =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hcPred
    obtain ⟨rfl, rfl⟩ := hcPred
    exact hsc
  | primaryKey t cols =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at hcPred
    obtain ⟨rfl, hcol⟩ := hcPred
    intro row hrow
    exact hsc.1 row hrow col hcol
  | unique _ _ => simp at hcPred
  | foreignKey _ _ _ _ | acyclic _ _ _ | unchained _ _ _ => simp at hcPred

theorem satisfiesDdl_allNotNull_of_ddlAllNotNull {α : Type}
    {ddl : SqlDdl} {db : Tables α} {table : String} {cols : List String}
    (hnn : ddlAllNotNull ddl table cols = true) (hsat : SatisfiesDdl db ddl) :
    ∀ row ∈ db table, ∀ col ∈ cols, (row col).isSome = true := by
  unfold ddlAllNotNull at hnn
  rw [List.all_eq_true] at hnn
  intro row hrow col hcol
  exact satisfiesDdl_notNull_of_ddlHasNotNull (hnn col hcol) hsat row hrow

theorem satisfiesDdl_pairwise_of_ddlHasUniqueOn {α : Type}
    {ddl : SqlDdl} {db : Tables α} {table : String} {cols : List String}
    (huniq : ddlHasUniqueOn ddl table cols = true) (hsat : SatisfiesDdl db ddl) :
    (db table).Pairwise fun r s => cols.map r ≠ cols.map s := by
  unfold ddlHasUniqueOn at huniq
  rw [List.any_eq_true] at huniq
  obtain ⟨c, hcMem, hcPred⟩ := huniq
  have hsc := hsat c hcMem
  cases c with
  | notNull _ _ => simp at hcPred
  | primaryKey t keyCols =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_eq_mem,
      decide_eq_true_eq] at hcPred
    obtain ⟨rfl, hsub⟩ := hcPred
    exact hsc.2.imp fun hne => map_ne_of_subset hsub hne
  | unique t keyCols =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_eq_mem,
      decide_eq_true_eq] at hcPred
    obtain ⟨rfl, hsub⟩ := hcPred
    exact hsc.imp fun hne => map_ne_of_subset hsub hne
  | foreignKey _ _ _ _ | acyclic _ _ _ | unchained _ _ _ => simp at hcPred

/-- Any `ddlHasUniqueOn` witness in a satisfied DDL schema implies `Sql.UniqueKeyOn`. -/
theorem satisfiesDdl_uniqueKeyOn_of_ddlHasUniqueOn {α : Type}
    {ddl : SqlDdl} {db : Tables α} {table : String} {cols : List String}
    (huniq : ddlHasUniqueOn ddl table cols = true) (hsat : SatisfiesDdl db ddl) :
    Sql.UniqueKeyOn (db table) cols := by
  unfold Sql.UniqueKeyOn Sql.rowKey
  rw [List.Nodup, List.pairwise_map]
  exact satisfiesDdl_pairwise_of_ddlHasUniqueOn huniq hsat

/-- A `PRIMARY KEY` or `UNIQUE` constraint on `(table, cols)` in `ddl` directly implies
`Sql.UniqueKeyOn (db table) cols`. -/
theorem satisfiesDdl_uniqueKeyOn {α : Type}
    {ddl : SqlDdl} {db : Tables α} {table : String} {cols : List String}
    (hmem : DdlConstraint.primaryKey table cols ∈ ddl ∨ DdlConstraint.unique table cols ∈ ddl)
    (hsat : SatisfiesDdl db ddl) :
    Sql.UniqueKeyOn (db table) cols := by
  unfold Sql.UniqueKeyOn Sql.rowKey
  rw [List.Nodup, List.pairwise_map]
  rcases hmem with hpk | huq
  · exact (hsat _ hpk).2
  · exact hsat _ huq

/-- **Soundness of `checkValidDbDdl`:** if `ddl` passes `checkValidDbDdl m ddl` and `db`
satisfies `ddl`, then `db` satisfies `ValidDb m db`. -/
theorem satisfiesDdl_validDb {α : Type} {m : Mapping} {ddl : SqlDdl} {db : Tables α}
    (hchk : checkValidDbDdl m ddl = .ok ()) (hsat : SatisfiesDdl db ddl) :
    ValidDb m db := by
  unfold checkValidDbDdl at hchk
  split at hchk
  · cases hchk
  · split at hchk
    · cases hchk
    · split at hchk
      · cases hchk
      split at hchk
      · cases hchk
      rename_i hnodes hedges hacyc hunch
      simp only [Bool.not_eq_true', Bool.not_eq_false, List.all_eq_true] at hnodes hedges hacyc hunch
      refine ⟨?_, ?_⟩
      · intro nm hnm
        have hk := hnodes nm hnm
        unfold ddlHasKey at hk
        simp only [Bool.and_eq_true] at hk
        exact ⟨satisfiesDdl_allNotNull_of_ddlAllNotNull hk.1 hsat,
               satisfiesDdl_pairwise_of_ddlHasUniqueOn hk.2 hsat⟩
      · intro em hem
        have hk := hedges em hem
        unfold ddlHasKey at hk
        simp only [Bool.and_eq_true] at hk
        refine ⟨satisfiesDdl_allNotNull_of_ddlAllNotNull hk.1 hsat,
               satisfiesDdl_pairwise_of_ddlHasUniqueOn hk.2 hsat, ?_, ?_⟩
        · intro hu
          have h := hunch em hem
          rw [hu] at h
          simp only [Bool.not_true, Bool.false_or, List.contains_iff_mem] at h
          exact hsat _ h
        · intro ha
          have h := hacyc em hem
          rw [ha] at h
          simp only [Bool.not_true, Bool.false_or, List.contains_iff_mem] at h
          exact hsat _ h

private theorem satisfiesDdl_fk_of_ddlHasNonNullFk {α : Type} [DecidableEq α]
    {ddl : SqlDdl} {db : Tables α} {table : String} {cols : List String}
    {refTable : String} {refCols : List String}
    (hfk : ddlHasNonNullFk ddl table cols refTable refCols = true)
    (hsat : SatisfiesDdl db ddl) :
    ∀ row ∈ db table, ∃ refRow ∈ db refTable, keyEq (refCols.map refRow) (cols.map row) = true := by
  unfold ddlHasNonNullFk at hfk
  simp only [Bool.and_eq_true, List.any_eq_true] at hfk
  obtain ⟨hnn, c, hcMem, hcPred⟩ := hfk
  have hall := satisfiesDdl_allNotNull_of_ddlAllNotNull hnn hsat
  have hsc := hsat c hcMem
  cases c with
  | foreignKey t cs rt rcs =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hcPred
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := hcPred
    intro row hrow
    have hrow_nn : ∀ col ∈ cs, (row col).isSome = true := hall row hrow
    obtain ⟨refRow, hrefMem, hrefEq⟩ := hsc row hrow hrow_nn
    refine ⟨refRow, hrefMem, (keyEq_eq_iff _ _).mpr ⟨hrefEq, ?_⟩⟩
    rw [hrefEq]
    intro v hv
    simp only [List.mem_map] at hv
    obtain ⟨col, hcol, rfl⟩ := hv
    exact hrow_nn col hcol
  | notNull _ _ | primaryKey _ _ | unique _ _ | acyclic _ _ _ | unchained _ _ _ => simp at hcPred

/-- **Soundness of `checkRefIntegrityDdl`:** if `ddl` passes `checkRefIntegrityDdl m ddl`
and `db` satisfies `ddl`, then `db` satisfies `RefIntegrity m db`. -/
theorem satisfiesDdl_refIntegrity {α : Type} [DecidableEq α]
    {m : Mapping} {ddl : SqlDdl} {db : Tables α}
    (hchk : checkRefIntegrityDdl m ddl = .ok ()) (hsat : SatisfiesDdl db ddl) :
    RefIntegrity m db := by
  unfold checkRefIntegrityDdl at hchk
  split at hchk
  · cases hchk
  · rename_i hedges
    simp only [Bool.not_eq_true', Bool.not_eq_false, List.all_eq_true] at hedges
    intro em hem row hrow
    have hpair := hedges em hem
    simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hpair
    obtain ⟨⟨ns, hnsMem, hnsLbl, hnsFk⟩, ⟨nt, hntMem, hntLbl, hntFk⟩⟩ := hpair
    exact ⟨⟨ns, hnsMem, hnsLbl, satisfiesDdl_fk_of_ddlHasNonNullFk hnsFk hsat row hrow⟩,
           ⟨nt, hntMem, hntLbl, satisfiesDdl_fk_of_ddlHasNonNullFk hntFk hsat row hrow⟩⟩

/-! ## Cardinality bounds from DDL constraints -/

/-- **Graph cardinality bound from SQL DDL:**
If `ddl` enforces uniqueness of `em.sourceKey` on `em.table` (`edgeHasUniqueSourceDdl`)
and uniqueness of `tnm.key` on `tnm.table` (`ddlHasUniqueOn`), then any source key `sk`
matches at most one `(edge, target)` pair (instantiating `Sql.cardAtMostOne_of_uniqueKeys`). -/
theorem satisfiesDdl_cardAtMostOne {α : Type} [Scalar α] [DecidableEq α]
    {ddl : SqlDdl} {db : Tables α}
    (em : EdgeMapping) (tnm : NodeMapping)
    (hedge : edgeHasUniqueSourceDdl ddl em = true)
    (htgt : ddlHasUniqueOn ddl tnm.table tnm.key = true)
    (hsat : SatisfiesDdl db ddl)
    (sk : List (Option α)) :
    (((db em.table).filter (fun e => decide (Sql.rowKey em.sourceKey e = sk))).flatMap fun e =>
      ((db tnm.table).filter (fun t => decide (Sql.rowKey tnm.key t = Sql.rowKey em.targetKey e))).map
        fun t => (e, t)).length ≤ 1 :=
  Sql.cardAtMostOne_of_uniqueKeys (db em.table) (db tnm.table)
    em.sourceKey em.targetKey tnm.key
    (satisfiesDdl_uniqueKeyOn_of_ddlHasUniqueOn hedge hsat)
    (satisfiesDdl_uniqueKeyOn_of_ddlHasUniqueOn htgt hsat)
    sk

/-- Corollary deriving target-key uniqueness directly from `checkValidDbDdl m ddl = .ok ()`. -/
theorem satisfiesDdl_cardAtMostOne_of_validDbDdl {α : Type} [Scalar α] [DecidableEq α]
    {m : Mapping} {ddl : SqlDdl} {db : Tables α}
    (hchk : checkValidDbDdl m ddl = .ok ())
    (em : EdgeMapping) {tnm : NodeMapping} (htnm : tnm ∈ m.nodes)
    (hedge : edgeHasUniqueSourceDdl ddl em = true)
    (hsat : SatisfiesDdl db ddl)
    (sk : List (Option α)) :
    (((db em.table).filter (fun e => decide (Sql.rowKey em.sourceKey e = sk))).flatMap fun e =>
      ((db tnm.table).filter (fun t => decide (Sql.rowKey tnm.key t = Sql.rowKey em.targetKey e))).map
        fun t => (e, t)).length ≤ 1 := by
  have htgt : ddlHasUniqueOn ddl tnm.table tnm.key = true := by
    unfold checkValidDbDdl at hchk
    split at hchk
    · cases hchk
    · rename_i hnodes
      simp only [Bool.not_eq_true', Bool.not_eq_false, List.all_eq_true] at hnodes
      have hk := hnodes tnm htnm
      unfold ddlHasKey at hk
      exact (Bool.and_eq_true _ _ |>.mp hk).2
  exact satisfiesDdl_cardAtMostOne em tnm hedge htgt hsat sk

/-! ## End-to-end well-formedness & compiler correctness from SQL DDL -/

/-- A mapping and DDL schema validated by `checkMappingDdl` produce a well-formed
property graph `PGraph` for every database satisfying `ddl`. -/
theorem ddl_graphOf_wellFormed {α : Type} [Scalar α] [DecidableEq α]
    {m : Mapping} {ddl : SqlDdl} {db : Tables α}
    (hchk : checkMappingDdl m ddl = .ok ()) (hsat : SatisfiesDdl db ddl) :
    (graphOf m db).WellFormed :=
  graphOf_wellFormed
    (checkMappingDdl_validateMapping hchk)
    (satisfiesDdl_validDb (checkMappingDdl_validDb hchk) hsat)
    (satisfiesDdl_refIntegrity (checkMappingDdl_refIntegrity hchk) hsat)

/-- **DDL-discharged openCypher Graph Well-Formedness:**
`checkMappingDdl m ddl = .ok ()` and `SatisfiesDdl db ddl` guarantee that
`embedGraph (graphOf m db)` is a well-formed openCypher `Graph` (distinct node IDs,
distinct relationship IDs, and zero dangling endpoints). -/
theorem ddl_embedGraph_wellFormed
    {m : Mapping} {ddl : SqlDdl} {db : Tables CypherScalar}
    (hchk : checkMappingDdl m ddl = .ok ()) (hsat : SatisfiesDdl db ddl) :
    (embedGraph (graphOf m db)).WellFormed :=
  validatedMapping_embedGraph_wellFormed
    (checkMappingDdl_validateMapping hchk)
    (satisfiesDdl_validDb (checkMappingDdl_validDb hchk) hsat)
    (satisfiesDdl_refIntegrity (checkMappingDdl_refIntegrity hchk) hsat)

theorem satisfiesDdl_notNullDb {α : Type} {m : Mapping} {ddl : SqlDdl} {db : Tables α}
    (hchk : checkNotNullDdl m ddl = .ok ()) (hsat : SatisfiesDdl db ddl) :
    NotNullDb m db := by
  unfold checkNotNullDdl at hchk
  split at hchk
  · cases hchk
  · rename_i h
    simp only [Bool.not_eq_true', Bool.not_eq_false, List.all_eq_true] at h
    intro tm htm row hrow col hcol hnull
    have hc := h tm htm col hcol
    rw [hnull, Bool.false_or] at hc
    exact satisfiesDdl_notNull_of_ddlHasNotNull hc hsat row hrow

/-- **DDL-discharged End-to-End Compiler Verification (`ddl_compileOptimized_verified`):**
Discharges both `ValidDb req.mapping db` and `RefIntegrity req.mapping db` in
`compileOptimized_verified` purely from `checkMappingDdl req.mapping ddl = .ok ()`
and `SatisfiesDdl db ddl`. -/
theorem ddl_compileOptimized_verified {req : Request} {ddl : SqlDdl} {q' : Sql.Query}
    (hddl : checkMappingDdl req.mapping ddl = .ok ())
    (hcomp : compileOptimized req = .ok q') :
    ResultContract req.mapping q' ∧ req.plan.root.resultNames = some q'.outputNames ∧
      ∀ {α} [Scalar α] [DecidableEq α] (db : Tables α),
        SatisfiesDdl db ddl →
        run (graphOf req.mapping db) req.plan = some ((evalQuery db q').map outS) := by
  obtain ⟨hc, hn, heval⟩ := compileOptimized_verified hcomp
  refine ⟨hc, hn, fun db hsat => heval db
    (satisfiesDdl_validDb (checkMappingDdl_validDb hddl) hsat)
    (satisfiesDdl_refIntegrity (checkMappingDdl_refIntegrity hddl) hsat)
    (satisfiesDdl_notNullDb (checkMappingDdl_notNull hddl) hsat)⟩

/-- **DDL-discharged Full Cypher-to-Optimized-SQL Composition:**
Discharges `ValidDb m db` and `RefIntegrity m db` in `end_to_end` from
`checkMappingDdl m ddl = .ok ()` and `SatisfiesDdl db ddl`. -/
theorem ddl_end_to_end
    (m : Mapping) (ddl : SqlDdl) (db : Tables CypherScalar)
    (hddl : checkMappingDdl m ddl = .ok ()) (hsat : SatisfiesDdl db ddl)
    (params : List (String × Cypher.Value)) (procs : Cypher.Procs)
    (q : Cypher.Query) {plan : GraphIR.Plan} {sql' : Sql.Query}
    (helab : Elaborate.elaborate q = .ok plan)
    (hcomp : compileCypher m q = .ok sql')
    {rows : List Cypher.Row}
    (helabCorrect :
      Cypher.run ⟨embedGraph (graphOf m db), params, procs⟩ q = .ok rows →
      ∃ grows, CypherLean.run (graphOf m db) plan = some grows ∧
        Forall2 (OutRowRel (graphOf m db)) rows grows)
    (hrun : Cypher.run ⟨embedGraph (graphOf m db), params, procs⟩ q = .ok rows) :
    ResultContract m sql' ∧
    Forall2 (OutRowRel (graphOf m db)) rows ((evalQuery db sql').map outS) :=
  end_to_end m db
    (satisfiesDdl_validDb (checkMappingDdl_validDb hddl) hsat)
    (satisfiesDdl_refIntegrity (checkMappingDdl_refIntegrity hddl) hsat)
    (satisfiesDdl_notNullDb (checkMappingDdl_notNull hddl) hsat)
    params procs q helab hcomp helabCorrect hrun

/-! ## Concrete Multi-Tenant Composite-Key Example -/

namespace Examples

/-- Multi-tenant `Person` node mapping with composite key `(tenant, id)`. -/
def peopleNode : NodeMapping :=
  { label := "Person"
    table := "people"
    key := ["tenant", "id"]
    properties := [("name", "name")] }

/-- Multi-tenant `Employee` node mapping with composite key `(tenant, id)`. -/
def employeesNode : NodeMapping :=
  { label := "Employee"
    table := "employees"
    key := ["tenant", "id"]
    properties := [("role", "role")] }

/-- Multi-tenant `LINKS_TO` edge mapping with composite id `(tenant, edge_id)` and
composite foreign keys `(tenant, src_id)` and `(tenant, dst_id)`. -/
def linksEdge : EdgeMapping :=
  { relationship := "LINKS_TO"
    table := "links"
    sourceLabel := "Person"
    targetLabel := "Employee"
    sourceKey := ["tenant", "src_id"]
    targetKey := ["tenant", "dst_id"]
    id := ["tenant", "edge_id"]
    properties := [("weight", "weight")] }

/-- Multi-tenant graph mapping over `people`, `employees`, and `links`. -/
def multiTenantMapping : Mapping :=
  { nodes := [peopleNode, employeesNode]
    edges := [linksEdge]
    computed := []
    tables :=
      [ { name := "people"
          columns :=
            [ ⟨"tenant", .int64, false, none⟩
            , ⟨"id", .int64, false, none⟩
            , ⟨"name", .text, true, none⟩ ] }
      , { name := "employees"
          columns :=
            [ ⟨"tenant", .int64, false, none⟩
            , ⟨"id", .int64, false, none⟩
            , ⟨"role", .text, true, none⟩ ] }
      , { name := "links"
          columns :=
            [ ⟨"tenant", .int64, false, none⟩
            , ⟨"edge_id", .int64, false, none⟩
            , ⟨"src_id", .int64, false, none⟩
            , ⟨"dst_id", .int64, false, none⟩
            , ⟨"weight", .int64, true, none⟩ ] } ] }

/-- SQL DDL constraints for the multi-tenant composite-key schema:
- `people`: `PRIMARY KEY (tenant, id)`
- `employees`: `PRIMARY KEY (tenant, id)`
- `links`: `PRIMARY KEY (tenant, edge_id)` (automatically makes `tenant` non-NULL),
  `NOT NULL` on `src_id` and `dst_id`,
  `UNIQUE (tenant, src_id)` (at most one outgoing link per person per tenant),
  composite `FOREIGN KEY (tenant, src_id) REFERENCES people (tenant, id)`, and
  composite `FOREIGN KEY (tenant, dst_id) REFERENCES employees (tenant, id)`. -/
def multiTenantDdl : SqlDdl :=
  [ .primaryKey "people" ["tenant", "id"]
  , .primaryKey "employees" ["tenant", "id"]
  , .primaryKey "links" ["tenant", "edge_id"]
  , .notNull "links" "src_id"
  , .notNull "links" "dst_id"
  , .unique "links" ["tenant", "src_id"]
  , .foreignKey "links" ["tenant", "src_id"] "people" ["tenant", "id"]
  , .foreignKey "links" ["tenant", "dst_id"] "employees" ["tenant", "id"] ]

/-- Static DDL validation succeeds by kernel reduction (`rfl`). -/
theorem multiTenant_checkMappingDdl :
    checkMappingDdl multiTenantMapping multiTenantDdl = .ok () := rfl

/-- Unique-source-key check succeeds by kernel reduction (`rfl`). -/
theorem multiTenant_edgeHasUniqueSource :
    edgeHasUniqueSourceDdl multiTenantDdl linksEdge = true := rfl

/-- Every multi-tenant database satisfying `multiTenantDdl` embeds into a well-formed
openCypher `Graph`. -/
theorem multiTenant_embedGraph_wellFormed (db : Tables CypherScalar)
    (hsat : SatisfiesDdl db multiTenantDdl) :
    (embedGraph (graphOf multiTenantMapping db)).WellFormed :=
  ddl_embedGraph_wellFormed multiTenant_checkMappingDdl hsat

/-- Every multi-tenant database satisfying `multiTenantDdl` satisfies the at-most-one
outgoing `(edge, target)` cardinality bound for `LINKS_TO` from any `(tenant, id)` key. -/
theorem multiTenant_cardAtMostOne (db : Tables CypherScalar)
    (hsat : SatisfiesDdl db multiTenantDdl) (sk : List (Option CypherScalar)) :
    (((db "links").filter (fun e => decide (Sql.rowKey ["tenant", "src_id"] e = sk))).flatMap fun e =>
      ((db "employees").filter (fun t =>
          decide (Sql.rowKey ["tenant", "id"] t = Sql.rowKey ["tenant", "dst_id"] e))).map
        fun t => (e, t)).length ≤ 1 :=
  satisfiesDdl_cardAtMostOne linksEdge employeesNode
    multiTenant_edgeHasUniqueSource rfl hsat sk

/-- End-to-end compilation verification for any Graph IR request over `multiTenantMapping`:
every database satisfying `multiTenantDdl` executes the optimized SQL identically to `run`. -/
theorem multiTenant_compileOptimized_verified {plan : GraphIR.Plan} {q' : Sql.Query}
    (hcomp : compileOptimized { plan := plan, mapping := multiTenantMapping } = .ok q') :
    ResultContract multiTenantMapping q' ∧ plan.root.resultNames = some q'.outputNames ∧
      ∀ {α} [Scalar α] [DecidableEq α] (db : Tables α),
        SatisfiesDdl db multiTenantDdl →
        run (graphOf multiTenantMapping db) plan = some ((evalQuery db q').map outS) :=
  ddl_compileOptimized_verified multiTenant_checkMappingDdl hcomp

end Examples

end CypherLean
