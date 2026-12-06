import CypherLean.Proof.Completeness

/-!
# Widened Compilation Completeness (`compileCypher` guaranteed `.ok sql'`)

Extends `compileCypher_complete_hop` (from `CypherLean.Proof.Completeness`) across
five concrete read-only openCypher query fragments, proving that every query
satisfying the stated schema, typing, and alias invariants compiles end-to-end
through `compileCypher` (`elaborate → lowerPlan → checkOutput → optimizeFor`):

1. **Node scan with optional `WHERE`, `DISTINCT`, `ORDER BY`, `SKIP`, and `LIMIT`**
   (`compileCypher_complete_node_where_return_order`):
   `MATCH (a:L) [WHERE pred] RETURN [DISTINCT] items [ORDER BY aliases] [SKIP s] [LIMIT l]`
2. **Single-hop + `WHERE` + `RETURN` + optional `DISTINCT` + optional `SKIP`/`LIMIT`**
   (`compileCypher_complete_hop_where_return`):
   `MATCH (a:L1)-[:R]->(b:L2) [WHERE pred] RETURN [DISTINCT] items [SKIP s] [LIMIT l]`
3. **`OPTIONAL MATCH` single-hop + `RETURN` + optional `DISTINCT` + optional `SKIP`/`LIMIT`**
   (`compileCypher_complete_optional_hop`):
   `MATCH (a:L1) OPTIONAL MATCH (a)-[:R]->(b:L2) RETURN [DISTINCT] items [SKIP s] [LIMIT l]`
4. **Standalone `RETURN` + optional `DISTINCT` + optional `SKIP`/`LIMIT`**
   (`compileCypher_complete_return`):
   `RETURN [DISTINCT] items [SKIP s] [LIMIT l]`
5. **`UNWIND` literal list + `RETURN` + optional `DISTINCT` + optional `SKIP`/`LIMIT`**
   (`compileCypher_complete_unwind_return`):
   `UNWIND [l₁, …, lₙ] AS v RETURN [DISTINCT] items [SKIP s] [LIMIT l]`

In addition, paired completeness + soundness theorems
(`compileCypher_complete_and_correct_node_where_return`,
`compileCypher_complete_and_correct_hop_where_return`,
`compileCypher_complete_and_correct_return`, and
`compileCypher_complete_and_correct_unwind_return`) combine guaranteed compilation
with `end_to_end_*` into a single statement.
-/

namespace CypherLean

open Sql GraphIR Elaborate

/-! ## Shared Literal, Window, Typing, and Return-Lowering Infrastructure -/

/-- Scalar literals accepted by PostgreSQL SQL typing (`Sql.Expr.outputType`):
NULL, booleans, 64-bit signed integers, finite IEEE-754 floats, and NUL-free strings. -/
inductive ValidLit : Cypher.Literal → Prop where
  | null : ValidLit .null
  | bool (b : Bool) : ValidLit (.bool b)
  | int (n : Int) (hlo : -(2^63 : Int) ≤ n) (hhi : n < (2^63 : Int)) : ValidLit (.int n)
  | float (f : Float) (hfin : (f.toBits.toNat / 2^52) % 2048 ≠ 2047) : ValidLit (.float f)
  | string (s : String) (h0 : s.contains (Char.ofNat 0) = false) : ValidLit (.string s)

/-- SQL output type assigned to a Cypher literal. -/
def litOutputType : Cypher.Literal → Sql.OutputType
  | .null => .nullLit
  | .bool _ => .boolean
  | .int _ => .int64
  | .float _ => .double
  | .string _ => .text

/-- Optional constant non-negative integer expression for `SKIP`/`LIMIT`. -/
inductive ValidConstNat : Option Cypher.Expr → Prop where
  | none : ValidConstNat none
  | int (i : Int) (h : 0 ≤ i) : ValidConstNat (some (.lit (.int i)))

theorem elabConstNat_valid (what : String) {e : Option Cypher.Expr} (hv : ValidConstNat e) :
    ∃ opt, Elaborate.elabConstNat what e = .ok opt := by
  cases hv with
  | none => exact ⟨none, rfl⟩
  | int i h =>
    refine ⟨some i.toNat, ?_⟩
    simp [Elaborate.elabConstNat, h]

theorem outputType_elabLit (m : Mapping) (s : Sql.TypeStack) {l : Cypher.Literal} (hv : ValidLit l) :
    (Sql.Expr.lit (elabLit l)).outputType m s = some (litOutputType l) := by
  cases hv with
  | null => rfl
  | bool b => rfl
  | int n hlo hhi =>
    have hlo' : -(9223372036854775808 : Int) ≤ n := hlo
    have hhi' : n < (9223372036854775808 : Int) := hhi
    simp [elabLit, litOutputType, Sql.Expr.outputType, hlo', hhi',
      guard, pure, Option.pure_def, bind, Option.bind]
  | float f hfin =>
    have hlt : f.toBits.toNat < 2 ^ 64 := f.toBits.toBitVec.isLt
    have hne : ((f.toBits.toNat / 2 ^ 52) % 2048 != 2047) = true := bne_iff_ne.mpr hfin
    simp [elabLit, litOutputType, Sql.Expr.outputType, decide_eq_true hlt, hne,
      guard, pure, Option.pure_def, bind, Option.bind]
  | string v h0 =>
    simp [elabLit, litOutputType, Sql.Expr.outputType, h0,
      guard, pure, Option.pure_def, bind, Option.bind]

theorem outputType_cmp_compatible (m : Mapping) (s : Sql.TypeStack) (op : CmpOp)
    (a b : Sql.Expr) (ta tb : Sql.OutputType)
    (ha : a.outputType m s = some ta) (hb : b.outputType m s = some tb)
    (hcompat : Sql.OutputType.Compatible ta tb) :
    (Sql.Expr.cmp op a b).outputType m s = some .boolean := by
  simp only [Sql.Expr.outputType, ha, hb, bind, Option.bind, guard, pure, Option.pure_def,
    Bool.false_or]
  rcases hcompat with rfl | rfl | rfl
  · cases ta with
    | array e =>
      change (if (Sql.OutputType.merge (.array e) (.array e)).isSome = true then some () else none).bind
        (fun _ => some Sql.OutputType.boolean) = some Sql.OutputType.boolean
      simp [Sql.OutputType.merge]
    | _ => rfl
  · cases tb with
    | array e =>
      change (if (Sql.OutputType.merge .nullLit (.array e)).isSome = true then some () else none).bind
        (fun _ => some Sql.OutputType.boolean) = some Sql.OutputType.boolean
      simp [Sql.OutputType.merge]
    | _ => rfl
  · cases ta with
    | array e =>
      change (if (Sql.OutputType.merge (.array e) .nullLit).isSome = true then some () else none).bind
        (fun _ => some Sql.OutputType.boolean) = some Sql.OutputType.boolean
      simp [Sql.OutputType.merge]
    | _ => rfl

private theorem mapM_except_cons_w {β γ : Type} {f : β → Except String γ} {x : β} {xs : List β}
    {y : γ} {ys : List γ}
    (hx : f x = .ok y) (hxs : xs.mapM f = .ok ys) :
    (x :: xs).mapM f = .ok (y :: ys) := by
  rw [List.mapM_cons, hx]
  change (xs.mapM f >>= fun r => Except.ok (y :: r)) = .ok (y :: ys)
  rw [hxs]; rfl

private theorem checkExprs_append (m : Mapping) (s : Sql.TypeStack) (pred : Bool)
    (xs ys : List Sql.Expr)
    (hx : Sql.checkExprs m s pred xs = some ())
    (hy : Sql.checkExprs m s pred ys = some ()) :
    Sql.checkExprs m s pred (xs ++ ys) = some () := by
  induction xs with
  | nil => exact hy
  | cons e rest ih =>
    simp only [List.cons_append, Sql.checkExprs, Option.bind_eq_bind, Option.bind_eq_some] at hx ⊢
    obtain ⟨t, ht, _, hguard, hrest⟩ := hx
    exact ⟨t, ht, (), hguard, ih hrest⟩

private theorem checkExprs_singleton_bool (m : Mapping) (s : Sql.TypeStack) (e : Sql.Expr)
    (h : e.outputType m s = some .boolean) :
    Sql.checkExprs m s true [e] = some () := by
  simp [Sql.checkExprs, h, Sql.OutputType.isPredicate, guard, pure, Option.pure_def, bind, Option.bind]

private theorem outputType_conjE_pred (m : Mapping) (s : Sql.TypeStack) (es : List Sql.Expr)
    (h : Sql.checkExprs m s true es = some ()) :
    ∃ t, (conjE es).outputType m s = some t ∧ t.isPredicate = true := by
  induction es with
  | nil => exact ⟨.boolean, rfl, rfl⟩
  | cons e rest ih =>
    simp only [Sql.checkExprs, Option.bind_eq_bind, Option.bind_eq_some] at h
    obtain ⟨t₁, ht₁, _, hguard₁, hrest⟩ := h
    have hp₁ : t₁.isPredicate = true := by
      simp only [Bool.not_true, Bool.false_or, guard, pure, Option.pure_def] at hguard₁
      split at hguard₁
      · assumption
      · cases hguard₁
    cases rest with
    | nil => exact ⟨t₁, ht₁, hp₁⟩
    | cons e₂ rest' =>
      obtain ⟨t₂, ht₂, hp₂⟩ := ih hrest
      refine ⟨.boolean, ?_, rfl⟩
      simp [conjE, Sql.Expr.outputType, ht₁, ht₂, hp₁, hp₂,
        guard, pure, Option.pure_def, bind, Option.bind]

private theorem fromColumns_leftJoin_two (m : Mapping) (t1 t2 t3 : String) (on : Sql.Expr)
    (sLevel : Sql.TypeLevel)
    (hfroms : Sql.fromColumns m [] [] [.item (.table t1), .item (.table t2), .item (.table t3)] = some sLevel)
    (hon : ∃ t, on.outputType m [sLevel] = some t ∧ t.isPredicate = true) :
    Sql.fromColumns m [] [] [.item (.table t1), .leftJoin [.table t2, .table t3] on] = some sLevel := by
  obtain ⟨t, ht, hpred⟩ := hon
  unfold Sql.fromColumns at hfroms ⊢
  simp only [Option.bind_eq_bind, Option.bind_eq_some] at hfroms
  obtain ⟨c1, hc1, hrest1⟩ := hfroms
  unfold Sql.fromColumns at hrest1
  simp only [Option.bind_eq_bind, Option.bind_eq_some] at hrest1
  obtain ⟨c2, hc2, hrest2⟩ := hrest1
  unfold Sql.fromColumns at hrest2
  simp only [Option.bind_eq_bind, Option.bind_eq_some] at hrest2
  obtain ⟨c3, hc3, hrest3⟩ := hrest2
  unfold Sql.fromColumns at hrest3
  cases hrest3
  simp only [List.nil_append, List.cons_append] at hc1 hc2 hc3 ht ⊢
  simp only [hc1, bind, Option.bind]
  unfold Sql.fromColumns
  simp only [Option.bind_eq_bind, Option.bind_eq_some]
  refine ⟨[c1, c2, c3], ?_, ?_⟩
  · apply Option.bind_eq_some.mpr
    refine ⟨c2, hc2, ?_⟩
    apply Option.bind_eq_some.mpr
    refine ⟨c3, hc3, rfl⟩
  · simp [ht, hpred, guard, Sql.fromColumns]

private theorem fromColumns_lateral_singleton (m : Mapping) (q : Sql.Select) (sch : Sql.OutputSchema)
    (hq : q.outputSchema m [[]] = some sch) :
    Sql.fromColumns m [] [] [.item (.lateral q)] = some [sch.map fun (n, t) => (n, t.resolved)] := by
  unfold Sql.fromColumns
  simp only [Option.bind_eq_bind, Option.bind_eq_some]
  refine ⟨sch.map fun (n, t) => (n, t.resolved), ?_, rfl⟩
  apply Option.bind_eq_some.mpr
  exact ⟨sch, hq, rfl⟩

private theorem projTypes_complete_w (m : Mapping) (s : Sql.TypeStack)
    (ois : List (Sql.Expr × String))
    (h : ∀ oi ∈ ois, (oi.1.outputType m s).isSome = true) :
    (Sql.projectionTypes m s ois).isSome = true := by
  induction ois with
  | nil => rfl
  | cons oi rest ih =>
    have h1 := h oi (List.mem_cons_self ..)
    obtain ⟨t1, ht1⟩ := Option.isSome_iff_exists.mp h1
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    obtain ⟨ts, hts⟩ := Option.isSome_iff_exists.mp h2
    simp [Sql.projectionTypes, ht1, hts]

private theorem outputSchema_mk_complete_w (m : Mapping) (distinct : Bool)
    (items : List (Sql.Expr × String)) (froms : List Sql.From) (cond : List Sql.Expr)
    (ord : List (Nat × SortDir × NullsOrder)) (off : Nat) (lim : Option Nat) (sLevel : Sql.TypeLevel) (ts : Sql.OutputSchema)
    (hvalid : (items.map Prod.snd).all Sql.validOutputName = true)
    (hord : (ord.all fun k => k.1 < items.length && k.2.2 != .providerDefined) = true)
    (hnd : (items.map Prod.snd).Nodup)
    (hfroms : Sql.fromColumns m [] [] froms = some sLevel)
    (hconds : Sql.checkExprs m [sLevel] true cond = some ())
    (hproj : Sql.projectionTypes m [sLevel] items = some ts) :
    (Sql.Select.mk distinct items froms cond none ord off lim).outputSchema m [] = some ts := by
  change (do
    let names := items.map Prod.snd
    guard (names.all Sql.validOutputName && decide names.Nodup)
    guard (ord.all fun k => k.1 < names.length && k.2.2 != .providerDefined)
    let level ← Sql.fromColumns m [] [] froms
    let s := [] ++ [level]
    Sql.checkExprs m s true cond
    pure ()
    Sql.projectionTypes m s items) = some ts
  simp only [hvalid, decide_eq_true hnd, Bool.and_self, List.length_map, hord, guard, pure,
    Option.pure_def, bind, Option.bind, ↓reduceIte, hfroms, List.nil_append, hconds, hproj]

/-- Assemble the modifiers around a projection in elaboration and lowering order. -/
private def wrapReturnBody (distinct : Bool) (fields : List String)
    (sk lim : Option Nat) (proj : GraphIR.Node) (keys : List SortKey := []) : GraphIR.Node :=
  let afterDistinct := if distinct then .graphDistinct fields .row .notApplicable proj else proj
  let afterOrder := match keys with
    | [] => afterDistinct
    | _ :: _ => .graphSort keys afterDistinct
  match sk, lim with
  | none, none => afterOrder
  | s, l => .graphSlice (s.getD 0) l none afterOrder

private theorem indexOf_of_mem {name : String} {fields : List String} (h : name ∈ fields) :
    ∃ i, indexOf name fields = some i := by
  induction fields with
  | nil => cases h
  | cons field fields ih =>
    by_cases he : field = name
    · exact ⟨0, by simp [indexOf, he]⟩
    · have ht : name ∈ fields :=
        (List.mem_cons.mp h).resolve_left (Ne.symm he)
      obtain ⟨i, hi⟩ := ih ht
      exact ⟨i + 1, by simp [indexOf, he, hi]⟩

private theorem ordinals_complete (fields : List String) :
    ∀ (order : List (String × Cypher.SortDir)),
      (∀ p ∈ order, p.1 ∈ fields) →
      ∃ ord, (order.map fun (name, dir) =>
          SortKey.mk (.binding name) (elabSortDir dir) (elabNullsOrder dir)).mapM (ordinal fields) = .ok ord ∧
        (ord.all fun k => k.1 < fields.length && k.2.2 != .providerDefined) = true
  | [], _ => ⟨[], rfl, rfl⟩
  | (name, dir) :: rest, h => by
    obtain ⟨i, hi⟩ := indexOf_of_mem (h (name, dir) (List.mem_cons_self ..))
    obtain ⟨ord, hord, hv⟩ := ordinals_complete fields rest
      (fun p hp => h p (List.mem_cons_of_mem _ hp))
    have hbound := List.getElem?_eq_some_iff.mp (indexOf_get hi)
    refine ⟨(i, elabSortDir dir, elabNullsOrder dir) :: ord, ?_, ?_⟩
    · simp only [List.map_cons, List.mapM_cons, ordinal, sortBinding, hi, hord]
      cases dir <;> simp [hord, elabNullsOrder, ensure, bind, Except.bind, pure, Except.pure]
    · cases dir <;> simp [elabNullsOrder, hbound.1, hv]

private theorem elabProjection_order_complete (scope : List String) (acc : GraphIR.Node)
    (distinct : Bool) (items : List Cypher.Item) (order : List (String × Cypher.SortDir))
    (skip limit : Option Cypher.Expr) (gitems : List ProjectionItem) (sk lim : Option Nat)
    (hnoAgg : Cypher.itemsAgg items = false)
    (hgitems : items.mapM (fun | .mk e name _ => do pure (⟨name, ← elabExpr e⟩ : ProjectionItem)) = .ok gitems)
    (hsk : Elaborate.elabConstNat "SKIP" skip = .ok sk)
    (hlim : Elaborate.elabConstNat "LIMIT" limit = .ok lim) :
    Elaborate.elabProjection scope acc (.mk distinct false items
      (order.map fun (name, dir) => (.var name, dir)) skip limit) =
      .ok (wrapReturnBody distinct (gitems.map ProjectionItem.alias) sk lim
            (.graphProject .replaceScope gitems .propagateError acc)
            (order.map fun (name, dir) => SortKey.mk (.binding name) (elabSortDir dir) (elabNullsOrder dir)),
           gitems.map ProjectionItem.alias) := by
  let elabKey : Cypher.Expr × Cypher.SortDir → Except String SortKey :=
    fun (e, d) => do pure ⟨← elabExpr e, elabSortDir d, elabNullsOrder d⟩
  have hkeys : (order.map fun (name, dir) => (Cypher.Expr.var name, dir)).mapM elabKey = .ok (order.map fun (name, dir) => SortKey.mk (.binding name) (elabSortDir dir) (elabNullsOrder dir)) := by
    induction order with
    | nil => rfl
    | cons p rest ih =>
      obtain ⟨name, dir⟩ := p
      have hhead : elabKey (.var name, dir) = .ok ⟨.binding name, elabSortDir dir, elabNullsOrder dir⟩ := rfl
      exact mapM_except_cons_w hhead ih
  simp only [elabProjection, hnoAgg, Bool.false_eq_true, ↓reduceIte, List.nil_append,
    hsk, hlim, wrapReturnBody, bind, Except.bind, pure, Except.pure]
  erw [hgitems]
  cases order with
  | nil => rfl
  | cons head rest =>
    dsimp only [List.map_cons, List.isEmpty_cons, Except.bind]
    erw [hkeys]
    rfl

private theorem elabProjection_plain_complete (scope : List String) (acc : GraphIR.Node)
    (distinct : Bool) (items : List Cypher.Item) (skip limit : Option Cypher.Expr)
    (gitems : List ProjectionItem) (sk lim : Option Nat)
    (hnoAgg : Cypher.itemsAgg items = false)
    (hgitems : items.mapM (fun | .mk e name _ => do pure (⟨name, ← elabExpr e⟩ : ProjectionItem)) = .ok gitems)
    (hsk : Elaborate.elabConstNat "SKIP" skip = .ok sk)
    (hlim : Elaborate.elabConstNat "LIMIT" limit = .ok lim) :
    Elaborate.elabProjection scope acc (.mk distinct false items [] skip limit) =
      .ok (wrapReturnBody distinct (gitems.map ProjectionItem.alias) sk lim
            (.graphProject .replaceScope gitems .propagateError acc),
           gitems.map ProjectionItem.alias) := by
  exact elabProjection_order_complete scope acc distinct items [] skip limit
    gitems sk lim hnoAgg hgitems hsk hlim

private theorem find_pair_slot (ps : List (String × Sql.Expr)) (p : String × Sql.Expr)
    (hnd : (ps.map Prod.fst).Nodup) (hp_in : p ∈ ps) :
    (ps.map fun q => (q.1, Slot.val q.2)).find? (fun e => e.1 == p.1) = some (p.1, .val p.2) := by
  induction ps with
  | nil => cases hp_in
  | cons q qs ihq =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.mem_cons] at hp_in
    simp only [List.map_cons, List.find?_cons]
    rcases hp_in with rfl | hmem
    · simp
    · have hne : (q.1 == p.1) = false := by
        apply beq_false_of_ne
        intro heq
        exact hnd.1 (heq ▸ List.mem_map_of_mem (f := Prod.fst) hmem)
      simp [hne, ihq hnd.2 hmem]

private theorem mapM_projSlot_val (m : Mapping) (sLevel : Sql.TypeLevel) (ctx : Ctx)
    (gs : List ProjectionItem)
    (hgs : ∀ git ∈ gs, ∃ se, projSlot ctx git = .ok (git.alias, .val se) ∧
      (se.outputType m [sLevel]).isSome = true ∧ se.noAgg = true) :
    ∃ pairs : List (String × Sql.Expr),
      gs.mapM (projSlot ctx) = .ok (pairs.map fun p => (p.1, .val p.2)) ∧
      pairs.map Prod.fst = gs.map ProjectionItem.alias ∧
      (∀ p ∈ pairs, (p.2.outputType m [sLevel]).isSome = true ∧ p.2.noAgg = true) := by
  induction gs with
  | nil => exact ⟨[], rfl, rfl, fun _ h => by cases h⟩
  | cons g rest ih =>
    obtain ⟨se, hse, hty, hna⟩ := hgs g (List.mem_cons_self ..)
    obtain ⟨prest, hprest, hnames, htyr⟩ := ih (fun x hx => hgs x (List.mem_cons_of_mem _ hx))
    refine ⟨(g.alias, se) :: prest, mapM_except_cons_w hse hprest, by simp [hnames], ?_⟩
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hmem
    · exact ⟨hty, hna⟩
    · exact htyr p hmem

private theorem mapM_returnItem_val (m : Mapping) (sLevel : Sql.TypeLevel)
    (ps : List (String × Sql.Expr)) (hnd : (ps.map Prod.fst).Nodup)
    (hps : ∀ p ∈ ps, (p.2.outputType m [sLevel]).isSome = true ∧ p.2.noAgg = true) :
    ∀ (sub : List (String × Sql.Expr)), (∀ p ∈ sub, p ∈ ps) →
      ∃ outItems : List (Sql.Expr × String),
        (sub.map Prod.fst).mapM (returnItem (ps.map fun p => (p.1, .val p.2))) = .ok outItems ∧
        outItems.map Prod.snd = sub.map Prod.fst ∧
        (∀ oi ∈ outItems, (oi.1.outputType m [sLevel]).isSome = true) := by
  intro sub hsub
  induction sub with
  | nil => exact ⟨[], rfl, rfl, fun _ h => by cases h⟩
  | cons p rest ih =>
    obtain ⟨orest, horest, hnames, htyr⟩ := ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
    have hp_in : p ∈ ps := hsub p (List.mem_cons_self ..)
    have hna : p.2.noAgg = true := (hps p hp_in).2
    have hret1 : returnItem (ps.map fun q => (q.1, .val q.2)) p.1 = .ok (p.2, p.1) := by
      simp [returnItem, ctxLookup, find_pair_slot ps p hnd hp_in, ensure, hna,
        bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
    refine ⟨(p.2, p.1) :: orest, mapM_except_cons_w hret1 horest, by simp [hnames], ?_⟩
    intro oi hoi
    simp only [List.mem_cons] at hoi
    rcases hoi with rfl | hmem
    · exact (hps p hp_in).1
    · exact htyr oi hmem

/-- Unified `lowerPlan` completeness for any already-lowered base fragment `F`
followed by `RETURN [DISTINCT] gitems [SKIP sk] [LIMIT lim]`. -/
private theorem lowerPlan_return_complete (m : Mapping) (baseNode : GraphIR.Node) (F : Frag)
    (sLevel : Sql.TypeLevel) (gitems : List ProjectionItem)
    (distinct : Bool) (sk lim : Option Nat)
    (hbase : lower m 0 0 [] baseNode = .ok F)
    (hnd : (gitems.map ProjectionItem.alias).Nodup)
    (hvalid : ∀ nm ∈ gitems.map ProjectionItem.alias, Sql.validOutputName nm = true)
    (hfroms : Sql.fromColumns m [] [] F.froms = some sLevel)
    (hconds : Sql.checkExprs m [sLevel] true F.conds = some ())
    (htf : Sql.checkTableFnFroms m 0 F.conds 0 F.froms = .ok ())
    (hproj : ∀ git ∈ gitems, ∃ se, projSlot F.ctx git = .ok (git.alias, .val se) ∧
      (se.outputType m [sLevel]).isSome = true ∧ se.noAgg = true)
    (keys : List SortKey := []) (ord : List (Nat × SortDir × NullsOrder) := [])
    (hord : keys.mapM (ordinal (gitems.map ProjectionItem.alias)) = .ok ord := by rfl)
    (hordValid : (ord.all fun k => k.1 < gitems.length && k.2.2 != .providerDefined) = true := by rfl) :
    ∃ sql, lowerPlan m ⟨Elaborate.cypherPolicy,
      .graphReturn (gitems.map ProjectionItem.alias) .rowSet
        (wrapReturnBody distinct (gitems.map ProjectionItem.alias) sk lim
          (.graphProject .replaceScope gitems .propagateError baseNode) keys)⟩ = .ok sql := by
  obtain ⟨pairs, hpairs, hpair_names, hpair_tys⟩ := mapM_projSlot_val m sLevel F.ctx gitems hproj
  let pctx : Ctx := pairs.map fun p => (p.1, .val p.2)
  have hpairs_nodup : (pairs.map Prod.fst).Nodup := by rw [hpair_names]; exact hnd
  obtain ⟨outItems, houtItems, houtNames, houtTys⟩ :=
    mapM_returnItem_val m sLevel pairs hpairs_nodup hpair_tys pairs (fun _ h => h)
  let off : Nat := sk.getD 0
  let q : Sql.Select := .mk distinct outItems F.froms F.conds none ord off lim
  have hvalid_out : (outItems.map Prod.snd).all Sql.validOutputName = true := by
    rw [List.all_eq_true]
    intro nm hnm
    rw [houtNames, hpair_names] at hnm
    exact hvalid nm hnm
  have hnodup_out : (outItems.map Prod.snd).Nodup := by
    rw [houtNames]; exact hpairs_nodup
  have hlen : outItems.length = gitems.length := by
    have he := congrArg List.length (houtNames.trans hpair_names)
    simpa only [List.length_map] using he
  have hvalid_ord : (ord.all fun k => k.1 < outItems.length && k.2.2 != .providerDefined) = true := by
    rw [hlen]
    exact hordValid
  have hbounded : (ord.all fun k => k.1 < outItems.length) = true := by
    exact List.all_eq_true.mpr fun k hk => (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hvalid_ord _ hk)).1
  have hschema : (q.outputSchema m []).isSome = true := by
    have hpt := projTypes_complete_w m [sLevel] outItems houtTys
    obtain ⟨ts, hts⟩ := Option.isSome_iff_exists.mp hpt
    have hqs := outputSchema_mk_complete_w m distinct outItems F.froms F.conds ord off lim
      sLevel ts hvalid_out hvalid_ord hnodup_out hfroms hconds hts
    simp [q, hqs]
  have hcheckOut : Sql.checkOutput m q = .ok () := by
    simp [q, Sql.checkOutput, hvalid_out, hnodup_out, hbounded, htf, hschema, ensure,
      bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
  have hproj_lower : lower m 0 0 [] (.graphProject .replaceScope gitems .propagateError baseNode) =
      .ok ⟨F.froms, F.conds, pctx⟩ := by
    simp only [lower, hbase, ensure, beq_self_eq_true, Bool.and_self, if_true,
      bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
    have hpairs' : List.mapM (projSlot F.ctx) gitems = .ok pctx := hpairs
    rw [hpairs']
  have hret_lower : lowerReturn m (.graphReturn (gitems.map ProjectionItem.alias) .rowSet
      (wrapReturnBody distinct (gitems.map ProjectionItem.alias) sk lim
        (.graphProject .replaceScope gitems .propagateError baseNode) keys)) = .ok q := by
    rw [← hpair_names] at hord
    cases keys <;> cases distinct <;> cases sk <;> cases lim <;>
      simp only [lowerReturn, wrapReturnBody, peelSlice, peelSort, peelDistinct,
        Option.all_none, Option.all_some, beq_self_eq_true, Bool.false_eq_true,
        if_false, if_true, ensure, hproj_lower, ← hpair_names, decide_eq_true hpairs_nodup,
        pctx, houtItems, hord, Option.isSome_none, Option.isSome_some,
        bind, Except.bind, pure, Except.pure, Functor.map, Except.map,
        q, off, Option.getD_none, Option.getD_some]
  refine ⟨q, ?_⟩
  have hpol : policySupported Elaborate.cypherPolicy = true := rfl
  simp [lowerPlan, hpol, ensure, lowerQuery, hret_lower, hcheckOut,
    bind, Except.bind, pure, Except.pure, Functor.map, Except.map]

/-- Helper for lowering a single comparison `.call (elabCmpCallName op) [ga, gb]`
whose arguments are non-binding scalar expressions. -/
private theorem lowerExpr_cmp_nonBinding (ctx : Ctx) (op : Cypher.CmpOp)
    (ga gb : GraphIR.Expr) (sa sb : Sql.Expr)
    (hnb : ∀ x, ga ≠ .binding x)
    (ha : lowerExpr ctx ga = .ok sa) (hb : lowerExpr ctx gb = .ok sb) :
    lowerExpr ctx (.call (elabCmpCallName op) [ga, gb]) = .ok (.cmp (cmpOpToBasic op) sa sb) := by
  have hhl : hasLabelExpr ctx (elabCmpCallName op) [ga, gb] = none := by
    cases op <;> rfl
  have hnc : nodeCmp ctx (elabCmpCallName op) [ga, gb] = none := by
    cases ga with
    | binding x => exact absurd rfl (hnb x)
    | lit _ | property _ _ _ | call _ _ | binary _ _ _ | stringPredicate _ _ _
    | not _ | isNull _ | isNotNull _ | caseWhen _ _ | list _ =>
      cases op <;> rfl
  have hck := callKind_elabCmp op
  simp only [lowerExpr, hhl, hnc, lowerAll, ha, hb, List.length_cons, List.length_nil, hck,
    bind, Except.bind, pure, Except.pure]

/-! ## 1. Node Scan + `WHERE` + `RETURN` + optional `DISTINCT` + optional `SKIP`/`LIMIT` -/

/-- AST of `MATCH (a:ls) [WHERE pred] RETURN [DISTINCT] items [SKIP skip] [LIMIT limit]`. -/
def nodeQuery (a : String) (ls : List String) (pred : Option Cypher.Expr)
    (distinct : Bool) (items : List Cypher.Item) (skip limit : Option Cypher.Expr) : Cypher.Query :=
  .mk [
    .match false [.mk none (.mk (.mk (some a) ls none) [])] pred,
    .return (.mk distinct false items [] skip limit)
  ] []

/-- Typed scalar expression over a single scanned node `a`: either a valid literal
or a mapped property `a.prop` with known SQL `OutputType`. -/
inductive NodeValTyped (m : Mapping) (sLevel : Sql.TypeLevel) (a : String) (nm : NodeMapping) :
    Cypher.Expr → Sql.OutputType → Prop where
  | lit (l : Cypher.Literal) :
      ValidLit l →
      NodeValTyped m sLevel a nm (.lit l) (litOutputType l)
  | prop (prop col : String) (t : Sql.OutputType) :
      nm.properties.filter (·.1 == prop) = [(prop, col)] →
      (Sql.Expr.col 0 0 col).outputType m [sLevel] = some t →
      NodeValTyped m sLevel a nm (.prop (.var a) prop) t

/-- Predicate expressions in `WHERE` for a single scanned node `a`:
type-compatible scalar comparisons (`=`, `<>`, `<`, `<=`, `>`, `>=`),
boolean connectives (`AND`, `OR`, `NOT`), null tests (`IS NULL`, `IS NOT NULL`),
and boolean literals. -/
inductive NodePredExpr (m : Mapping) (sLevel : Sql.TypeLevel) (a : String) (nm : NodeMapping) :
    Cypher.Expr → Prop where
  | litBool (b : Bool) : NodePredExpr m sLevel a nm (.lit (.bool b))
  | cmp (op : Cypher.CmpOp) {e₁ e₂ : Cypher.Expr} {t₁ t₂ : Sql.OutputType} :
      NodeValTyped m sLevel a nm e₁ t₁ →
      NodeValTyped m sLevel a nm e₂ t₂ →
      Sql.OutputType.Compatible t₁ t₂ →
      NodePredExpr m sLevel a nm (.cmp e₁ [(op, e₂)])
  | and {e₁ e₂ : Cypher.Expr} :
      NodePredExpr m sLevel a nm e₁ → NodePredExpr m sLevel a nm e₂ →
      NodePredExpr m sLevel a nm (.and e₁ e₂)
  | or {e₁ e₂ : Cypher.Expr} :
      NodePredExpr m sLevel a nm e₁ → NodePredExpr m sLevel a nm e₂ →
      NodePredExpr m sLevel a nm (.or e₁ e₂)
  | not {e : Cypher.Expr} :
      NodePredExpr m sLevel a nm e →
      NodePredExpr m sLevel a nm (.not e)
  | isNull {e : Cypher.Expr} {t : Sql.OutputType} :
      NodeValTyped m sLevel a nm e t →
      NodePredExpr m sLevel a nm (.isNull e)
  | isNotNull {e : Cypher.Expr} {t : Sql.OutputType} :
      NodeValTyped m sLevel a nm e t →
      NodePredExpr m sLevel a nm (.isNotNull e)

/-- Sufficient schema, predicate, projection, alias, and window conditions for
`MATCH (a:L) [WHERE pred] RETURN [DISTINCT] items [SKIP skip] [LIMIT limit]`
to compile through `compileCypher`. -/
structure NodeFragmentOk (m : Mapping) (a L : String) (nm : NodeMapping)
    (pred : Option Cypher.Expr) (items : List Cypher.Item)
    (skip limit : Option Cypher.Expr) : Prop where
  node_map : m.nodes.filter (fun n => n.canMatch (.allOf [L])) = [nm]
  no_subtypes : nm.subtypes = none
  no_table_fns : m.tableFunctions = []
  aliases_nodup : (items.map itemAlias).Nodup
  aliases_ok : ∀ it ∈ items, Sql.validOutputName (itemAlias it) = true
  skip_ok : ValidConstNat skip
  limit_ok : ValidConstNat limit
  typed : ∃ sLevel,
    Sql.fromColumns m [] [] [.item (.table nm.table)] = some sLevel ∧
    (∀ p, pred = some p → NodePredExpr m sLevel a nm p) ∧
    (∀ it ∈ items, ∃ t, NodeValTyped m sLevel a nm it.expr t)

private theorem nodeVal_lower {m : Mapping} {sLevel : Sql.TypeLevel} {a : String} {nm : NodeMapping}
    {e : Cypher.Expr} {t : Sql.OutputType} (h : NodeValTyped m sLevel a nm e t) :
    ∃ ge se,
      elabExpr e = .ok ge ∧
      (∀ x, ge ≠ .binding x) ∧
      lowerExpr [(a, .node 0 0 nm "")] ge = .ok se ∧
      se.outputType m [sLevel] = some t ∧
      se.noAgg = true ∧
      e.hasAgg = false := by
  cases h with
  | lit l hvl =>
    refine ⟨.lit (elabLit l), .lit (elabLit l), rfl, (fun _ hc => by cases hc),
      by simp [lowerExpr], outputType_elabLit m [sLevel] hvl, rfl, rfl⟩
  | prop prop col t hcol hty =>
    refine ⟨.property a prop .nullOnMissing, .col 0 0 col, rfl, (fun _ hc => by cases hc),
      ?_, hty, rfl, rfl⟩
    simp [lowerExpr, ctxLookup, propCol, findUnique, hcol,
      bind, Except.bind, pure, Except.pure, String.empty_append]

private theorem nodePred_lower {m : Mapping} {sLevel : Sql.TypeLevel} {a : String} {nm : NodeMapping}
    {p : Cypher.Expr} (h : NodePredExpr m sLevel a nm p) :
    ∃ gp sp,
      elabExpr p = .ok gp ∧
      lowerExpr [(a, .node 0 0 nm "")] gp = .ok sp ∧
      sp.outputType m [sLevel] = some .boolean := by
  induction h with
  | litBool b =>
    exact ⟨.lit (.bool b), .lit (.bool b), rfl, by simp [lowerExpr], rfl⟩
  | cmp op h₁ h₂ hcompat =>
    obtain ⟨g₁, s₁, hg₁, hnb₁, hs₁, ht₁, _, _⟩ := nodeVal_lower h₁
    obtain ⟨g₂, s₂, hg₂, _, hs₂, ht₂, _, _⟩ := nodeVal_lower h₂
    refine ⟨.call (elabCmpCallName op) [g₁, g₂], .cmp (cmpOpToBasic op) s₁ s₂, ?_, ?_, ?_⟩
    · simp [elabExpr, elabCmpRest, elabCmpChain, hg₁, hg₂, bind, Except.bind, pure, Except.pure]
    · exact lowerExpr_cmp_nonBinding _ op g₁ g₂ s₁ s₂ hnb₁ hs₁ hs₂
    · exact outputType_cmp_compatible m [sLevel] (cmpOpToBasic op) s₁ s₂ _ _ ht₁ ht₂ hcompat
  | and _ _ ih₁ ih₂ =>
    obtain ⟨g₁, s₁, hg₁, hs₁, ht₁⟩ := ih₁
    obtain ⟨g₂, s₂, hg₂, hs₂, ht₂⟩ := ih₂
    refine ⟨.binary .and g₁ g₂, .and s₁ s₂, ?_, ?_, ?_⟩
    · simp [elabExpr, hg₁, hg₂, bind, Except.bind, pure, Except.pure]
    · simp [lowerExpr, hs₁, hs₂, cmpOfBinary, arithOfBinary, bind, Except.bind, pure, Except.pure]
    · simp [Sql.Expr.outputType, ht₁, ht₂, Sql.OutputType.isPredicate,
        guard, pure, Option.pure_def, bind, Option.bind]
  | or _ _ ih₁ ih₂ =>
    obtain ⟨g₁, s₁, hg₁, hs₁, ht₁⟩ := ih₁
    obtain ⟨g₂, s₂, hg₂, hs₂, ht₂⟩ := ih₂
    refine ⟨.binary .or g₁ g₂, .or s₁ s₂, ?_, ?_, ?_⟩
    · simp [elabExpr, hg₁, hg₂, bind, Except.bind, pure, Except.pure]
    · simp [lowerExpr, hs₁, hs₂, cmpOfBinary, arithOfBinary, bind, Except.bind, pure, Except.pure]
    · simp [Sql.Expr.outputType, ht₁, ht₂, Sql.OutputType.isPredicate,
        guard, pure, Option.pure_def, bind, Option.bind]
  | not _ ih =>
    obtain ⟨g, s, hg, hs, ht⟩ := ih
    refine ⟨.not g, .not s, ?_, ?_, ?_⟩
    · simp [elabExpr, hg, bind, Except.bind, pure, Except.pure]
    · simp [lowerExpr, hs, bind, Except.bind, pure, Except.pure]
    · simp [Sql.Expr.outputType, ht, Sql.OutputType.isPredicate,
        guard, pure, Option.pure_def, bind, Option.bind]
  | isNull hv =>
    obtain ⟨g, s, hg, hnb, hs, ht, _, _⟩ := nodeVal_lower hv
    have hpres : lowerPresence [(a, .node 0 0 nm "")] g = .ok s := by
      cases g with
      | binding x => exact absurd rfl (hnb x)
      | _ => simpa [lowerPresence] using hs
    refine ⟨.isNull g, .isNull s, ?_, ?_, ?_⟩
    · simp [elabExpr, hg, bind, Except.bind, pure, Except.pure]
    · simp [lowerExpr, hpres, bind, Except.bind, pure, Except.pure]
    · simp [Sql.Expr.outputType, ht, pure, Option.pure_def, bind, Option.bind]
  | isNotNull hv =>
    obtain ⟨g, s, hg, hnb, hs, ht, _, _⟩ := nodeVal_lower hv
    have hpres : lowerPresence [(a, .node 0 0 nm "")] g = .ok s := by
      cases g with
      | binding x => exact absurd rfl (hnb x)
      | _ => simpa [lowerPresence] using hs
    refine ⟨.isNotNull g, .isNotNull s, ?_, ?_, ?_⟩
    · simp [elabExpr, hg, bind, Except.bind, pure, Except.pure]
    · simp [lowerExpr, hpres, bind, Except.bind, pure, Except.pure]
    · simp [Sql.Expr.outputType, ht, pure, Option.pure_def, bind, Option.bind]

private theorem nodeItems_noAgg {m : Mapping} {sLevel : Sql.TypeLevel} {a : String}
    {nm : NodeMapping} {items : List Cypher.Item}
    (h : ∀ it ∈ items, ∃ t, NodeValTyped m sLevel a nm it.expr t) :
    Cypher.itemsAgg items = false := by
  induction items with
  | nil => rfl
  | cons it rest ih =>
    cases it with
    | mk e name expl =>
      obtain ⟨_, ht⟩ := h _ (List.mem_cons_self ..)
      have h1 : e.hasAgg = false := by cases ht <;> rfl
      have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      simpa [Cypher.itemsAgg, Cypher.Item.expr, h1] using h2

private theorem nodeItems_elab_lower {m : Mapping} {sLevel : Sql.TypeLevel} {a : String}
    {nm : NodeMapping} {items : List Cypher.Item}
    (h : ∀ it ∈ items, ∃ t, NodeValTyped m sLevel a nm it.expr t) :
    ∃ gitems,
      items.mapM (fun | .mk e name _ => do pure (⟨name, ← elabExpr e⟩ : ProjectionItem)) = .ok gitems ∧
      gitems.map ProjectionItem.alias = items.map itemAlias ∧
      ∀ git ∈ gitems, ∃ se,
        projSlot [(a, .node 0 0 nm "")] git = .ok (git.alias, .val se) ∧
        (se.outputType m [sLevel]).isSome = true ∧ se.noAgg = true := by
  induction items with
  | nil => exact ⟨[], rfl, rfl, fun _ h => by cases h⟩
  | cons it rest ih =>
    cases it with
    | mk e name expl =>
      obtain ⟨t, ht⟩ := h _ (List.mem_cons_self ..)
      obtain ⟨ge, se, hge, hnb, hse, hty, hna, _⟩ := nodeVal_lower ht
      dsimp only [Cypher.Item.expr] at hge
      obtain ⟨grest, hgrest, haliases, hslots⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      have h1 : (do pure (⟨name, ← elabExpr e⟩ : ProjectionItem)) = .ok ⟨name, ge⟩ := by
        simp [hge, bind, Except.bind, pure, Except.pure]
      have hps : projSlot [(a, .node 0 0 nm "")] ⟨name, ge⟩ = .ok (name, .val se) := by
        cases ge with
        | binding x => exact absurd rfl (hnb x)
        | _ => simp [projSlot, hse, bind, Except.bind, pure, Except.pure]
      refine ⟨⟨name, ge⟩ :: grest, mapM_except_cons_w h1 hgrest, by simp [itemAlias, haliases], ?_⟩
      intro git hgit
      simp only [List.mem_cons] at hgit
      rcases hgit with rfl | hmem
      · exact ⟨se, hps, by simp [hty], hna⟩
      · exact hslots git hmem

/-- Compilation completeness for typed node scans ordered by projected aliases. -/
theorem compileCypher_complete_node_where_return_order
    (m : Mapping) (a L : String) (nm : NodeMapping)
    (pred : Option Cypher.Expr) (distinct : Bool)
    (items : List Cypher.Item) (order : List (String × Cypher.SortDir))
    (skip limit : Option Cypher.Expr)
    (hok : NodeFragmentOk m a L nm pred items skip limit)
    (horder : ∀ p ∈ order, p.1 ∈ items.map itemAlias) :
    ∃ sql', compileCypher m (.mk [
        .match false [.mk none (.mk (.mk (some a) [L] none) [])] pred,
        .return (.mk distinct false items
          (order.map fun (name, dir) => (.var name, dir)) skip limit)] []) = .ok sql' := by
  obtain ⟨sLevel, hsFroms, hpredOk, hitemsOk⟩ := hok.typed
  have hnoAgg := nodeItems_noAgg hitemsOk
  obtain ⟨gitems, hgitems, haliases, hslots⟩ := nodeItems_elab_lower hitemsOk
  obtain ⟨sk, hsk⟩ := elabConstNat_valid "SKIP" hok.skip_ok
  obtain ⟨lim, hlim⟩ := elabConstNat_valid "LIMIT" hok.limit_ok
  have hscan : lower m 0 0 [] (.graphNodeScan "default" a (.allOf [L])) =
      .ok ⟨[.item (.table nm.table)], [], [(a, .node 0 0 nm "")]⟩ := by
    simp [lower, findUnique, hok.node_map, labelConds, hok.no_subtypes,
      bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
  have hnd : (gitems.map ProjectionItem.alias).Nodup := by
    rw [haliases]; exact hok.aliases_nodup
  have hvalid : ∀ nm' ∈ gitems.map ProjectionItem.alias, Sql.validOutputName nm' = true := by
    intro nm' hnm'
    rw [haliases] at hnm'
    simp only [List.mem_map] at hnm'
    obtain ⟨it, hit, rfl⟩ := hnm'
    exact hok.aliases_ok it hit
  let keys := order.map fun (name, dir) => SortKey.mk (.binding name) (elabSortDir dir) (elabNullsOrder dir)
  obtain ⟨ord, hord, hordValid⟩ := ordinals_complete (gitems.map ProjectionItem.alias) order
    (fun p hp => haliases.symm ▸ horder p hp)
  have ho : (ord.all fun k => k.1 < gitems.length && k.2.2 != .providerDefined) = true := by
    simpa only [List.length_map] using hordValid
  cases pred with
  | none =>
    let baseNode : GraphIR.Node := .graphNodeScan "default" a (.allOf [L])
    have helab : Elaborate.elaborate (.mk [
        .match false [.mk none (.mk (.mk (some a) [L] none) [])] none,
        .return (.mk distinct false items
          (order.map fun (name, dir) => (.var name, dir)) skip limit)] []) =
        .ok ⟨Elaborate.cypherPolicy, .graphReturn (gitems.map ProjectionItem.alias) .rowSet
          (wrapReturnBody distinct (gitems.map ProjectionItem.alias) sk lim
            (.graphProject .replaceScope gitems .propagateError baseNode) keys)⟩ := by
      have hproj := elabProjection_order_complete [a] baseNode distinct items order skip limit
        gitems sk lim hnoAgg hgitems hsk hlim
      simp only [Elaborate.elaborate, Elaborate.elabClauses, Elaborate.elabUnions,
        Elaborate.elabClause, matchHistoryName_node,
        matchHistoryName_hop, Option.isSome_none, Elaborate.elabMatchParts, Elaborate.elabPatternPart,
        Elaborate.elabChain, Elaborate.elabPropMapFilters, Elaborate.elabLabels,
        List.length_cons, List.length_nil, Nat.lt_irrefl, List.contains_nil,
        Bool.false_eq_true, if_false, List.nil_append, List.foldl_nil,
        bind, Except.bind, pure, Except.pure]
      erw [hproj]
      rfl
    have htf : Sql.checkTableFnFroms m 0 [] 0 [.item (.table nm.table)] = .ok () := by
      simp [Sql.checkTableFnFroms, Sql.checkTableFnItems, Sql.checkTableFnItem, hok.no_table_fns,
        bind, Except.bind, pure, Except.pure]
    obtain ⟨sql, hlower⟩ := lowerPlan_return_complete m baseNode
      ⟨[.item (.table nm.table)], [], [(a, .node 0 0 nm "")]⟩
      sLevel gitems distinct sk lim hscan hnd hvalid hsFroms rfl htf hslots keys ord hord ho
    exact ⟨Sql.optimizeFor m sql, by
      simp [compileCypher, helab, hlower, bind, Except.bind, pure, Except.pure]⟩
  | some p =>
    obtain ⟨gp, sp, hgp, hsp, hspTy⟩ := nodePred_lower (hpredOk p rfl)
    let baseNode : GraphIR.Node := .graphFilter gp (.graphNodeScan "default" a (.allOf [L]))
    have helab : Elaborate.elaborate (.mk [
        .match false [.mk none (.mk (.mk (some a) [L] none) [])] (some p),
        .return (.mk distinct false items
          (order.map fun (name, dir) => (.var name, dir)) skip limit)] []) =
        .ok ⟨Elaborate.cypherPolicy, .graphReturn (gitems.map ProjectionItem.alias) .rowSet
          (wrapReturnBody distinct (gitems.map ProjectionItem.alias) sk lim
            (.graphProject .replaceScope gitems .propagateError baseNode) keys)⟩ := by
      have hproj := elabProjection_order_complete [a] baseNode distinct items order skip limit
        gitems sk lim hnoAgg hgitems hsk hlim
      simp only [Elaborate.elaborate, Elaborate.elabClauses, Elaborate.elabUnions,
        Elaborate.elabClause, matchHistoryName_node,
        matchHistoryName_hop, Option.isSome_none, Elaborate.elabMatchParts, Elaborate.elabPatternPart,
        Elaborate.elabChain, Elaborate.elabPropMapFilters, Elaborate.elabLabels,
        List.length_cons, List.length_nil, Nat.lt_irrefl, List.contains_nil,
        Bool.false_eq_true, if_false, List.nil_append, List.foldl_nil, hgp,
        bind, Except.bind, pure, Except.pure]
      erw [hproj]
      rfl
    have hfilt : lower m 0 0 [] baseNode =
        .ok ⟨[.item (.table nm.table)], [sp], [(a, .node 0 0 nm "")]⟩ := by
      simp [baseNode, lower, hscan, hsp, bind, Except.bind, pure, Except.pure]
    have hconds : Sql.checkExprs m [sLevel] true [sp] = some () :=
      checkExprs_singleton_bool m [sLevel] sp hspTy
    have htf : Sql.checkTableFnFroms m 0 [sp] 0 [.item (.table nm.table)] = .ok () := by
      simp [Sql.checkTableFnFroms, Sql.checkTableFnItems, Sql.checkTableFnItem, hok.no_table_fns,
        bind, Except.bind, pure, Except.pure]
    obtain ⟨sql, hlower⟩ := lowerPlan_return_complete m baseNode
      ⟨[.item (.table nm.table)], [sp], [(a, .node 0 0 nm "")]⟩
      sLevel gitems distinct sk lim hfilt hnd hvalid hsFroms hconds htf hslots keys ord hord ho
    exact ⟨Sql.optimizeFor m sql, by
      simp [compileCypher, helab, hlower, bind, Except.bind, pure, Except.pure]⟩

/-- Compilation completeness for the unordered node-scan fragment. -/
theorem compileCypher_complete_node_where_return
    (m : Mapping) (a L : String) (nm : NodeMapping)
    (pred : Option Cypher.Expr) (distinct : Bool)
    (items : List Cypher.Item) (skip limit : Option Cypher.Expr)
    (hok : NodeFragmentOk m a L nm pred items skip limit) :
    ∃ sql', compileCypher m (nodeQuery a [L] pred distinct items skip limit) = .ok sql' :=
  compileCypher_complete_node_where_return_order m a L nm pred distinct items [] skip limit hok
    (fun _ h => nomatch h)

/-- **Paired completeness + end-to-end soundness for `MATCH (a:L) [WHERE pred] RETURN items [SKIP s] [LIMIT l]`:**
combines `compileCypher_complete_node_where_return` with `end_to_end_match_where_return`. -/
theorem compileCypher_complete_and_correct_node_where_return
    (m : Mapping) (db : Tables CypherScalar) (hv : ValidDb m db) (href : RefIntegrity m db)
    (hnn : NotNullDb m db)
    (params : List (String × Cypher.Value)) (procs : Cypher.Procs)
    (a L : String) (nm : NodeMapping) (pred : Option Cypher.Expr)
    (items : List Cypher.Item) (skip limit : Option Cypher.Expr)
    (hok : NodeFragmentOk m a L nm pred items skip limit)
    (hcorePred : ∀ p, pred = some p → ∀ r gr,
      RowRel (graphOf m db) r gr → CoreExpr (graphOf m db) ⟨embedGraph (graphOf m db), params, procs⟩ r gr p)
    (hcoreItems : ∀ it ∈ items, ∀ r gr,
      RowRel (graphOf m db) r gr → CoreExpr (graphOf m db) ⟨embedGraph (graphOf m db), params, procs⟩ r gr it.expr) :
    ∃ sql', compileCypher m (nodeQuery a [L] pred false items skip limit) = .ok sql' ∧
      ∀ {rows : List Cypher.Row},
        Cypher.run ⟨embedGraph (graphOf m db), params, procs⟩
          (nodeQuery a [L] pred false items skip limit) = .ok rows →
        ResultContract m sql' ∧
        Forall2 (OutRowRel (graphOf m db)) rows ((evalQuery db sql').map outS) := by
  obtain ⟨sql', hcomp⟩ := compileCypher_complete_node_where_return m a L nm pred false items skip limit hok
  obtain ⟨_, _, _, hitemsOk⟩ := hok.typed
  have hnoAgg := nodeItems_noAgg hitemsOk
  have hnd : (items.map fun | .mk _ n _ => n).Nodup := hok.aliases_nodup
  exact ⟨sql', hcomp, fun hrun =>
    end_to_end_match_where_return m db hv href hnn params procs a [L] pred items skip limit
      hnoAgg hnd hcorePred hcoreItems hcomp hrun⟩

/-! ## 2. Single-Hop + `WHERE` + `RETURN` + optional `DISTINCT` + optional `SKIP`/`LIMIT` -/

/-- AST of `MATCH (a:ls1)-[rv:rtypes dir]->(b:ls2) [WHERE pred] RETURN [DISTINCT] items [SKIP skip] [LIMIT limit]`. -/
def hopQueryExt (a b : String) (ls1 ls2 : List String) (rv : Option String)
    (rtypes : List String) (dir : Cypher.Direction) (pred : Option Cypher.Expr)
    (distinct : Bool) (items : List Cypher.Item) (skip limit : Option Cypher.Expr) : Cypher.Query :=
  .mk [
    .match false [.mk none (.mk (.mk (some a) ls1 none) [(.mk rv rtypes none dir none, .mk (some b) ls2 none)])] pred,
    .return (.mk distinct false items [] skip limit)
  ] []

/-- Typed scalar expression over a single-hop context `(a, b)`: a valid literal,
a mapped property of `a` (FROM position 0), or a mapped property of `b` (FROM position 2). -/
inductive HopValTyped (m : Mapping) (sLevel : Sql.TypeLevel) (a b : String)
    (snm tnm : NodeMapping) : Cypher.Expr → Sql.OutputType → Prop where
  | lit (l : Cypher.Literal) :
      ValidLit l →
      HopValTyped m sLevel a b snm tnm (.lit l) (litOutputType l)
  | srcProp (prop col : String) (t : Sql.OutputType) :
      snm.properties.filter (·.1 == prop) = [(prop, col)] →
      (Sql.Expr.col 0 0 col).outputType m [sLevel] = some t →
      HopValTyped m sLevel a b snm tnm (.prop (.var a) prop) t
  | tgtProp (prop col : String) (t : Sql.OutputType) :
      tnm.properties.filter (·.1 == prop) = [(prop, col)] →
      (Sql.Expr.col 0 2 col).outputType m [sLevel] = some t →
      HopValTyped m sLevel a b snm tnm (.prop (.var b) prop) t

/-- Predicate expressions in `WHERE` over a single-hop context `(a, b)`:
compatible comparisons between source/target properties and literals, boolean
connectives (`AND`, `OR`, `NOT`), null tests (`IS NULL`, `IS NOT NULL`), and boolean literals. -/
inductive HopPredExpr (m : Mapping) (sLevel : Sql.TypeLevel) (a b : String)
    (snm tnm : NodeMapping) : Cypher.Expr → Prop where
  | litBool (bv : Bool) : HopPredExpr m sLevel a b snm tnm (.lit (.bool bv))
  | cmp (op : Cypher.CmpOp) {e₁ e₂ : Cypher.Expr} {t₁ t₂ : Sql.OutputType} :
      HopValTyped m sLevel a b snm tnm e₁ t₁ →
      HopValTyped m sLevel a b snm tnm e₂ t₂ →
      Sql.OutputType.Compatible t₁ t₂ →
      HopPredExpr m sLevel a b snm tnm (.cmp e₁ [(op, e₂)])
  | and {e₁ e₂ : Cypher.Expr} :
      HopPredExpr m sLevel a b snm tnm e₁ → HopPredExpr m sLevel a b snm tnm e₂ →
      HopPredExpr m sLevel a b snm tnm (.and e₁ e₂)
  | or {e₁ e₂ : Cypher.Expr} :
      HopPredExpr m sLevel a b snm tnm e₁ → HopPredExpr m sLevel a b snm tnm e₂ →
      HopPredExpr m sLevel a b snm tnm (.or e₁ e₂)
  | not {e : Cypher.Expr} :
      HopPredExpr m sLevel a b snm tnm e →
      HopPredExpr m sLevel a b snm tnm (.not e)
  | isNull {e : Cypher.Expr} {t : Sql.OutputType} :
      HopValTyped m sLevel a b snm tnm e t →
      HopPredExpr m sLevel a b snm tnm (.isNull e)
  | isNotNull {e : Cypher.Expr} {t : Sql.OutputType} :
      HopValTyped m sLevel a b snm tnm e t →
      HopPredExpr m sLevel a b snm tnm (.isNotNull e)

/-- Sufficient schema, predicate, projection, alias, and window conditions for
`MATCH (a:L1)-[:R]->(b:L2) [WHERE pred] RETURN [DISTINCT] items [SKIP skip] [LIMIT limit]`
to compile through `compileCypher`. -/
structure HopWhereFragmentOk (m : Mapping) (a b L1 L2 R : String)
    (snm tnm : NodeMapping) (em : EdgeMapping)
    (pred : Option Cypher.Expr) (items : List Cypher.Item)
    (skip limit : Option Cypher.Expr) : Prop where
  b_ne_a : b ≠ a
  nodup_nodes : (m.nodes.map (·.label)).Nodup
  src_node : m.nodes.filter (fun nm => nm.canMatch (.allOf [L1])) = [snm]
  src_no_subtypes : snm.subtypes = none
  rel_map : relMapping m (hopExpandSpec a b [L2] none [R] .right) snm.label = .ok (.table em)
  tgt_node : m.nodes.filter (fun nm => nm.label == em.targetLabel) = [tnm]
  tgt_no_subtypes : tnm.subtypes = none
  src_keys : checkKeys snm.key em.sourceKey "relationship source" = .ok ()
  tgt_keys : checkKeys em.targetKey tnm.key "relationship target" = .ok ()
  em_props_nodup : (em.properties.map (·.1)).Nodup
  no_table_fns : m.tableFunctions = []
  aliases_nodup : (items.map itemAlias).Nodup
  aliases_ok : ∀ it ∈ items, Sql.validOutputName (itemAlias it) = true
  skip_ok : ValidConstNat skip
  limit_ok : ValidConstNat limit
  froms_typed : ∃ sLevel,
    Sql.fromColumns m [] [] [.item (.table snm.table), .item (.table em.table), .item (.table tnm.table)] =
      some sLevel ∧
    Sql.checkExprs m [sLevel] true
      (eqExprs (nodeKey 0 0 snm "") (cols 0 1 "" em.sourceKey) ++
        eqExprs (cols 0 1 "" em.targetKey) (nodeKey 0 2 tnm "")) = some () ∧
    (∀ p, pred = some p → HopPredExpr m sLevel a b snm tnm p) ∧
    (∀ it ∈ items, ∃ t, HopValTyped m sLevel a b snm tnm it.expr t)

private theorem hopVal_lower {m : Mapping} {sLevel : Sql.TypeLevel} {a b : String}
    {snm tnm : NodeMapping} (hba : b ≠ a)
    {e : Cypher.Expr} {t : Sql.OutputType} (h : HopValTyped m sLevel a b snm tnm e t) :
    ∃ ge se,
      elabExpr e = .ok ge ∧
      (∀ x, ge ≠ .binding x) ∧
      lowerExpr [(b, .node 0 2 tnm ""), (a, .node 0 0 snm "")] ge = .ok se ∧
      se.outputType m [sLevel] = some t ∧
      se.noAgg = true ∧
      e.hasAgg = false := by
  cases h with
  | lit l hvl =>
    refine ⟨.lit (elabLit l), .lit (elabLit l), rfl, (fun _ hc => by cases hc),
      by simp [lowerExpr], outputType_elabLit m [sLevel] hvl, rfl, rfl⟩
  | srcProp prop col t hcol hty =>
    have hba_eq : (b == a) = false := beq_false_of_ne hba
    refine ⟨.property a prop .nullOnMissing, .col 0 0 col, rfl, (fun _ hc => by cases hc),
      ?_, hty, rfl, rfl⟩
    simp [lowerExpr, ctxLookup, hba_eq, propCol, findUnique, hcol,
      bind, Except.bind, pure, Except.pure, String.empty_append]
  | tgtProp prop col t hcol hty =>
    refine ⟨.property b prop .nullOnMissing, .col 0 2 col, rfl, (fun _ hc => by cases hc),
      ?_, hty, rfl, rfl⟩
    simp [lowerExpr, ctxLookup, propCol, findUnique, hcol,
      bind, Except.bind, pure, Except.pure, String.empty_append]

private theorem hopPred_lower {m : Mapping} {sLevel : Sql.TypeLevel} {a b : String}
    {snm tnm : NodeMapping} (hba : b ≠ a)
    {p : Cypher.Expr} (h : HopPredExpr m sLevel a b snm tnm p) :
    ∃ gp sp,
      elabExpr p = .ok gp ∧
      lowerExpr [(b, .node 0 2 tnm ""), (a, .node 0 0 snm "")] gp = .ok sp ∧
      sp.outputType m [sLevel] = some .boolean := by
  induction h with
  | litBool bv =>
    exact ⟨.lit (.bool bv), .lit (.bool bv), rfl, by simp [lowerExpr], rfl⟩
  | cmp op h₁ h₂ hcompat =>
    obtain ⟨g₁, s₁, hg₁, hnb₁, hs₁, ht₁, _, _⟩ := hopVal_lower hba h₁
    obtain ⟨g₂, s₂, hg₂, _, hs₂, ht₂, _, _⟩ := hopVal_lower hba h₂
    refine ⟨.call (elabCmpCallName op) [g₁, g₂], .cmp (cmpOpToBasic op) s₁ s₂, ?_, ?_, ?_⟩
    · simp [elabExpr, elabCmpRest, elabCmpChain, hg₁, hg₂, bind, Except.bind, pure, Except.pure]
    · exact lowerExpr_cmp_nonBinding _ op g₁ g₂ s₁ s₂ hnb₁ hs₁ hs₂
    · exact outputType_cmp_compatible m [sLevel] (cmpOpToBasic op) s₁ s₂ _ _ ht₁ ht₂ hcompat
  | and _ _ ih₁ ih₂ =>
    obtain ⟨g₁, s₁, hg₁, hs₁, ht₁⟩ := ih₁
    obtain ⟨g₂, s₂, hg₂, hs₂, ht₂⟩ := ih₂
    refine ⟨.binary .and g₁ g₂, .and s₁ s₂, ?_, ?_, ?_⟩
    · simp [elabExpr, hg₁, hg₂, bind, Except.bind, pure, Except.pure]
    · simp [lowerExpr, hs₁, hs₂, cmpOfBinary, arithOfBinary, bind, Except.bind, pure, Except.pure]
    · simp [Sql.Expr.outputType, ht₁, ht₂, Sql.OutputType.isPredicate,
        guard, pure, Option.pure_def, bind, Option.bind]
  | or _ _ ih₁ ih₂ =>
    obtain ⟨g₁, s₁, hg₁, hs₁, ht₁⟩ := ih₁
    obtain ⟨g₂, s₂, hg₂, hs₂, ht₂⟩ := ih₂
    refine ⟨.binary .or g₁ g₂, .or s₁ s₂, ?_, ?_, ?_⟩
    · simp [elabExpr, hg₁, hg₂, bind, Except.bind, pure, Except.pure]
    · simp [lowerExpr, hs₁, hs₂, cmpOfBinary, arithOfBinary, bind, Except.bind, pure, Except.pure]
    · simp [Sql.Expr.outputType, ht₁, ht₂, Sql.OutputType.isPredicate,
        guard, pure, Option.pure_def, bind, Option.bind]
  | not _ ih =>
    obtain ⟨g, s, hg, hs, ht⟩ := ih
    refine ⟨.not g, .not s, ?_, ?_, ?_⟩
    · simp [elabExpr, hg, bind, Except.bind, pure, Except.pure]
    · simp [lowerExpr, hs, bind, Except.bind, pure, Except.pure]
    · simp [Sql.Expr.outputType, ht, Sql.OutputType.isPredicate,
        guard, pure, Option.pure_def, bind, Option.bind]
  | isNull hv =>
    obtain ⟨g, s, hg, hnb, hs, ht, _, _⟩ := hopVal_lower hba hv
    have hpres : lowerPresence [(b, .node 0 2 tnm ""), (a, .node 0 0 snm "")] g = .ok s := by
      cases g with
      | binding x => exact absurd rfl (hnb x)
      | _ => simpa [lowerPresence] using hs
    refine ⟨.isNull g, .isNull s, ?_, ?_, ?_⟩
    · simp [elabExpr, hg, bind, Except.bind, pure, Except.pure]
    · simp [lowerExpr, hpres, bind, Except.bind, pure, Except.pure]
    · simp [Sql.Expr.outputType, ht, pure, Option.pure_def, bind, Option.bind]
  | isNotNull hv =>
    obtain ⟨g, s, hg, hnb, hs, ht, _, _⟩ := hopVal_lower hba hv
    have hpres : lowerPresence [(b, .node 0 2 tnm ""), (a, .node 0 0 snm "")] g = .ok s := by
      cases g with
      | binding x => exact absurd rfl (hnb x)
      | _ => simpa [lowerPresence] using hs
    refine ⟨.isNotNull g, .isNotNull s, ?_, ?_, ?_⟩
    · simp [elabExpr, hg, bind, Except.bind, pure, Except.pure]
    · simp [lowerExpr, hpres, bind, Except.bind, pure, Except.pure]
    · simp [Sql.Expr.outputType, ht, pure, Option.pure_def, bind, Option.bind]

private theorem hopItems_noAgg {m : Mapping} {sLevel : Sql.TypeLevel} {a b : String}
    {snm tnm : NodeMapping} {items : List Cypher.Item}
    (h : ∀ it ∈ items, ∃ t, HopValTyped m sLevel a b snm tnm it.expr t) :
    Cypher.itemsAgg items = false := by
  induction items with
  | nil => rfl
  | cons it rest ih =>
    cases it with
    | mk e name expl =>
      obtain ⟨_, ht⟩ := h _ (List.mem_cons_self ..)
      have h1 : e.hasAgg = false := by cases ht <;> rfl
      have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      simpa [Cypher.itemsAgg, Cypher.Item.expr, h1] using h2

private theorem hopItems_elab_lower {m : Mapping} {sLevel : Sql.TypeLevel} {a b : String}
    {snm tnm : NodeMapping} (hba : b ≠ a) {items : List Cypher.Item}
    (h : ∀ it ∈ items, ∃ t, HopValTyped m sLevel a b snm tnm it.expr t) :
    ∃ gitems,
      items.mapM (fun | .mk e name _ => do pure (⟨name, ← elabExpr e⟩ : ProjectionItem)) = .ok gitems ∧
      gitems.map ProjectionItem.alias = items.map itemAlias ∧
      ∀ git ∈ gitems, ∃ se,
        projSlot [(b, .node 0 2 tnm ""), (a, .node 0 0 snm "")] git = .ok (git.alias, .val se) ∧
        (se.outputType m [sLevel]).isSome = true ∧ se.noAgg = true := by
  induction items with
  | nil => exact ⟨[], rfl, rfl, fun _ h => by cases h⟩
  | cons it rest ih =>
    cases it with
    | mk e name expl =>
      obtain ⟨t, ht⟩ := h _ (List.mem_cons_self ..)
      obtain ⟨ge, se, hge, hnb, hse, hty, hna, _⟩ := hopVal_lower hba ht
      dsimp only [Cypher.Item.expr] at hge
      obtain ⟨grest, hgrest, haliases, hslots⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      have h1 : (do pure (⟨name, ← elabExpr e⟩ : ProjectionItem)) = .ok ⟨name, ge⟩ := by
        simp [hge, bind, Except.bind, pure, Except.pure]
      have hps : projSlot [(b, .node 0 2 tnm ""), (a, .node 0 0 snm "")] ⟨name, ge⟩ = .ok (name, .val se) := by
        cases ge with
        | binding x => exact absurd rfl (hnb x)
        | _ => simp [projSlot, hse, bind, Except.bind, pure, Except.pure]
      refine ⟨⟨name, ge⟩ :: grest, mapM_except_cons_w h1 hgrest, by simp [itemAlias, haliases], ?_⟩
      intro git hgit
      simp only [List.mem_cons] at hgit
      rcases hgit with rfl | hmem
      · exact ⟨se, hps, by simp [hty], hna⟩
      · exact hslots git hmem

private theorem lower_hop_base (m : Mapping) (a b L1 L2 R : String)
    (snm tnm : NodeMapping) (em : EdgeMapping)
    (hnodup : (m.nodes.map (·.label)).Nodup)
    (hsrc : m.nodes.filter (fun nm => nm.canMatch (.allOf [L1])) = [snm])
    (hsrcSub : snm.subtypes = none)
    (hrel : relMapping m (hopExpandSpec a b [L2] none [R] .right) snm.label = .ok (.table em))
    (htgt : m.nodes.filter (fun nm => nm.label == em.targetLabel) = [tnm])
    (htgtSub : tnm.subtypes = none)
    (hsrcKeys : checkKeys snm.key em.sourceKey "relationship source" = .ok ())
    (htgtKeys : checkKeys em.targetKey tnm.key "relationship target" = .ok ())
    (hemProps : (em.properties.map (·.1)).Nodup) :
    lower m 0 0 []
      (.graphExpand (hopExpandSpec a b [L2] none [R] .right)
        (.graphNodeScan "default" a (.allOf [L1]))) =
      .ok ⟨[.item (.table snm.table), .item (.table em.table), .item (.table tnm.table)],
        eqExprs (nodeKey 0 0 snm "") (cols 0 1 "" em.sourceKey) ++
          eqExprs (cols 0 1 "" em.targetKey) (nodeKey 0 2 tnm ""),
        [(b, .node 0 2 tnm ""), (a, .node 0 0 snm "")]⟩ := by
  have hscan : lower m 0 0 [] (.graphNodeScan "default" a (.allOf [L1])) =
      .ok ⟨[.item (.table snm.table)], [], [(a, .node 0 0 snm "")]⟩ := by
    simp [lower, findUnique, hsrc, labelConds, hsrcSub,
      bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
  have hscoped : (Frag.mk [.item (.table snm.table)] []
      [(a, .node 0 0 snm "")]).scoped 0 1 = true := by
    simp [Frag.scoped, Sql.exprsScoped, Slot.scoped]
  have hexp_sup : expandSupported (hopExpandSpec a b [L2] none [R] .right) = true := rfl
  have hsingle : singleHop (hopExpandSpec a b [L2] none [R] .right) = true := rfl
  have hboth1 : expandBothSupported (hopExpandSpec a b [L2] none [R] .right) = false := rfl
  have hboth2 : expandBothVarSupported (hopExpandSpec a b [L2] none [R] .right) = false := rfl
  have hfar : farNode m ⟨[.item (.table snm.table)], [],
      [(a, .node 0 0 snm "")]⟩ (hopExpandSpec a b [L2] none [R] .right) em.targetLabel 0 2 =
      .ok (some (0, 2, tnm, "")) := by
    simp [farNode, hopExpandSpec, findUnique, htgt,
      bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
  have hle : lowerExpand m 0 0 ⟨[.item (.table snm.table)], [], [(a, .node 0 0 snm "")]⟩
      (hopExpandSpec a b [L2] none [R] .right) =
      lowerExpandOne m 0 0 ⟨[.item (.table snm.table)], [], [(a, .node 0 0 snm "")]⟩
      (hopExpandSpec a b [L2] none [R] .right) := by
    simp [lowerExpand, hboth1, hboth2, hsingle]
  have hsrcF : (hopExpandSpec a b [L2] none [R] .right).source = a := rfl
  have hdir : (hopExpandSpec a b [L2] none [R] .right).dir = .out := rfl
  have hhist : (hopExpandSpec a b [L2] none [R] .right).history = none := rfl
  simp only [lower, hscan, bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
  rw [hle]
  simp only [lowerExpandOne, ensure, hexp_sup, if_true, width, Nat.zero_add,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, From.width, Nat.add_zero,
    hscoped, decide_eq_true hnodup, hsrcF, ctxLookup, List.find?, beq_self_eq_true,
    hsingle, lowerSingleHop, hrel, hdir, nearFarLabels, RelMapping.ends, hhist, historyEdges,
    bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
  rw [hfar]
  simp only [hopExpandSpec, hsrcKeys, htgtKeys,
    decide_eq_true hemProps, ensure, if_true, distinctFrom, bindHop,
    labelConds, htgtSub, bne_self_eq_false, bne_iff_ne, ne_eq, reduceCtorEq,
    not_false_eq_true, List.filter_nil, List.map_nil, Option.isNone_none,
    List.append_nil, List.cons_append, List.nil_append,
    bind, Except.bind, pure, Except.pure, Functor.map, Except.map]

/-- **Compilation completeness for `MATCH (a:L1)-[:R]->(b:L2) [WHERE pred] RETURN [DISTINCT] items [SKIP s] [LIMIT l]`:**
every query satisfying `HopWhereFragmentOk` elaborates, lowers, passes `checkOutput`,
and optimizes via `compileCypher`. -/
theorem compileCypher_complete_hop_where_return
    (m : Mapping) (a b L1 L2 R : String)
    (snm tnm : NodeMapping) (em : EdgeMapping)
    (pred : Option Cypher.Expr) (distinct : Bool)
    (items : List Cypher.Item) (skip limit : Option Cypher.Expr)
    (hok : HopWhereFragmentOk m a b L1 L2 R snm tnm em pred items skip limit) :
    ∃ sql', compileCypher m
      (hopQueryExt a b [L1] [L2] none [R] .right pred distinct items skip limit) = .ok sql' := by
  obtain ⟨sLevel, hsFroms, hsConds, hpredOk, hitemsOk⟩ := hok.froms_typed
  have hnoAgg := hopItems_noAgg hitemsOk
  obtain ⟨gitems, hgitems, haliases, hslots⟩ := hopItems_elab_lower hok.b_ne_a hitemsOk
  obtain ⟨sk, hsk⟩ := elabConstNat_valid "SKIP" hok.skip_ok
  obtain ⟨lim, hlim⟩ := elabConstNat_valid "LIMIT" hok.limit_ok
  have hhop := lower_hop_base m a b L1 L2 R snm tnm em hok.nodup_nodes hok.src_node
    hok.src_no_subtypes hok.rel_map hok.tgt_node hok.tgt_no_subtypes
    hok.src_keys hok.tgt_keys hok.em_props_nodup
  have hnd : (gitems.map ProjectionItem.alias).Nodup := by
    rw [haliases]; exact hok.aliases_nodup
  have hvalid : ∀ nm' ∈ gitems.map ProjectionItem.alias, Sql.validOutputName nm' = true := by
    intro nm' hnm'
    rw [haliases] at hnm'
    simp only [List.mem_map] at hnm'
    obtain ⟨it, hit, rfl⟩ := hnm'
    exact hok.aliases_ok it hit
  have hba : ([a].contains b) = false := by simp [hok.b_ne_a]
  let hopNode : GraphIR.Node :=
    .graphExpand (hopExpandSpec a b [L2] none [R] .right) (.graphNodeScan "default" a (.allOf [L1]))
  let hopFroms : List Sql.From :=
    [.item (.table snm.table), .item (.table em.table), .item (.table tnm.table)]
  let hopConds : List Sql.Expr :=
    eqExprs (nodeKey 0 0 snm "") (cols 0 1 "" em.sourceKey) ++
      eqExprs (cols 0 1 "" em.targetKey) (nodeKey 0 2 tnm "")
  cases pred with
  | none =>
    have helab : Elaborate.elaborate
        (hopQueryExt a b [L1] [L2] none [R] .right none distinct items skip limit) =
        .ok ⟨Elaborate.cypherPolicy, .graphReturn (gitems.map ProjectionItem.alias) .rowSet
          (wrapReturnBody distinct (gitems.map ProjectionItem.alias) sk lim
            (.graphProject .replaceScope gitems .propagateError hopNode))⟩ := by
      have hproj := elabProjection_plain_complete [a, b] hopNode distinct items skip limit
        gitems sk lim hnoAgg hgitems hsk hlim
      simp only [Elaborate.elaborate, hopQueryExt, Elaborate.elabClauses, Elaborate.elabUnions,
        Elaborate.elabClause, matchHistoryName_node,
        matchHistoryName_hop, Option.isSome_none, Elaborate.elabMatchParts, Elaborate.elabPatternPart,
        Elaborate.elabChain, Elaborate.elabPropMapFilters, Elaborate.elabLabels,
        Elaborate.elabRelTypes, Elaborate.elabDir, Elaborate.elabLength,
        List.length_cons, List.length_nil, Nat.lt_irrefl, List.contains_nil,
        Bool.false_eq_true, if_false, List.nil_append, List.cons_append,
        List.foldl_nil, hba, bind, Except.bind, pure, Except.pure]
      erw [hproj]
      rfl
    have htf : Sql.checkTableFnFroms m 0 hopConds 0 hopFroms = .ok () := by
      simp [hopFroms, Sql.checkTableFnFroms, Sql.checkTableFnItem, hok.no_table_fns,
        bind, Except.bind, pure, Except.pure]
    obtain ⟨sql, hlower⟩ := lowerPlan_return_complete m hopNode
      ⟨hopFroms, hopConds, [(b, .node 0 2 tnm ""), (a, .node 0 0 snm "")]⟩
      sLevel gitems distinct sk lim hhop hnd hvalid hsFroms hsConds htf hslots
    exact ⟨Sql.optimizeFor m sql, by
      simp [compileCypher, helab, hlower, bind, Except.bind, pure, Except.pure]⟩
  | some p =>
    obtain ⟨gp, sp, hgp, hsp, hspTy⟩ := hopPred_lower hok.b_ne_a (hpredOk p rfl)
    let baseNode : GraphIR.Node := .graphFilter gp hopNode
    have helab : Elaborate.elaborate
        (hopQueryExt a b [L1] [L2] none [R] .right (some p) distinct items skip limit) =
        .ok ⟨Elaborate.cypherPolicy, .graphReturn (gitems.map ProjectionItem.alias) .rowSet
          (wrapReturnBody distinct (gitems.map ProjectionItem.alias) sk lim
            (.graphProject .replaceScope gitems .propagateError baseNode))⟩ := by
      have hproj := elabProjection_plain_complete [a, b] baseNode distinct items skip limit
        gitems sk lim hnoAgg hgitems hsk hlim
      simp only [Elaborate.elaborate, hopQueryExt, Elaborate.elabClauses, Elaborate.elabUnions,
        Elaborate.elabClause, matchHistoryName_node,
        matchHistoryName_hop, Option.isSome_none, Elaborate.elabMatchParts, Elaborate.elabPatternPart,
        Elaborate.elabChain, Elaborate.elabPropMapFilters, Elaborate.elabLabels,
        Elaborate.elabRelTypes, Elaborate.elabDir, Elaborate.elabLength,
        List.length_cons, List.length_nil, Nat.lt_irrefl, List.contains_nil,
        Bool.false_eq_true, if_false, List.nil_append, List.cons_append,
        List.foldl_nil, hba, hgp, bind, Except.bind, pure, Except.pure]
      erw [hproj]
      rfl
    have hfilt : lower m 0 0 [] baseNode =
        .ok ⟨hopFroms, hopConds ++ [sp], [(b, .node 0 2 tnm ""), (a, .node 0 0 snm "")]⟩ := by
      simp [baseNode, hopNode, lower, hhop, hsp, hopFroms, hopConds, bind, Except.bind, pure, Except.pure]
    have hconds : Sql.checkExprs m [sLevel] true (hopConds ++ [sp]) = some () :=
      checkExprs_append m [sLevel] true hopConds [sp] hsConds
        (checkExprs_singleton_bool m [sLevel] sp hspTy)
    have htf : Sql.checkTableFnFroms m 0 (hopConds ++ [sp]) 0 hopFroms = .ok () := by
      simp [hopFroms, Sql.checkTableFnFroms, Sql.checkTableFnItem, hok.no_table_fns,
        bind, Except.bind, pure, Except.pure]
    obtain ⟨sql, hlower⟩ := lowerPlan_return_complete m baseNode
      ⟨hopFroms, hopConds ++ [sp], [(b, .node 0 2 tnm ""), (a, .node 0 0 snm "")]⟩
      sLevel gitems distinct sk lim hfilt hnd hvalid hsFroms hconds htf hslots
    exact ⟨Sql.optimizeFor m sql, by
      simp [compileCypher, helab, hlower, bind, Except.bind, pure, Except.pure]⟩

/-- **Paired completeness + end-to-end soundness for `MATCH (a:L1)-[:R]->(b:L2) [WHERE pred] RETURN items [SKIP s] [LIMIT l]`:**
combines `compileCypher_complete_hop_where_return` with `end_to_end_match_hop_where_return`. -/
theorem compileCypher_complete_and_correct_hop_where_return
    (m : Mapping) (db : Tables CypherScalar) (hv : ValidDb m db) (href : RefIntegrity m db)
    (hnn : NotNullDb m db)
    (hval : validateMapping m = .ok ())
    (params : List (String × Cypher.Value)) (procs : Cypher.Procs)
    (a b L1 L2 R : String) (snm tnm : NodeMapping) (em : EdgeMapping)
    (pred : Option Cypher.Expr) (items : List Cypher.Item) (skip limit : Option Cypher.Expr)
    (hok : HopWhereFragmentOk m a b L1 L2 R snm tnm em pred items skip limit)
    (hcorePred : ∀ p, pred = some p → ∀ r gr,
      RowRel (graphOf m db) r gr → CoreExpr (graphOf m db) ⟨embedGraph (graphOf m db), params, procs⟩ r gr p)
    (hcoreItems : ∀ it ∈ items, ∀ r gr,
      RowRel (graphOf m db) r gr → CoreExpr (graphOf m db) ⟨embedGraph (graphOf m db), params, procs⟩ r gr it.expr) :
    ∃ sql', compileCypher m (hopQuery a b [L1] [L2] none [R] .right pred items skip limit) = .ok sql' ∧
      ∀ {rows : List Cypher.Row},
        Cypher.run ⟨embedGraph (graphOf m db), params, procs⟩
          (hopQuery a b [L1] [L2] none [R] .right pred items skip limit) = .ok rows →
        ResultContract m sql' ∧
        Forall2 (OutRowRel (graphOf m db)) rows ((evalQuery db sql').map outS) := by
  have hcomp_ext := compileCypher_complete_hop_where_return m a b L1 L2 R snm tnm em
    pred false items skip limit hok
  obtain ⟨sql', hcomp⟩ := hcomp_ext
  obtain ⟨_, _, _, _, hitemsOk⟩ := hok.froms_typed
  have hnoAgg := hopItems_noAgg hitemsOk
  have hnd : (items.map fun | .mk _ n _ => n).Nodup := hok.aliases_nodup
  exact ⟨sql', hcomp, fun hrun =>
    end_to_end_match_hop_where_return m db hv href hnn hval params procs
      a b hok.b_ne_a none ⟨by simp, by simp⟩ [L1] [L2] [R] .right (Or.inl rfl)
      pred items skip limit hnoAgg hnd hcorePred hcoreItems hcomp hrun⟩

/-! ## 3. `OPTIONAL MATCH` Single-Hop + `RETURN` -/

/-- AST of `MATCH (a:ls1) OPTIONAL MATCH (a)-[:rtypes]->(b:ls2) RETURN [DISTINCT] items [SKIP skip] [LIMIT limit]`. -/
def optionalHopQuery (a b : String) (ls1 ls2 rtypes : List String)
    (distinct : Bool) (items : List Cypher.Item) (skip limit : Option Cypher.Expr) : Cypher.Query :=
  .mk [
    .match false [.mk none (.mk (.mk (some a) ls1 none) [])] none,
    .match true [.mk none (.mk (.mk (some a) [] none) [(.mk none rtypes none .right none, .mk (some b) ls2 none)])] none,
    .return (.mk distinct false items [] skip limit)
  ] []

/-- Sufficient schema, typing, alias, and window conditions for
`MATCH (a:L1) OPTIONAL MATCH (a)-[:R]->(b:L2) RETURN [DISTINCT] items [SKIP skip] [LIMIT limit]`
to compile through `compileCypher`. -/
structure OptionalHopFragmentOk (m : Mapping) (a b L1 L2 R : String)
    (snm tnm : NodeMapping) (em : EdgeMapping)
    (items : List Cypher.Item) (skip limit : Option Cypher.Expr) : Prop where
  b_ne_a : b ≠ a
  nodup_nodes : (m.nodes.map (·.label)).Nodup
  src_node : m.nodes.filter (fun nm => nm.canMatch (.allOf [L1])) = [snm]
  src_no_subtypes : snm.subtypes = none
  rel_map : relMapping m (hopExpandSpec a b [L2] none [R] .right) snm.label = .ok (.table em)
  tgt_node : m.nodes.filter (fun nm => nm.label == em.targetLabel) = [tnm]
  tgt_no_subtypes : tnm.subtypes = none
  src_keys : checkKeys snm.key em.sourceKey "relationship source" = .ok ()
  tgt_keys : checkKeys em.targetKey tnm.key "relationship target" = .ok ()
  em_props_nodup : (em.properties.map (·.1)).Nodup
  no_table_fns : m.tableFunctions = []
  aliases_nodup : (items.map itemAlias).Nodup
  aliases_ok : ∀ it ∈ items, Sql.validOutputName (itemAlias it) = true
  skip_ok : ValidConstNat skip
  limit_ok : ValidConstNat limit
  froms_typed : ∃ sLevel,
    Sql.fromColumns m [] [] [.item (.table snm.table), .item (.table em.table), .item (.table tnm.table)] =
      some sLevel ∧
    Sql.checkExprs m [sLevel] true
      (eqExprs (nodeKey 0 0 snm "") (cols 0 1 "" em.sourceKey) ++
        eqExprs (cols 0 1 "" em.targetKey) (nodeKey 0 2 tnm "")) = some () ∧
    (∀ it ∈ items, ∃ t, HopValTyped m sLevel a b snm tnm it.expr t)

/-- **Compilation completeness for `MATCH (a:L1) OPTIONAL MATCH (a)-[:R]->(b:L2) RETURN [DISTINCT] items [SKIP s] [LIMIT l]`:**
every query satisfying `OptionalHopFragmentOk` elaborates to a `.graphApply .optional`,
lowers to a `LEFT JOIN`, passes `checkOutput`, and optimizes via `compileCypher`. -/
theorem compileCypher_complete_optional_hop
    (m : Mapping) (a b L1 L2 R : String)
    (snm tnm : NodeMapping) (em : EdgeMapping)
    (distinct : Bool) (items : List Cypher.Item) (skip limit : Option Cypher.Expr)
    (hok : OptionalHopFragmentOk m a b L1 L2 R snm tnm em items skip limit) :
    ∃ sql', compileCypher m
      (optionalHopQuery a b [L1] [L2] [R] distinct items skip limit) = .ok sql' := by
  obtain ⟨sLevel, hsFroms, hsConds, hitemsOk⟩ := hok.froms_typed
  have hnoAgg := hopItems_noAgg hitemsOk
  obtain ⟨gitems, hgitems, haliases, hslots⟩ := hopItems_elab_lower hok.b_ne_a hitemsOk
  obtain ⟨sk, hsk⟩ := elabConstNat_valid "SKIP" hok.skip_ok
  obtain ⟨lim, hlim⟩ := elabConstNat_valid "LIMIT" hok.limit_ok
  have hba : ([a].contains b) = false := by simp [hok.b_ne_a]
  have hab : ([b].contains a) = false := by simp [Ne.symm hok.b_ne_a]
  have haa : ([a].contains a) = true := by simp
  let optNode : GraphIR.Node :=
    .graphApply .optional [a] [b] .null
      (.graphNodeScan "default" a (.allOf [L1]))
      (.graphExpand (hopExpandSpec a b [L2] none [R] .right) (.graphCorrelate [a]))
  have helab : Elaborate.elaborate
      (optionalHopQuery a b [L1] [L2] [R] distinct items skip limit) =
      .ok ⟨Elaborate.cypherPolicy, .graphReturn (gitems.map ProjectionItem.alias) .rowSet
        (wrapReturnBody distinct (gitems.map ProjectionItem.alias) sk lim
          (.graphProject .replaceScope gitems .propagateError optNode))⟩ := by
    have hproj := elabProjection_plain_complete [a, b] optNode distinct items skip limit
      gitems sk lim hnoAgg hgitems hsk hlim
    have hfresh : (([Cypher.PatternPart.mk none
        (.mk (.mk (some a) [] none) [(.mk none [R] none .right none, .mk (some b) [L2] none)])].flatMap
        Cypher.PatternPart.vars).filter (![a].contains ·)) = [b] := by
      simp [Cypher.PatternPart.vars, Cypher.NodePat.var?, Cypher.RelPat.var?, hba, hok.b_ne_a]
    simp only [Elaborate.elaborate, optionalHopQuery, Elaborate.elabClauses, Elaborate.elabUnions,
      Elaborate.elabClause, matchHistoryName_node,
        matchHistoryName_hop, Option.isSome_none, Elaborate.elabMatchParts, Elaborate.elabPatternPart,
      Elaborate.elabChain, Elaborate.elabPropMapFilters, Elaborate.elabLabels,
      Elaborate.elabRelTypes, Elaborate.elabDir, Elaborate.elabLength,
      List.length_cons, List.length_nil, Nat.lt_irrefl, List.contains_nil,
      Bool.false_eq_true, if_false, if_true, List.nil_append, List.cons_append,
      List.foldl_nil, hfresh, haa, hba, bind, Except.bind, pure, Except.pure]
    erw [hproj]
    rfl
  let hopConds : List Sql.Expr :=
    eqExprs (nodeKey 0 0 snm "") (cols 0 1 "" em.sourceKey) ++
      eqExprs (cols 0 1 "" em.targetKey) (nodeKey 0 2 tnm "")
  have hscan : lower m 0 0 [] (.graphNodeScan "default" a (.allOf [L1])) =
      .ok ⟨[.item (.table snm.table)], [], [(a, .node 0 0 snm "")]⟩ := by
    simp [lower, findUnique, hok.src_node, labelConds, hok.src_no_subtypes,
      bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
  have hscopedL : (Frag.mk [.item (.table snm.table)] [] [(a, .node 0 0 snm "")]).scoped 0 1 = true := by
    simp [Frag.scoped, Sql.exprsScoped, Slot.scoped]
  have hscopedR0 : (Frag.mk [] [] [(a, .node 0 0 snm "")]).scoped 0 1 = true := by
    simp [Frag.scoped, Sql.exprsScoped, Slot.scoped]
  have hR : lower m 0 1 [(a, .node 0 0 snm "")]
      (.graphExpand (hopExpandSpec a b [L2] none [R] .right) (.graphCorrelate [a])) =
      .ok ⟨[.item (.table em.table), .item (.table tnm.table)], hopConds,
        [(b, .node 0 2 tnm ""), (a, .node 0 0 snm "")]⟩ := by
    have hexp_sup : expandSupported (hopExpandSpec a b [L2] none [R] .right) = true := rfl
    have hsingle : singleHop (hopExpandSpec a b [L2] none [R] .right) = true := rfl
    have hboth1 : expandBothSupported (hopExpandSpec a b [L2] none [R] .right) = false := rfl
    have hboth2 : expandBothVarSupported (hopExpandSpec a b [L2] none [R] .right) = false := rfl
    have hfar : farNode m ⟨[], [], [(a, .node 0 0 snm "")]⟩
        (hopExpandSpec a b [L2] none [R] .right) em.targetLabel 0 2 =
        .ok (some (0, 2, tnm, "")) := by
      simp [farNode, hopExpandSpec, findUnique, hok.tgt_node,
        bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
    have hle : lowerExpand m 0 1 ⟨[], [], [(a, .node 0 0 snm "")]⟩
        (hopExpandSpec a b [L2] none [R] .right) =
        lowerExpandOne m 0 1 ⟨[], [], [(a, .node 0 0 snm "")]⟩
        (hopExpandSpec a b [L2] none [R] .right) := by
      simp [lowerExpand, hboth1, hboth2, hsingle]
    have hsrcF : (hopExpandSpec a b [L2] none [R] .right).source = a := rfl
    have hdir : (hopExpandSpec a b [L2] none [R] .right).dir = .out := rfl
    have hhist : (hopExpandSpec a b [L2] none [R] .right).history = none := rfl
    simp only [lower, bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
    rw [hle]
    simp only [lowerExpandOne, ensure, hexp_sup, if_true, width, List.map_nil, List.sum_nil,
      Nat.add_zero, hscopedR0, decide_eq_true hok.nodup_nodes, hsrcF, ctxLookup, List.find?,
      beq_self_eq_true, hsingle, lowerSingleHop, hok.rel_map, hdir, nearFarLabels,
      RelMapping.ends, hhist, historyEdges,
      bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
    rw [hfar]
    simp only [hopExpandSpec, hok.src_keys, hok.tgt_keys,
      decide_eq_true hok.em_props_nodup, ensure, if_true, distinctFrom, bindHop,
      labelConds, hok.tgt_no_subtypes, bne_self_eq_false, bne_iff_ne, ne_eq, reduceCtorEq,
      not_false_eq_true, List.filter_nil, List.map_nil, Option.isNone_none,
      List.append_nil, List.cons_append, List.nil_append, hopConds,
      bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
  have hopt_lower : lower m 0 0 [] optNode =
      .ok ⟨[.item (.table snm.table), .leftJoin [.table em.table, .table tnm.table] (conjE hopConds)],
        [], [(b, .node 0 2 tnm ""), (a, .node 0 0 snm "")]⟩ := by
    have hne_ab : a ≠ b := Ne.symm hok.b_ne_a
    simp [optNode, lower, hscan, ensure, beq_self_eq_true, if_true,
      width, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, From.width,
      Nat.zero_add, Nat.add_zero, hscopedL, corrCtx, List.filter_cons, List.filter_nil,
      List.mem_singleton, decide_true, hR, asItems, List.isEmpty_cons, Bool.not_false,
      untrackPaths, List.map_cons, List.map_nil, decide_eq_false hne_ab,
      decide_eq_true hne_ab, List.all_cons, List.all_nil, Slot.strict, mergeCtx,
      List.cons_append, List.nil_append, Bool.false_eq_true, if_false,
      bind, Except.bind, pure, Except.pure]
  have hfroms_lj : Sql.fromColumns m [] []
      [.item (.table snm.table), .leftJoin [.table em.table, .table tnm.table] (conjE hopConds)] =
      some sLevel :=
    fromColumns_leftJoin_two m snm.table em.table tnm.table (conjE hopConds) sLevel hsFroms
      (outputType_conjE_pred m [sLevel] hopConds hsConds)
  have htf : Sql.checkTableFnFroms m 0 [] 0
      [.item (.table snm.table), .leftJoin [.table em.table, .table tnm.table] (conjE hopConds)] =
      .ok () := by
    simp [Sql.checkTableFnFroms, Sql.checkTableFnItems, Sql.checkTableFnItem, hok.no_table_fns,
      bind, Except.bind, pure, Except.pure]
  have hnd : (gitems.map ProjectionItem.alias).Nodup := by
    rw [haliases]; exact hok.aliases_nodup
  have hvalid : ∀ nm' ∈ gitems.map ProjectionItem.alias, Sql.validOutputName nm' = true := by
    intro nm' hnm'
    rw [haliases] at hnm'
    simp only [List.mem_map] at hnm'
    obtain ⟨it, hit, rfl⟩ := hnm'
    exact hok.aliases_ok it hit
  obtain ⟨sql, hlower⟩ := lowerPlan_return_complete m optNode
    ⟨[.item (.table snm.table), .leftJoin [.table em.table, .table tnm.table] (conjE hopConds)],
      [], [(b, .node 0 2 tnm ""), (a, .node 0 0 snm "")]⟩
    sLevel gitems distinct sk lim hopt_lower hnd hvalid hfroms_lj rfl htf hslots
  exact ⟨Sql.optimizeFor m sql, by
    simp [compileCypher, helab, hlower, bind, Except.bind, pure, Except.pure]⟩

/-! ## 4. Standalone `RETURN` + optional `DISTINCT` + optional `SKIP`/`LIMIT` -/

/-- AST of standalone `RETURN [DISTINCT] items [SKIP skip] [LIMIT limit]`. -/
def returnQuery (distinct : Bool) (items : List Cypher.Item)
    (skip limit : Option Cypher.Expr) : Cypher.Query :=
  .mk [.return (.mk distinct false items [] skip limit)] []

/-- Sufficient conditions for standalone `RETURN [DISTINCT] items [SKIP skip] [LIMIT limit]`
over valid scalar literals to compile through `compileCypher` for any mapping `m`. -/
structure ReturnLitFragmentOk (items : List Cypher.Item)
    (skip limit : Option Cypher.Expr) : Prop where
  items_ok : ∀ it ∈ items, ∃ l, it.expr = .lit l ∧ ValidLit l
  aliases_nodup : (items.map itemAlias).Nodup
  aliases_ok : ∀ it ∈ items, Sql.validOutputName (itemAlias it) = true
  skip_ok : ValidConstNat skip
  limit_ok : ValidConstNat limit

private theorem retLitItems_noAgg {items : List Cypher.Item}
    (h : ∀ it ∈ items, ∃ l, it.expr = .lit l ∧ ValidLit l) :
    Cypher.itemsAgg items = false := by
  induction items with
  | nil => rfl
  | cons it rest ih =>
    cases it with
    | mk e name expl =>
      obtain ⟨l, rfl, _⟩ := h _ (List.mem_cons_self ..)
      have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      simpa [Cypher.itemsAgg, Cypher.Item.expr, Cypher.Expr.hasAgg] using h2

private theorem retLitItems_elab_lower (m : Mapping) {items : List Cypher.Item}
    (h : ∀ it ∈ items, ∃ l, it.expr = .lit l ∧ ValidLit l) :
    ∃ gitems,
      items.mapM (fun | .mk e name _ => do pure (⟨name, ← elabExpr e⟩ : ProjectionItem)) = .ok gitems ∧
      gitems.map ProjectionItem.alias = items.map itemAlias ∧
      ∀ git ∈ gitems, ∃ se,
        projSlot [] git = .ok (git.alias, .val se) ∧
        (se.outputType m [[]]).isSome = true ∧ se.noAgg = true := by
  induction items with
  | nil => exact ⟨[], rfl, rfl, fun _ h => by cases h⟩
  | cons it rest ih =>
    cases it with
    | mk e name expl =>
      obtain ⟨l, rfl, hvl⟩ := h _ (List.mem_cons_self ..)
      obtain ⟨grest, hgrest, haliases, hslots⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      have h1 : (do pure (⟨name, ← elabExpr (.lit l)⟩ : ProjectionItem)) = .ok ⟨name, .lit (elabLit l)⟩ := rfl
      refine ⟨⟨name, .lit (elabLit l)⟩ :: grest, mapM_except_cons_w h1 hgrest, by simp [itemAlias, haliases], ?_⟩
      intro git hgit
      simp only [List.mem_cons] at hgit
      rcases hgit with rfl | hmem
      · refine ⟨.lit (elabLit l), by simp [projSlot, lowerExpr, bind, Except.bind, pure, Except.pure], ?_, rfl⟩
        rw [outputType_elabLit m [[]] hvl]; rfl
      · exact hslots git hmem

/-- **Compilation completeness for standalone `RETURN [DISTINCT] items [SKIP s] [LIMIT l]`:**
works for ANY `Mapping` `m` whenever `items` are valid scalar literals with valid,
distinct aliases and constant non-negative `SKIP`/`LIMIT`. -/
theorem compileCypher_complete_return
    (m : Mapping) (distinct : Bool) (items : List Cypher.Item)
    (skip limit : Option Cypher.Expr)
    (hok : ReturnLitFragmentOk items skip limit) :
    ∃ sql', compileCypher m (returnQuery distinct items skip limit) = .ok sql' := by
  have hnoAgg := retLitItems_noAgg hok.items_ok
  obtain ⟨gitems, hgitems, haliases, hslots⟩ := retLitItems_elab_lower m hok.items_ok
  obtain ⟨sk, hsk⟩ := elabConstNat_valid "SKIP" hok.skip_ok
  obtain ⟨lim, hlim⟩ := elabConstNat_valid "LIMIT" hok.limit_ok
  have helab : Elaborate.elaborate (returnQuery distinct items skip limit) =
      .ok ⟨Elaborate.cypherPolicy, .graphReturn (gitems.map ProjectionItem.alias) .rowSet
        (wrapReturnBody distinct (gitems.map ProjectionItem.alias) sk lim
          (.graphProject .replaceScope gitems .propagateError .graphOneRow))⟩ := by
    have hproj := elabProjection_plain_complete [] .graphOneRow distinct items skip limit
      gitems sk lim hnoAgg hgitems hsk hlim
    simp only [Elaborate.elaborate, returnQuery, Elaborate.elabClauses, Elaborate.elabUnions,
      Elaborate.elabClause, bind, Except.bind, pure, Except.pure]
    erw [hproj]
    rfl
  have hnd : (gitems.map ProjectionItem.alias).Nodup := by
    rw [haliases]; exact hok.aliases_nodup
  have hvalid : ∀ nm' ∈ gitems.map ProjectionItem.alias, Sql.validOutputName nm' = true := by
    intro nm' hnm'
    rw [haliases] at hnm'
    simp only [List.mem_map] at hnm'
    obtain ⟨it, hit, rfl⟩ := hnm'
    exact hok.aliases_ok it hit
  obtain ⟨sql, hlower⟩ := lowerPlan_return_complete m .graphOneRow ⟨[], [], []⟩
    [] gitems distinct sk lim (by simp [lower]) hnd hvalid rfl rfl rfl hslots
  exact ⟨Sql.optimizeFor m sql, by
    simp [compileCypher, helab, hlower, bind, Except.bind, pure, Except.pure]⟩

/-- A literal projection with ORDER BY references to returned aliases always compiles. -/
theorem compileCypher_complete_return_order
    (m : Mapping) (distinct : Bool) (items : List Cypher.Item)
    (order : List (String × Cypher.SortDir)) (skip limit : Option Cypher.Expr)
    (hok : ReturnLitFragmentOk items skip limit)
    (horder : ∀ p ∈ order, p.1 ∈ items.map itemAlias) :
    ∃ sql, compileCypher m (.mk [.return (.mk distinct false items
      (order.map fun (name, dir) => (.var name, dir)) skip limit)] []) = .ok sql := by
  have hnoAgg := retLitItems_noAgg hok.items_ok
  obtain ⟨gitems, hgitems, haliases, hslots⟩ := retLitItems_elab_lower m hok.items_ok
  obtain ⟨sk, hsk⟩ := elabConstNat_valid "SKIP" hok.skip_ok
  obtain ⟨lim, hlim⟩ := elabConstNat_valid "LIMIT" hok.limit_ok
  let fields := gitems.map ProjectionItem.alias
  let keys := order.map fun (name, dir) => SortKey.mk (.binding name) (elabSortDir dir) (elabNullsOrder dir)
  let body := wrapReturnBody distinct fields sk lim
    (.graphProject .replaceScope gitems .propagateError .graphOneRow) keys
  have helab : Elaborate.elaborate (.mk [.return (.mk distinct false items
      (order.map fun (name, dir) => (.var name, dir)) skip limit)] []) =
      .ok ⟨cypherPolicy, .graphReturn fields .rowSet body⟩ := by
    have hproj := elabProjection_order_complete [] .graphOneRow distinct items order skip limit
      gitems sk lim hnoAgg hgitems hsk hlim
    simp only [Elaborate.elaborate, elabClauses, elabUnions, elabClause, hproj,
      bind, Except.bind, pure, Except.pure]
    rfl
  obtain ⟨ord, hord, hordValid⟩ := ordinals_complete fields order
    (fun p hp => by simpa only [fields, haliases] using horder p hp)
  have hnd : fields.Nodup := by simpa only [fields, haliases] using hok.aliases_nodup
  have hvalid : ∀ nm ∈ fields, Sql.validOutputName nm = true := by
    intro nm hn
    change nm ∈ gitems.map ProjectionItem.alias at hn
    rw [haliases] at hn
    obtain ⟨it, hi, rfl⟩ := List.mem_map.mp hn
    exact hok.aliases_ok it hi
  have ho : (ord.all fun k => k.1 < gitems.length && k.2.2 != .providerDefined) = true := by
    simpa only [fields, List.length_map] using hordValid
  obtain ⟨sql, hlower⟩ :=
    lowerPlan_return_complete m .graphOneRow ⟨[], [], []⟩ [] gitems distinct sk lim
      (by simp [lower]) hnd hvalid rfl rfl rfl hslots keys ord hord ho
  exact ⟨Sql.optimizeFor m sql, by
    simp [compileCypher, helab, show lowerPlan m ⟨cypherPolicy, .graphReturn fields .rowSet body⟩ =
      .ok sql from hlower, bind, Except.bind, pure, Except.pure]⟩

/-- **Paired completeness + end-to-end soundness for standalone `RETURN items [SKIP s] [LIMIT l]`:**
combines `compileCypher_complete_return` with `end_to_end_return` with no extra
`CoreExpr` hypothesis (all literals are unconditionally core). -/
theorem compileCypher_complete_and_correct_return
    (m : Mapping) (db : Tables CypherScalar) (hv : ValidDb m db) (href : RefIntegrity m db)
    (hnn : NotNullDb m db)
    (params : List (String × Cypher.Value)) (procs : Cypher.Procs)
    (items : List Cypher.Item) (skip limit : Option Cypher.Expr)
    (hok : ReturnLitFragmentOk items skip limit) :
    ∃ sql', compileCypher m (returnQuery false items skip limit) = .ok sql' ∧
      ∀ {rows : List Cypher.Row},
        Cypher.run ⟨embedGraph (graphOf m db), params, procs⟩
          (returnQuery false items skip limit) = .ok rows →
        ResultContract m sql' ∧
        Forall2 (OutRowRel (graphOf m db)) rows ((evalQuery db sql').map outS) := by
  obtain ⟨sql', hcomp⟩ := compileCypher_complete_return m false items skip limit hok
  have hnoAgg := retLitItems_noAgg hok.items_ok
  have hnd : (items.map fun | .mk _ n _ => n).Nodup := hok.aliases_nodup
  have hcoreItems : ∀ it ∈ items, ∀ r gr,
      RowRel (graphOf m db) r gr →
      CoreExpr (graphOf m db) ⟨embedGraph (graphOf m db), params, procs⟩ r gr it.expr := by
    intro it hit r gr _
    obtain ⟨l, hl, _⟩ := hok.items_ok it hit
    rw [hl]
    exact CoreExpr.lit l
  exact ⟨sql', hcomp, fun hrun =>
    end_to_end_return m db hv href hnn params procs items skip limit
      hnoAgg hnd hcoreItems hcomp hrun⟩

/-- A standalone COUNT(*) with a valid output alias compiles on every mapping. -/
theorem compileCypher_complete_countStar (m : Mapping) (alias : String)
    (h : Sql.validOutputName alias = true) :
    ∃ sql, compileCypher m (.mk [.return (.mk false false [.mk .countStar alias true] [] none none)] []) =
      .ok sql := by
  let inner : Sql.Query := .mk false [(.countStar, alias)] [] [] (some []) [] 0 none
  let outer : Sql.Query := .mk false [(.col 0 0 alias, alias)] [.item (.derived inner)] [] none [] 0 none
  have hinner : inner.outputSchema m [] = some [(alias, .int64)] := by
    change (do
      let names := [alias]
      guard (names.all Sql.validOutputName && decide names.Nodup)
      guard true
      let level ← Sql.fromColumns m [] [] []
      let stack := [level]
      Sql.checkExprs m stack true []
      Sql.checkExprs m stack false []
      Sql.projectionTypes m stack [(.countStar, alias)]) = _
    simp only [List.all_cons, h, List.all_nil, Bool.and_self, List.nodup_cons, List.not_mem_nil, List.nodup_nil, true_and, decide_true,
      guard, ↓reduceIte, pure, Bind.bind, Option.bind, Option.pure_def,
      Sql.fromColumns, Sql.checkExprs]
    rfl
  have hcols : Sql.fromColumns m [] [] [.item (.derived inner)] = some [[(alias, .int64)]] := by
    change ((do
      let cols ← inner.outputSchema m []
      pure (cols.map fun (c, t) => (c, t.resolved))) >>= fun cols => some [cols]) = _
    rw [hinner]
    rfl
  have hcol := Sql.singletonColumn_outputType (m := m) alias .int64 h
  have hs : outer.outputSchema m [] = some [(alias, .int64)] := by
    change (do
      let names := [alias]
      guard (names.all Sql.validOutputName && decide names.Nodup)
      guard true
      let level ← Sql.fromColumns m [] [] [.item (.derived inner)]
      Sql.checkExprs m [level] true []
      pure ()
      Sql.projectionTypes m [level] [(.col 0 0 alias, alias)]) = _
    simp only [List.all_cons, h, List.all_nil, Bool.and_self, List.nodup_cons, List.not_mem_nil, List.nodup_nil, true_and, decide_true,
      guard, ↓reduceIte, pure, Bind.bind, Option.bind, Option.pure_def, hcols,
      Sql.checkExprs, Sql.projectionTypes]
    rw [hcol]
    rfl
  have hcheck : Sql.checkOutput m outer = .ok () := by
    have hs' : (outer.outputSchema m []).isSome = true := by rw [hs]; rfl
    change (do
      ensure ([alias].all Sql.validOutputName) _
      ensure [alias].Nodup _
      Sql.checkTableFnFroms m 0 [] 0 [.item (.derived inner)]
      ensure (outer.outputSchema m []).isSome _) = _
    simp [Sql.checkTableFnFroms, Sql.checkTableFnItem, Sql.checkTableFnSelect, inner, h, hs', ensure, bind, Except.bind, pure, Except.pure]
  refine ⟨Sql.optimizeFor m outer, ?_⟩
  have hcheck' : Sql.checkOutput m (.mk false [(.col 0 0 alias, alias)]
    [.item (.derived (.mk false [(.countStar, alias)] [] [] (some []) [] 0 none))] [] none [] 0 none) = .ok () := hcheck
  simp [compileCypher, elaborate, elabClauses, elabUnions, elabClause, elabProjection, Cypher.itemsAgg,
    Cypher.Item.expr, Cypher.Expr.hasAgg, elabAggCall, elabConstNat,
    lowerPlan, lowerQuery, lowerReturn, lower, lowerAgg, aggArg, returnItem, ctxLookup,
    policySupported, cypherPolicy, ensure, peelSlice, peelSort, peelDistinct, inner, outer,
    hcheck', Sql.Expr.noAgg, bind, Except.bind, pure, Except.pure, Functor.map, Except.map]

/-! ## 5. `UNWIND` Literal List + `RETURN` + optional `DISTINCT` + optional `SKIP`/`LIMIT` -/

/-- AST of `UNWIND es AS v RETURN [DISTINCT] items [SKIP skip] [LIMIT limit]`. -/
def unwindReturnQuery (es : List Cypher.Expr) (v : String) (distinct : Bool)
    (items : List Cypher.Item) (skip limit : Option Cypher.Expr) : Cypher.Query :=
  .mk [
    .unwind (.list es) v,
    .return (.mk distinct false items [] skip limit)
  ] []

/-- Projection expressions over an unwound scalar variable `v`:
`v`, valid literals, `v IS NULL`, and `v IS NOT NULL`. -/
inductive UnwindItemExpr (v : String) : Cypher.Expr → Prop where
  | var : UnwindItemExpr v (.var v)
  | lit (l : Cypher.Literal) : ValidLit l → UnwindItemExpr v (.lit l)
  | isNullVar : UnwindItemExpr v (.isNull (.var v))
  | isNotNullVar : UnwindItemExpr v (.isNotNull (.var v))

/-- Sufficient conditions for `UNWIND [l₁, …, lₙ] AS v RETURN [DISTINCT] items [SKIP skip] [LIMIT limit]`
to compile through `compileCypher` for any mapping `m`:
homogeneous valid literal list, valid variable name `v`, `UnwindItemExpr v` items,
valid/distinct aliases, and constant non-negative `SKIP`/`LIMIT`. -/
structure UnwindFragmentOk (ls : List Cypher.Literal) (v : String)
    (items : List Cypher.Item) (skip limit : Option Cypher.Expr) : Prop where
  v_valid : Sql.validOutputName v = true
  lits_typed : ∃ elemTy, ∀ l ∈ ls, ValidLit l ∧ litOutputType l = elemTy
  items_ok : ∀ it ∈ items, UnwindItemExpr v it.expr
  aliases_nodup : (items.map itemAlias).Nodup
  aliases_ok : ∀ it ∈ items, Sql.validOutputName (itemAlias it) = true
  skip_ok : ValidConstNat skip
  limit_ok : ValidConstNat limit

private theorem elabExprList_lits (ls : List Cypher.Literal) :
    Elaborate.elabExprList (ls.map Cypher.Expr.lit) = .ok (ls.map fun l => .lit (elabLit l)) := by
  induction ls with
  | nil => rfl
  | cons l rest ih =>
    simp [Elaborate.elabExprList, elabExpr, ih, bind, Except.bind, pure, Except.pure]

private theorem lowerAll_lits (ctx : Ctx) (ls : List Cypher.Literal) :
    lowerAll ctx (ls.map fun l => .lit (elabLit l)) = .ok (ls.map fun l => .lit (elabLit l)) := by
  induction ls with
  | nil => simp [lowerAll]
  | cons l rest ih =>
    simp [lowerAll, lowerExpr, ih, bind, Except.bind, pure, Except.pure]

private theorem lits_levelsBelow_noAgg (ls : List Cypher.Literal) :
    (ls.map fun l => Sql.Expr.lit (elabLit l)).all (fun e => e.levelsBelow 1 && e.noAgg) = true := by
  induction ls with
  | nil => rfl
  | cons l rest ih =>
    simp [Sql.Expr.levelsBelow, Sql.Expr.noAgg, ih]

private theorem outputSchema_single_lit (m : Mapping) (v : String) (e : Sql.Expr)
    (t : Sql.OutputType) (off : Nat) (lim : Option Nat)
    (hv : Sql.validOutputName v = true)
    (ht : e.outputType m [[], []] = some t) :
    (Sql.Select.mk false [(e, v)] [] [] none [] off lim).outputSchema m [[]] = some [(v, t)] := by
  change (do
    guard ([v].all Sql.validOutputName && decide [v].Nodup)
    guard true
    let level ← Sql.fromColumns m [[]] [] []
    let s := [[]] ++ [level]
    Sql.checkExprs m s true []
    pure ()
    Sql.projectionTypes m s [(e, v)]) = some [(v, t)]
  simp [hv, guard, Sql.fromColumns, Sql.checkExprs, Sql.projectionTypes, ht,
    pure, Option.pure_def, bind, Option.bind]

private theorem outputSchema_unwindQuery_lits (m : Mapping) (v : String)
    (hv : Sql.validOutputName v = true) (elemTy : Sql.OutputType)
    (ls : List Cypher.Literal)
    (hls : ∀ l ∈ ls, ValidLit l ∧ litOutputType l = elemTy) :
    ∃ t, (unwindQuery v false (ls.map fun l => .lit (elabLit l))).outputSchema m [[]] = some [(v, t)] ∧
      (t = elemTy ∨ t = elemTy.resolved ∨ t = .nullLit) := by
  induction ls with
  | nil =>
    refine ⟨.nullLit, ?_, Or.inr (Or.inr rfl)⟩
    exact outputSchema_single_lit m v (.lit .null) .nullLit 0 (some 0) hv rfl
  | cons l rest ih =>
    have ⟨hvl, htl⟩ := hls l (List.mem_cons_self ..)
    have ht1 : (Sql.Expr.lit (elabLit l)).outputType m [[], []] = some elemTy := by
      rw [outputType_elabLit m [[], []] hvl, htl]
    cases rest with
    | nil =>
      refine ⟨elemTy, ?_, Or.inl rfl⟩
      exact outputSchema_single_lit m v (.lit (elabLit l)) elemTy 0 none hv ht1
    | cons l₂ rest' =>
      obtain ⟨t₂, ht₂, ht₂_cases⟩ := ih (fun x hx => hls x (List.mem_cons_of_mem _ hx))
      have hleft : (Sql.Select.mk false [(.lit (elabLit l), v)] [] [] none [] 0 none).outputSchema m [[]] =
          some [(v, elemTy)] :=
        outputSchema_single_lit m v (.lit (elabLit l)) elemTy 0 none hv ht1
      have hmerge : ∃ tm, elemTy.merge t₂ = some tm ∧ tm.resolved = elemTy.resolved := by
        rcases ht₂_cases with ht2 | ht2 | ht2
        · rw [ht2]
          refine ⟨elemTy, ?_, rfl⟩
          cases elemTy <;> simp [Sql.OutputType.merge]
        · rw [ht2]
          cases elemTy <;> simp [Sql.OutputType.resolved, Sql.OutputType.merge]
        · rw [ht2]
          refine ⟨elemTy, ?_, rfl⟩
          cases elemTy <;> simp [Sql.OutputType.merge]
      obtain ⟨tm, htm, hres⟩ := hmerge
      refine ⟨tm.resolved, ?_, Or.inr (Or.inl hres)⟩
      simp only [List.map_cons] at ht₂
      change (do
        let left ← (Sql.Select.mk false [(.lit (elabLit l), v)] [] [] none [] 0 none).outputSchema m [[]]
        let right ← (unwindQuery v false (.lit (elabLit l₂) :: rest'.map fun l => .lit (elabLit l))).outputSchema m [[]]
        guard ([v] == left.map Prod.fst)
        return [v].zip (← Sql.mergeOutputs (left.map Prod.snd) (right.map Prod.snd))) =
        some [(v, tm.resolved)]
      simp only [hleft, ht₂, List.map_cons, List.map_nil, beq_self_eq_true, guard,
        Sql.mergeOutputs, htm, pure, Option.pure_def, bind, Option.bind, ↓reduceIte,
        List.zip_cons_cons, List.zip_nil_right]

private theorem unwindItems_noAgg {v : String} {items : List Cypher.Item}
    (h : ∀ it ∈ items, UnwindItemExpr v it.expr) :
    Cypher.itemsAgg items = false := by
  induction items with
  | nil => rfl
  | cons it rest ih =>
    cases it with
    | mk e name expl =>
      have h1 : e.hasAgg = false := by cases h _ (List.mem_cons_self ..) <;> rfl
      have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      simpa [Cypher.itemsAgg, Cypher.Item.expr, h1] using h2

private theorem unwindItems_elab_lower (m : Mapping) (v : String) (t : Sql.OutputType)
    (hv : Sql.validOutputName v = true) {items : List Cypher.Item}
    (h : ∀ it ∈ items, UnwindItemExpr v it.expr) :
    ∃ gitems,
      items.mapM (fun | .mk e name _ => do pure (⟨name, ← elabExpr e⟩ : ProjectionItem)) = .ok gitems ∧
      gitems.map ProjectionItem.alias = items.map itemAlias ∧
      ∀ git ∈ gitems, ∃ se,
        projSlot [(v, .val (.col 0 0 v))] git = .ok (git.alias, .val se) ∧
        (se.outputType m [[[(v, t)]]]).isSome = true ∧ se.noAgg = true := by
  have hcolTy : (Sql.Expr.col 0 0 v).outputType m [[[(v, t)]]] = some t := by
    simp [Sql.Expr.outputType, hv, guard]
    rw [Option.bind_eq_some]
    refine ⟨(v, t), ?_, rfl⟩
    conv => lhs; whnf
    simp
  induction items with
  | nil => exact ⟨[], rfl, rfl, fun _ h => by cases h⟩
  | cons it rest ih =>
    cases it with
    | mk e name expl =>
      have hit := h _ (List.mem_cons_self ..)
      obtain ⟨grest, hgrest, haliases, hslots⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      cases hit with
      | var =>
        have h1 : (do pure (⟨name, ← elabExpr (.var v)⟩ : ProjectionItem)) = .ok ⟨name, .binding v⟩ := rfl
        refine ⟨⟨name, .binding v⟩ :: grest, mapM_except_cons_w h1 hgrest, by simp [itemAlias, haliases], ?_⟩
        intro git hgit
        simp only [List.mem_cons] at hgit
        rcases hgit with rfl | hmem
        · refine ⟨.col 0 0 v, ?_, by simp [hcolTy], rfl⟩
          simp [projSlot, ctxLookup, bind, Except.bind, pure, Except.pure]
        · exact hslots git hmem
      | lit l hvl =>
        have h1 : (do pure (⟨name, ← elabExpr (.lit l)⟩ : ProjectionItem)) = .ok ⟨name, .lit (elabLit l)⟩ := rfl
        refine ⟨⟨name, .lit (elabLit l)⟩ :: grest, mapM_except_cons_w h1 hgrest, by simp [itemAlias, haliases], ?_⟩
        intro git hgit
        simp only [List.mem_cons] at hgit
        rcases hgit with rfl | hmem
        · refine ⟨.lit (elabLit l), by simp [projSlot, lowerExpr, bind, Except.bind, pure, Except.pure], ?_, rfl⟩
          rw [outputType_elabLit m [[[(v, t)]]] hvl]; rfl
        · exact hslots git hmem
      | isNullVar =>
        have h1 : (do pure (⟨name, ← elabExpr (.isNull (.var v))⟩ : ProjectionItem)) =
            .ok ⟨name, .isNull (.binding v)⟩ := rfl
        refine ⟨⟨name, .isNull (.binding v)⟩ :: grest, mapM_except_cons_w h1 hgrest,
          by simp [itemAlias, haliases], ?_⟩
        intro git hgit
        simp only [List.mem_cons] at hgit
        rcases hgit with rfl | hmem
        · refine ⟨.isNull (.col 0 0 v), ?_, ?_, rfl⟩
          · simp [projSlot, lowerExpr, lowerPresence, ctxLookup, bind, Except.bind, pure, Except.pure]
          · rw [Sql.Expr.outputType]; simp [hcolTy]
        · exact hslots git hmem
      | isNotNullVar =>
        have h1 : (do pure (⟨name, ← elabExpr (.isNotNull (.var v))⟩ : ProjectionItem)) =
            .ok ⟨name, .isNotNull (.binding v)⟩ := rfl
        refine ⟨⟨name, .isNotNull (.binding v)⟩ :: grest, mapM_except_cons_w h1 hgrest,
          by simp [itemAlias, haliases], ?_⟩
        intro git hgit
        simp only [List.mem_cons] at hgit
        rcases hgit with rfl | hmem
        · refine ⟨.isNotNull (.col 0 0 v), ?_, ?_, rfl⟩
          · simp [projSlot, lowerExpr, lowerPresence, ctxLookup, bind, Except.bind, pure, Except.pure]
          · rw [Sql.Expr.outputType]; simp [hcolTy]
        · exact hslots git hmem

/-- **Compilation completeness for `UNWIND [l₁, …, lₙ] AS v RETURN [DISTINCT] items [SKIP s] [LIMIT l]`:**
works for ANY `Mapping` `m` whenever `ls` is a homogeneous list of valid literals,
`v` is a valid column name, and `items` are in `UnwindItemExpr v`. -/
theorem compileCypher_complete_unwind_return
    (m : Mapping) (ls : List Cypher.Literal) (v : String) (distinct : Bool)
    (items : List Cypher.Item) (skip limit : Option Cypher.Expr)
    (hok : UnwindFragmentOk ls v items skip limit) :
    ∃ sql', compileCypher m
      (unwindReturnQuery (ls.map Cypher.Expr.lit) v distinct items skip limit) = .ok sql' := by
  obtain ⟨elemTy, hls⟩ := hok.lits_typed
  obtain ⟨t, htSchema, _⟩ := outputSchema_unwindQuery_lits m v hok.v_valid elemTy ls hls
  have hnoAgg := unwindItems_noAgg hok.items_ok
  obtain ⟨gitems, hgitems, haliases, hslots⟩ :=
    unwindItems_elab_lower m v t.resolved hok.v_valid hok.items_ok
  obtain ⟨sk, hsk⟩ := elabConstNat_valid "SKIP" hok.skip_ok
  obtain ⟨lim, hlim⟩ := elabConstNat_valid "LIMIT" hok.limit_ok
  let glits : List GraphIR.Expr := ls.map fun l => .lit (elabLit l)
  let slits : List Sql.Expr := ls.map fun l => .lit (elabLit l)
  let baseNode : GraphIR.Node := .graphUnwind (.list glits) v false .graphOneRow
  have helab : Elaborate.elaborate
      (unwindReturnQuery (ls.map Cypher.Expr.lit) v distinct items skip limit) =
      .ok ⟨Elaborate.cypherPolicy, .graphReturn (gitems.map ProjectionItem.alias) .rowSet
        (wrapReturnBody distinct (gitems.map ProjectionItem.alias) sk lim
          (.graphProject .replaceScope gitems .propagateError baseNode))⟩ := by
    have hproj := elabProjection_plain_complete [v] baseNode distinct items skip limit
      gitems sk lim hnoAgg hgitems hsk hlim
    simp only [Elaborate.elaborate, unwindReturnQuery, Elaborate.elabClauses, Elaborate.elabUnions,
      Elaborate.elabClause, elabExpr, elabExprList_lits, List.nil_append,
      bind, Except.bind, pure, Except.pure]
    erw [hproj]
    rfl
  have hbase : lower m 0 0 [] baseNode =
      .ok ⟨[.item (.lateral (unwindQuery v false slits))], [], [(v, .val (.col 0 0 v))]⟩ := by
    simp [baseNode, lower, Frag.scoped, Sql.exprsScoped, ensure,
      glits, slits, lowerAll_lits, lits_levelsBelow_noAgg, width,
      Sql.Expr.levelsBelow, Sql.Expr.noAgg,
      bind, Except.bind, pure, Except.pure]
  have hfroms : Sql.fromColumns m [] [] [.item (.lateral (unwindQuery v false slits))] =
      some [[(v, t.resolved)]] := by
    simpa [List.map] using fromColumns_lateral_singleton m (unwindQuery v false slits) [(v, t)] htSchema
  have htf : Sql.checkTableFnFroms m 0 [] 0 [.item (.lateral (unwindQuery v false slits))] = .ok () := by
    have h : ∀ xs, Sql.checkTableFnSelect m 1 (unwindQuery v false xs) = .ok () := by
      intro xs
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        cases xs with
        | nil => rfl
        | cons y ys => simpa [unwindQuery, Sql.checkTableFnSelect, Sql.checkTableFnFroms,
            bind, Except.bind, pure, Except.pure] using ih
    simp [Sql.checkTableFnFroms, Sql.checkTableFnItem, h, bind, Except.bind, pure, Except.pure]
  have hnd : (gitems.map ProjectionItem.alias).Nodup := by
    rw [haliases]; exact hok.aliases_nodup
  have hvalid : ∀ nm' ∈ gitems.map ProjectionItem.alias, Sql.validOutputName nm' = true := by
    intro nm' hnm'
    rw [haliases] at hnm'
    simp only [List.mem_map] at hnm'
    obtain ⟨it, hit, rfl⟩ := hnm'
    exact hok.aliases_ok it hit
  obtain ⟨sql, hlower⟩ := lowerPlan_return_complete m baseNode
    ⟨[.item (.lateral (unwindQuery v false slits))], [], [(v, .val (.col 0 0 v))]⟩
    [[(v, t.resolved)]] gitems distinct sk lim hbase hnd hvalid hfroms rfl htf hslots
  exact ⟨Sql.optimizeFor m sql, by
    simp [compileCypher, helab, hlower, bind, Except.bind, pure, Except.pure]⟩

/-- **Paired completeness + end-to-end soundness for `UNWIND [l₁, …, lₙ] AS v RETURN items [SKIP s] [LIMIT l]`:**
combines `compileCypher_complete_unwind_return` with `end_to_end_unwind_return` with no extra
`CoreExpr` hypothesis (all literals, `v`, `v IS NULL`, and `v IS NOT NULL` are unconditionally core). -/
theorem compileCypher_complete_and_correct_unwind_return
    (m : Mapping) (db : Tables CypherScalar) (hv : ValidDb m db) (href : RefIntegrity m db)
    (hnn : NotNullDb m db)
    (params : List (String × Cypher.Value)) (procs : Cypher.Procs)
    (ls : List Cypher.Literal) (v : String)
    (items : List Cypher.Item) (skip limit : Option Cypher.Expr)
    (hok : UnwindFragmentOk ls v items skip limit) :
    ∃ sql', compileCypher m
      (unwindReturnQuery (ls.map Cypher.Expr.lit) v false items skip limit) = .ok sql' ∧
      ∀ {rows : List Cypher.Row},
        Cypher.run ⟨embedGraph (graphOf m db), params, procs⟩
          (unwindReturnQuery (ls.map Cypher.Expr.lit) v false items skip limit) = .ok rows →
        ResultContract m sql' ∧
        Forall2 (OutRowRel (graphOf m db)) rows ((evalQuery db sql').map outS) := by
  obtain ⟨sql', hcomp⟩ := compileCypher_complete_unwind_return m ls v false items skip limit hok
  have hnoAgg := unwindItems_noAgg hok.items_ok
  have hnd : (items.map fun | .mk _ n _ => n).Nodup := hok.aliases_nodup
  have hcoreEs : ∀ e ∈ ls.map Cypher.Expr.lit,
      CoreExpr (graphOf m db) ⟨embedGraph (graphOf m db), params, procs⟩ [] emptyRow e := by
    intro e he
    simp only [List.mem_map] at he
    obtain ⟨l, _, rfl⟩ := he
    exact CoreExpr.lit l
  have hcoreItems : ∀ it ∈ items, ∀ r gr,
      RowRel (graphOf m db) r gr →
      CoreExpr (graphOf m db) ⟨embedGraph (graphOf m db), params, procs⟩ r gr it.expr := by
    intro it hit r gr _
    cases it with
    | mk e name expl =>
      dsimp only [Cypher.Item.expr]
      cases hok.items_ok _ hit with
      | var => exact CoreExpr.var v
      | lit l _ => exact CoreExpr.lit l
      | isNullVar => exact CoreExpr.isNull (CoreExpr.var v)
      | isNotNullVar => exact CoreExpr.isNotNull (CoreExpr.var v)
  exact ⟨sql', hcomp, fun hrun =>
    end_to_end_unwind_return m db hv href hnn params procs (ls.map Cypher.Expr.lit) v
      items skip limit hnoAgg hnd hcoreEs hcoreItems hcomp hrun⟩

end CypherLean
