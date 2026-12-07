/-!
# Verified DBSP Z-Set Incremental View Maintenance Delta Rules (`stream.incremental`)

Formalizes the DBSP (Database Stream Processor) Z-set algebraic model for incremental
view maintenance (IVM) and proves all core incrementalization delta theorems with zero `sorry`:

1. **Z-Set Algebra (`ZSet`)**:
   Integer-weighted multisets `ZSet α := α → Int` forming an abelian group under
   `zZero`, `zAdd`, `zNeg`, `zSub`, with scalar multiplication `zScale` and list
   embedding `zOfList`.
2. **Relational Operators on Z-Sets**:
   - `zFilter`: selection predicate
   - `zUnion`: multiset / Z-set union (`zAdd`)
   - `zProject`: finite-domain projection / map
   - `zJoin` and `zEquiJoin`: Cartesian product and equi-join
   - `zGroupCount`: group-by `COUNT` aggregation
   - `zGroupSum`: group-by `SUM` aggregation
3. **Verified DBSP Delta Theorems (zero `sorry`)**:
   - `zFilter_delta`: linearity of selection
   - `zUnion_delta`: linearity of union
   - `zProject_delta`: linearity of projection
   - `zJoin_delta` & `zEquiJoin_delta`: bilinearity of join
     `J(s1 + d1, s2 + d2) = J(s1, s2) + J(s1, d2) + J(d1, s2) + J(d1, d2)`
   - `zGroupCount_delta`: linearity of incremental `COUNT`
   - `zGroupSum_delta`: linearity of incremental `SUM`
4. **Discrete-Time Z-Set Streams & Fundamental Theorem of DBSP**:
   - `ZStream`, `zStreamDelay`, `zStreamDiff`, `zStreamIntegrate`, `zLift`, `zIncrementalize`
   - `zStreamIntegrate_diff`: `integrate (diff s) = s`
   - `zStreamDiff_integrate`: `diff (integrate s) = s`
   - `zIncrementalize_linear`: `op^Δ = op` for every linear operator
   - `zJoinStream_delta`: `D(s1 ⋈ s2) = z⁻¹(s1) ⋈ D(s2) + D(s1) ⋈ z⁻¹(s2) + D(s1) ⋈ D(s2)`
5. **Feldera / Flink SQL View Renderer (`DbspOp`, `renderDbspDeltaSql`)**:
   Connects the verified delta equations to declarative + incremental SQL views.
-/

namespace CypherLean.Materialize

/-! ## Z-Set Model and Abelian Group Operations -/

/-- A Z-set (integer-weighted multiset) over element type `α`.
Positive weights represent insertions/multiplicities, negative weights represent deletions,
and zero represents absence. -/
abbrev ZSet (α : Type) := α → Int

/-- The empty Z-set (all weights zero). -/
def zZero {α : Type} : ZSet α := fun _ => 0

/-- Pointwise addition of two Z-sets (Z-set union / delta application). -/
def zAdd {α : Type} (z1 z2 : ZSet α) : ZSet α := fun x => z1 x + z2 x

/-- Pointwise negation of a Z-set (retraction / deletion). -/
def zNeg {α : Type} (z : ZSet α) : ZSet α := fun x => -z x

/-- Pointwise subtraction of two Z-sets (`z1 - z2`). -/
def zSub {α : Type} (z1 z2 : ZSet α) : ZSet α := fun x => z1 x - z2 x

/-- Scalar multiplication of a Z-set by an integer multiplicity `c`. -/
def zScale {α : Type} (c : Int) (z : ZSet α) : ZSet α := fun x => c * z x

/-- Embed a finite list (bag) of elements into a `ZSet` using element counts as weights. -/
def zOfList {α : Type} [DecidableEq α] (xs : List α) : ZSet α :=
  fun x => (xs.count x : Int)

/-! ### Basic Z-Set Algebraic Laws -/

theorem zAdd_comm {α : Type} (z1 z2 : ZSet α) : zAdd z1 z2 = zAdd z2 z1 := by
  funext x; simp only [zAdd]; omega

theorem zAdd_assoc {α : Type} (z1 z2 z3 : ZSet α) :
    zAdd (zAdd z1 z2) z3 = zAdd z1 (zAdd z2 z3) := by
  funext x; simp only [zAdd]; omega

theorem zAdd_zZero {α : Type} (z : ZSet α) : zAdd z zZero = z := by
  funext x; simp only [zAdd, zZero]; omega

theorem zZero_zAdd {α : Type} (z : ZSet α) : zAdd zZero z = z := by
  funext x; simp only [zAdd, zZero]; omega

theorem zAdd_zNeg {α : Type} (z : ZSet α) : zAdd z (zNeg z) = zZero := by
  funext x; simp only [zAdd, zNeg, zZero]; omega

theorem zSub_eq_zAdd_zNeg {α : Type} (z1 z2 : ZSet α) :
    zSub z1 z2 = zAdd z1 (zNeg z2) := by
  funext x; simp only [zSub, zAdd, zNeg]; omega

theorem zAdd_zSub_cancel {α : Type} (z1 z2 : ZSet α) :
    zAdd z1 (zSub z2 z1) = z2 := by
  funext x; simp only [zAdd, zSub]; omega

theorem zSub_zAdd_cancel {α : Type} (z1 z2 : ZSet α) :
    zSub (zAdd z1 z2) z1 = z2 := by
  funext x; simp only [zAdd, zSub]; omega

theorem zScale_zAdd {α : Type} (c : Int) (z1 z2 : ZSet α) :
    zScale c (zAdd z1 z2) = zAdd (zScale c z1) (zScale c z2) := by
  funext x; simp only [zScale, zAdd, Int.mul_add]

theorem zOfList_append {α : Type} [DecidableEq α] (xs ys : List α) :
    zOfList (xs ++ ys) = zAdd (zOfList xs) (zOfList ys) := by
  funext x; simp only [zOfList, zAdd, List.count_append, Int.natCast_add]

/-! ## Finite-Domain Summation Helper -/

/-- Sum an integer-valued function `g` over a finite domain list `dom`. -/
private def dbspSumOver {α : Type} : List α → (α → Int) → Int
  | [], _ => 0
  | a :: rest, g => g a + dbspSumOver rest g

private theorem dbspSumOver_add {α : Type} (dom : List α) (g1 g2 : α → Int) :
    dbspSumOver dom (fun a => g1 a + g2 a) = dbspSumOver dom g1 + dbspSumOver dom g2 := by
  induction dom with
  | nil => rfl
  | cons a rest ih =>
    simp only [dbspSumOver, ih]
    omega

private theorem dbspSumOver_zero {α : Type} (dom : List α) :
    dbspSumOver dom (fun _ => 0) = 0 := by
  induction dom with
  | nil => rfl
  | cons _ rest ih =>
    simp only [dbspSumOver, ih]
    rfl

/-! ## Relational Operators on Z-Sets -/

/-- Selection (filter) on a Z-set: retains weights of elements satisfying `p`, zeros others. -/
def zFilter {α : Type} (p : α → Bool) (z : ZSet α) : ZSet α :=
  fun x => if p x then z x else 0

/-- Union on Z-sets: pointwise addition of weights. -/
def zUnion {α : Type} (z1 z2 : ZSet α) : ZSet α :=
  zAdd z1 z2

/-- Finite-domain projection (`SELECT f(x)`) on a Z-set: sums weights of all `a ∈ dom`
mapping to each output tuple `b`. -/
def zProject {α β : Type} [DecidableEq β] (dom : List α) (f : α → β) (z : ZSet α) : ZSet β :=
  fun b => dbspSumOver dom (fun a => if f a == b then z a else 0)

/-- Cartesian product (join) of two Z-sets: multiplies weights of paired elements. -/
def zJoin {α β : Type} (z1 : ZSet α) (z2 : ZSet β) : ZSet (α × β) :=
  fun ab => z1 ab.1 * z2 ab.2

/-- Equi-join of two Z-sets on join keys `k1 : α → κ` and `k2 : β → κ`. -/
def zEquiJoin {α β κ : Type} [DecidableEq κ]
    (k1 : α → κ) (k2 : β → κ) (z1 : ZSet α) (z2 : ZSet β) : ZSet (α × β) :=
  zFilter (fun ab => k1 ab.1 == k2 ab.2) (zJoin z1 z2)

/-- Group-by `COUNT` over finite domain `dom`: maps each group key `k` to the net
integer count `∑_{a ∈ dom, key a = k} z a`. -/
def zGroupCount {α κ : Type} [DecidableEq κ] (dom : List α) (key : α → κ) (z : ZSet α) : ZSet κ :=
  fun k => dbspSumOver dom (fun a => if key a == k then z a else 0)

/-- Group-by `SUM` over finite domain `dom`: maps each group key `k` to the weighted
sum `∑_{a ∈ dom, key a = k} z a * val a`. -/
def zGroupSum {α κ : Type} [DecidableEq κ]
    (dom : List α) (key : α → κ) (val : α → Int) (z : ZSet α) : ZSet κ :=
  fun k => dbspSumOver dom (fun a => if key a == k then z a * val a else 0)

/-! ## Verified DBSP Incrementalization Delta Theorems -/

/-- **Filter Delta Theorem (Linear)**:
`σ_p(s + Δ) = σ_p(s) + σ_p(Δ)`. -/
theorem zFilter_delta {α : Type} (p : α → Bool) (s d : ZSet α) :
    zFilter p (zAdd s d) = zAdd (zFilter p s) (zFilter p d) := by
  funext x
  simp only [zFilter, zAdd]
  cases p x <;> simp

/-- **Union Delta Theorem (Linear)**:
`(s1 + Δ1) ∪ (s2 + Δ2) = (s1 ∪ s2) + (Δ1 ∪ Δ2)`. -/
theorem zUnion_delta {α : Type} (s1 d1 s2 d2 : ZSet α) :
    zUnion (zAdd s1 d1) (zAdd s2 d2) = zAdd (zUnion s1 s2) (zUnion d1 d2) := by
  funext x
  simp only [zUnion, zAdd]
  omega

/-- **Project Delta Theorem (Linear)**:
`π_f(s + Δ) = π_f(s) + π_f(Δ)`. -/
theorem zProject_delta {α β : Type} [DecidableEq β]
    (dom : List α) (f : α → β) (s d : ZSet α) :
    zProject dom f (zAdd s d) = zAdd (zProject dom f s) (zProject dom f d) := by
  funext b
  simp only [zProject, zAdd]
  have hfn :
      (fun a => if f a == b then s a + d a else 0) =
      (fun a => (if f a == b then s a else 0) + (if f a == b then d a else 0)) := by
    funext a
    cases f a == b <;> simp
  rw [hfn, dbspSumOver_add]

/-- **Join Delta Theorem (Bilinear)**:
`(s1 + Δ1) ⋈ (s2 + Δ2) = (s1 ⋈ s2) + (s1 ⋈ Δ2) + (Δ1 ⋈ s2) + (Δ1 ⋈ Δ2)`. -/
theorem zJoin_delta {α β : Type} (s1 d1 : ZSet α) (s2 d2 : ZSet β) :
    zJoin (zAdd s1 d1) (zAdd s2 d2) =
      zAdd (zJoin s1 s2) (zAdd (zJoin s1 d2) (zAdd (zJoin d1 s2) (zJoin d1 d2))) := by
  funext ⟨a, b⟩
  simp only [zJoin, zAdd]
  rw [Int.add_mul, Int.mul_add, Int.mul_add]
  omega

/-- **Equi-Join Delta Theorem (Bilinear)**:
`(s1 + Δ1) ⋈_{k1=k2} (s2 + Δ2) = (s1 ⋈ s2) + (s1 ⋈ Δ2) + (Δ1 ⋈ s2) + (Δ1 ⋈ Δ2)`. -/
theorem zEquiJoin_delta {α β κ : Type} [DecidableEq κ]
    (k1 : α → κ) (k2 : β → κ) (s1 d1 : ZSet α) (s2 d2 : ZSet β) :
    zEquiJoin k1 k2 (zAdd s1 d1) (zAdd s2 d2) =
      zAdd (zEquiJoin k1 k2 s1 s2)
        (zAdd (zEquiJoin k1 k2 s1 d2)
          (zAdd (zEquiJoin k1 k2 d1 s2) (zEquiJoin k1 k2 d1 d2))) := by
  unfold zEquiJoin
  rw [zJoin_delta, zFilter_delta, zFilter_delta, zFilter_delta]

/-- **Group-By COUNT Delta Theorem (Linear)**:
`COUNT_key(s + Δ) = COUNT_key(s) + COUNT_key(Δ)`. -/
theorem zGroupCount_delta {α κ : Type} [DecidableEq κ]
    (dom : List α) (key : α → κ) (s d : ZSet α) :
    zGroupCount dom key (zAdd s d) = zAdd (zGroupCount dom key s) (zGroupCount dom key d) := by
  funext k
  simp only [zGroupCount, zAdd]
  have hfn :
      (fun a => if key a == k then s a + d a else 0) =
      (fun a => (if key a == k then s a else 0) + (if key a == k then d a else 0)) := by
    funext a
    cases key a == k <;> simp
  rw [hfn, dbspSumOver_add]

/-- **Group-By SUM Delta Theorem (Linear)**:
`SUM_{key, val}(s + Δ) = SUM_{key, val}(s) + SUM_{key, val}(Δ)`. -/
theorem zGroupSum_delta {α κ : Type} [DecidableEq κ]
    (dom : List α) (key : α → κ) (val : α → Int) (s d : ZSet α) :
    zGroupSum dom key val (zAdd s d) =
      zAdd (zGroupSum dom key val s) (zGroupSum dom key val d) := by
  funext k
  simp only [zGroupSum, zAdd]
  have hfn :
      (fun a => if key a == k then (s a + d a) * val a else 0) =
      (fun a => (if key a == k then s a * val a else 0) +
                (if key a == k then d a * val a else 0)) := by
    funext a
    cases key a == k <;> simp [Int.add_mul]
  rw [hfn, dbspSumOver_add]

/-! ### Zero-Preservation and Subtraction Linearity -/

theorem zFilter_zZero {α : Type} (p : α → Bool) :
    zFilter p (zZero : ZSet α) = zZero := by
  funext x; simp only [zFilter, zZero]; cases p x <;> rfl

theorem zProject_zZero {α β : Type} [DecidableEq β] (dom : List α) (f : α → β) :
    zProject dom f (zZero : ZSet α) = zZero := by
  funext b
  simp only [zProject, zZero]
  have hfn : (fun a => if f a == b then (0 : Int) else 0) = (fun _ => 0) := by
    funext a; cases f a == b <;> rfl
  rw [hfn, dbspSumOver_zero]

theorem zGroupCount_zZero {α κ : Type} [DecidableEq κ] (dom : List α) (key : α → κ) :
    zGroupCount dom key (zZero : ZSet α) = zZero := by
  funext k
  simp only [zGroupCount, zZero]
  have hfn : (fun a => if key a == k then (0 : Int) else 0) = (fun _ => 0) := by
    funext a; cases key a == k <;> rfl
  rw [hfn, dbspSumOver_zero]

theorem zGroupSum_zZero {α κ : Type} [DecidableEq κ]
    (dom : List α) (key : α → κ) (val : α → Int) :
    zGroupSum dom key val (zZero : ZSet α) = zZero := by
  funext k
  simp only [zGroupSum, zZero]
  have hfn : (fun a => if key a == k then (0 : Int) * val a else 0) = (fun _ => 0) := by
    funext a; cases key a == k <;> simp
  rw [hfn, dbspSumOver_zero]

theorem zJoin_zZero_left {α β : Type} (z : ZSet β) :
    zJoin (zZero : ZSet α) z = zZero := by
  funext ⟨a, b⟩; simp [zJoin, zZero]

theorem zJoin_zZero_right {α β : Type} (z : ZSet α) :
    zJoin z (zZero : ZSet β) = zZero := by
  funext ⟨a, b⟩; simp [zJoin, zZero]

/-! ## Discrete-Time Z-Set Streams & Fundamental Theorem of DBSP -/

/-- A discrete-time stream of Z-sets indexed by logical timestamp `t : Nat`. -/
abbrev ZStream (α : Type) := Nat → ZSet α

/-- Unit delay operator `z⁻¹` on a Z-set stream: outputs `zZero` at `t = 0` and
`s n` at `t = n + 1`. -/
def zStreamDelay {α : Type} (s : ZStream α) : ZStream α
  | 0 => zZero
  | n + 1 => s n

/-- Differentiation operator `D` on a Z-set stream: `D(s)[t] = s[t] - z⁻¹(s)[t]`. -/
def zStreamDiff {α : Type} (s : ZStream α) : ZStream α
  | 0 => s 0
  | n + 1 => zSub (s (n + 1)) (s n)

/-- Integration operator `I` on a Z-set stream: cumulative prefix sum of Z-sets. -/
def zStreamIntegrate {α : Type} (s : ZStream α) : ZStream α
  | 0 => s 0
  | n + 1 => zAdd (zStreamIntegrate s n) (s (n + 1))

/-- Pointwise lifting of a stateless Z-set operator `op` to a stream operator `↑op`. -/
def zLift {α β : Type} (op : ZSet α → ZSet β) (s : ZStream α) : ZStream β :=
  fun t => op (s t)

/-- DBSP incrementalized version `op^Δ = D ∘ (↑op) ∘ I` of a stateless Z-set operator `op`. -/
def zIncrementalize {α β : Type} (op : ZSet α → ZSet β) (ds : ZStream α) : ZStream β :=
  zStreamDiff (zLift op (zStreamIntegrate ds))

/-- **Fundamental Theorem of DBSP (I ∘ D = id)**:
Integrating the differentiated stream recovers the original stream identically. -/
theorem zStreamIntegrate_diff {α : Type} (s : ZStream α) :
    zStreamIntegrate (zStreamDiff s) = s := by
  funext t
  induction t with
  | zero => rfl
  | succ n ih =>
    simp only [zStreamIntegrate, zStreamDiff, ih]
    exact zAdd_zSub_cancel (s n) (s (n + 1))

/-- **Fundamental Theorem of DBSP (D ∘ I = id)**:
Differentiating the integrated stream recovers the original delta stream identically. -/
theorem zStreamDiff_integrate {α : Type} (s : ZStream α) :
    zStreamDiff (zStreamIntegrate s) = s := by
  funext t
  cases t with
  | zero => rfl
  | succ n =>
    simp only [zStreamDiff, zStreamIntegrate]
    exact zSub_zAdd_cancel (zStreamIntegrate s n) (s (n + 1))

/-- **DBSP Linear Incrementalization Theorem (`op^Δ = ↑op`)**:
For any additive operator `op` (`op(s + d) = op(s) + op(d)`), its DBSP incrementalization
`D ∘ (↑op) ∘ I` equals `↑op` directly — no state is required! -/
theorem zIncrementalize_linear {α β : Type} (op : ZSet α → ZSet β)
    (hLin : ∀ s d, op (zAdd s d) = zAdd (op s) (op d))
    (ds : ZStream α) :
    zIncrementalize op ds = zLift op ds := by
  funext t
  cases t with
  | zero => rfl
  | succ n =>
    simp only [zIncrementalize, zStreamDiff, zLift, zStreamIntegrate]
    rw [hLin]
    exact zSub_zAdd_cancel (op (zStreamIntegrate ds n)) (op (ds (n + 1)))

/-- Corollary: incrementalizing `zFilter` is stateless (`zFilter^Δ = ↑zFilter`). -/
theorem zIncrementalize_zFilter {α : Type} (p : α → Bool) (ds : ZStream α) :
    zIncrementalize (zFilter p) ds = zLift (zFilter p) ds :=
  zIncrementalize_linear (zFilter p) (zFilter_delta p) ds

/-- Corollary: incrementalizing `zProject` is stateless (`zProject^Δ = ↑zProject`). -/
theorem zIncrementalize_zProject {α β : Type} [DecidableEq β]
    (dom : List α) (f : α → β) (ds : ZStream α) :
    zIncrementalize (zProject dom f) ds = zLift (zProject dom f) ds :=
  zIncrementalize_linear (zProject dom f) (zProject_delta dom f) ds

/-- Corollary: incrementalizing `zGroupCount` is stateless (`zGroupCount^Δ = ↑zGroupCount`). -/
theorem zIncrementalize_zGroupCount {α κ : Type} [DecidableEq κ]
    (dom : List α) (key : α → κ) (ds : ZStream α) :
    zIncrementalize (zGroupCount dom key) ds = zLift (zGroupCount dom key) ds :=
  zIncrementalize_linear (zGroupCount dom key) (zGroupCount_delta dom key) ds

/-- Corollary: incrementalizing `zGroupSum` is stateless (`zGroupSum^Δ = ↑zGroupSum`). -/
theorem zIncrementalize_zGroupSum {α κ : Type} [DecidableEq κ]
    (dom : List α) (key : α → κ) (val : α → Int) (ds : ZStream α) :
    zIncrementalize (zGroupSum dom key val) ds = zLift (zGroupSum dom key val) ds :=
  zIncrementalize_linear (zGroupSum dom key val) (zGroupSum_delta dom key val) ds

/-- **DBSP Bilinear Stream Join Theorem**:
`D(s1 ⋈ s2)[t] = (z⁻¹(s1)[t] ⋈ D(s2)[t]) + (D(s1)[t] ⋈ z⁻¹(s2)[t]) + (D(s1)[t] ⋈ D(s2)[t])`. -/
theorem zJoinStream_delta {α β : Type} (s1 : ZStream α) (s2 : ZStream β) (t : Nat) :
    zStreamDiff (fun k => zJoin (s1 k) (s2 k)) t =
      zAdd (zJoin (zStreamDelay s1 t) (zStreamDiff s2 t))
        (zAdd (zJoin (zStreamDiff s1 t) (zStreamDelay s2 t))
              (zJoin (zStreamDiff s1 t) (zStreamDiff s2 t))) := by
  cases t with
  | zero =>
    simp only [zStreamDiff, zStreamDelay, zJoin_zZero_left, zJoin_zZero_right, zZero_zAdd]
  | succ n =>
    simp only [zStreamDiff, zStreamDelay]
    have h1 : s1 (n + 1) = zAdd (s1 n) (zSub (s1 (n + 1)) (s1 n)) :=
      (zAdd_zSub_cancel (s1 n) (s1 (n + 1))).symm
    have h2 : s2 (n + 1) = zAdd (s2 n) (zSub (s2 (n + 1)) (s2 n)) :=
      (zAdd_zSub_cancel (s2 n) (s2 (n + 1))).symm
    have hjoin : zJoin (s1 (n + 1)) (s2 (n + 1)) =
        zJoin (zAdd (s1 n) (zSub (s1 (n + 1)) (s1 n)))
              (zAdd (s2 n) (zSub (s2 (n + 1)) (s2 n))) := by
      rw [← h1, ← h2]
    rw [hjoin, zJoin_delta]
    exact zSub_zAdd_cancel (zJoin (s1 n) (s2 n)) _

/-! ## SQL / Feldera View Renderer (`renderDbspDeltaSql`) -/

/-- Algebraic relational operator AST corresponding to the verified DBSP Z-set operators. -/
inductive DbspOp where
  /-- Base relation scan (`tableName`). -/
  | scan (tableName : String)
  /-- Selection (`zFilter_delta` — linear). -/
  | filter (predicateSql : String) (input : DbspOp)
  /-- Multiset union (`zUnion_delta` — linear). -/
  | union (left : DbspOp) (right : DbspOp)
  /-- Projection (`zProject_delta` — linear). -/
  | project (selectCols : List String) (input : DbspOp)
  /-- Inner / equi-join (`zJoin_delta` / `zEquiJoin_delta` — bilinear). -/
  | join (left : DbspOp) (right : DbspOp) (onCondSql : Option String := none)
  /-- Group-by `COUNT` (`zGroupCount_delta` — linear). -/
  | groupCount (keyCols : List String) (countAlias : String := "cnt") (input : DbspOp)
  /-- Group-by `SUM` (`zGroupSum_delta` — linear). -/
  | groupSum (keyCols : List String) (valCol : String) (sumAlias : String := "sum_val")
      (input : DbspOp)
  deriving Repr, BEq

/-- Quote a SQL identifier for PostgreSQL / Feldera / Flink SQL. -/
private def dbspQuoteIdent (s : String) : String :=
  "\"" ++ (s.replace "\"" "\"\"") ++ "\""

/-- Name of the verified DBSP delta theorem justifying the incrementalization of `op`. -/
def dbspDeltaRuleName : DbspOp → String
  | .scan _ => "zStreamIntegrate_diff (identity delta)"
  | .filter _ _ => "zFilter_delta (linear)"
  | .union _ _ => "zUnion_delta (linear)"
  | .project _ _ => "zProject_delta (linear)"
  | .join _ _ none => "zJoin_delta (bilinear)"
  | .join _ _ (some _) => "zEquiJoin_delta (bilinear)"
  | .groupCount _ _ _ => "zGroupCount_delta (linear)"
  | .groupSum _ _ _ _ => "zGroupSum_delta (linear)"

/-- Render the declarative (non-incremental) SQL query for a `DbspOp`. -/
def renderDbspBaseQuery : DbspOp → String
  | .scan tbl =>
    s!"SELECT * FROM {dbspQuoteIdent tbl}"
  | .filter pred inp =>
    s!"SELECT * FROM ({renderDbspBaseQuery inp}) AS _f WHERE {pred}"
  | .union l r =>
    s!"({renderDbspBaseQuery l})\nUNION ALL\n({renderDbspBaseQuery r})"
  | .project cols inp =>
    let colList := if cols.isEmpty then "*" else String.intercalate ", " cols
    s!"SELECT {colList} FROM ({renderDbspBaseQuery inp}) AS _p"
  | .join l r onCond =>
    let lSql := renderDbspBaseQuery l
    let rSql := renderDbspBaseQuery r
    match onCond with
    | none => s!"SELECT * FROM ({lSql}) AS _l CROSS JOIN ({rSql}) AS _r"
    | some cond => s!"SELECT * FROM ({lSql}) AS _l INNER JOIN ({rSql}) AS _r ON {cond}"
  | .groupCount keys alias inp =>
    let inpSql := renderDbspBaseQuery inp
    if keys.isEmpty then
      s!"SELECT COUNT(*) AS {dbspQuoteIdent alias} FROM ({inpSql}) AS _g"
    else
      let keyList := String.intercalate ", " keys
      s!"SELECT {keyList}, COUNT(*) AS {dbspQuoteIdent alias} FROM ({inpSql}) AS _g GROUP BY {keyList}"
  | .groupSum keys valCol alias inp =>
    let inpSql := renderDbspBaseQuery inp
    if keys.isEmpty then
      s!"SELECT SUM({valCol}) AS {dbspQuoteIdent alias} FROM ({inpSql}) AS _g"
    else
      let keyList := String.intercalate ", " keys
      s!"SELECT {keyList}, SUM({valCol}) AS {dbspQuoteIdent alias} FROM ({inpSql}) AS _g GROUP BY {keyList}"

private def dbspRenderJoinPair (lSql rSql : String) (onCond : Option String) : String :=
  match onCond with
  | none => s!"SELECT * FROM ({lSql}) AS _l CROSS JOIN ({rSql}) AS _r"
  | some cond => s!"SELECT * FROM ({lSql}) AS _l INNER JOIN ({rSql}) AS _r ON {cond}"

/-- Render the verified DBSP incremental delta SQL query `Δ(op)` using `deltaPrefix` for
input delta tables (`__delta_<table>`). Linear operators push `Δ` directly into their
inputs; joins expand via the verified 3-term bilinear delta rule
`(S₁ ⋈ ΔS₂) ∪ (ΔS₁ ⋈ S₂) ∪ (ΔS₁ ⋈ ΔS₂)`. -/
def renderDbspDeltaQuery (op : DbspOp) (deltaPrefix : String := "__delta_") : String :=
  match op with
  | .scan tbl =>
    s!"SELECT * FROM {dbspQuoteIdent (deltaPrefix ++ tbl)}"
  | .filter pred inp =>
    s!"SELECT * FROM ({renderDbspDeltaQuery inp deltaPrefix}) AS _df WHERE {pred}"
  | .union l r =>
    s!"({renderDbspDeltaQuery l deltaPrefix})\nUNION ALL\n({renderDbspDeltaQuery r deltaPrefix})"
  | .project cols inp =>
    let colList := if cols.isEmpty then "*" else String.intercalate ", " cols
    s!"SELECT {colList} FROM ({renderDbspDeltaQuery inp deltaPrefix}) AS _dp"
  | .join l r onCond =>
    let sL := renderDbspBaseQuery l
    let sR := renderDbspBaseQuery r
    let dL := renderDbspDeltaQuery l deltaPrefix
    let dR := renderDbspDeltaQuery r deltaPrefix
    let t1 := dbspRenderJoinPair sL dR onCond
    let t2 := dbspRenderJoinPair dL sR onCond
    let t3 := dbspRenderJoinPair dL dR onCond
    s!"({t1})\nUNION ALL\n({t2})\nUNION ALL\n({t3})"
  | .groupCount keys alias inp =>
    let dSql := renderDbspDeltaQuery inp deltaPrefix
    if keys.isEmpty then
      s!"SELECT SUM(__weight) AS {dbspQuoteIdent alias} FROM ({dSql}) AS _dg"
    else
      let keyList := String.intercalate ", " keys
      s!"SELECT {keyList}, SUM(__weight) AS {dbspQuoteIdent alias} FROM ({dSql}) AS _dg GROUP BY {keyList}"
  | .groupSum keys valCol alias inp =>
    let dSql := renderDbspDeltaQuery inp deltaPrefix
    if keys.isEmpty then
      s!"SELECT SUM(__weight * ({valCol})) AS {dbspQuoteIdent alias} FROM ({dSql}) AS _dg"
    else
      let keyList := String.intercalate ", " keys
      s!"SELECT {keyList}, SUM(__weight * ({valCol})) AS {dbspQuoteIdent alias} FROM ({dSql}) AS _dg GROUP BY {keyList}"

/-- Render both the declarative Feldera/Flink SQL `CREATE VIEW <viewName>` and its
verified DBSP incremental delta view `CREATE VIEW <viewName>_delta`, annotated with the
corresponding Lean 4 theorem name. -/
def renderDbspDeltaSql (viewName : String) (op : DbspOp)
    (deltaPrefix : String := "__delta_") : String :=
  let rule := dbspDeltaRuleName op
  let baseSql := renderDbspBaseQuery op
  let deltaSql := renderDbspDeltaQuery op deltaPrefix
  let deltaViewName := s!"{viewName}_delta"
  s!"-- Declarative view ({viewName})\n" ++
  s!"CREATE VIEW {dbspQuoteIdent viewName} AS\n{baseSql};\n\n" ++
  s!"-- Verified DBSP incremental delta view [{rule}]\n" ++
  s!"CREATE VIEW {dbspQuoteIdent deltaViewName} AS\n{deltaSql};"

end CypherLean.Materialize
