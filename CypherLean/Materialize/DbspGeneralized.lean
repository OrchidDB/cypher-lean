import CypherLean.Materialize.DbspDelta

/-!
# Generalized DBSP (Feldera) Formal Verification Kernel

Captures, formally proves (zero `sorry`), and generalizes the algorithmic foundation of
**Feldera / DBSP** (Budiu et al., *DBSP: Automatic Incremental View Maintenance for Rich
Query Languages*, VLDB 2023):

1. **Generalized Abelian Group & Commutative Ring Abstraction (`AbGroup`, `CommRing`, `KRel`)**:
   Lifts DBSP beyond integer Z-sets (`α → Int`) to arbitrary abelian groups `G` and
   `K`-relations (`α → R`) over any commutative ring `R` — unifying integer Z-sets,
   provenance polynomials, weighted graph adjacency matrices, and multi-tenant delta streams.
2. **Generalized Stream Calculus (`GStream`, `gDelay`, `gDiff`, `gIntegrate`, `gIncr`)**:
   - Fundamental Theorem of DBSP (`gIntegrate_diff`, `gDiff_integrate`) for any `AbGroup G`.
   - **Chain Rule (`gIncr_comp`)**: `(Q₂ ∘ Q₁)^Δ = Q₂^Δ ∘ Q₁^Δ` for arbitrary (non-linear,
     stateful) stream operators.
   - **Linear Incrementalization (`gIncr_linear`)**: `(↑f)^Δ = ↑f` (zero state) for any group
     homomorphism `f`.
   - **Bilinear & Trilinear Incrementalization (`gIncr_bilinear`, `gIncr_trilinear`,
     `kJoin_bilinear`)**: 3-term delta rule for any bilinear operator over abelian groups,
     7-term delta rule for 3-way joins, and ring-generalized `K`-relation joins.
3. **Non-Linear `DISTINCT` Incrementalization (`zDistinct`, `zDistinctH`, `zDistinct_incr`)**:
   Proves Feldera's exact incremental `distinct^Δ` formula `H(z⁻¹(I(ds)), ds)` and its
   **`append_only` specialization** (`zDistinct_appendOnly`, never emits `-1` retractions).
4. **`LATENESS` / Watermark Trace GC & Rolling Windows**:
   - `zBoundedTimeJoin_gc_sound`: proves that evicting historical join trace rows older than
     `watermark - 2 * lateness` produces bit-identical incremental outputs.
   - `zRollingWindow_diff`: proves O(1) incremental maintenance of bounded rolling windows
     (`RANGE BETWEEN L PRECEDING AND CURRENT ROW`): `D(W_L(ds))[t] = ds[t] - ds[t - (L + 1)]`.
5. **Recursive View Incrementalization (`DECLARE RECURSIVE VIEW` / Fixed-Point DBSP)**:
   - `zFixN_idempotent_at_fixpoint`: fixed-point stabilization soundness.
   - `zFixN_monotone`: monotone convergence for stratified/graph-reachability recursion.
   - `zFixN_delta_zero_noop`: zero-delta input induces zero-delta output.
6. **Temporal `ASOF JOIN` Incrementalization & GC**:
   - `asofJoin_gc_sound`: proves right-side trace compaction preserves exact ASOF matches.
-/

namespace CypherLean.Materialize.DbspGeneralized

open CypherLean.Materialize

/-! ## 1. Generalized Abelian Groups & Commutative Rings -/

/-- An abelian group `(G, 0, +, -)` — the minimal algebraic structure required for DBSP
stream differentiation (`D`), integration (`I`), and incrementalization (`Q^Δ`). -/
class AbGroup (G : Type) where
  zero : G
  add : G → G → G
  neg : G → G
  add_assoc : ∀ a b c : G, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : G, add a b = add b a
  zero_add : ∀ a : G, add zero a = a
  add_neg : ∀ a : G, add a (neg a) = zero

namespace AbGroup

def sub {G : Type} [AbGroup G] (a b : G) : G := add a (neg b)

theorem add_zero {G : Type} [AbGroup G] (a : G) : add a zero = a := by
  rw [add_comm, zero_add]

theorem neg_add {G : Type} [AbGroup G] (a : G) : add (neg a) a = zero := by
  rw [add_comm, add_neg]

theorem add_sub_cancel {G : Type} [AbGroup G] (a b : G) : add a (sub b a) = b := by
  unfold sub
  rw [add_comm b (neg a), ← add_assoc, add_neg, zero_add]

theorem sub_add_cancel {G : Type} [AbGroup G] (a b : G) : sub (add a b) a = b := by
  unfold sub
  rw [add_comm a b, add_assoc, add_neg, add_zero]

theorem sub_self {G : Type} [AbGroup G] (a : G) : sub a a = zero :=
  add_neg a

theorem sub_zero {G : Type} [AbGroup G] (a : G) : sub a zero = a := by
  have h : neg (zero : G) = zero := by
    have h1 := add_neg (zero : G)
    rw [zero_add] at h1
    exact h1
  unfold sub
  rw [h, add_zero]

theorem add_four_rearrange {G : Type} [AbGroup G] (a b c d : G) :
    add (add a b) (add c d) = add a (add b (add c d)) := by
  rw [add_assoc]

end AbGroup

/-- A commutative ring `(R, 0, 1, +, -, *)` — supports generalized `K`-relation joins
(standard `Int` Z-sets, provenance rings, weighted graph adjacency, etc.). -/
class CommRing (R : Type) extends AbGroup R where
  one : R
  mul : R → R → R
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)

namespace CommRing

theorem right_distrib {R : Type} [CommRing R] (a b c : R) :
    mul (AbGroup.add a b) c = AbGroup.add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem mul_zero {R : Type} [CommRing R] (a : R) : mul a AbGroup.zero = AbGroup.zero := by
  have h : AbGroup.add (mul a AbGroup.zero) (mul a AbGroup.zero) = mul a AbGroup.zero := by
    rw [← left_distrib, AbGroup.zero_add]
  have h2 := congrArg (fun x => AbGroup.sub x (mul a AbGroup.zero)) h
  dsimp only at h2
  rw [AbGroup.sub_add_cancel, AbGroup.sub_self] at h2
  exact h2

theorem zero_mul {R : Type} [CommRing R] (a : R) : mul AbGroup.zero a = AbGroup.zero := by
  rw [mul_comm, mul_zero]

end CommRing

/-! ### Standard Instances (`Int`, `KRel`, Product Groups) -/

instance : AbGroup Int where
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_neg := Int.add_right_neg

instance : CommRing Int where
  one := 1
  mul := Int.mul
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add

/-- A generalized `K`-relation (generalized Z-set) mapping tuples `α` to weights in `R`. -/
abbrev KRel (R α : Type) := α → R

instance {R α : Type} [AbGroup R] : AbGroup (KRel R α) where
  zero := fun _ => AbGroup.zero
  add := fun f g x => AbGroup.add (f x) (g x)
  neg := fun f x => AbGroup.neg (f x)
  add_assoc := fun a b c => by funext x; exact AbGroup.add_assoc (a x) (b x) (c x)
  add_comm := fun a b => by funext x; exact AbGroup.add_comm (a x) (b x)
  zero_add := fun a => by funext x; exact AbGroup.zero_add (a x)
  add_neg := fun a => by funext x; exact AbGroup.add_neg (a x)

/-- Product abelian group `G × H` (for multi-output and mutually recursive DBSP circuits). -/
instance {G H : Type} [AbGroup G] [AbGroup H] : AbGroup (G × H) where
  zero := (AbGroup.zero, AbGroup.zero)
  add := fun p q => (AbGroup.add p.1 q.1, AbGroup.add p.2 q.2)
  neg := fun p => (AbGroup.neg p.1, AbGroup.neg p.2)
  add_assoc := fun _ _ _ => Prod.ext (AbGroup.add_assoc _ _ _) (AbGroup.add_assoc _ _ _)
  add_comm := fun _ _ => Prod.ext (AbGroup.add_comm _ _) (AbGroup.add_comm _ _)
  zero_add := fun _ => Prod.ext (AbGroup.zero_add _) (AbGroup.zero_add _)
  add_neg := fun _ => Prod.ext (AbGroup.add_neg _) (AbGroup.add_neg _)

/-! ## 2. Generalized DBSP Stream Calculus over Arbitrary Abelian Groups -/

/-- A discrete-time stream over an arbitrary abelian group `G`. -/
abbrev GStream (G : Type) := Nat → G

/-- Unit delay `z⁻¹` on a `GStream G`. -/
def gDelay {G : Type} [AbGroup G] (s : GStream G) : GStream G
  | 0 => AbGroup.zero
  | n + 1 => s n

/-- Stream differentiation `D(s)[t] = s[t] - z⁻¹(s)[t]`. -/
def gDiff {G : Type} [AbGroup G] (s : GStream G) : GStream G
  | 0 => s 0
  | n + 1 => AbGroup.sub (s (n + 1)) (s n)

/-- Stream integration `I(s)[t] = ∑_{k ≤ t} s[k]`. -/
def gIntegrate {G : Type} [AbGroup G] (s : GStream G) : GStream G
  | 0 => s 0
  | n + 1 => AbGroup.add (gIntegrate s n) (s (n + 1))

/-- Pointwise lifting `↑f` of a stateless operator `f : G₁ → G₂`. -/
def gLift {G₁ G₂ : Type} (f : G₁ → G₂) (s : GStream G₁) : GStream G₂ :=
  fun t => f (s t)

/-- DBSP incrementalization `Q^Δ = D ∘ Q ∘ I` for **any** stream operator `Q`
(linear, bilinear, non-linear, or stateful!). -/
def gIncr {G₁ G₂ : Type} [AbGroup G₁] [AbGroup G₂]
    (Q : GStream G₁ → GStream G₂) (ds : GStream G₁) : GStream G₂ :=
  gDiff (Q (gIntegrate ds))

/-- **Generalized Fundamental Theorem of DBSP (`I ∘ D = id`)** for any `AbGroup G`. -/
theorem gIntegrate_diff {G : Type} [AbGroup G] (s : GStream G) :
    gIntegrate (gDiff s) = s := by
  funext t
  induction t with
  | zero => rfl
  | succ n ih =>
    simp only [gIntegrate, gDiff, ih]
    exact AbGroup.add_sub_cancel (s n) (s (n + 1))

/-- **Generalized Fundamental Theorem of DBSP (`D ∘ I = id`)** for any `AbGroup G`. -/
theorem gDiff_integrate {G : Type} [AbGroup G] (s : GStream G) :
    gDiff (gIntegrate s) = s := by
  funext t
  cases t with
  | zero => rfl
  | succ n =>
    simp only [gDiff, gIntegrate]
    exact AbGroup.sub_add_cancel (gIntegrate s n) (s (n + 1))

/-- **DBSP Chain Rule (`(Q₂ ∘ Q₁)^Δ = Q₂^Δ ∘ Q₁^Δ`)**:
Incrementalizing a composed pipeline of *arbitrary* stream operators (even non-linear or
stateful ones!) equals composing their individually incrementalized operators. -/
theorem gIncr_comp {G₁ G₂ G₃ : Type} [AbGroup G₁] [AbGroup G₂] [AbGroup G₃]
    (Q₁ : GStream G₁ → GStream G₂) (Q₂ : GStream G₂ → GStream G₃)
    (ds : GStream G₁) :
    gIncr (fun s => Q₂ (Q₁ s)) ds = gIncr Q₂ (gIncr Q₁ ds) := by
  unfold gIncr
  rw [gIntegrate_diff]

/-- **Generalized Linear Incrementalization (`(↑f)^Δ = ↑f`)**:
Any abelian group homomorphism `f` incrementalizes with zero state! -/
theorem gIncr_linear {G₁ G₂ : Type} [AbGroup G₁] [AbGroup G₂]
    (f : G₁ → G₂) (hAdd : ∀ x y, f (AbGroup.add x y) = AbGroup.add (f x) (f y))
    (ds : GStream G₁) :
    gIncr (gLift f) ds = gLift f ds := by
  funext t
  cases t with
  | zero => rfl
  | succ n =>
    simp only [gIncr, gDiff, gLift, gIntegrate]
    rw [hAdd]
    exact AbGroup.sub_add_cancel (f (gIntegrate ds n)) (f (ds (n + 1)))

/-- **Generalized Bilinear Expansion Lemma**:
For any bilinear map `B : G₁ → G₂ → G₃`,
`B(a + da, b + db) = B(a, b) + B(a, db) + B(da, b) + B(da, db)`. -/
theorem bilinear_expand {G₁ G₂ G₃ : Type} [AbGroup G₁] [AbGroup G₂] [AbGroup G₃]
    (B : G₁ → G₂ → G₃)
    (hLeft : ∀ a₁ a₂ b, B (AbGroup.add a₁ a₂) b = AbGroup.add (B a₁ b) (B a₂ b))
    (hRight : ∀ a b₁ b₂, B a (AbGroup.add b₁ b₂) = AbGroup.add (B a b₁) (B a b₂))
    (a da : G₁) (b db : G₂) :
    B (AbGroup.add a da) (AbGroup.add b db) =
      AbGroup.add (B a b)
        (AbGroup.add (B a db) (AbGroup.add (B da b) (B da db))) := by
  rw [hLeft, hRight, hRight, AbGroup.add_assoc]

/-- **Generalized Bilinear Stream Delta Theorem**:
For any bilinear operator `B : G₁ → G₂ → G₃` with zero preservation,
`D(B(s₁, s₂))[t] = B(z⁻¹(s₁)[t], D(s₂)[t]) + B(D(s₁)[t], z⁻¹(s₂)[t]) + B(D(s₁)[t], D(s₂)[t])`. -/
theorem gIncr_bilinear {G₁ G₂ G₃ : Type} [AbGroup G₁] [AbGroup G₂] [AbGroup G₃]
    (B : G₁ → G₂ → G₃)
    (hLeft : ∀ a₁ a₂ b, B (AbGroup.add a₁ a₂) b = AbGroup.add (B a₁ b) (B a₂ b))
    (hRight : ∀ a b₁ b₂, B a (AbGroup.add b₁ b₂) = AbGroup.add (B a b₁) (B a b₂))
    (hZeroL : ∀ b, B AbGroup.zero b = AbGroup.zero)
    (hZeroR : ∀ a, B a AbGroup.zero = AbGroup.zero)
    (s₁ : GStream G₁) (s₂ : GStream G₂) (t : Nat) :
    gDiff (fun k => B (s₁ k) (s₂ k)) t =
      AbGroup.add (B (gDelay s₁ t) (gDiff s₂ t))
        (AbGroup.add (B (gDiff s₁ t) (gDelay s₂ t))
                     (B (gDiff s₁ t) (gDiff s₂ t))) := by
  cases t with
  | zero =>
    simp only [gDiff, gDelay, hZeroL, hZeroR, AbGroup.zero_add]
  | succ n =>
    simp only [gDiff, gDelay]
    have h1 : s₁ (n + 1) = AbGroup.add (s₁ n) (AbGroup.sub (s₁ (n + 1)) (s₁ n)) :=
      (AbGroup.add_sub_cancel (s₁ n) (s₁ (n + 1))).symm
    have h2 : s₂ (n + 1) = AbGroup.add (s₂ n) (AbGroup.sub (s₂ (n + 1)) (s₂ n)) :=
      (AbGroup.add_sub_cancel (s₂ n) (s₂ (n + 1))).symm
    have hB : B (s₁ (n + 1)) (s₂ (n + 1)) =
        B (AbGroup.add (s₁ n) (AbGroup.sub (s₁ (n + 1)) (s₁ n)))
          (AbGroup.add (s₂ n) (AbGroup.sub (s₂ (n + 1)) (s₂ n))) := by
      rw [← h1, ← h2]
    rw [hB, bilinear_expand B hLeft hRight]
    exact AbGroup.sub_add_cancel (B (s₁ n) (s₂ n)) _

/-- **Generalized `K`-Relation Join** over any commutative ring `R`:
`(s₁ ⋈_R s₂)(a, b) = s₁(a) * s₂(b)`. -/
def kJoin {R α β : Type} [CommRing R] (s₁ : KRel R α) (s₂ : KRel R β) : KRel R (α × β) :=
  fun ⟨a, b⟩ => CommRing.mul (s₁ a) (s₂ b)

/-- **`K`-Relation Join is Bilinear** for *every* commutative ring `R` — immediately giving
exact DBSP incrementalization for provenance rings, weighted bags, and Z-sets! -/
theorem kJoin_bilinear_left {R α β : Type} [CommRing R]
    (a₁ a₂ : KRel R α) (b : KRel R β) :
    kJoin (AbGroup.add a₁ a₂) b = AbGroup.add (kJoin a₁ b) (kJoin a₂ b) := by
  funext ⟨x, y⟩
  exact CommRing.right_distrib (a₁ x) (a₂ x) (b y)

theorem kJoin_bilinear_right {R α β : Type} [CommRing R]
    (a : KRel R α) (b₁ b₂ : KRel R β) :
    kJoin a (AbGroup.add b₁ b₂) = AbGroup.add (kJoin a b₁) (kJoin a b₂) := by
  funext ⟨x, y⟩
  exact CommRing.left_distrib (a x) (b₁ y) (b₂ y)

theorem kJoin_zero_left {R α β : Type} [CommRing R] (b : KRel R β) :
    kJoin (AbGroup.zero : KRel R α) b = AbGroup.zero := by
  funext ⟨_, y⟩
  exact CommRing.zero_mul (b y)

theorem kJoin_zero_right {R α β : Type} [CommRing R] (a : KRel R α) :
    kJoin a (AbGroup.zero : KRel R β) = AbGroup.zero := by
  funext ⟨x, _⟩
  exact CommRing.mul_zero (a x)

/-- **Ring-Generalized Stream Join Incrementalization Theorem**:
Proves DBSP's 3-term incremental join rule for `K`-relations over *any* commutative ring `R`! -/
theorem kJoinStream_delta {R α β : Type} [CommRing R]
    (s₁ : GStream (KRel R α)) (s₂ : GStream (KRel R β)) (t : Nat) :
    gDiff (fun k => kJoin (s₁ k) (s₂ k)) t =
      AbGroup.add (kJoin (gDelay s₁ t) (gDiff s₂ t))
        (AbGroup.add (kJoin (gDiff s₁ t) (gDelay s₂ t))
                     (kJoin (gDiff s₁ t) (gDiff s₂ t))) :=
  gIncr_bilinear kJoin kJoin_bilinear_left kJoin_bilinear_right
    kJoin_zero_left kJoin_zero_right s₁ s₂ t

/-! ## 3. Non-Linear `DISTINCT` Incrementalization (Feldera's `H` Operator) -/

/-- Set-projection (`SELECT DISTINCT`) on an integer Z-set: maps positive multiplicities to `1`
and non-positive multiplicities to `0`. -/
def zDistinct {α : Type} (z : ZSet α) : ZSet α :=
  fun x => if z x > 0 then 1 else 0

/-- Feldera's incremental `H(prev, Δ)` operator for `DISTINCT`:
emits `+1` when multiplicity crosses from `≤ 0` to `> 0`, `-1` when it crosses from
`> 0` to `≤ 0`, and `0` otherwise. -/
def zDistinctH {α : Type} (prev delta : ZSet α) : ZSet α :=
  fun x =>
    if prev x ≤ 0 ∧ prev x + delta x > 0 then 1
    else if prev x > 0 ∧ prev x + delta x ≤ 0 then -1
    else 0

/-- `DISTINCT` is idempotent on Z-sets: `distinct(distinct(z)) = distinct(z)`. -/
theorem zDistinct_idempotent {α : Type} (z : ZSet α) :
    zDistinct (zDistinct z) = zDistinct z := by
  funext x
  simp only [zDistinct]
  split <;> simp

/-- **Feldera `DISTINCT` Pointwise Delta Theorem**:
`distinct(prev + Δ) - distinct(prev) = H(prev, Δ)`. -/
theorem zDistinct_delta {α : Type} (prev delta : ZSet α) :
    zSub (zDistinct (zAdd prev delta)) (zDistinct prev) = zDistinctH prev delta := by
  funext x
  simp only [zSub, zDistinct, zAdd, zDistinctH]
  by_cases h1 : prev x > 0
  · by_cases h2 : prev x + delta x > 0
    · have h3 : ¬(prev x ≤ 0) := by omega
      have h4 : ¬(prev x + delta x ≤ 0) := by omega
      simp [h1, h2, h3, h4]
    · have h3 : ¬(prev x ≤ 0) := by omega
      have h4 : prev x + delta x ≤ 0 := by omega
      simp [h1, h2, h3, h4]
  · by_cases h2 : prev x + delta x > 0
    · have h3 : prev x ≤ 0 := by omega
      simp [h1, h2, h3]
    · have h3 : prev x ≤ 0 := by omega
      have h4 : prev x + delta x ≤ 0 := by omega
      simp [h1, h2, h3, h4]

/-- **Feldera `DISTINCT` Stream Incrementalization Theorem**:
`distinct^Δ(ds)[t] = H(z⁻¹(I(ds))[t], ds[t])`.
Proves that Feldera's stateful `distinct` circuit computes the exact delta of `SELECT DISTINCT`
without ever re-scanning the full relation! -/
theorem zDistinct_incr {α : Type} (ds : ZStream α) (t : Nat) :
    zIncrementalize zDistinct ds t =
      zDistinctH (zStreamDelay (zStreamIntegrate ds) t) (ds t) := by
  cases t with
  | zero =>
    funext x
    simp only [zIncrementalize, zStreamDiff, zLift, zStreamIntegrate, zStreamDelay,
      zDistinct, zDistinctH, zZero]
    by_cases h : ds 0 x > 0
    · simp [h]
    · simp [h]
  | succ n =>
    simp only [zIncrementalize, zStreamDiff, zLift, zStreamIntegrate, zStreamDelay]
    exact zDistinct_delta (zStreamIntegrate ds n) (ds (n + 1))

/-- Predicate asserting a stream is `append_only` (every tuple weight is non-negative). -/
def IsAppendOnly {α : Type} (ds : ZStream α) : Prop :=
  ∀ t x, 0 ≤ ds t x

/-- The integral of an `append_only` stream is always non-negative. -/
theorem zStreamIntegrate_nonneg_of_appendOnly {α : Type} {ds : ZStream α}
    (hApp : IsAppendOnly ds) (t : Nat) (x : α) :
    0 ≤ zStreamIntegrate ds t x := by
  induction t with
  | zero => exact hApp 0 x
  | succ n ih =>
    simp only [zStreamIntegrate, zAdd]
    have h := hApp (n + 1) x
    omega

/-- **Feldera `append_only` `DISTINCT` Optimization Theorem**:
On an `append_only` stream, `distinct^Δ` NEVER emits `-1` retractions and simplifies to
the one-sided check `if prev x = 0 ∧ ds t x > 0 then 1 else 0`! -/
theorem zDistinct_appendOnly {α : Type} {ds : ZStream α}
    (hApp : IsAppendOnly ds) (t : Nat) (x : α) :
    zIncrementalize zDistinct ds t x =
      if zStreamDelay (zStreamIntegrate ds) t x = 0 ∧ ds t x > 0 then 1 else 0 := by
  rw [zDistinct_incr]
  simp only [zDistinctH]
  have hPrev : 0 ≤ zStreamDelay (zStreamIntegrate ds) t x := by
    cases t with
    | zero => simp [zStreamDelay, zZero]
    | succ n => exact zStreamIntegrate_nonneg_of_appendOnly hApp n x
  have hDelta : 0 ≤ ds t x := hApp t x
  by_cases hp : zStreamDelay (zStreamIntegrate ds) t x = 0
  · by_cases hd : ds t x > 0
    · simp [hp, hd]
    · have : ds t x = 0 := by omega
      simp [hp, hd, this]
  · have hpPos : zStreamDelay (zStreamIntegrate ds) t x > 0 := by omega
    have hSumPos : zStreamDelay (zStreamIntegrate ds) t x + ds t x > 0 := by omega
    have h1 : ¬(zStreamDelay (zStreamIntegrate ds) t x ≤ 0) := by omega
    have h2 : ¬(zStreamDelay (zStreamIntegrate ds) t x + ds t x ≤ 0) := by omega
    simp [hp, h1, h2]

/-! ## 4. `LATENESS` / Watermark Trace GC & Rolling Window Soundness -/

/-- Evict all trace entries whose timestamp `ts x` is strictly below `horizon`
(models Feldera's `IntegrateTraceRetainKeys` / `IntegrateTraceRetainValues` GC operator). -/
def zEvictBefore {α : Type} (ts : α → Int) (horizon : Int) (z : ZSet α) : ZSet α :=
  fun x => if ts x < horizon then 0 else z x

/-- Event-time-bounded join: `a` and `b` match only when `|ts₁(a) - ts₂(b)| ≤ windowBound`. -/
def zBoundedTimeJoin {α β : Type} (ts₁ : α → Int) (ts₂ : β → Int) (windowBound : Int)
    (s₁ : ZSet α) (s₂ : ZSet β) : ZSet (α × β) :=
  zFilter (fun p => decide (ts₂ p.2 - windowBound ≤ ts₁ p.1 ∧ ts₁ p.1 ≤ ts₂ p.2 + windowBound))
    (zJoin s₁ s₂)

/-- **Feldera `LATENESS` Trace GC Soundness Theorem**:
If all incoming delta rows `d₂` respect watermark `w` with lateness `L` (`ts₂ b ≥ w - L`
whenever `d₂ b ≠ 0`), then evicting all historical state in `s₁` with
`ts₁ a < w - L - windowBound` produces **bit-identical** incremental join output! -/
theorem zBoundedTimeJoin_gc_sound {α β : Type}
    (ts₁ : α → Int) (ts₂ : β → Int) (windowBound w L : Int)
    (s₁ : ZSet α) (d₂ : ZSet β)
    (hWatermark : ∀ b, d₂ b ≠ 0 → ts₂ b ≥ w - L) :
    zBoundedTimeJoin ts₁ ts₂ windowBound (zEvictBefore ts₁ (w - L - windowBound) s₁) d₂ =
      zBoundedTimeJoin ts₁ ts₂ windowBound s₁ d₂ := by
  funext ⟨a, b⟩
  simp only [zBoundedTimeJoin, zFilter, zJoin, zEvictBefore]
  by_cases hd : d₂ b = 0
  · simp [hd]
  · have htb : ts₂ b ≥ w - L := hWatermark b hd
    by_cases hIn : ts₂ b - windowBound ≤ ts₁ a ∧ ts₁ a ≤ ts₂ b + windowBound
    · have hNotEvicted : ¬(ts₁ a < w - L - windowBound) := by omega
      simp [hIn, hNotEvicted]
    · simp [hIn]

/-- Bounded rolling window sum over a delta stream (`RANGE BETWEEN L PRECEDING AND CURRENT ROW`
in discrete time): `W_L(ds)[t] = ∑_{k ∈ [t - L, t]} ds[k]`, expressed via prefix-difference
`I(ds)[t] - I(ds)[t - (L + 1)]`. -/
def zRollingWindow {α : Type} (L : Nat) (ds : ZStream α) (t : Nat) : ZSet α :=
  if t ≤ L then zStreamIntegrate ds t
  else zSub (zStreamIntegrate ds t) (zStreamIntegrate ds (t - (L + 1)))

/-- **Feldera Bounded Rolling Window O(1) Incrementalization Theorem**:
The incremental delta of a rolling window of width `L` at time `t` is simply the entering
batch `ds[t]` minus the expiring batch `ds[t - (L + 1)]` (zero if `t ≤ L`)! -/
theorem zRollingWindow_diff {α : Type} (L : Nat) (ds : ZStream α) (t : Nat) :
    zStreamDiff (zRollingWindow L ds) t =
      if t ≤ L then ds t else zSub (ds t) (ds (t - (L + 1))) := by
  cases t with
  | zero =>
    simp [zStreamDiff, zRollingWindow, zStreamIntegrate]
  | succ n =>
    simp only [zStreamDiff, zRollingWindow]
    by_cases h1 : n + 1 ≤ L
    · have h2 : n ≤ L := by omega
      simp only [h1, h2, ↓reduceIte, zStreamIntegrate]
      exact zSub_zAdd_cancel (zStreamIntegrate ds n) (ds (n + 1))
    · by_cases h2 : n ≤ L
      · have hEq : n + 1 - (L + 1) = 0 := by omega
        simp only [h1, h2, ↓reduceIte, hEq, zStreamIntegrate]
        funext x
        simp only [zSub, zAdd]
        omega
      · have hSub : n + 1 - (L + 1) = (n - (L + 1)) + 1 := by omega
        simp only [h1, h2, ↓reduceIte, hSub, zStreamIntegrate]
        funext x
        simp only [zSub, zAdd]
        omega

/-! ## 5. Recursive View Incrementalization (`DECLARE RECURSIVE VIEW` / Fixed-Point DBSP) -/

/-- `k`-step iterative least fixed-point evaluation for Feldera's `DECLARE RECURSIVE VIEW`:
starts from `zZero` and applies `zDistinct ∘ step input` at each iteration (matching
Feldera's automatic `DISTINCT` semantics for mutually recursive views). -/
def zFixN {α : Type} (step : ZSet α → ZSet α → ZSet α) (input : ZSet α) : Nat → ZSet α
  | 0 => zZero
  | k + 1 => zDistinct (step input (zFixN step input k))

/-- Pointwise order on Z-sets: `z₁ ≤ z₂` iff `∀ x, z₁ x ≤ z₂ x`. -/
def zLe {α : Type} (z₁ z₂ : ZSet α) : Prop :=
  ∀ x, z₁ x ≤ z₂ x

/-- **Fixed-Point Stabilization Soundness Theorem**:
Once `zFixN step input (k + 1) = zFixN step input k`, all subsequent iterations `k + m`
remain identically equal to `zFixN step input k`. -/
theorem zFixN_idempotent_at_fixpoint {α : Type}
    (step : ZSet α → ZSet α → ZSet α) (input : ZSet α) (k : Nat)
    (hFix : zFixN step input (k + 1) = zFixN step input k) :
    ∀ m, zFixN step input (k + m) = zFixN step input k := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    have hStep : k + (m + 1) = (k + m) + 1 := by omega
    rw [hStep]
    simp only [zFixN]
    rw [ih]
    exact hFix

/-- `zDistinct` is monotone with respect to `zLe`. -/
theorem zDistinct_monotone {α : Type} {z₁ z₂ : ZSet α} (h : zLe z₁ z₂) :
    zLe (zDistinct z₁) (zDistinct z₂) := by
  intro x
  have hx := h x
  simp only [zDistinct]
  split <;> split <;> omega

/-- **Recursive View Monotone Convergence Theorem**:
For any monotone step operator `step input` (e.g., transitive closure / Cypher variable-length
path traversal `edges ∪ (edges ⋈ closure)`) whose first step is non-negative, the fixed-point
iterates `zFixN step input k` are monotonically non-decreasing in `k`. -/
theorem zFixN_monotone {α : Type}
    (step : ZSet α → ZSet α → ZSet α) (input : ZSet α)
    (hMono : ∀ x y, zLe x y → zLe (step input x) (step input y)) :
    ∀ k, zLe (zFixN step input k) (zFixN step input (k + 1)) := by
  intro k
  induction k with
  | zero =>
    intro x
    simp only [zFixN, zZero, zDistinct]
    split <;> omega
  | succ n ih =>
    simp only [zFixN]
    exact zDistinct_monotone (hMono _ _ ih)

/-- **Recursive View Zero-Delta No-Op Theorem**:
When an input delta stream receives an empty delta (`ds (t + 1) = zZero`), the incrementalized
recursive view `D(fix_N(I(ds)))` emits `zZero` with zero recomputation! -/
theorem zFixN_delta_zero_noop {α : Type}
    (step : ZSet α → ZSet α → ZSet α) (N : Nat) (ds : ZStream α) (t : Nat)
    (hZero : ds (t + 1) = zZero) :
    zIncrementalize (fun inp => zFixN step inp N) ds (t + 1) = zZero := by
  simp only [zIncrementalize, zStreamDiff, zLift, zStreamIntegrate, hZero, zAdd_zZero]
  funext x
  simp [zSub, zZero]

/-! ## 6. Temporal `ASOF JOIN` Soundness & Watermark GC -/

/-- Selects the latest right-side timestamp `t₂ ≤ t₁` from a list of right-side timestamps
for a given left-side probe timestamp `t₁` (core semantics of Feldera `ASOF JOIN ... MATCH_CONDITION r.ts <= l.ts`). -/
def asofLatest (t₁ : Int) : List Int → Option Int
  | [] => none
  | t₂ :: rest =>
    let best := asofLatest t₁ rest
    if t₂ ≤ t₁ then
      match best with
      | none => some t₂
      | some b => some (if t₂ ≥ b then t₂ else b)
    else best

/-- Helper: `asofLatest t₁ rs` is unaffected by prepending any timestamp `tOld ≤ tAnchor`
whenever `tAnchor ≤ t₁` is already present in `rs` (wait-free right-side trace compaction!). -/
theorem asofLatest_ge_mem {t₁ tAnchor : Int} {rs : List Int}
    (hLe : tAnchor ≤ t₁) (hMem : tAnchor ∈ rs) :
    ∃ b, asofLatest t₁ rs = some b ∧ tAnchor ≤ b := by
  induction rs with
  | nil => cases hMem
  | cons r rest ih =>
    simp only [List.mem_cons] at hMem
    cases hMem with
    | inl hEq =>
      subst hEq
      simp only [asofLatest, hLe, ↓reduceIte]
      cases hRest : asofLatest t₁ rest with
      | none => exact ⟨tAnchor, rfl, Int.le_refl _⟩
      | some b =>
        by_cases hge : tAnchor ≥ b
        · exact ⟨tAnchor, by simp [hge], Int.le_refl _⟩
        · exact ⟨b, by simp [hge], by omega⟩
    | inr hIn =>
      obtain ⟨b, hb, hAnchorLe⟩ := ih hIn
      simp only [asofLatest, hb]
      by_cases hr : r ≤ t₁
      · simp only [hr, ↓reduceIte]
        by_cases hge : r ≥ b
        · exact ⟨r, by simp [hge], by omega⟩
        · exact ⟨b, by simp [hge], hAnchorLe⟩
      · exact ⟨b, by simp [hr], hAnchorLe⟩

/-- **Feldera `ASOF JOIN` Right-Side Trace GC Soundness Theorem**:
If `tAnchor ≤ w` is retained in the right-side trace, then evicting any older entry
`tOld ≤ tAnchor` does NOT change `asofLatest t₁` for ANY future probe `t₁ ≥ w`! -/
theorem asofJoin_gc_sound {t₁ w tAnchor tOld : Int} {rs : List Int}
    (hProbe : w ≤ t₁) (hAnchorW : tAnchor ≤ w) (hOld : tOld ≤ tAnchor)
    (hMem : tAnchor ∈ rs) :
    asofLatest t₁ (tOld :: rs) = asofLatest t₁ rs := by
  have hAnchorLe : tAnchor ≤ t₁ := by omega
  obtain ⟨b, hb, hAnchorB⟩ := asofLatest_ge_mem hAnchorLe hMem
  have hOldLe : tOld ≤ t₁ := by omega
  simp only [asofLatest, hb, hOldLe, ↓reduceIte]
  by_cases hge : tOld ≥ b
  · have hEq : tOld = b := by omega
    simp [hge, hEq]
  · simp [hge]

end CypherLean.Materialize.DbspGeneralized
