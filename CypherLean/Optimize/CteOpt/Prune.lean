import CypherLean.Optimize.CteOpt.Base

namespace CypherLean.Sql

open CypherLean

/-! ## Section 6: Pass 4 — `proj.unused-cte` (`pruneUnusedCtes`) -/

/-! ### Phase 6a: Backward-reachability dead-CTE elimination (`cteDropUnused`) -/

private def cteDropUnusedAux : List CteDef → List String → List CteDef × List String
  | [], live => ([], live)
  | c :: rest, liveAfter =>
      let (rest', liveForC) := cteDropUnusedAux rest liveAfter
      if liveForC.contains c.name then
        (c :: rest', (liveForC.filter (· != c.name)) ++ cteSelectTables c.body)
      else
        (rest', liveForC)

/-- Drop CTE definitions never referenced by `main` or any live CTE (backward reachability). -/
def cteDropUnused (p : CtePlan) : CtePlan :=
  ⟨(cteDropUnusedAux p.ctes (cteSelectTables p.main)).1, p.main⟩

theorem cteDropUnused_outputNames (p : CtePlan) :
    (cteDropUnused p).outputNames = p.outputNames := rfl

private theorem cteDropUnusedAux_sound {α : Type} [Scalar α] [DecidableEq α] :
    ∀ (ctes : List CteDef) (liveAfter : List String) (db₁ db₂ : Tables α),
      (∀ t ∈ (cteDropUnusedAux ctes liveAfter).2, db₁ t = db₂ t) →
      ∀ t ∈ liveAfter,
        evalCteDefs db₁ (cteDropUnusedAux ctes liveAfter).1 t = evalCteDefs db₂ ctes t
  | [], _, _, _, hagree, t, ht => hagree t ht
  | c :: rest, liveAfter, db₁, db₂, hagree, t, ht => by
    simp only [cteDropUnusedAux] at hagree ⊢
    split at hagree
    · rename_i hlive
      simp only [hlive, ↓reduceIte, evalCteDefs]
      have hbody : evalQuery db₁ c.body = evalQuery db₂ c.body :=
        cteEvalSelect_congr_db db₁ db₂ [] c.body fun u hu =>
          hagree u (List.mem_append.mpr (Or.inr hu))
      rw [hbody]
      apply cteDropUnusedAux_sound rest liveAfter _ _ _ t ht
      intro u hu
      simp only [cteBindTable]
      by_cases huc : u == c.name
      · simp [huc]
      · simp only [huc, Bool.false_eq_true, ↓reduceIte]
        have hne : (u != c.name) = true := by simp [bne, huc]
        exact hagree u (List.mem_append.mpr (Or.inl (List.mem_filter.mpr ⟨hu, hne⟩)))
    · rename_i hdead
      simp only [hdead, Bool.false_eq_true, ↓reduceIte, evalCteDefs]
      apply cteDropUnusedAux_sound rest liveAfter _ _ _ t ht
      intro u hu
      simp only [cteBindTable]
      have hne : (u == c.name) = false := by
        cases h : (u == c.name)
        · rfl
        · exfalso
          have heq : u = c.name := by simpa using h
          subst heq
          exact hdead (by simpa using hu)
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact hagree u hu

theorem cteDropUnused_sound {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (p : CtePlan) :
    evalCtePlan db (cteDropUnused p) = evalCtePlan db p := by
  unfold evalCtePlan cteDropUnused
  exact cteEvalSelect_congr_db _ _ [] p.main fun t ht =>
    cteDropUnusedAux_sound p.ctes (cteSelectTables p.main) db db (fun _ _ => rfl) t ht

/-! ### Phase 6b: Column-agreement semantics & unused-column pruning (`ctePruneColumns`) -/

def cteRowsAgreeOn {α : Type} (cols : List String) (r₁ r₂ : Row α) : Prop :=
  ∀ c ∈ cols, r₁ c = r₂ c

def cteLevelAgree {α : Type} (lvl : Nat) (tracked : List (Nat × Nat))
    (cols : List String) (lv₁ lv₂ : Level α) : Prop :=
  lv₁.length = lv₂.length ∧
  ∀ p : Nat, match lv₁[p]?, lv₂[p]? with
    | some r₁, some r₂ => if (lvl, p) ∈ tracked then cteRowsAgreeOn cols r₁ r₂ else r₁ = r₂
    | none, none => True
    | _, _ => False

def cteStackAgree {α : Type} (tracked : List (Nat × Nat)) (cols : List String)
    (S₁ S₂ : Stack α) : Prop :=
  S₁.length = S₂.length ∧
  ∀ l : Nat, match S₁[l]?, S₂[l]? with
    | some lv₁, some lv₂ => cteLevelAgree l tracked cols lv₁ lv₂
    | none, none => True
    | _, _ => False

theorem cteLevelAgree_refl {α : Type} (lvl : Nat) (tracked : List (Nat × Nat))
    (cols : List String) (lv : Level α) : cteLevelAgree lvl tracked cols lv lv := by
  refine ⟨rfl, fun p => ?_⟩
  cases lv[p]? with
  | none => trivial
  | some r => dsimp only; split <;> first | exact fun _ _ => rfl | rfl

theorem cteStackAgree_refl {α : Type} (tracked : List (Nat × Nat)) (cols : List String)
    (S : Stack α) : cteStackAgree tracked cols S S := by
  refine ⟨rfl, fun l => ?_⟩
  cases S[l]? with
  | none => trivial
  | some lv => exact cteLevelAgree_refl l tracked cols lv

theorem cteLevelAgree_append_row {α : Type} (lvl : Nat) (tracked : List (Nat × Nat))
    (cols : List String) {lv₁ lv₂ : Level α} {r₁ r₂ : Row α}
    (hlv : cteLevelAgree lvl tracked cols lv₁ lv₂)
    (hr : if (lvl, lv₁.length) ∈ tracked then cteRowsAgreeOn cols r₁ r₂ else r₁ = r₂) :
    cteLevelAgree lvl tracked cols (lv₁ ++ [r₁]) (lv₂ ++ [r₂]) := by
  refine ⟨by simp [hlv.1], fun p => ?_⟩
  by_cases hlt : p < lv₁.length
  · have hlt2 : p < lv₂.length := hlv.1 ▸ hlt
    rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt2]
    exact hlv.2 p
  · by_cases heq : p = lv₁.length
    · subst heq
      have hlen := hlv.1
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_append_right (by omega), hlen, Nat.sub_self]
      simpa [hlen] using hr
    · have hlen := hlv.1
      have hgt1 : (lv₁ ++ [r₁]).length ≤ p := by simp; omega
      have hgt2 : (lv₂ ++ [r₂]).length ≤ p := by simp; omega
      rw [List.getElem?_eq_none hgt1, List.getElem?_eq_none hgt2]
      trivial

theorem cteLevelAgree_append_nulls {α : Type} (lvl : Nat) (tracked : List (Nat × Nat))
    (cols : List String) {lv₁ lv₂ : Level α} (n : Nat)
    (hlv : cteLevelAgree lvl tracked cols lv₁ lv₂) :
    cteLevelAgree lvl tracked cols (lv₁ ++ List.replicate n nullRow) (lv₂ ++ List.replicate n nullRow) := by
  refine ⟨by simp [hlv.1], fun p => ?_⟩
  by_cases hlt : p < lv₁.length
  · have hlt2 : p < lv₂.length := hlv.1 ▸ hlt
    rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt2]
    exact hlv.2 p
  · have hlen := hlv.1
    have hge2 : lv₂.length ≤ p := by omega
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right hge2, hlen]
    cases (List.replicate n (nullRow : Row α))[p - lv₂.length]? with
    | none => trivial
    | some r => dsimp only; split <;> first | exact fun _ _ => rfl | rfl

theorem cteStackAgree_append {α : Type} (tracked : List (Nat × Nat)) (cols : List String)
    {S₁ S₂ : Stack α} {lv₁ lv₂ : Level α}
    (hS : cteStackAgree tracked cols S₁ S₂)
    (hlv : cteLevelAgree S₁.length tracked cols lv₁ lv₂) :
    cteStackAgree tracked cols (S₁ ++ [lv₁]) (S₂ ++ [lv₂]) := by
  refine ⟨by simp [hS.1], fun l => ?_⟩
  by_cases hlt : l < S₁.length
  · have hlt2 : l < S₂.length := hS.1 ▸ hlt
    rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt2]
    exact hS.2 l
  · by_cases heq : l = S₁.length
    · subst heq
      have hlen := hS.1
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_append_right (by omega), hlen, Nat.sub_self]
      simpa [hlen] using hlv
    · have hlen := hS.1
      have hgt1 : (S₁ ++ [lv₁]).length ≤ l := by simp; omega
      have hgt2 : (S₂ ++ [lv₂]).length ≤ l := by simp; omega
      rw [List.getElem?_eq_none hgt1, List.getElem?_eq_none hgt2]
      trivial

private theorem cteStackAgree_dropLast_append {α : Type} (tracked : List (Nat × Nat))
    (cols : List String) {S₁ S₂ : Stack α} {lv₁ lv₂ : Level α}
    (hS : cteStackAgree tracked cols S₁ S₂) (hSne : S₁ ≠ [])
    (hlv : cteLevelAgree (S₁.length - 1) tracked cols lv₁ lv₂) :
    cteStackAgree tracked cols (S₁.dropLast ++ [lv₁]) (S₂.dropLast ++ [lv₂]) := by
  have hlen1 : S₁.dropLast.length = S₁.length - 1 := List.length_dropLast
  have hlen2 : S₂.dropLast.length = S₂.length - 1 := List.length_dropLast
  have hlenS : S₁.length = S₂.length := hS.1
  have hpos : 0 < S₁.length := by cases S₁ with | nil => exact absurd rfl hSne | cons _ _ => simp
  have hdl : cteStackAgree tracked cols S₁.dropLast S₂.dropLast := by
    refine ⟨by omega, fun l => ?_⟩
    by_cases hlt : l < S₁.length - 1
    · have h1 : S₁.dropLast[l]? = S₁[l]? := by
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), List.getElem_dropLast]
      have h2 : S₂.dropLast[l]? = S₂[l]? := by
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), List.getElem_dropLast]
      rw [h1, h2]; exact hS.2 l
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
      trivial
  exact cteStackAgree_append tracked cols hdl (hlen1 ▸ hlv)

private theorem cteStackAgree_weaken {α : Type} {tr1 tr2 : List (Nat × Nat)} {cols : List String}
    {S₁ S₂ : Stack α} (hsub : ∀ x ∈ tr1, x ∈ tr2)
    (h : cteStackAgree tr1 cols S₁ S₂) : cteStackAgree tr2 cols S₁ S₂ := by
  refine ⟨h.1, fun l => ?_⟩
  have hl := h.2 l
  cases h1 : S₁[l]? with
  | none =>
    cases h2 : S₂[l]? with
    | none => trivial
    | some _ => rw [h1, h2] at hl; exact hl
  | some lv₁ =>
    cases h2 : S₂[l]? with
    | none => rw [h1, h2] at hl; exact hl
    | some lv₂ =>
      rw [h1, h2] at hl
      refine ⟨hl.1, fun p => ?_⟩
      have hp := hl.2 p
      cases hr1 : lv₁[p]? with
      | none =>
        cases hr2 : lv₂[p]? with
        | none => trivial
        | some _ => rw [hr1, hr2] at hp; exact hp
      | some r₁ =>
        cases hr2 : lv₂[p]? with
        | none => rw [hr1, hr2] at hp; exact hp
        | some r₂ =>
          rw [hr1, hr2] at hp
          by_cases htr1 : (l, p) ∈ tr1
          · simp only [htr1, ↓reduceIte] at hp
            simp only [hsub _ htr1, ↓reduceIte]
            exact hp
          · simp only [htr1, ↓reduceIte] at hp
            subst hp
            dsimp only; split <;> first | exact fun _ _ => rfl | rfl

private theorem cteLookupCol_agree {α : Type} {tracked : List (Nat × Nat)} {cols : List String}
    {S₁ S₂ : Stack α} (hS : cteStackAgree tracked cols S₁ S₂)
    (l p : Nat) (c : String) (hc : (l, p) ∈ tracked → c ∈ cols) :
    lookupCol S₁ l p c = lookupCol S₂ l p c := by
  unfold lookupCol
  have hl := hS.2 l
  cases h1 : S₁[l]? with
  | none =>
    cases h2 : S₂[l]? with
    | none => simp only [h1, h2]
    | some _ => rw [h1, h2] at hl; exact False.elim hl
  | some lv₁ =>
    cases h2 : S₂[l]? with
    | none => rw [h1, h2] at hl; exact False.elim hl
    | some lv₂ =>
      rw [h1, h2] at hl
      simp only [h1, h2]
      have hp := hl.2 p
      cases hr1 : lv₁[p]? with
      | none =>
        cases hr2 : lv₂[p]? with
        | none => simp only [hr1, hr2]
        | some _ => rw [hr1, hr2] at hp; exact False.elim hp
      | some r₁ =>
        cases hr2 : lv₂[p]? with
        | none => rw [hr1, hr2] at hp; exact False.elim hp
        | some r₂ =>
          rw [hr1, hr2] at hp
          simp only [hr1, hr2]
          by_cases htr : (l, p) ∈ tracked
          · simp only [htr, ↓reduceIte] at hp
            exact hp c (hc htr)
          · simp only [htr, ↓reduceIte] at hp
            rw [hp]

private def cteFromsTracked (cname : String) (lvl pos : Nat) : List From → List (Nat × Nat)
  | [] => []
  | .item (.table n) :: rest =>
      (if n == cname then [(lvl, pos)] else []) ++ cteFromsTracked cname lvl (pos + 1) rest
  | .item _ :: rest => cteFromsTracked cname lvl (pos + 1) rest
  | .leftJoin is _ :: rest =>
      let ljPos := (is.zipIdx pos).filterMap fun (it, p) =>
        match it with | .table n => if n == cname then some (lvl, p) else none | _ => none
      ljPos ++ cteFromsTracked cname lvl (pos + is.length) rest

mutual
def cteOnlyReadsColsExpr (cname : String) (cols : List String)
    (tracked : List (Nat × Nat)) (depth : Nat) : Expr → Bool
  | .col l p c => if tracked.contains (l, p) then cols.contains c else true
  | .lit _ | .countStar => true
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b =>
      cteOnlyReadsColsExpr cname cols tracked depth a &&
      cteOnlyReadsColsExpr cname cols tracked depth b
  | .not a | .isNull a | .isNotNull a | .size a | .abs a | .agg _ a =>
      cteOnlyReadsColsExpr cname cols tracked depth a
  | .caseWhen arms d =>
      cteOnlyReadsColsPairs cname cols tracked depth arms &&
      cteOnlyReadsColsExpr cname cols tracked depth d
  | .fn _ xs | .array xs => cteOnlyReadsColsList cname cols tracked depth xs
  | .exists q | .sub q => cteOnlyReadsColsSelect cname cols tracked depth q

def cteOnlyReadsColsList (cname : String) (cols : List String)
    (tracked : List (Nat × Nat)) (depth : Nat) : List Expr → Bool
  | [] => true
  | e :: rest =>
      cteOnlyReadsColsExpr cname cols tracked depth e &&
      cteOnlyReadsColsList cname cols tracked depth rest

def cteOnlyReadsColsPairs (cname : String) (cols : List String)
    (tracked : List (Nat × Nat)) (depth : Nat) : List (Expr × Expr) → Bool
  | [] => true
  | (c, v) :: rest =>
      cteOnlyReadsColsExpr cname cols tracked depth c &&
      cteOnlyReadsColsExpr cname cols tracked depth v &&
      cteOnlyReadsColsPairs cname cols tracked depth rest

def cteOnlyReadsColsStrExprList (cname : String) (cols : List String)
    (tracked : List (Nat × Nat)) (depth : Nat) : List (String × Expr) → Bool
  | [] => true
  | (_, e) :: rest =>
      cteOnlyReadsColsExpr cname cols tracked depth e &&
      cteOnlyReadsColsStrExprList cname cols tracked depth rest

def cteOnlyReadsColsNatExprList (cname : String) (cols : List String)
    (tracked : List (Nat × Nat)) (depth : Nat) : List (Nat × Expr) → Bool
  | [] => true
  | (_, e) :: rest =>
      cteOnlyReadsColsExpr cname cols tracked depth e &&
      cteOnlyReadsColsNatExprList cname cols tracked depth rest

def cteOnlyReadsColsListList (cname : String) (cols : List String)
    (tracked : List (Nat × Nat)) (depth : Nat) : List (List Expr) → Bool
  | [] => true
  | xs :: rest =>
      cteOnlyReadsColsList cname cols tracked depth xs &&
      cteOnlyReadsColsListList cname cols tracked depth rest

def cteOnlyReadsColsExprStrList (cname : String) (cols : List String)
    (tracked : List (Nat × Nat)) (depth : Nat) : List (Expr × String) → Bool
  | [] => true
  | (e, _) :: rest =>
      cteOnlyReadsColsExpr cname cols tracked depth e &&
      cteOnlyReadsColsExprStrList cname cols tracked depth rest

def cteOnlyReadsColsItem (cname : String) (cols : List String)
    (tracked : List (Nat × Nat)) (depth : Nat) : Item → Bool
  | .table _ => true
  | .derived q => cteOnlyReadsColsSelect cname cols tracked depth q
  | .lateral q => cteOnlyReadsColsSelect cname cols tracked (depth + 1) q
  | .unnest e => cteOnlyReadsColsExpr cname cols tracked (depth + 1) e
  | .recTrail et _ _ _ tt _ _ _ sk sc prior kf =>
      et != cname && tt != cname &&
      cteOnlyReadsColsList cname cols tracked (depth + 1) sk &&
      cteOnlyReadsColsStrExprList cname cols tracked (depth + 1) sc &&
      cteOnlyReadsColsListList cname cols tracked (depth + 1) prior &&
      cteOnlyReadsColsNatExprList cname cols tracked (depth + 1) kf
  | .magicRecTrail seed et _ _ _ tt _ _ _ kf =>
      et != cname && tt != cname &&
      cteOnlyReadsColsSelect cname cols tracked depth seed &&
      cteOnlyReadsColsNatExprList cname cols tracked depth kf
  | .reach et _ _ tt _ sk | .minDepthReach et _ _ tt _ sk =>
      et != cname && tt != cname && cteOnlyReadsColsList cname cols tracked (depth + 1) sk
  | .windowAgg tbl _ _ _ => tbl != cname

def cteOnlyReadsColsItemList (cname : String) (cols : List String)
    (tracked : List (Nat × Nat)) (depth : Nat) : List Item → Bool
  | [] => true
  | i :: rest =>
      cteOnlyReadsColsItem cname cols tracked depth i &&
      cteOnlyReadsColsItemList cname cols tracked depth rest

def cteOnlyReadsColsFrom (cname : String) (cols : List String)
    (tracked : List (Nat × Nat)) (depth : Nat) : From → Bool
  | .item i => cteOnlyReadsColsItem cname cols tracked depth i
  | .leftJoin is on =>
      cteOnlyReadsColsItemList cname cols tracked depth is &&
      cteOnlyReadsColsExpr cname cols tracked (depth + 1) on

def cteOnlyReadsColsFromList (cname : String) (cols : List String)
    (tracked : List (Nat × Nat)) (depth : Nat) : List From → Bool
  | [] => true
  | f :: rest =>
      cteOnlyReadsColsFrom cname cols tracked depth f &&
      cteOnlyReadsColsFromList cname cols tracked depth rest

def cteOnlyReadsColsSelect (cname : String) (cols : List String)
    (tracked : List (Nat × Nat)) (depth : Nat) : Select → Bool
  | .mk _ items froms filter grp _ _ _ =>
      let tr' := tracked ++ cteFromsTracked cname depth 0 froms
      cteOnlyReadsColsExprStrList cname cols tr' (depth + 1) items &&
      cteOnlyReadsColsFromList cname cols tr' depth froms &&
      cteOnlyReadsColsList cname cols tr' (depth + 1) filter &&
      (match grp with | none => true | some ks => cteOnlyReadsColsList cname cols tr' (depth + 1) ks)
  | .unionAll _ a b =>
      cteOnlyReadsColsSelect cname cols tracked depth a &&
      cteOnlyReadsColsSelect cname cols tracked depth b
end

private def cteOnlyReadsColsTail (cname : String) (cols : List String) : List CteDef → Query → Bool
  | [], main => cteOnlyReadsColsSelect cname cols [] 0 main
  | c :: rest, main =>
      cteOnlyReadsColsSelect cname cols [] 0 c.body &&
      (if c.name == cname then true else cteOnlyReadsColsTail cname cols rest main)

private theorem cteForall2_flatMap {α₁ β₁ α₂ β₂ : Type} {R₁ : α₁ → α₂ → Prop} {R₂ : β₁ → β₂ → Prop}
    {xs : List α₁} {ys : List α₂} {f : α₁ → List β₁} {g : α₂ → List β₂}
    (hxy : Forall2 R₁ xs ys) (hfg : ∀ x y, R₁ x y → Forall2 R₂ (f x) (g y)) :
    Forall2 R₂ (xs.flatMap f) (ys.flatMap g) := by
  induction hxy with
  | nil => exact .nil
  | cons hr _ ih =>
    simp only [List.flatMap_cons]
    exact Forall2.append (hfg _ _ hr) ih

private theorem cteForall2_map {α₁ β₁ α₂ β₂ : Type} {R₁ : α₁ → α₂ → Prop} {R₂ : β₁ → β₂ → Prop}
    {xs : List α₁} {ys : List α₂} {f : α₁ → β₁} {g : α₂ → β₂}
    (hxy : Forall2 R₁ xs ys) (hfg : ∀ x y, R₁ x y → R₂ (f x) (g y)) :
    Forall2 R₂ (xs.map f) (ys.map g) := by
  induction hxy with
  | nil => exact .nil
  | cons hr _ ih => exact .cons (hfg _ _ hr) ih

theorem cteForall2_headD {β γ : Type} {R : β → γ → Prop} {xs : List β} {ys : List γ}
    {d₁ : β} {d₂ : γ} (h : Forall2 R xs ys) (hd : R d₁ d₂) : R (xs.headD d₁) (ys.headD d₂) := by
  cases h with
  | nil => exact hd
  | cons hr _ => exact hr

private theorem cteMem_zipIdx_filterMap (cname : String) (lvl : Nat) :
    ∀ (is : List Item) (pos idx : Nat) (n : String),
      is[idx]? = some (.table n) → n = cname →
      (lvl, pos + idx) ∈ (is.zipIdx pos).filterMap fun (it, p) =>
        match it with | .table m => if m == cname then some (lvl, p) else none | _ => none
  | [], _, _, _, h, _ => by simp at h
  | it :: rest, pos, 0, n, h, hn => by
    simp at h; subst h; subst hn
    simp [List.zipIdx_cons]
  | it :: rest, pos, idx + 1, n, h, hn => by
    simp only [List.getElem?_cons_succ] at h
    simp only [List.zipIdx_cons, List.filterMap_cons]
    have ih := cteMem_zipIdx_filterMap cname lvl rest (pos + 1) idx n h hn
    have heq : pos + 1 + idx = pos + (idx + 1) := by omega
    rw [heq] at ih
    split
    · exact ih
    · exact List.mem_cons_of_mem _ ih

section AgreeColsSound
variable {α : Type} [Scalar α] [DecidableEq α]

mutual
theorem cteEvalExpr_agreeCols (cname : String) (cols : List String) (db₁ db₂ : Tables α)
    (hother : ∀ t, t ≠ cname → db₁ t = db₂ t)
    (hbind : Forall2 (cteRowsAgreeOn cols) (db₁ cname) (db₂ cname)) :
    ∀ (tracked : List (Nat × Nat)) (S₁ S₂ : Stack α) (grp₁ grp₂ : List (Level α)) (e : Expr),
      cteStackAgree tracked cols S₁ S₂ →
      (grp₁ ≠ [] → S₁ ≠ []) →
      Forall2 (cteLevelAgree (S₁.length - 1) tracked cols) grp₁ grp₂ →
      cteOnlyReadsColsExpr cname cols tracked S₁.length e = true →
      evalExpr db₁ S₁ grp₁ e = evalExpr db₂ S₂ grp₂ e
  | tracked, S₁, S₂, _, _, .col l p c, hS, _, _, h => by
    simp only [cteOnlyReadsColsExpr] at h
    exact cteLookupCol_agree hS l p c fun htr => by
      have hc : tracked.contains (l, p) = true := by simpa using htr
      rw [hc] at h; simpa using h
  | _, _, _, _, _, .lit _, _, _, _, _ => rfl
  | _, _, _, grp₁, grp₂, .countStar, _, _, hgrp, _ => by
    simp only [evalExpr, hgrp.length]
  | tr, S₁, S₂, grp₁, grp₂, .cmp _ a b, hS, hne, hgrp, h => by
    simp only [cteOnlyReadsColsExpr, Bool.and_eq_true] at h
    simp only [evalExpr,
      cteEvalExpr_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ grp₁ grp₂ a hS hne hgrp h.1,
      cteEvalExpr_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ grp₁ grp₂ b hS hne hgrp h.2]
  | tr, S₁, S₂, grp₁, grp₂, .arith _ a b, hS, hne, hgrp, h => by
    simp only [cteOnlyReadsColsExpr, Bool.and_eq_true] at h
    simp only [evalExpr,
      cteEvalExpr_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ grp₁ grp₂ a hS hne hgrp h.1,
      cteEvalExpr_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ grp₁ grp₂ b hS hne hgrp h.2]
  | tr, S₁, S₂, grp₁, grp₂, .and a b, hS, hne, hgrp, h => by
    simp only [cteOnlyReadsColsExpr, Bool.and_eq_true] at h
    simp only [evalExpr,
      cteEvalExpr_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ grp₁ grp₂ a hS hne hgrp h.1,
      cteEvalExpr_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ grp₁ grp₂ b hS hne hgrp h.2]
  | tr, S₁, S₂, grp₁, grp₂, .or a b, hS, hne, hgrp, h => by
    simp only [cteOnlyReadsColsExpr, Bool.and_eq_true] at h
    simp only [evalExpr,
      cteEvalExpr_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ grp₁ grp₂ a hS hne hgrp h.1,
      cteEvalExpr_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ grp₁ grp₂ b hS hne hgrp h.2]
  | tr, S₁, S₂, grp₁, grp₂, .not a, hS, hne, hgrp, h => by
    simp only [evalExpr,
      cteEvalExpr_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ grp₁ grp₂ a hS hne hgrp h]
  | tr, S₁, S₂, grp₁, grp₂, .isNull a, hS, hne, hgrp, h => by
    simp only [evalExpr,
      cteEvalExpr_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ grp₁ grp₂ a hS hne hgrp h]
  | tr, S₁, S₂, grp₁, grp₂, .isNotNull a, hS, hne, hgrp, h => by
    simp only [evalExpr,
      cteEvalExpr_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ grp₁ grp₂ a hS hne hgrp h]
  | tr, S₁, S₂, grp₁, grp₂, .caseWhen arms d, hS, hne, hgrp, h => by
    simp only [cteOnlyReadsColsExpr, Bool.and_eq_true] at h
    simp only [evalExpr,
      cteEvalArms_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ grp₁ grp₂ arms hS hne hgrp h.1,
      cteEvalExpr_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ grp₁ grp₂ d hS hne hgrp h.2]
  | tr, S₁, S₂, grp₁, grp₂, .size a, hS, hne, hgrp, h => by
    simp only [evalExpr,
      cteEvalExpr_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ grp₁ grp₂ a hS hne hgrp h]
  | tr, S₁, S₂, grp₁, grp₂, .abs a, hS, hne, hgrp, h => by
    simp only [evalExpr,
      cteEvalExpr_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ grp₁ grp₂ a hS hne hgrp h]
  | tr, S₁, S₂, grp₁, grp₂, .strPred _ a b, hS, hne, hgrp, h => by
    simp only [cteOnlyReadsColsExpr, Bool.and_eq_true] at h
    simp only [evalExpr,
      cteEvalExpr_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ grp₁ grp₂ a hS hne hgrp h.1,
      cteEvalExpr_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ grp₁ grp₂ b hS hne hgrp h.2]
  | tr, S₁, S₂, grp₁, grp₂, .fn _ xs, hS, hne, hgrp, h => by
    simp only [evalExpr,
      cteEvalValues_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ grp₁ grp₂ xs hS hne hgrp h]
  | tr, S₁, S₂, grp₁, grp₂, .agg fn a, hS, hne, hgrp, h => by
    simp only [evalExpr]
    cases hgrp with
    | nil => rfl
    | cons h1 hrest =>
      have hSne : S₁ ≠ [] := hne (by simp)
      congr 1
      exact Forall2.map_eq (fun lv₁ lv₂ hlv => by
        have hlen := cteLength_dropLast_append S₁ lv₁ hSne
        exact cteEvalExpr_agreeCols cname cols db₁ db₂ hother hbind tr
          (S₁.dropLast ++ [lv₁]) (S₂.dropLast ++ [lv₂]) [] [] a
          (cteStackAgree_dropLast_append tr cols hS hSne hlv)
          (fun hc => absurd rfl hc) .nil (hlen ▸ h)) (.cons h1 hrest)
  | tr, S₁, S₂, _, _, .exists q, hS, _, _, h => by
    simp only [evalExpr,
      cteEvalSelect_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ q hS h]
  | tr, S₁, S₂, _, _, .sub q, hS, _, _, h => by
    simp only [evalExpr,
      cteEvalSelect_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ q hS h]
  | tr, S₁, S₂, grp₁, grp₂, .array xs, hS, hne, hgrp, h => by
    simp only [evalExpr,
      cteEvalValues_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ grp₁ grp₂ xs hS hne hgrp h]

theorem cteEvalValues_agreeCols (cname : String) (cols : List String) (db₁ db₂ : Tables α)
    (hother : ∀ t, t ≠ cname → db₁ t = db₂ t)
    (hbind : Forall2 (cteRowsAgreeOn cols) (db₁ cname) (db₂ cname)) :
    ∀ (tracked : List (Nat × Nat)) (S₁ S₂ : Stack α) (grp₁ grp₂ : List (Level α)) (xs : List Expr),
      cteStackAgree tracked cols S₁ S₂ →
      (grp₁ ≠ [] → S₁ ≠ []) →
      Forall2 (cteLevelAgree (S₁.length - 1) tracked cols) grp₁ grp₂ →
      cteOnlyReadsColsList cname cols tracked S₁.length xs = true →
      evalValues db₁ S₁ grp₁ xs = evalValues db₂ S₂ grp₂ xs
  | _, _, _, _, _, [], _, _, _, _ => rfl
  | tr, S₁, S₂, grp₁, grp₂, e :: rest, hS, hne, hgrp, h => by
    simp only [cteOnlyReadsColsList, Bool.and_eq_true] at h
    simp only [evalValues,
      cteEvalExpr_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ grp₁ grp₂ e hS hne hgrp h.1,
      cteEvalValues_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ grp₁ grp₂ rest hS hne hgrp h.2]

theorem cteEvalValueLists_agreeCols (cname : String) (cols : List String) (db₁ db₂ : Tables α)
    (hother : ∀ t, t ≠ cname → db₁ t = db₂ t)
    (hbind : Forall2 (cteRowsAgreeOn cols) (db₁ cname) (db₂ cname)) :
    ∀ (tracked : List (Nat × Nat)) (S₁ S₂ : Stack α) (grp₁ grp₂ : List (Level α)) (xss : List (List Expr)),
      cteStackAgree tracked cols S₁ S₂ →
      (grp₁ ≠ [] → S₁ ≠ []) →
      Forall2 (cteLevelAgree (S₁.length - 1) tracked cols) grp₁ grp₂ →
      cteOnlyReadsColsListList cname cols tracked S₁.length xss = true →
      evalValueLists db₁ S₁ grp₁ xss = evalValueLists db₂ S₂ grp₂ xss
  | _, _, _, _, _, [], _, _, _, _ => rfl
  | tr, S₁, S₂, grp₁, grp₂, xs :: rest, hS, hne, hgrp, h => by
    simp only [cteOnlyReadsColsListList, Bool.and_eq_true] at h
    simp only [evalValueLists,
      cteEvalValues_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ grp₁ grp₂ xs hS hne hgrp h.1,
      cteEvalValueLists_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ grp₁ grp₂ rest hS hne hgrp h.2]

theorem cteEvalNamedExprs_agreeCols (cname : String) (cols : List String) (db₁ db₂ : Tables α)
    (hother : ∀ t, t ≠ cname → db₁ t = db₂ t)
    (hbind : Forall2 (cteRowsAgreeOn cols) (db₁ cname) (db₂ cname)) :
    ∀ (tracked : List (Nat × Nat)) (S₁ S₂ : Stack α) (grp₁ grp₂ : List (Level α)) (xs : List (String × Expr)),
      cteStackAgree tracked cols S₁ S₂ →
      (grp₁ ≠ [] → S₁ ≠ []) →
      Forall2 (cteLevelAgree (S₁.length - 1) tracked cols) grp₁ grp₂ →
      cteOnlyReadsColsStrExprList cname cols tracked S₁.length xs = true →
      evalNamedExprs db₁ S₁ grp₁ xs = evalNamedExprs db₂ S₂ grp₂ xs
  | _, _, _, _, _, [], _, _, _, _ => rfl
  | tr, S₁, S₂, grp₁, grp₂, (n, e) :: rest, hS, hne, hgrp, h => by
    simp only [cteOnlyReadsColsStrExprList, Bool.and_eq_true] at h
    simp only [evalNamedExprs,
      cteEvalExpr_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ grp₁ grp₂ e hS hne hgrp h.1,
      cteEvalNamedExprs_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ grp₁ grp₂ rest hS hne hgrp h.2]

theorem cteEvalKeyFilters_agreeCols (cname : String) (cols : List String) (db₁ db₂ : Tables α)
    (hother : ∀ t, t ≠ cname → db₁ t = db₂ t)
    (hbind : Forall2 (cteRowsAgreeOn cols) (db₁ cname) (db₂ cname)) :
    ∀ (tracked : List (Nat × Nat)) (S₁ S₂ : Stack α) (grp₁ grp₂ : List (Level α)) (xs : List (Nat × Expr)),
      cteStackAgree tracked cols S₁ S₂ →
      (grp₁ ≠ [] → S₁ ≠ []) →
      Forall2 (cteLevelAgree (S₁.length - 1) tracked cols) grp₁ grp₂ →
      cteOnlyReadsColsNatExprList cname cols tracked S₁.length xs = true →
      evalKeyFilters db₁ S₁ grp₁ xs = evalKeyFilters db₂ S₂ grp₂ xs
  | _, _, _, _, _, [], _, _, _, _ => rfl
  | tr, S₁, S₂, grp₁, grp₂, (idx, e) :: rest, hS, hne, hgrp, h => by
    simp only [cteOnlyReadsColsNatExprList, Bool.and_eq_true] at h
    simp only [evalKeyFilters,
      cteEvalExpr_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ grp₁ grp₂ e hS hne hgrp h.1,
      cteEvalKeyFilters_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ grp₁ grp₂ rest hS hne hgrp h.2]

theorem cteEvalArms_agreeCols (cname : String) (cols : List String) (db₁ db₂ : Tables α)
    (hother : ∀ t, t ≠ cname → db₁ t = db₂ t)
    (hbind : Forall2 (cteRowsAgreeOn cols) (db₁ cname) (db₂ cname)) :
    ∀ (tracked : List (Nat × Nat)) (S₁ S₂ : Stack α) (grp₁ grp₂ : List (Level α)) (arms : List (Expr × Expr)),
      cteStackAgree tracked cols S₁ S₂ →
      (grp₁ ≠ [] → S₁ ≠ []) →
      Forall2 (cteLevelAgree (S₁.length - 1) tracked cols) grp₁ grp₂ →
      cteOnlyReadsColsPairs cname cols tracked S₁.length arms = true →
      evalArms db₁ S₁ grp₁ arms = evalArms db₂ S₂ grp₂ arms
  | _, _, _, _, _, [], _, _, _, _ => rfl
  | tr, S₁, S₂, grp₁, grp₂, (c, v) :: rest, hS, hne, hgrp, h => by
    simp only [cteOnlyReadsColsPairs, Bool.and_eq_true] at h
    simp only [evalArms,
      cteEvalExpr_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ grp₁ grp₂ c hS hne hgrp h.1.1,
      cteEvalExpr_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ grp₁ grp₂ v hS hne hgrp h.1.2,
      cteEvalArms_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ grp₁ grp₂ rest hS hne hgrp h.2]

theorem cteEvalItems_agreeCols (cname : String) (cols : List String) (db₁ db₂ : Tables α)
    (hother : ∀ t, t ≠ cname → db₁ t = db₂ t)
    (hbind : Forall2 (cteRowsAgreeOn cols) (db₁ cname) (db₂ cname)) :
    ∀ (tracked : List (Nat × Nat)) (S₁ S₂ : Stack α) (grp₁ grp₂ : List (Level α)) (items : List (Expr × String)),
      cteStackAgree tracked cols S₁ S₂ →
      (grp₁ ≠ [] → S₁ ≠ []) →
      Forall2 (cteLevelAgree (S₁.length - 1) tracked cols) grp₁ grp₂ →
      cteOnlyReadsColsExprStrList cname cols tracked S₁.length items = true →
      evalItems db₁ S₁ grp₁ items = evalItems db₂ S₂ grp₂ items
  | _, _, _, _, _, [], _, _, _, _ => rfl
  | tr, S₁, S₂, grp₁, grp₂, (e, n) :: rest, hS, hne, hgrp, h => by
    simp only [cteOnlyReadsColsExprStrList, Bool.and_eq_true] at h
    simp only [evalItems,
      cteEvalExpr_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ grp₁ grp₂ e hS hne hgrp h.1,
      cteEvalItems_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ grp₁ grp₂ rest hS hne hgrp h.2]

theorem cteEvalKeys_agreeCols (cname : String) (cols : List String) (db₁ db₂ : Tables α)
    (hother : ∀ t, t ≠ cname → db₁ t = db₂ t)
    (hbind : Forall2 (cteRowsAgreeOn cols) (db₁ cname) (db₂ cname)) :
    ∀ (tracked : List (Nat × Nat)) (S₁ S₂ : Stack α) (ks : List Expr),
      cteStackAgree tracked cols S₁ S₂ →
      cteOnlyReadsColsList cname cols tracked S₁.length ks = true →
      evalKeys db₁ S₁ ks = evalKeys db₂ S₂ ks
  | _, _, _, [], _, _ => rfl
  | tr, S₁, S₂, e :: rest, hS, h => by
    simp only [cteOnlyReadsColsList, Bool.and_eq_true] at h
    simp only [evalKeys,
      cteEvalExpr_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ [] [] e hS (fun hc => absurd rfl hc) .nil h.1,
      cteEvalKeys_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ rest hS h.2]

theorem cteHoldsAll_agreeCols (cname : String) (cols : List String) (db₁ db₂ : Tables α)
    (hother : ∀ t, t ≠ cname → db₁ t = db₂ t)
    (hbind : Forall2 (cteRowsAgreeOn cols) (db₁ cname) (db₂ cname)) :
    ∀ (tracked : List (Nat × Nat)) (S₁ S₂ : Stack α) (fs : List Expr),
      cteStackAgree tracked cols S₁ S₂ →
      cteOnlyReadsColsList cname cols tracked S₁.length fs = true →
      holdsAll db₁ S₁ fs = holdsAll db₂ S₂ fs
  | _, _, _, [], _, _ => rfl
  | tr, S₁, S₂, e :: rest, hS, h => by
    simp only [cteOnlyReadsColsList, Bool.and_eq_true] at h
    simp only [holdsAll,
      cteEvalExpr_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ [] [] e hS (fun hc => absurd rfl hc) .nil h.1,
      cteHoldsAll_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ rest hS h.2]

theorem cteEvalItem_agreeCols (cname : String) (cols : List String) (db₁ db₂ : Tables α)
    (hother : ∀ t, t ≠ cname → db₁ t = db₂ t)
    (hbind : Forall2 (cteRowsAgreeOn cols) (db₁ cname) (db₂ cname)) :
    ∀ (tracked : List (Nat × Nat)) (S₁ S₂ : Stack α) (lv₁ lv₂ : Level α) (i : Item),
      cteStackAgree tracked cols S₁ S₂ →
      cteLevelAgree S₁.length tracked cols lv₁ lv₂ →
      cteOnlyReadsColsItem cname cols tracked S₁.length i = true →
      (match i with | .table n => n = cname → (S₁.length, lv₁.length) ∈ tracked | _ => True) →
      Forall2 (fun r₁ r₂ => if (S₁.length, lv₁.length) ∈ tracked then cteRowsAgreeOn cols r₁ r₂ else r₁ = r₂)
        (evalItem db₁ S₁ lv₁ i) (evalItem db₂ S₂ lv₂ i)
  | tr, S₁, _, lv₁, _, .table n, _, _, _, htr => by
    simp only [evalItem]
    by_cases hnc : n = cname
    · subst hnc
      have hmem := htr rfl
      simp only [hmem, ↓reduceIte]
      exact hbind
    · rw [hother n hnc]
      exact Forall2.refl_of_mem _ fun r _ => by split <;> first | exact fun _ _ => rfl | rfl
  | tr, S₁, S₂, _, _, .derived q, hS, _, h, _ => by
    simp only [evalItem]
    rw [cteEvalSelect_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ q hS h]
    exact Forall2.refl_of_mem _ fun r _ => by split <;> first | exact fun _ _ => rfl | rfl
  | tr, S₁, S₂, lv₁, lv₂, .lateral q, hS, hlv, h, _ => by
    simp only [evalItem]
    have hlen : (S₁ ++ [lv₁]).length = S₁.length + 1 := by simp
    rw [cteEvalSelect_agreeCols cname cols db₁ db₂ hother hbind tr (S₁ ++ [lv₁]) (S₂ ++ [lv₂]) q
      (cteStackAgree_append tr cols hS hlv) (hlen ▸ h)]
    exact Forall2.refl_of_mem _ fun r _ => by split <;> first | exact fun _ _ => rfl | rfl
  | tr, S₁, S₂, lv₁, lv₂, .unnest e, hS, hlv, h, _ => by
    simp only [evalItem]
    have hlen : (S₁ ++ [lv₁]).length = S₁.length + 1 := by simp
    rw [cteEvalExpr_agreeCols cname cols db₁ db₂ hother hbind tr (S₁ ++ [lv₁]) (S₂ ++ [lv₂]) [] [] e
      (cteStackAgree_append tr cols hS hlv) (fun hc => absurd rfl hc) .nil (hlen ▸ h)]
    exact Forall2.refl_of_mem _ fun r _ => by split <;> first | exact fun _ _ => rfl | rfl
  | tr, S₁, S₂, lv₁, lv₂, .recTrail et near far eid tt tk tc minD sk sc prior kf, hS, hlv, h, _ => by
    simp only [cteOnlyReadsColsItem, Bool.and_eq_true, bne_iff_ne] at h
    rcases h with ⟨⟨⟨⟨⟨het, htt⟩, hsk⟩, hsc⟩, hpi⟩, hkf⟩
    have hlen : (S₁ ++ [lv₁]).length = S₁.length + 1 := by simp
    have hS' := cteStackAgree_append tr cols hS hlv
    simp only [evalItem, hother et het, hother tt htt,
      cteEvalValues_agreeCols cname cols db₁ db₂ hother hbind tr _ _ [] [] sk hS' (fun hc => absurd rfl hc) .nil (hlen ▸ hsk),
      cteEvalNamedExprs_agreeCols cname cols db₁ db₂ hother hbind tr _ _ [] [] sc hS' (fun hc => absurd rfl hc) .nil (hlen ▸ hsc),
      cteEvalValueLists_agreeCols cname cols db₁ db₂ hother hbind tr _ _ [] [] prior hS' (fun hc => absurd rfl hc) .nil (hlen ▸ hpi),
      cteEvalKeyFilters_agreeCols cname cols db₁ db₂ hother hbind tr _ _ [] [] kf hS' (fun hc => absurd rfl hc) .nil (hlen ▸ hkf)]
    exact Forall2.refl_of_mem _ fun r _ => by split <;> first | exact fun _ _ => rfl | rfl
  | tr, S₁, S₂, _, _, .magicRecTrail seed et near far eid tt tk tc minD kf, hS, _, h, _ => by
    simp only [cteOnlyReadsColsItem, Bool.and_eq_true, bne_iff_ne] at h
    rcases h with ⟨⟨⟨het, htt⟩, hs⟩, hkf⟩
    simp only [evalItem, hother et het, hother tt htt,
      cteEvalSelect_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ seed hS hs,
      cteEvalKeyFilters_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ [] [] kf hS (fun hc => absurd rfl hc) .nil hkf]
    exact Forall2.refl_of_mem _ fun r _ => by split <;> first | exact fun _ _ => rfl | rfl
  | tr, S₁, S₂, lv₁, lv₂, .reach et near far tt tk sk, hS, hlv, h, _ => by
    simp only [cteOnlyReadsColsItem, Bool.and_eq_true, bne_iff_ne] at h
    rcases h with ⟨⟨het, htt⟩, hsk⟩
    have hlen : (S₁ ++ [lv₁]).length = S₁.length + 1 := by simp
    simp only [evalItem, hother et het, hother tt htt,
      cteEvalValues_agreeCols cname cols db₁ db₂ hother hbind tr (S₁ ++ [lv₁]) (S₂ ++ [lv₂]) [] [] sk
        (cteStackAgree_append tr cols hS hlv) (fun hc => absurd rfl hc) .nil (hlen ▸ hsk)]
    exact Forall2.refl_of_mem _ fun r _ => by split <;> first | exact fun _ _ => rfl | rfl
  | tr, S₁, S₂, lv₁, lv₂, .minDepthReach et near far tt tk sk, hS, hlv, h, _ => by
    simp only [cteOnlyReadsColsItem, Bool.and_eq_true, bne_iff_ne] at h
    rcases h with ⟨⟨het, htt⟩, hsk⟩
    have hlen : (S₁ ++ [lv₁]).length = S₁.length + 1 := by simp
    simp only [evalItem, hother et het, hother tt htt,
      cteEvalValues_agreeCols cname cols db₁ db₂ hother hbind tr (S₁ ++ [lv₁]) (S₂ ++ [lv₂]) [] [] sk
        (cteStackAgree_append tr cols hS hlv) (fun hc => absurd rfl hc) .nil (hlen ▸ hsk)]
    exact Forall2.refl_of_mem _ fun r _ => by split <;> first | exact fun _ _ => rfl | rfl
  | _, _, _, _, _, .windowAgg tbl _ _ _, _, _, h, _ => by
    simp only [cteOnlyReadsColsItem, bne_iff_ne] at h
    simp only [evalItem, hother tbl h]
    exact Forall2.refl_of_mem _ fun r _ => by split <;> first | exact fun _ _ => rfl | rfl

theorem cteCrossItems_agreeCols (cname : String) (cols : List String) (db₁ db₂ : Tables α)
    (hother : ∀ t, t ≠ cname → db₁ t = db₂ t)
    (hbind : Forall2 (cteRowsAgreeOn cols) (db₁ cname) (db₂ cname)) :
    ∀ (tracked : List (Nat × Nat)) (S₁ S₂ : Stack α) (is : List Item) (pos : Nat)
      (acc₁ acc₂ : List (Level α)),
      cteStackAgree tracked cols S₁ S₂ →
      Forall2 (cteLevelAgree S₁.length tracked cols) acc₁ acc₂ →
      (∀ lv ∈ acc₁, lv.length = pos) →
      (∀ idx n, is[idx]? = some (.table n) → n = cname → (S₁.length, pos + idx) ∈ tracked) →
      cteOnlyReadsColsItemList cname cols tracked S₁.length is = true →
      Forall2 (cteLevelAgree S₁.length tracked cols) (crossItems db₁ S₁ is acc₁) (crossItems db₂ S₂ is acc₂)
  | _, _, _, [], _, _, _, _, hacc, _, _, _ => hacc
  | tr, S₁, S₂, i :: rest, pos, acc₁, acc₂, hS, hacc, hlen, htr, h => by
    simp only [cteOnlyReadsColsItemList, Bool.and_eq_true] at h
    simp only [crossItems]
    have hacc' : Forall2 (cteLevelAgree S₁.length tr cols)
        (acc₁.flatMap fun lv => (evalItem db₁ S₁ lv i).map fun row => lv ++ [row])
        (acc₂.flatMap fun lv => (evalItem db₂ S₂ lv i).map fun row => lv ++ [row]) := by
      -- Prove by induction on hacc
      have haux : ∀ {xs ys : List (Level α)},
          Forall2 (cteLevelAgree S₁.length tr cols) xs ys →
          (∀ lv ∈ xs, lv.length = pos) →
          Forall2 (cteLevelAgree S₁.length tr cols)
            (xs.flatMap fun lv => (evalItem db₁ S₁ lv i).map fun row => lv ++ [row])
            (ys.flatMap fun lv => (evalItem db₂ S₂ lv i).map fun row => lv ++ [row]) := by
        intro xs ys hxy hxs
        induction hxy with
        | nil => exact .nil
        | @cons lv₁ lv₂ _ _ hlv _ ih =>
          simp only [List.flatMap_cons]
          have hlvLen : lv₁.length = pos := hxs lv₁ (List.mem_cons_self ..)
          have hitem := cteEvalItem_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ lv₁ lv₂ i hS hlv h.1
            (by
              cases i with
              | table n => intro hn; rw [hlvLen]; exact htr 0 n rfl hn
              | _ => trivial)
          exact Forall2.append
            (cteForall2_map hitem fun r₁ r₂ hr => cteLevelAgree_append_row S₁.length tr cols hlv hr)
            (ih fun a ha => hxs a (List.mem_cons_of_mem lv₁ ha))
      exact haux hacc hlen
    apply cteCrossItems_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ rest (pos + 1) _ _ hS hacc'
    · intro lv hlv
      obtain ⟨a, ha, hmem⟩ := List.mem_flatMap.mp hlv
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hmem
      simp [hlen a ha]
    · intro idx n hidx hn
      have heq : pos + 1 + idx = pos + (idx + 1) := by omega
      rw [heq]; exact htr (idx + 1) n hidx hn
    · exact h.2

theorem cteEvalFroms_agreeCols (cname : String) (cols : List String) (db₁ db₂ : Tables α)
    (hother : ∀ t, t ≠ cname → db₁ t = db₂ t)
    (hbind : Forall2 (cteRowsAgreeOn cols) (db₁ cname) (db₂ cname)) :
    ∀ (tracked : List (Nat × Nat)) (S₁ S₂ : Stack α) (fs : List From) (pos : Nat)
      (acc₁ acc₂ : List (Level α)),
      cteStackAgree tracked cols S₁ S₂ →
      Forall2 (cteLevelAgree S₁.length tracked cols) acc₁ acc₂ →
      (∀ lv ∈ acc₁, lv.length = pos) →
      (∀ p ∈ cteFromsTracked cname S₁.length pos fs, p ∈ tracked) →
      cteOnlyReadsColsFromList cname cols tracked S₁.length fs = true →
      Forall2 (cteLevelAgree S₁.length tracked cols) (evalFroms db₁ S₁ fs acc₁) (evalFroms db₂ S₂ fs acc₂)
  | _, _, _, [], _, _, _, _, hacc, _, _, _ => hacc
  | tr, S₁, S₂, .item i :: rest, pos, acc₁, acc₂, hS, hacc, hlen, htr, h => by
    simp only [cteOnlyReadsColsFromList, cteOnlyReadsColsFrom, Bool.and_eq_true] at h
    simp only [evalFroms]
    have hacc' : Forall2 (cteLevelAgree S₁.length tr cols)
        (acc₁.flatMap fun lv => (evalItem db₁ S₁ lv i).map fun row => lv ++ [row])
        (acc₂.flatMap fun lv => (evalItem db₂ S₂ lv i).map fun row => lv ++ [row]) := by
      have haux : ∀ {xs ys : List (Level α)},
          Forall2 (cteLevelAgree S₁.length tr cols) xs ys →
          (∀ lv ∈ xs, lv.length = pos) →
          Forall2 (cteLevelAgree S₁.length tr cols)
            (xs.flatMap fun lv => (evalItem db₁ S₁ lv i).map fun row => lv ++ [row])
            (ys.flatMap fun lv => (evalItem db₂ S₂ lv i).map fun row => lv ++ [row]) := by
        intro xs ys hxy hxs
        induction hxy with
        | nil => exact .nil
        | @cons lv₁ lv₂ _ _ hlv _ ih =>
          simp only [List.flatMap_cons]
          have hlvLen : lv₁.length = pos := hxs lv₁ (List.mem_cons_self ..)
          have hitem := cteEvalItem_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ lv₁ lv₂ i hS hlv h.1
            (by
              cases i with
              | table n =>
                intro hn; rw [hlvLen]; subst hn
                exact htr _ (by simp [cteFromsTracked])
              | _ => trivial)
          exact Forall2.append
            (cteForall2_map hitem fun r₁ r₂ hr => cteLevelAgree_append_row S₁.length tr cols hlv hr)
            (ih fun a ha => hxs a (List.mem_cons_of_mem lv₁ ha))
      exact haux hacc hlen
    apply cteEvalFroms_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ rest (pos + 1) _ _ hS hacc'
    · intro lv hlv
      obtain ⟨a, ha, hmem⟩ := List.mem_flatMap.mp hlv
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hmem
      simp [hlen a ha]
    · intro p hp
      apply htr p
      cases i <;> simp [cteFromsTracked, hp]
    · exact h.2
  | tr, S₁, S₂, .leftJoin is on :: rest, pos, acc₁, acc₂, hS, hacc, hlen, htr, h => by
    simp only [cteOnlyReadsColsFromList, cteOnlyReadsColsFrom, Bool.and_eq_true] at h
    rcases h with ⟨⟨his, hon⟩, hrest⟩
    simp only [evalFroms]
    have hacc' : Forall2 (cteLevelAgree S₁.length tr cols)
        (acc₁.flatMap fun lv =>
          let ms := (crossItems db₁ S₁ is [lv]).filter fun lv' => isTrue (evalExpr db₁ (S₁ ++ [lv']) [] on)
          if ms.isEmpty then [lv ++ is.map fun _ => nullRow] else ms)
        (acc₂.flatMap fun lv =>
          let ms := (crossItems db₂ S₂ is [lv]).filter fun lv' => isTrue (evalExpr db₂ (S₂ ++ [lv']) [] on)
          if ms.isEmpty then [lv ++ is.map fun _ => nullRow] else ms) := by
      have haux : ∀ {xs ys : List (Level α)},
          Forall2 (cteLevelAgree S₁.length tr cols) xs ys →
          (∀ lv ∈ xs, lv.length = pos) →
          Forall2 (cteLevelAgree S₁.length tr cols)
            (xs.flatMap fun lv =>
              let ms := (crossItems db₁ S₁ is [lv]).filter fun lv' => isTrue (evalExpr db₁ (S₁ ++ [lv']) [] on)
              if ms.isEmpty then [lv ++ is.map fun _ => nullRow] else ms)
            (ys.flatMap fun lv =>
              let ms := (crossItems db₂ S₂ is [lv]).filter fun lv' => isTrue (evalExpr db₂ (S₂ ++ [lv']) [] on)
              if ms.isEmpty then [lv ++ is.map fun _ => nullRow] else ms) := by
        intro xs ys hxy hxs
        induction hxy with
        | nil => exact .nil
        | @cons lv₁ lv₂ _ _ hlv _ ih =>
          simp only [List.flatMap_cons]
          have hlvLen : lv₁.length = pos := hxs lv₁ (List.mem_cons_self ..)
          have hcross := cteCrossItems_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ is pos [lv₁] [lv₂] hS
            (.cons hlv .nil) (fun a ha => by simp at ha; subst ha; exact hlvLen)
            (fun idx n hidx hn => htr _ (by
              simp only [cteFromsTracked, List.mem_append]
              exact Or.inl (cteMem_zipIdx_filterMap cname S₁.length is pos idx n hidx hn)))
            his
          have hms : Forall2 (cteLevelAgree S₁.length tr cols)
              ((crossItems db₁ S₁ is [lv₁]).filter fun lv' => isTrue (evalExpr db₁ (S₁ ++ [lv']) [] on))
              ((crossItems db₂ S₂ is [lv₂]).filter fun lv' => isTrue (evalExpr db₂ (S₂ ++ [lv']) [] on)) :=
            Forall2.filter (fun a b hab => by
              have hSlen : (S₁ ++ [a]).length = S₁.length + 1 := by simp
              exact congrArg isTrue
                (cteEvalExpr_agreeCols cname cols db₁ db₂ hother hbind tr (S₁ ++ [a]) (S₂ ++ [b]) [] [] on
                  (cteStackAgree_append tr cols hS hab) (fun hc => absurd rfl hc) .nil (hSlen ▸ hon))) hcross
          have hstep : Forall2 (cteLevelAgree S₁.length tr cols)
              (let ms := (crossItems db₁ S₁ is [lv₁]).filter fun lv' => isTrue (evalExpr db₁ (S₁ ++ [lv']) [] on)
               if ms.isEmpty then [lv₁ ++ is.map fun _ => nullRow] else ms)
              (let ms := (crossItems db₂ S₂ is [lv₂]).filter fun lv' => isTrue (evalExpr db₂ (S₂ ++ [lv']) [] on)
               if ms.isEmpty then [lv₂ ++ is.map fun _ => nullRow] else ms) := by
            dsimp only
            have hempty : ((crossItems db₁ S₁ is [lv₁]).filter fun lv' => isTrue (evalExpr db₁ (S₁ ++ [lv']) [] on)).isEmpty =
                          ((crossItems db₂ S₂ is [lv₂]).filter fun lv' => isTrue (evalExpr db₂ (S₂ ++ [lv']) [] on)).isEmpty := by
              have hauxE : ∀ {l₁ l₂ : List (Level α)},
                  Forall2 (cteLevelAgree S₁.length tr cols) l₁ l₂ → l₁.isEmpty = l₂.isEmpty := fun h => by
                cases h <;> rfl
              exact hauxE hms
            rw [hempty]
            split
            · have hrep : ∀ l : List Item, l.map (fun _ => (nullRow : Row α)) = List.replicate l.length nullRow := by
                intro l; induction l with
                | nil => rfl
                | cons _ _ ihis => simp [List.replicate_succ, ihis]
              rw [hrep is]
              exact .cons (cteLevelAgree_append_nulls S₁.length tr cols is.length hlv) .nil
            · exact hms
          exact Forall2.append hstep (ih fun a ha => hxs a (List.mem_cons_of_mem lv₁ ha))
      exact haux hacc hlen
    apply cteEvalFroms_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ rest (pos + is.length) _ _ hS hacc'
    · intro lv hlv
      obtain ⟨a, ha, hmem⟩ := List.mem_flatMap.mp hlv
      dsimp only at hmem
      split at hmem
      · simp at hmem; rw [hmem, List.length_append, List.length_map, hlen a ha]
      · obtain ⟨ext, heq, hex⟩ := crossItems_prefix db₁ S₁ is a lv (List.mem_filter.mp hmem).1
        rw [heq, List.length_append, hlen a ha, hex]
    · intro p hp
      exact htr p (by simp [cteFromsTracked, hp])
    · exact hrest

theorem cteEvalSelect_agreeCols (cname : String) (cols : List String) (db₁ db₂ : Tables α)
    (hother : ∀ t, t ≠ cname → db₁ t = db₂ t)
    (hbind : Forall2 (cteRowsAgreeOn cols) (db₁ cname) (db₂ cname)) :
    ∀ (tracked : List (Nat × Nat)) (S₁ S₂ : Stack α) (q : Select),
      cteStackAgree tracked cols S₁ S₂ →
      cteOnlyReadsColsSelect cname cols tracked S₁.length q = true →
      evalSelect db₁ S₁ q = evalSelect db₂ S₂ q
  | tr, S₁, S₂, .mk d items froms filter none ord off lim, hS, h => by
    simp only [cteOnlyReadsColsSelect, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨hi, hf⟩, hfl⟩, _⟩
    let tr' := tr ++ cteFromsTracked cname S₁.length 0 froms
    have hS' : cteStackAgree tr' cols S₁ S₂ :=
      cteStackAgree_weaken (fun x hx => List.mem_append.mpr (Or.inl hx)) hS
    have hfroms : Forall2 (cteLevelAgree S₁.length tr' cols) (evalFroms db₁ S₁ froms [[]]) (evalFroms db₂ S₂ froms [[]]) :=
      cteEvalFroms_agreeCols cname cols db₁ db₂ hother hbind tr' S₁ S₂ froms 0 [[]] [[]] hS'
        (.cons (cteLevelAgree_refl S₁.length tr' cols []) .nil)
        (fun lv hlv => by simp at hlv; simp [hlv])
        (fun p hp => List.mem_append.mpr (Or.inr hp))
        hf
    have hkept : Forall2 (cteLevelAgree S₁.length tr' cols)
        ((evalFroms db₁ S₁ froms [[]]).filter fun lv => holdsAll db₁ (S₁ ++ [lv]) filter)
        ((evalFroms db₂ S₂ froms [[]]).filter fun lv => holdsAll db₂ (S₂ ++ [lv]) filter) :=
      Forall2.filter (fun lv₁ lv₂ hlv => by
        have hlen : (S₁ ++ [lv₁]).length = S₁.length + 1 := by simp
        exact cteHoldsAll_agreeCols cname cols db₁ db₂ hother hbind tr' (S₁ ++ [lv₁]) (S₂ ++ [lv₂]) filter
          (cteStackAgree_append tr' cols hS' hlv) (hlen ▸ hfl)) hfroms
    have hout :
        ((((evalFroms db₁ S₁ froms [[]]).filter fun lv => holdsAll db₁ (S₁ ++ [lv]) filter).map fun lv => (lv, [lv])).map
          fun p => evalItems db₁ (S₁ ++ [p.1]) p.2 items) =
        ((((evalFroms db₂ S₂ froms [[]]).filter fun lv => holdsAll db₂ (S₂ ++ [lv]) filter).map fun lv => (lv, [lv])).map
          fun p => evalItems db₂ (S₂ ++ [p.1]) p.2 items) := by
      rw [List.map_map, List.map_map]
      exact Forall2.map_eq (fun lv₁ lv₂ hlv => by
        have hlen : (S₁ ++ [lv₁]).length = S₁.length + 1 := by simp
        have hsub : (S₁ ++ [lv₁]).length - 1 = S₁.length := by simp
        have hgr : Forall2 (cteLevelAgree ((S₁ ++ [lv₁]).length - 1) tr' cols) [lv₁] [lv₂] := by
          simpa [hsub] using Forall2.cons hlv .nil
        exact cteEvalItems_agreeCols cname cols db₁ db₂ hother hbind tr' (S₁ ++ [lv₁]) (S₂ ++ [lv₂]) [lv₁] [lv₂] items
          (cteStackAgree_append tr' cols hS' hlv) (fun _ => by simp)
          hgr (hlen ▸ hi)) hkept
    simp only [evalSelect, hout]
  | tr, S₁, S₂, .mk d items froms filter (some []) ord off lim, hS, h => by
    simp only [cteOnlyReadsColsSelect, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨hi, hf⟩, hfl⟩, _⟩
    let tr' := tr ++ cteFromsTracked cname S₁.length 0 froms
    have hS' : cteStackAgree tr' cols S₁ S₂ :=
      cteStackAgree_weaken (fun x hx => List.mem_append.mpr (Or.inl hx)) hS
    have hfroms : Forall2 (cteLevelAgree S₁.length tr' cols) (evalFroms db₁ S₁ froms [[]]) (evalFroms db₂ S₂ froms [[]]) :=
      cteEvalFroms_agreeCols cname cols db₁ db₂ hother hbind tr' S₁ S₂ froms 0 [[]] [[]] hS'
        (.cons (cteLevelAgree_refl S₁.length tr' cols []) .nil)
        (fun lv hlv => by simp at hlv; simp [hlv])
        (fun p hp => List.mem_append.mpr (Or.inr hp))
        hf
    have hkept : Forall2 (cteLevelAgree S₁.length tr' cols)
        ((evalFroms db₁ S₁ froms [[]]).filter fun lv => holdsAll db₁ (S₁ ++ [lv]) filter)
        ((evalFroms db₂ S₂ froms [[]]).filter fun lv => holdsAll db₂ (S₂ ++ [lv]) filter) :=
      Forall2.filter (fun lv₁ lv₂ hlv => by
        have hlen : (S₁ ++ [lv₁]).length = S₁.length + 1 := by simp
        exact cteHoldsAll_agreeCols cname cols db₁ db₂ hother hbind tr' (S₁ ++ [lv₁]) (S₂ ++ [lv₂]) filter
          (cteStackAgree_append tr' cols hS' hlv) (hlen ▸ hfl)) hfroms
    have hhead := cteForall2_headD hkept (cteLevelAgree_refl S₁.length tr' cols [])
    have hlen : (S₁ ++ [((evalFroms db₁ S₁ froms [[]]).filter fun lv => holdsAll db₁ (S₁ ++ [lv]) filter).headD []]).length = S₁.length + 1 := by simp
    have hsub : (S₁ ++ [((evalFroms db₁ S₁ froms [[]]).filter fun lv => holdsAll db₁ (S₁ ++ [lv]) filter).headD []]).length - 1 = S₁.length := by simp
    have hkept' : Forall2 (cteLevelAgree ((S₁ ++ [((evalFroms db₁ S₁ froms [[]]).filter fun lv => holdsAll db₁ (S₁ ++ [lv]) filter).headD []]).length - 1) tr' cols)
        ((evalFroms db₁ S₁ froms [[]]).filter fun lv => holdsAll db₁ (S₁ ++ [lv]) filter)
        ((evalFroms db₂ S₂ froms [[]]).filter fun lv => holdsAll db₂ (S₂ ++ [lv]) filter) := by
      simpa [hsub] using hkept
    have hitems := cteEvalItems_agreeCols cname cols db₁ db₂ hother hbind tr'
      (S₁ ++ [((evalFroms db₁ S₁ froms [[]]).filter fun lv => holdsAll db₁ (S₁ ++ [lv]) filter).headD []])
      (S₂ ++ [((evalFroms db₂ S₂ froms [[]]).filter fun lv => holdsAll db₂ (S₂ ++ [lv]) filter).headD []])
      _ _ items (cteStackAgree_append tr' cols hS' hhead) (fun _ => by simp)
      hkept' (hlen ▸ hi)
    simp only [evalSelect, List.map_cons, List.map_nil, hitems]
  | tr, S₁, S₂, .mk d items froms filter (some (k :: ks')) ord off lim, hS, h => by
    simp only [cteOnlyReadsColsSelect, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨hi, hf⟩, hfl⟩, hg⟩
    let tr' := tr ++ cteFromsTracked cname S₁.length 0 froms
    have hS' : cteStackAgree tr' cols S₁ S₂ :=
      cteStackAgree_weaken (fun x hx => List.mem_append.mpr (Or.inl hx)) hS
    have hfroms : Forall2 (cteLevelAgree S₁.length tr' cols) (evalFroms db₁ S₁ froms [[]]) (evalFroms db₂ S₂ froms [[]]) :=
      cteEvalFroms_agreeCols cname cols db₁ db₂ hother hbind tr' S₁ S₂ froms 0 [[]] [[]] hS'
        (.cons (cteLevelAgree_refl S₁.length tr' cols []) .nil)
        (fun lv hlv => by simp at hlv; simp [hlv])
        (fun p hp => List.mem_append.mpr (Or.inr hp))
        hf
    have hkept : Forall2 (cteLevelAgree S₁.length tr' cols)
        ((evalFroms db₁ S₁ froms [[]]).filter fun lv => holdsAll db₁ (S₁ ++ [lv]) filter)
        ((evalFroms db₂ S₂ froms [[]]).filter fun lv => holdsAll db₂ (S₂ ++ [lv]) filter) :=
      Forall2.filter (fun lv₁ lv₂ hlv => by
        have hlen : (S₁ ++ [lv₁]).length = S₁.length + 1 := by simp
        exact cteHoldsAll_agreeCols cname cols db₁ db₂ hother hbind tr' (S₁ ++ [lv₁]) (S₂ ++ [lv₂]) filter
          (cteStackAgree_append tr' cols hS' hlv) (hlen ▸ hfl)) hfroms
    have hgrps := Forall2.groupBy_eq hkept fun lv₁ lv₂ hlv => by
      have hlen : (S₁ ++ [lv₁]).length = S₁.length + 1 := by simp
      exact cteEvalKeys_agreeCols cname cols db₁ db₂ hother hbind tr' (S₁ ++ [lv₁]) (S₂ ++ [lv₂]) (k :: ks')
        (cteStackAgree_append tr' cols hS' hlv) (hlen ▸ hg)
    have hout :
        (((groupBy (fun lv => evalKeys db₁ (S₁ ++ [lv]) (k :: ks'))
            ((evalFroms db₁ S₁ froms [[]]).filter fun lv => holdsAll db₁ (S₁ ++ [lv]) filter)).map
            fun g => (g.headD [], g)).map fun p => evalItems db₁ (S₁ ++ [p.1]) p.2 items) =
        (((groupBy (fun lv => evalKeys db₂ (S₂ ++ [lv]) (k :: ks'))
            ((evalFroms db₂ S₂ froms [[]]).filter fun lv => holdsAll db₂ (S₂ ++ [lv]) filter)).map
            fun g => (g.headD [], g)).map fun p => evalItems db₂ (S₂ ++ [p.1]) p.2 items) := by
      rw [List.map_map, List.map_map]
      exact Forall2.map_eq (fun g₁ g₂ hgRel => by
        have hhead := cteForall2_headD hgRel (cteLevelAgree_refl S₁.length tr' cols [])
        have hlen : (S₁ ++ [g₁.headD []]).length = S₁.length + 1 := by simp
        have hsub : (S₁ ++ [g₁.headD []]).length - 1 = S₁.length := by simp
        have hgRel' : Forall2 (cteLevelAgree ((S₁ ++ [g₁.headD []]).length - 1) tr' cols) g₁ g₂ := by
          simpa [hsub] using hgRel
        exact cteEvalItems_agreeCols cname cols db₁ db₂ hother hbind tr'
          (S₁ ++ [g₁.headD []]) (S₂ ++ [g₂.headD []]) g₁ g₂ items
          (cteStackAgree_append tr' cols hS' hhead) (fun _ => by simp)
          hgRel' (hlen ▸ hi)) hgrps
    simp only [evalSelect, hout]
  | tr, S₁, S₂, .unionAll names a b, hS, h => by
    simp only [cteOnlyReadsColsSelect, Bool.and_eq_true] at h
    simp only [evalSelect,
      cteEvalSelect_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ a hS h.1,
      cteEvalSelect_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ b hS h.2]
end

private theorem cteEvalCtePlan_agreeCols (cname : String) (cols : List String) :
    ∀ (rest : List CteDef) (main : Query) (db₁ db₂ : Tables α),
      (∀ t, t ≠ cname → db₁ t = db₂ t) →
      Forall2 (cteRowsAgreeOn cols) (db₁ cname) (db₂ cname) →
      cteOnlyReadsColsTail cname cols rest main = true →
      evalCtePlan db₁ ⟨rest, main⟩ = evalCtePlan db₂ ⟨rest, main⟩
  | [], main, db₁, db₂, hother, hbind, h => by
    simp only [cteOnlyReadsColsTail] at h
    simp only [evalCtePlan, evalCteDefs]
    exact cteEvalSelect_agreeCols cname cols db₁ db₂ hother hbind [] [] [] main
      (cteStackAgree_refl [] cols []) h
  | c :: rest, main, db₁, db₂, hother, hbind, h => by
    simp only [cteOnlyReadsColsTail, Bool.and_eq_true] at h
    rcases h with ⟨hc, hrest⟩
    have hcBody : evalQuery db₁ c.body = evalQuery db₂ c.body :=
      cteEvalSelect_agreeCols cname cols db₁ db₂ hother hbind [] [] [] c.body
        (cteStackAgree_refl [] cols []) hc
    simp only [evalCtePlan, evalCteDefs]
    rw [hcBody]
    by_cases hsh : c.name == cname
    · have hcEq : c.name = cname := by simpa using hsh
      have hdbEq : cteBindTable db₁ c.name ((evalQuery db₂ c.body).map lookupCell) =
                   cteBindTable db₂ c.name ((evalQuery db₂ c.body).map lookupCell) := by
        funext t
        simp only [cteBindTable]
        split
        · rfl
        · rename_i hnt
          have hne : t ≠ cname := by rw [← hcEq]; simpa using hnt
          exact hother t hne
      rw [hdbEq]
    · have hcNe : c.name ≠ cname := by simpa using hsh
      simp only [hsh, Bool.false_eq_true, ↓reduceIte] at hrest
      exact cteEvalCtePlan_agreeCols cname cols rest main
        (cteBindTable db₁ c.name ((evalQuery db₂ c.body).map lookupCell))
        (cteBindTable db₂ c.name ((evalQuery db₂ c.body).map lookupCell))
        (fun t ht => by simp only [cteBindTable]; split; rfl; exact hother t ht)
        (by
          simp only [cteBindTable]
          have hcb : (cname == c.name) = false := by simp [hcNe.symm]
          rw [hcb]; exact hbind)
        hrest

end AgreeColsSound

/-! #### Collecting used columns and pruning CTE projections -/

def cteDedup : List String → List String
  | [] => []
  | s :: rest => let r := cteDedup rest; if r.contains s then r else s :: r

mutual
def cteCollectUsedColsExpr (tracked : List (Nat × Nat)) : Expr → List String
  | .col l p c => if tracked.contains (l, p) then [c] else []
  | .lit _ | .countStar => []
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b =>
      cteCollectUsedColsExpr tracked a ++ cteCollectUsedColsExpr tracked b
  | .not a | .isNull a | .isNotNull a | .size a | .abs a | .agg _ a =>
      cteCollectUsedColsExpr tracked a
  | .caseWhen arms d => cteCollectUsedColsPairs tracked arms ++ cteCollectUsedColsExpr tracked d
  | .fn _ xs | .array xs => cteCollectUsedColsList tracked xs
  | .exists q | .sub q => cteCollectUsedColsSelect tracked 0 q

def cteCollectUsedColsList (tracked : List (Nat × Nat)) : List Expr → List String
  | [] => []
  | e :: rest => cteCollectUsedColsExpr tracked e ++ cteCollectUsedColsList tracked rest

def cteCollectUsedColsPairs (tracked : List (Nat × Nat)) : List (Expr × Expr) → List String
  | [] => []
  | (c, v) :: rest =>
      cteCollectUsedColsExpr tracked c ++ cteCollectUsedColsExpr tracked v ++
      cteCollectUsedColsPairs tracked rest

def cteCollectUsedColsStrExprList (tracked : List (Nat × Nat)) : List (String × Expr) → List String
  | [] => []
  | (_, e) :: rest => cteCollectUsedColsExpr tracked e ++ cteCollectUsedColsStrExprList tracked rest

def cteCollectUsedColsNatExprList (tracked : List (Nat × Nat)) : List (Nat × Expr) → List String
  | [] => []
  | (_, e) :: rest => cteCollectUsedColsExpr tracked e ++ cteCollectUsedColsNatExprList tracked rest

def cteCollectUsedColsListList (tracked : List (Nat × Nat)) : List (List Expr) → List String
  | [] => []
  | xs :: rest => cteCollectUsedColsList tracked xs ++ cteCollectUsedColsListList tracked rest

def cteCollectUsedColsExprStrList (tracked : List (Nat × Nat)) : List (Expr × String) → List String
  | [] => []
  | (e, _) :: rest => cteCollectUsedColsExpr tracked e ++ cteCollectUsedColsExprStrList tracked rest

def cteCollectUsedColsItem (tracked : List (Nat × Nat)) (depth : Nat) : Item → List String
  | .table _ | .windowAgg .. => []
  | .derived q => cteCollectUsedColsSelect tracked depth q
  | .lateral q => cteCollectUsedColsSelect tracked (depth + 1) q
  | .unnest e => cteCollectUsedColsExpr tracked e
  | .recTrail _ _ _ _ _ _ _ _ sk sc prior kf =>
      cteCollectUsedColsList tracked sk ++ cteCollectUsedColsStrExprList tracked sc ++
      cteCollectUsedColsListList tracked prior ++ cteCollectUsedColsNatExprList tracked kf
  | .magicRecTrail seed _ _ _ _ _ _ _ _ kf =>
      cteCollectUsedColsSelect tracked depth seed ++ cteCollectUsedColsNatExprList tracked kf
  | .reach _ _ _ _ _ sk | .minDepthReach _ _ _ _ _ sk => cteCollectUsedColsList tracked sk

def cteCollectUsedColsItemList (tracked : List (Nat × Nat)) (depth : Nat) : List Item → List String
  | [] => []
  | i :: rest => cteCollectUsedColsItem tracked depth i ++ cteCollectUsedColsItemList tracked depth rest

def cteCollectUsedColsFrom (tracked : List (Nat × Nat)) (depth : Nat) : From → List String
  | .item i => cteCollectUsedColsItem tracked depth i
  | .leftJoin is on => cteCollectUsedColsItemList tracked depth is ++ cteCollectUsedColsExpr tracked on

def cteCollectUsedColsFromList (tracked : List (Nat × Nat)) (depth : Nat) : List From → List String
  | [] => []
  | f :: rest => cteCollectUsedColsFrom tracked depth f ++ cteCollectUsedColsFromList tracked depth rest

def cteCollectUsedColsSelect (tracked : List (Nat × Nat)) (depth : Nat) : Select → List String
  | .mk _ items froms filter grp _ _ _ =>
      cteCollectUsedColsExprStrList tracked items ++
      cteCollectUsedColsFromList tracked depth froms ++
      cteCollectUsedColsList tracked filter ++
      (match grp with | none => [] | some ks => cteCollectUsedColsList tracked ks)
  | .unionAll _ a b =>
      cteCollectUsedColsSelect tracked depth a ++ cteCollectUsedColsSelect tracked depth b
end

mutual
private def cteCollectCteColsExpr (cname : String) (tracked : List (Nat × Nat)) (depth : Nat) :
    Expr → List String
  | .col l p c => if tracked.contains (l, p) then [c] else []
  | .lit _ | .countStar => []
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b =>
      cteCollectCteColsExpr cname tracked depth a ++ cteCollectCteColsExpr cname tracked depth b
  | .not a | .isNull a | .isNotNull a | .size a | .abs a | .agg _ a =>
      cteCollectCteColsExpr cname tracked depth a
  | .caseWhen arms d =>
      cteCollectCteColsPairs cname tracked depth arms ++ cteCollectCteColsExpr cname tracked depth d
  | .fn _ xs | .array xs => cteCollectCteColsList cname tracked depth xs
  | .exists q | .sub q => cteCollectCteColsSelect cname tracked depth q

private def cteCollectCteColsList (cname : String) (tracked : List (Nat × Nat)) (depth : Nat) :
    List Expr → List String
  | [] => []
  | e :: rest => cteCollectCteColsExpr cname tracked depth e ++ cteCollectCteColsList cname tracked depth rest

private def cteCollectCteColsPairs (cname : String) (tracked : List (Nat × Nat)) (depth : Nat) :
    List (Expr × Expr) → List String
  | [] => []
  | (c, v) :: rest =>
      cteCollectCteColsExpr cname tracked depth c ++ cteCollectCteColsExpr cname tracked depth v ++
      cteCollectCteColsPairs cname tracked depth rest

private def cteCollectCteColsStrExprList (cname : String) (tracked : List (Nat × Nat)) (depth : Nat) :
    List (String × Expr) → List String
  | [] => []
  | (_, e) :: rest =>
      cteCollectCteColsExpr cname tracked depth e ++ cteCollectCteColsStrExprList cname tracked depth rest

private def cteCollectCteColsNatExprList (cname : String) (tracked : List (Nat × Nat)) (depth : Nat) :
    List (Nat × Expr) → List String
  | [] => []
  | (_, e) :: rest =>
      cteCollectCteColsExpr cname tracked depth e ++ cteCollectCteColsNatExprList cname tracked depth rest

private def cteCollectCteColsListList (cname : String) (tracked : List (Nat × Nat)) (depth : Nat) :
    List (List Expr) → List String
  | [] => []
  | xs :: rest =>
      cteCollectCteColsList cname tracked depth xs ++ cteCollectCteColsListList cname tracked depth rest

private def cteCollectCteColsExprStrList (cname : String) (tracked : List (Nat × Nat)) (depth : Nat) :
    List (Expr × String) → List String
  | [] => []
  | (e, _) :: rest =>
      cteCollectCteColsExpr cname tracked depth e ++ cteCollectCteColsExprStrList cname tracked depth rest

private def cteCollectCteColsItem (cname : String) (tracked : List (Nat × Nat)) (depth : Nat) :
    Item → List String
  | .table _ | .windowAgg .. => []
  | .derived q => cteCollectCteColsSelect cname tracked depth q
  | .lateral q => cteCollectCteColsSelect cname tracked (depth + 1) q
  | .unnest e => cteCollectCteColsExpr cname tracked (depth + 1) e
  | .recTrail _ _ _ _ _ _ _ _ sk sc prior kf =>
      cteCollectCteColsList cname tracked (depth + 1) sk ++
      cteCollectCteColsStrExprList cname tracked (depth + 1) sc ++
      cteCollectCteColsListList cname tracked (depth + 1) prior ++
      cteCollectCteColsNatExprList cname tracked (depth + 1) kf
  | .magicRecTrail seed _ _ _ _ _ _ _ _ kf =>
      cteCollectCteColsSelect cname tracked depth seed ++
      cteCollectCteColsNatExprList cname tracked depth kf
  | .reach _ _ _ _ _ sk | .minDepthReach _ _ _ _ _ sk =>
      cteCollectCteColsList cname tracked (depth + 1) sk

private def cteCollectCteColsItemList (cname : String) (tracked : List (Nat × Nat)) (depth : Nat) :
    List Item → List String
  | [] => []
  | i :: rest =>
      cteCollectCteColsItem cname tracked depth i ++ cteCollectCteColsItemList cname tracked depth rest

private def cteCollectCteColsFrom (cname : String) (tracked : List (Nat × Nat)) (depth : Nat) :
    From → List String
  | .item i => cteCollectCteColsItem cname tracked depth i
  | .leftJoin is on =>
      cteCollectCteColsItemList cname tracked depth is ++
      cteCollectCteColsExpr cname tracked (depth + 1) on

private def cteCollectCteColsFromList (cname : String) (tracked : List (Nat × Nat)) (depth : Nat) :
    List From → List String
  | [] => []
  | f :: rest =>
      cteCollectCteColsFrom cname tracked depth f ++ cteCollectCteColsFromList cname tracked depth rest

private def cteCollectCteColsSelect (cname : String) (tracked : List (Nat × Nat)) (depth : Nat) :
    Select → List String
  | .mk _ items froms filter grp _ _ _ =>
      let tr' := tracked ++ cteFromsTracked cname depth 0 froms
      cteCollectCteColsExprStrList cname tr' (depth + 1) items ++
      cteCollectCteColsFromList cname tr' depth froms ++
      cteCollectCteColsList cname tr' (depth + 1) filter ++
      (match grp with | none => [] | some ks => cteCollectCteColsList cname tr' (depth + 1) ks)
  | .unionAll _ a b =>
      cteCollectCteColsSelect cname tracked depth a ++ cteCollectCteColsSelect cname tracked depth b
end

private def cteCollectCteColsTail (cname : String) : List CteDef → Query → List String
  | [], main => cteCollectCteColsSelect cname [] 0 main
  | c :: rest, main =>
      cteCollectCteColsSelect cname [] 0 c.body ++
      (if c.name == cname then [] else cteCollectCteColsTail cname rest main)

private theorem cteLookupCell_filter_items {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) (grp : List (Level α)) (cols : List String)
    (items : List (Expr × String)) :
    cteRowsAgreeOn cols
      (lookupCell (evalItems db S grp (items.filter fun p => cols.contains p.2)))
      (lookupCell (evalItems db S grp items)) := by
  intro c hc
  induction items with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨e, nm⟩
    simp only [List.filter_cons]
    by_cases hnm : cols.contains nm
    · simp only [hnm, ↓reduceIte, evalItems, lookupCell, List.find?_cons]
      cases (nm == c)
      · exact ih
      · rfl
    · simp only [hnm, Bool.false_eq_true, ↓reduceIte, evalItems, lookupCell, List.find?_cons]
      have hneq : (nm == c) = false := by
        cases h : (nm == c)
        · rfl
        · exfalso
          have heq : nm = c := by simpa using h
          subst heq; exact hnm (by simpa using hc)
      rw [hneq]; exact ih

private theorem cteWindow_map {β γ : Type} (off : Nat) (lim : Option Nat) (f : β → γ) (xs : List β) :
    window off lim (xs.map f) = (window off lim xs).map f := by
  unfold window
  cases lim with
  | none => simp only [List.map_drop]
  | some n => simp only [List.map_drop, List.map_take]

private theorem ctePruneBody_rows {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (cols : List String) (items : List (Expr × String))
    (froms : List From) (filter : List Expr) (grp : Option (List Expr))
    (off : Nat) (lim : Option Nat) :
    Forall2 (cteRowsAgreeOn cols)
      ((evalQuery db (.mk false (items.filter fun p => cols.contains p.2) froms filter grp [] off lim)).map lookupCell)
      ((evalQuery db (.mk false items froms filter grp [] off lim)).map lookupCell) := by
  cases grp with
  | none =>
    simp only [evalQuery, evalSelect, Bool.false_eq_true, ↓reduceIte, orderRows_nil, cteWindow_map, List.map_map]
    exact Forall2.of_map fun lv _ => cteLookupCell_filter_items db ([] ++ [lv]) [lv] cols items
  | some ks =>
    cases ks with
    | nil =>
      simp only [evalQuery, evalSelect, Bool.false_eq_true, ↓reduceIte, orderRows_nil, cteWindow_map, List.map_map]
      exact Forall2.of_map fun (p : Level α × List (Level α)) _ => cteLookupCell_filter_items db ([] ++ [p.1]) p.2 cols items
    | cons k ks' =>
      simp only [evalQuery, evalSelect, Bool.false_eq_true, ↓reduceIte, orderRows_nil, cteWindow_map, List.map_map]
      exact Forall2.of_map fun g _ => cteLookupCell_filter_items db ([] ++ [g.headD []]) g cols items

private def ctePruneBody (cname : String) (body : Query) (rest : List CteDef) (main : Query) : Query :=
  match body with
  | .mk false items froms filter grp [] off lim =>
      let usedCols := cteDedup (cteCollectCteColsTail cname rest main)
      let items' := items.filter fun p => usedCols.contains p.2
      if items'.length < items.length && cteOnlyReadsColsTail cname usedCols rest main then
        .mk false items' froms filter grp [] off lim
      else
        body
  | _ => body

private def ctePruneColsLoop : List CteDef → Query → List CteDef
  | [], _ => []
  | c :: rest, main =>
      let body' := ctePruneBody c.name c.body rest main
      { name := c.name, body := body' } :: ctePruneColsLoop rest main

/-- Prune unused output columns from referenced CTEs. -/
def ctePruneColumns (p : CtePlan) : CtePlan :=
  ⟨ctePruneColsLoop p.ctes p.main, p.main⟩

theorem ctePruneColumns_outputNames (p : CtePlan) :
    (ctePruneColumns p).outputNames = p.outputNames := rfl

private theorem ctePruneColsLoop_sound {α : Type} [Scalar α] [DecidableEq α] :
    ∀ (ctes : List CteDef) (main : Query) (db : Tables α),
      evalCtePlan db ⟨ctePruneColsLoop ctes main, main⟩ = evalCtePlan db ⟨ctes, main⟩
  | [], _, _ => rfl
  | c :: rest, main, db => by
    simp only [ctePruneColsLoop]
    change evalCtePlan (cteBindTable db c.name ((evalQuery db (ctePruneBody c.name c.body rest main)).map lookupCell))
        ⟨ctePruneColsLoop rest main, main⟩ =
      evalCtePlan (cteBindTable db c.name ((evalQuery db c.body).map lookupCell)) ⟨rest, main⟩
    rw [ctePruneColsLoop_sound rest main _]
    unfold ctePruneBody
    cases hbody : c.body with
    | unionAll _ _ _ => rfl
    | mk dist items froms filter grp ord off lim =>
      cases dist with
      | true => rfl
      | false =>
        cases ord with
        | cons _ _ => rfl
        | nil =>
          dsimp only
          split
          · rename_i hcond
            simp only [Bool.and_eq_true] at hcond
            exact cteEvalCtePlan_agreeCols c.name (cteDedup (cteCollectCteColsTail c.name rest main)) rest main
              (cteBindTable db c.name ((evalQuery db (.mk false (items.filter fun p => (cteDedup (cteCollectCteColsTail c.name rest main)).contains p.2) froms filter grp [] off lim)).map lookupCell))
              (cteBindTable db c.name ((evalQuery db (.mk false items froms filter grp [] off lim)).map lookupCell))
              (fun t ht => by simp [cteBindTable, ht])
              (by simp only [cteBindTable, beq_self_eq_true, ↓reduceIte]; exact ctePruneBody_rows db _ items froms filter grp off lim)
              hcond.2
          · rfl

theorem ctePruneColumns_sound {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (p : CtePlan) :
    evalCtePlan db (ctePruneColumns p) = evalCtePlan db p :=
  ctePruneColsLoop_sound p.ctes p.main db

/-- **`proj.unused-cte`**: Drop unreachable CTE definitions (backward reachability)
and prune unused output columns from referenced CTEs. -/
def pruneUnusedCtes (p : CtePlan) : CtePlan :=
  ctePruneColumns (cteDropUnused p)

theorem pruneUnusedCtes_outputNames (p : CtePlan) :
    (pruneUnusedCtes p).outputNames = p.outputNames := rfl

/-- **Soundness of `proj.unused-cte`**: `pruneUnusedCtes` preserves `evalCtePlan` row-for-row. -/
theorem pruneUnusedCtes_sound {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (p : CtePlan) :
    evalCtePlan db (pruneUnusedCtes p) = evalCtePlan db p := by
  unfold pruneUnusedCtes
  rw [ctePruneColumns_sound, cteDropUnused_sound]


end CypherLean.Sql
