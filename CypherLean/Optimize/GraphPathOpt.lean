import CypherLean.Sql
import CypherLean.Sql.Traverse
import CypherLean.Optimize.ShortestPath

/-!
# Graph Path & Quantified Path Pattern Optimizations (`GraphPathOpt`)

Five formally verified graph-path SQL IR optimizations (zero `sorry`, zero warnings):

1. **`graph.bfs-depth-reuse` (`bfsDepthReuse`)**:
   Neo4j `RewriteToBfsWithDepth`: when a `SELECT` computes `MIN("_depth")` over
   `Item.minDepthReach` grouping by target key columns (or `(src, dst)` containing
   the target key columns), eliminates the redundant `GROUP BY` and `MIN` aggregation
   to read `"_depth"` directly from `Item.minDepthReach`.
   - `bfsDepthReuse_sound` (exact `evalQuery` preservation under `Scalar.min [x] = some x`)
   - `bfsDepthReuse_outputNames`

2. **`graph.path-mat-elide` (`pathMatElide`)**:
   AGE `path-mat-elide`: when a derived table constructs path/edge-list array columns
   (`.array ...`) that the enclosing query never references, elides those path columns
   from the derived table; and inside `EXISTS` subqueries over a derived table wrapping
   `Item.minDepthReach` whose enclosing filter only observes endpoint columns (never
   path/depth), elides path materialization and lowers to endpoint-only `Item.reach`.
   - `pathMatElide_sound` (strictly unconditional `evalQuery` preservation)
   - `pathMatElide_outputNames`

3. **`graph.shortest-fixed-length` (`shortestFixedLengthToJoin`, `shortestFixedLengthOneHop`)**:
   Neo4j `FixedLengthShortestToAllRewriter`:
   - `shortestFixedLengthToJoin`: when `Item.minDepthReach` has an exact fixed-length
     equality bound `_depth = lo` in `WHERE`, replaces all downstream `"_depth"` reads
     with the constant literal `lo`; and inside `EXISTS` where `"_depth"` is unused,
     lowers `Item.minDepthReach` directly to `Item.reach`.
     - `shortestFixedLengthToJoin_sound` (strictly unconditional!)
     - `shortestFixedLengthToJoin_outputNames`
   - `shortestFixedLengthOneHop`: when `Item.minDepthReach` has exact fixed bound
     `_depth = 1` (`lo = hi = 1`), rewrites `Item.minDepthReach` into a direct 1-hop
     `SELECT DISTINCT` edge+target join with constant depth `1`.
     - `shortestFixedLengthOneHop_sound` (unconditional on `db`, requiring only
       `∀ d ≥ 2, Scalar.ofNat d ≠ Scalar.ofNat 1`)
     - `shortestFixedLengthOneHop_outputNames`

4. **`graph.qpp-boundary-predicates` (`qppBoundaryPredCopy`)**:
   Neo4j `CopyQuantifiedPathPatternPredicatesToJuxtaposedNodes`: when a variable-length
   `reach` / `recTrail` / `magicRecTrail` / `minDepthReach` item is joined to a
   juxtaposed outer node `a` via `r.col = a.id` and `WHERE` has `a.id = lit`, copies
   `r.col = lit` directly onto `r` in `WHERE`; and when `srcKey` directly references
   `a.id`, seeds `srcKey` with `lit` immediately.
   - `qppBoundaryPredCopy_sound` (strictly unconditional!)
   - `qppBoundaryPredCopy_outputNames`

5. **`graph.qpp-to-varexpand` (`QppPattern`, `qppToVarExpand`)**:
   Clean `QppPattern` representation of single-edge quantified path patterns
   `((a)-[r:TYPE WHERE edgePred]->(b)){lo, hi}`, lowering to `Sql.Item.reach` /
   `Sql.Item.recTrail` (handling `lo`, `hi`, direction, and edge filter), with
   - `qppToVarExpand_sound`: exact equivalence to iterated fixed-point QPP semantics
     `evalQppFixedPoint`
   - `evalQppFixedPoint_mem_iff_walk`: equivalence to mathematical `ReachWalk` existence.
-/

namespace CypherLean.Sql

open CypherLean Optimize

set_option linter.unusedSectionVars false

/-! ## Shared Private Helpers -/

section SharedHelpers

/-- Check that every `From` in `fs` is a plain `.item` (no `leftJoin`). -/
private def gpoAllPlainItems : List From → Bool
  | [] => true
  | .item _ :: rest => gpoAllPlainItems rest
  | .leftJoin _ _ :: _ => false

/-- Check whether `e` is a literal equality `col = lit` or `lit = col` at level `lvl`. -/
private def gpoMatchColLitEq (lvl : Nat) : Expr → Option (Nat × String × GraphIR.Lit)
  | .cmp .eq (.col l p c) (.lit v) => if l == lvl then some (p, c, v) else none
  | .cmp .eq (.lit v) (.col l p c) => if l == lvl then some (p, c, v) else none
  | _ => none

/-- Check whether `e` is a column-to-column equality at level `lvl`. -/
private def gpoMatchColColEq (lvl : Nat) : Expr → Option (Nat × String × Nat × String)
  | .cmp .eq (.col l1 p1 c1) (.col l2 p2 c2) =>
    if l1 == lvl && l2 == lvl then some (p1, c1, p2, c2) else none
  | _ => none

/-- Whether an `Item` is a variable-length recursive graph item. -/
private def gpoIsVarLenItem : Item → Bool
  | .reach .. | .recTrail .. | .magicRecTrail .. | .minDepthReach .. => true
  | _ => false

/-- Structural equality on pure `Expr` (sound subset). -/
private def gpoExprEq : Expr → Expr → Bool
  | .col l1 p1 c1, .col l2 p2 c2 => l1 == l2 && p1 == p2 && c1 == c2
  | .lit v1, .lit v2 => v1 == v2
  | .cmp o1 a1 b1, .cmp o2 a2 b2 => o1 == o2 && gpoExprEq a1 a2 && gpoExprEq b1 b2
  | .arith o1 a1 b1, .arith o2 a2 b2 => o1 == o2 && gpoExprEq a1 a2 && gpoExprEq b1 b2
  | .and a1 b1, .and a2 b2 => gpoExprEq a1 a2 && gpoExprEq b1 b2
  | .or a1 b1, .or a2 b2 => gpoExprEq a1 a2 && gpoExprEq b1 b2
  | .not a1, .not a2 => gpoExprEq a1 a2
  | .isNull a1, .isNull a2 => gpoExprEq a1 a2
  | .isNotNull a1, .isNotNull a2 => gpoExprEq a1 a2
  | .size a1, .size a2 => gpoExprEq a1 a2
  | .abs a1, .abs a2 => gpoExprEq a1 a2
  | .strPred o1 a1 b1, .strPred o2 a2 b2 => o1 == o2 && gpoExprEq a1 a2 && gpoExprEq b1 b2
  | .countStar, .countStar => true
  | .agg f1 a1, .agg f2 a2 => f1 == f2 && gpoExprEq a1 a2
  | _, _ => false

private theorem gpoExprEq_sound : ∀ {e1 e2 : Expr}, gpoExprEq e1 e2 = true → e1 = e2
  | .col l1 p1 c1, .col l2 p2 c2, h => by
    simp only [gpoExprEq, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; rfl
  | .lit v1, .lit v2, h => by
    simp only [gpoExprEq, beq_iff_eq] at h; rw [h]
  | .cmp o1 a1 b1, .cmp o2 a2 b2, h => by
    simp only [gpoExprEq, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨rfl, ha⟩, hb⟩
    rw [gpoExprEq_sound ha, gpoExprEq_sound hb]
  | .arith o1 a1 b1, .arith o2 a2 b2, h => by
    simp only [gpoExprEq, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨rfl, ha⟩, hb⟩
    rw [gpoExprEq_sound ha, gpoExprEq_sound hb]
  | .and a1 b1, .and a2 b2, h => by
    simp only [gpoExprEq, Bool.and_eq_true] at h
    rw [gpoExprEq_sound h.1, gpoExprEq_sound h.2]
  | .or a1 b1, .or a2 b2, h => by
    simp only [gpoExprEq, Bool.and_eq_true] at h
    rw [gpoExprEq_sound h.1, gpoExprEq_sound h.2]
  | .not a1, .not a2, h => by
    simp only [gpoExprEq] at h; rw [gpoExprEq_sound h]
  | .isNull a1, .isNull a2, h => by
    simp only [gpoExprEq] at h; rw [gpoExprEq_sound h]
  | .isNotNull a1, .isNotNull a2, h => by
    simp only [gpoExprEq] at h; rw [gpoExprEq_sound h]
  | .size a1, .size a2, h => by
    simp only [gpoExprEq] at h; rw [gpoExprEq_sound h]
  | .abs a1, .abs a2, h => by
    simp only [gpoExprEq] at h; rw [gpoExprEq_sound h]
  | .strPred o1 a1 b1, .strPred o2 a2 b2, h => by
    simp only [gpoExprEq, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨rfl, ha⟩, hb⟩
    rw [gpoExprEq_sound ha, gpoExprEq_sound hb]
  | .countStar, .countStar, _ => rfl
  | .agg f1 a1, .agg f2 a2, h => by
    simp only [gpoExprEq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, gpoExprEq_sound h.2]
  | .col .., .lit _, h | .col .., .cmp .., h | .col .., .arith .., h
  | .col .., .and .., h | .col .., .or .., h | .col .., .not _, h
  | .col .., .isNull _, h | .col .., .isNotNull _, h | .col .., .caseWhen .., h
  | .col .., .size _, h | .col .., .abs _, h | .col .., .strPred .., h
  | .col .., .fn .., h | .col .., .countStar, h | .col .., .agg .., h
  | .col .., .exists _, h | .col .., .sub _, h | .col .., .array _, h
  | .lit _, .col .., h | .lit _, .cmp .., h | .lit _, .arith .., h
  | .lit _, .and .., h | .lit _, .or .., h | .lit _, .not _, h
  | .lit _, .isNull _, h | .lit _, .isNotNull _, h | .lit _, .caseWhen .., h
  | .lit _, .size _, h | .lit _, .abs _, h | .lit _, .strPred .., h
  | .lit _, .fn .., h | .lit _, .countStar, h | .lit _, .agg .., h
  | .lit _, .exists _, h | .lit _, .sub _, h | .lit _, .array _, h
  | .cmp .., .col .., h | .cmp .., .lit _, h | .cmp .., .arith .., h
  | .cmp .., .and .., h | .cmp .., .or .., h | .cmp .., .not _, h
  | .cmp .., .isNull _, h | .cmp .., .isNotNull _, h | .cmp .., .caseWhen .., h
  | .cmp .., .size _, h | .cmp .., .abs _, h | .cmp .., .strPred .., h
  | .cmp .., .fn .., h | .cmp .., .countStar, h | .cmp .., .agg .., h
  | .cmp .., .exists _, h | .cmp .., .sub _, h | .cmp .., .array _, h
  | .arith .., .col .., h | .arith .., .lit _, h | .arith .., .cmp .., h
  | .arith .., .and .., h | .arith .., .or .., h | .arith .., .not _, h
  | .arith .., .isNull _, h | .arith .., .isNotNull _, h | .arith .., .caseWhen .., h
  | .arith .., .size _, h | .arith .., .abs _, h | .arith .., .strPred .., h
  | .arith .., .fn .., h | .arith .., .countStar, h | .arith .., .agg .., h
  | .arith .., .exists _, h | .arith .., .sub _, h | .arith .., .array _, h
  | .and .., .col .., h | .and .., .lit _, h | .and .., .cmp .., h
  | .and .., .arith .., h | .and .., .or .., h | .and .., .not _, h
  | .and .., .isNull _, h | .and .., .isNotNull _, h | .and .., .caseWhen .., h
  | .and .., .size _, h | .and .., .abs _, h | .and .., .strPred .., h
  | .and .., .fn .., h | .and .., .countStar, h | .and .., .agg .., h
  | .and .., .exists _, h | .and .., .sub _, h | .and .., .array _, h
  | .or .., .col .., h | .or .., .lit _, h | .or .., .cmp .., h
  | .or .., .arith .., h | .or .., .and .., h | .or .., .not _, h
  | .or .., .isNull _, h | .or .., .isNotNull _, h | .or .., .caseWhen .., h
  | .or .., .size _, h | .or .., .abs _, h | .or .., .strPred .., h
  | .or .., .fn .., h | .or .., .countStar, h | .or .., .agg .., h
  | .or .., .exists _, h | .or .., .sub _, h | .or .., .array _, h
  | .not _, .col .., h | .not _, .lit _, h | .not _, .cmp .., h
  | .not _, .arith .., h | .not _, .and .., h | .not _, .or .., h
  | .not _, .isNull _, h | .not _, .isNotNull _, h | .not _, .caseWhen .., h
  | .not _, .size _, h | .not _, .abs _, h | .not _, .strPred .., h
  | .not _, .fn .., h | .not _, .countStar, h | .not _, .agg .., h
  | .not _, .exists _, h | .not _, .sub _, h | .not _, .array _, h
  | .isNull _, .col .., h | .isNull _, .lit _, h | .isNull _, .cmp .., h
  | .isNull _, .arith .., h | .isNull _, .and .., h | .isNull _, .or .., h
  | .isNull _, .not _, h | .isNull _, .isNotNull _, h | .isNull _, .caseWhen .., h
  | .isNull _, .size _, h | .isNull _, .abs _, h | .isNull _, .strPred .., h
  | .isNull _, .fn .., h | .isNull _, .countStar, h | .isNull _, .agg .., h
  | .isNull _, .exists _, h | .isNull _, .sub _, h | .isNull _, .array _, h
  | .isNotNull _, .col .., h | .isNotNull _, .lit _, h | .isNotNull _, .cmp .., h
  | .isNotNull _, .arith .., h | .isNotNull _, .and .., h | .isNotNull _, .or .., h
  | .isNotNull _, .not _, h | .isNotNull _, .isNull _, h | .isNotNull _, .caseWhen .., h
  | .isNotNull _, .size _, h | .isNotNull _, .abs _, h | .isNotNull _, .strPred .., h
  | .isNotNull _, .fn .., h | .isNotNull _, .countStar, h | .isNotNull _, .agg .., h
  | .isNotNull _, .exists _, h | .isNotNull _, .sub _, h | .isNotNull _, .array _, h
  | .caseWhen .., _, h
  | .size _, .col .., h | .size _, .lit _, h | .size _, .cmp .., h
  | .size _, .arith .., h | .size _, .and .., h | .size _, .or .., h
  | .size _, .not _, h | .size _, .isNull _, h | .size _, .isNotNull _, h
  | .size _, .caseWhen .., h | .size _, .abs _, h | .size _, .strPred .., h
  | .size _, .fn .., h | .size _, .countStar, h | .size _, .agg .., h
  | .size _, .exists _, h | .size _, .sub _, h | .size _, .array _, h
  | .abs _, .col .., h | .abs _, .lit _, h | .abs _, .cmp .., h
  | .abs _, .arith .., h | .abs _, .and .., h | .abs _, .or .., h
  | .abs _, .not _, h | .abs _, .isNull _, h | .abs _, .isNotNull _, h
  | .abs _, .caseWhen .., h | .abs _, .size _, h | .abs _, .strPred .., h
  | .abs _, .fn .., h | .abs _, .countStar, h | .abs _, .agg .., h
  | .abs _, .exists _, h | .abs _, .sub _, h | .abs _, .array _, h
  | .strPred .., .col .., h | .strPred .., .lit _, h | .strPred .., .cmp .., h
  | .strPred .., .arith .., h | .strPred .., .and .., h | .strPred .., .or .., h
  | .strPred .., .not _, h | .strPred .., .isNull _, h | .strPred .., .isNotNull _, h
  | .strPred .., .caseWhen .., h | .strPred .., .size _, h | .strPred .., .abs _, h
  | .strPred .., .fn .., h | .strPred .., .countStar, h | .strPred .., .agg .., h
  | .strPred .., .exists _, h | .strPred .., .sub _, h | .strPred .., .array _, h
  | .fn .., _, h
  | .countStar, .col .., h | .countStar, .lit _, h | .countStar, .cmp .., h
  | .countStar, .arith .., h | .countStar, .and .., h | .countStar, .or .., h
  | .countStar, .not _, h | .countStar, .isNull _, h | .countStar, .isNotNull _, h
  | .countStar, .caseWhen .., h | .countStar, .size _, h | .countStar, .abs _, h
  | .countStar, .strPred .., h | .countStar, .fn .., h | .countStar, .agg .., h
  | .countStar, .exists _, h | .countStar, .sub _, h | .countStar, .array _, h
  | .agg .., .col .., h | .agg .., .lit _, h | .agg .., .cmp .., h
  | .agg .., .arith .., h | .agg .., .and .., h | .agg .., .or .., h
  | .agg .., .not _, h | .agg .., .isNull _, h | .agg .., .isNotNull _, h
  | .agg .., .caseWhen .., h | .agg .., .size _, h | .agg .., .abs _, h
  | .agg .., .strPred .., h | .agg .., .fn .., h | .agg .., .countStar, h
  | .agg .., .exists _, h | .agg .., .sub _, h | .agg .., .array _, h
  | .exists _, _, h | .sub _, _, h | .array _, _, h => by simp [gpoExprEq] at h

private theorem gpoGroupBy_of_nodup_keys {β γ : Type} [DecidableEq β] (key : γ → β) :
    ∀ l : List γ, (l.map key).Nodup → groupBy key l = l.map (fun x => [x])
  | [], _ => by simp [groupBy]
  | x :: xs, hnd => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have h1 : xs.filter (fun y => decide (key y = key x)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro y hy
      simp only [decide_eq_true_eq]
      intro heq
      exact hnd.1 (List.mem_map.mpr ⟨y, hy, heq⟩)
    have h2 : xs.filter (fun y => !decide (key y = key x)) = xs := by
      rw [List.filter_eq_self]
      intro y hy
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      intro heq
      exact hnd.1 (List.mem_map.mpr ⟨y, hy, heq⟩)
    rw [groupBy, h1, h2]
    simp only [List.map_cons, List.cons.injEq, true_and]
    exact gpoGroupBy_of_nodup_keys key xs hnd.2

private theorem gpoForall2_imp {β γ : Type} {P Q : β → γ → Prop} (h : ∀ a b, P a b → Q a b) :
    ∀ {xs ys}, Forall2 P xs ys → Forall2 Q xs ys
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons hab hrest => .cons (h _ _ hab) (gpoForall2_imp h hrest)

private theorem gpoWidth_of_plain : ∀ {fs : List From}, gpoAllPlainItems fs = true → width fs = fs.length
  | [], _ => rfl
  | .item _ :: rest, h => by
    simp only [gpoAllPlainItems] at h
    simp only [width, List.map_cons, From.width, List.sum_cons, List.length_cons]
    have ih := gpoWidth_of_plain h
    simp only [width] at ih
    omega
  | .leftJoin _ _ :: _, h => by simp [gpoAllPlainItems] at h

private theorem gpoAllPlainItems_take : ∀ {fs : List From} (n : Nat),
    gpoAllPlainItems fs = true → gpoAllPlainItems (fs.take n) = true
  | [], _, _ => by simp [gpoAllPlainItems]
  | _, 0, _ => rfl
  | .item _ :: rest, n + 1, h => gpoAllPlainItems_take n h
  | .leftJoin _ _ :: _, _ + 1, h => by simp [gpoAllPlainItems] at h

private theorem gpoAllPlainItems_drop : ∀ {fs : List From} (n : Nat),
    gpoAllPlainItems fs = true → gpoAllPlainItems (fs.drop n) = true
  | [], _, _ => by simp [gpoAllPlainItems]
  | _, 0, h => h
  | .item _ :: rest, n + 1, h => gpoAllPlainItems_drop n h
  | .leftJoin _ _ :: _, _ + 1, h => by simp [gpoAllPlainItems] at h

private theorem gpoDropLast_append_singleton {β : Type} :
    ∀ (xs : List β) (x : β), (xs ++ [x]).dropLast = xs
  | [], _ => rfl
  | _ :: [], _ => rfl
  | a :: b :: bs, x => by
    simp only [List.cons_append, List.dropLast]
    exact congrArg (a :: ·) (gpoDropLast_append_singleton (b :: bs) x)

private theorem gpoTAppend_ne_depth (c : String) : ("t." ++ c == "_depth") = false := by
  rw [beq_eq_false_iff_ne]
  intro heq
  have hd := congrArg String.data heq
  simp [String.data_append] at hd

private theorem gpoFind_zip_nodup {β : Type} :
    ∀ {ks : List String} {vs : List β} {c : String} {v : β},
      ks.Nodup → (hlen : ks.length = vs.length) →
      ∀ (i : Nat) (hi : i < ks.length),
        ks[i] = c → vs[i]'(by omega) = v →
        (ks.zip vs).find? (fun p => "t." ++ p.1 == "t." ++ c) = some (c, v)
  | [], _, _, _, _, _, _, hi, _, _ => by simp at hi
  | _ :: _, [], _, _, _, hlen, _, _, _, _ => by simp at hlen
  | k :: ks, w :: ws, c, v, hnd, hlen, 0, hi, hc, hv => by
    simp only [List.getElem_cons_zero] at hc hv
    subst hc; subst hv
    simp [List.zip_cons_cons, List.find?_cons]
  | k :: ks, w :: ws, c, v, hnd, hlen, i + 1, hi, hc, hv => by
    simp only [List.nodup_cons] at hnd
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [List.getElem_cons_succ] at hc hv
    have hne : k ≠ c := by
      intro heq; subst heq
      exact hnd.1 (hc ▸ List.getElem_mem (by simp at hi; omega))
    have hbeq : ("t." ++ k == "t." ++ c) = false := by
      rw [beq_eq_false_iff_ne]
      intro heq
      have hd := congrArg String.data heq
      simp only [String.data_append, List.append_cancel_left_eq] at hd
      exact hne (String.ext hd)
    simp only [List.zip_cons_cons, List.find?_cons, hbeq]
    exact gpoFind_zip_nodup hnd.2 hlen i (by simp at hi; omega) hc hv

private theorem gpoReachRow_recover_key {α : Type} {tk : List String} {k : List (Option α)}
    (hnd : tk.Nodup) (hlen : k.length = tk.length) :
    tk.map (fun c => reachRow tk k ("t." ++ c)) = k := by
  apply List.ext_getElem
  · simp [hlen]
  · intro i h1 h2
    simp only [List.getElem_map, reachRow]
    have hi : i < tk.length := by simpa using h1
    rw [gpoFind_zip_nodup hnd hlen.symm i hi rfl rfl]

private theorem gpoMinDepthReachRow_recover_key {α : Type} [Scalar α]
    {tk : List String} {k : List (Option α)} {d : Nat}
    (hnd : tk.Nodup) (hlen : k.length = tk.length) :
    tk.map (fun c => minDepthReachRow tk (k, d) ("t." ++ c)) = k := by
  have h : tk.map (fun c => minDepthReachRow tk (k, d) ("t." ++ c)) =
      tk.map (fun c => reachRow tk k ("t." ++ c)) := by
    apply List.map_congr_left
    intro c _
    simp [minDepthReachRow, gpoTAppend_ne_depth]
  rw [h]
  exact gpoReachRow_recover_key hnd hlen

private theorem gpoWindow_map {β γ : Type} (off : Nat) (lim : Option Nat) (f : β → γ) (xs : List β) :
    window off lim (xs.map f) = (window off lim xs).map f := by
  unfold window
  cases lim with
  | none => simp [List.map_drop]
  | some n => simp [List.map_take, List.map_drop]

end SharedHelpers

/-! ## Pass 1: `graph.bfs-depth-reuse` (`bfsDepthReuse`) -/

section BfsDepthReuse

mutual
/-- Replace `.agg .min (.col lvl 0 "_depth")` with `.col lvl 0 "_depth"`.
Returns `none` if any other aggregate or `countStar` is present. -/
private def gpoReplaceMinDepth (lvl : Nat) : Expr → Option Expr
  | .agg .min (.col l p c) =>
    if l == lvl && p == 0 && c == "_depth" then some (.col l p c) else none
  | .agg _ _ | .countStar => none
  | .col l p c => some (.col l p c)
  | .lit v => some (.lit v)
  | .cmp op a b => do pure (.cmp op (← gpoReplaceMinDepth lvl a) (← gpoReplaceMinDepth lvl b))
  | .arith op a b => do pure (.arith op (← gpoReplaceMinDepth lvl a) (← gpoReplaceMinDepth lvl b))
  | .and a b => do pure (.and (← gpoReplaceMinDepth lvl a) (← gpoReplaceMinDepth lvl b))
  | .or a b => do pure (.or (← gpoReplaceMinDepth lvl a) (← gpoReplaceMinDepth lvl b))
  | .not a => do pure (.not (← gpoReplaceMinDepth lvl a))
  | .isNull a => do pure (.isNull (← gpoReplaceMinDepth lvl a))
  | .isNotNull a => do pure (.isNotNull (← gpoReplaceMinDepth lvl a))
  | .caseWhen arms d => do
    pure (.caseWhen (← gpoReplaceMinDepthArms lvl arms) (← gpoReplaceMinDepth lvl d))
  | .size a => do pure (.size (← gpoReplaceMinDepth lvl a))
  | .abs a => do pure (.abs (← gpoReplaceMinDepth lvl a))
  | .strPred op a b => do
    pure (.strPred op (← gpoReplaceMinDepth lvl a) (← gpoReplaceMinDepth lvl b))
  | .fn nm xs => do pure (.fn nm (← gpoReplaceMinDepthList lvl xs))
  | .array xs => do pure (.array (← gpoReplaceMinDepthList lvl xs))
  | .exists q => some (.exists q)
  | .sub q => some (.sub q)

private def gpoReplaceMinDepthList (lvl : Nat) : List Expr → Option (List Expr)
  | [] => some []
  | e :: es => do pure ((← gpoReplaceMinDepth lvl e) :: (← gpoReplaceMinDepthList lvl es))

private def gpoReplaceMinDepthArms (lvl : Nat) : List (Expr × Expr) → Option (List (Expr × Expr))
  | [] => some []
  | (c, v) :: rest => do
    pure ((← gpoReplaceMinDepth lvl c, ← gpoReplaceMinDepth lvl v) ::
      (← gpoReplaceMinDepthArms lvl rest))
end

private def gpoReplaceMinDepthItems (lvl : Nat) : List (Expr × String) → Option (List (Expr × String))
  | [] => some []
  | (e, nm) :: rest => do
    pure ((← gpoReplaceMinDepth lvl e, nm) :: (← gpoReplaceMinDepthItems lvl rest))

private theorem gpoReplaceMinDepthItems_names (lvl : Nat) :
    ∀ {items items' : List (Expr × String)},
      gpoReplaceMinDepthItems lvl items = some items' →
      items'.map Prod.snd = items.map Prod.snd
  | [], _, h => by simp [gpoReplaceMinDepthItems] at h; subst h; rfl
  | (e, nm) :: rest, items', h => by
    simp only [gpoReplaceMinDepthItems, bind, Option.bind] at h
    cases he : gpoReplaceMinDepth lvl e with
    | none => rw [he] at h; cases h
    | some e' =>
      rw [he] at h
      cases hr : gpoReplaceMinDepthItems lvl rest with
      | none => rw [hr] at h; cases h
      | some rest' =>
        rw [hr] at h
        simp only [pure, Option.some.injEq] at h
        subst h
        simp only [List.map_cons, gpoReplaceMinDepthItems_names lvl hr]

/-- Check that every target key column `"t." ++ c` for `c ∈ tk` appears in `ks`. -/
private def gpoKeysCoverTarget (lvl : Nat) (tk : List String) (ks : List Expr) : Bool :=
  tk.all fun c => ks.any fun k => gpoExprEq k (.col lvl 0 ("t." ++ c))

/-- Single-`SELECT` step of `bfsDepthReuse` at query level `lvl`. -/
private def gpoBfsDepthReuseSelect (lvl : Nat) : Select → Select
  | q@(.mk d items [.item (.minDepthReach et near far tt tk sk)] filter (some ks) ord off lim) =>
    if !tk.isEmpty && decide tk.Nodup && gpoKeysCoverTarget lvl tk ks then
      match gpoReplaceMinDepthItems lvl items with
      | some items' =>
        .mk d items' [.item (.minDepthReach et near far tt tk sk)] filter none ord off lim
      | none => q
    else q
  | q => q

/-- **`graph.bfs-depth-reuse`**: when a `SELECT` computes `MIN("_depth")` over
`Item.minDepthReach` grouping by target key columns (or `(src, dst)` containing
the target key columns), eliminate the redundant `GROUP BY` and `MIN` aggregation
and read `"_depth"` directly from `Item.minDepthReach`. -/
def bfsDepthReuse (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) gpoBfsDepthReuseSelect 0

theorem bfsDepthReuse_outputNames (q : Query) :
    (bfsDepthReuse q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ (fun lvl s => by
    unfold gpoBfsDepthReuseSelect
    split
    · rename_i d items et near far tt tk sk filter ks ord off lim
      split
      · cases hrep : gpoReplaceMinDepthItems lvl items with
        | none => rfl
        | some items' =>
          simp only [Select.outputNames]
          exact gpoReplaceMinDepthItems_names lvl hrep
      · rfl
    · rfl) 0 q

section BfsDepthReuseSound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem gpoMinDepthFromN_key_len (edges targets : List (Row α))
    (near far tk : List String) (src : List (Option α)) :
    ∀ (n : Nat) (k : List (Option α)) (d : Nat),
      (k, d) ∈ minDepthFromN edges targets near far tk src n → k.length = tk.length := by
  intro n k d hmem
  have ⟨_, _, hw, _⟩ := (minDepthFromN_sound edges targets near far tk src n k d).mp hmem
  cases hw with
  | single hhop =>
    obtain ⟨_, _, _, tr, _, _, rfl⟩ := hhop
    simp
  | step _ hhop =>
    obtain ⟨_, _, _, tr, _, _, rfl⟩ := hhop
    simp

private theorem gpoNodup_filter_map {β γ : Type} (f : β → γ) (p : β → Bool) :
    ∀ {l : List β}, (l.map f).Nodup → ((l.filter p).map f).Nodup
  | [], _ => .nil
  | x :: xs, hnd => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.filter_cons]
    split
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, gpoNodup_filter_map f p hnd.2⟩
      intro hmem
      obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hmem
      exact hnd.1 (List.mem_map.mpr ⟨y, (List.mem_filter.mp hy).1, hfy⟩)
    · exact gpoNodup_filter_map f p hnd.2

private theorem gpoNodup_map_of_cover {β γ δ : Type} (f : β → γ) (g : β → δ) :
    ∀ {l : List β}, (l.map f).Nodup → (∀ x ∈ l, ∀ y ∈ l, g x = g y → f x = f y) →
      (l.map g).Nodup
  | [], _, _ => .nil
  | x :: xs, hnd, hcov => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, gpoNodup_map_of_cover f g hnd.2 (fun a ha b hb =>
      hcov a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))⟩
    intro hmem
    obtain ⟨y, hy, hgy⟩ := List.mem_map.mp hmem
    have hfy := hcov y (List.mem_cons_of_mem _ hy) x (List.mem_cons_self ..) hgy
    exact hnd.1 (List.mem_map.mpr ⟨y, hy, hfy⟩)

private theorem gpoEvalKeys_eq_of_cover (db : Tables α) (S : Stack α) (tk : List String)
    (ks : List Expr) (hcov : gpoKeysCoverTarget S.length tk ks = true)
    (lv₁ lv₂ : Level α)
    (hkeq : evalKeys db (S ++ [lv₁]) ks = evalKeys db (S ++ [lv₂]) ks) :
    tk.map (fun c => lookupCol (S ++ [lv₁]) S.length 0 ("t." ++ c)) =
    tk.map (fun c => lookupCol (S ++ [lv₂]) S.length 0 ("t." ++ c)) := by
  rw [evalKeys_map, evalKeys_map] at hkeq
  apply List.map_congr_left
  intro c hc
  have h1 := List.all_eq_true.mp hcov c hc
  obtain ⟨k, hk, hke⟩ := List.any_eq_true.mp h1
  have hkcol : k = .col S.length 0 ("t." ++ c) := gpoExprEq_sound hke
  subst hkcol
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hk
  have hval := congrArg (fun l => l[i]?) hkeq
  dsimp only at hval
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hi, hget] at hval
  simp only [Option.map, Option.some.injEq, evalExpr] at hval
  exact hval

mutual
private theorem gpoReplaceMinDepth_sound (db : Tables α) (S : Stack α) (r : Row α)
    (hmin : ∀ x : α, Scalar.min [x] = some x)
    (hdepth : ∃ d : Nat, r "_depth" = some (Scalar.ofNat d)) :
    ∀ (e e' : Expr), gpoReplaceMinDepth S.length e = some e' →
      evalExpr db (S ++ [[r]]) [[r]] e' = evalExpr db (S ++ [[r]]) [[r]] e
  | .agg .min (.col l p c), e', h => by
    simp only [gpoReplaceMinDepth] at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hcond
      cases h
      obtain ⟨d, hd⟩ := hdepth
      simp only [evalExpr, lookupCol, gpoDropLast_append_singleton,
        List.getElem?_append_right (Nat.le_refl S.length), Nat.sub_self,
        List.getElem?_cons_zero, List.map_cons, List.map_nil, hd, aggCells,
        List.filterMap_cons, id_eq, List.filterMap_nil, hmin]
    · cases h
  | .agg .min (.lit _), _, h | .agg .min (.cmp ..), _, h | .agg .min (.arith ..), _, h
  | .agg .min (.and ..), _, h | .agg .min (.or ..), _, h | .agg .min (.not _), _, h
  | .agg .min (.isNull _), _, h | .agg .min (.isNotNull _), _, h | .agg .min (.caseWhen ..), _, h
  | .agg .min (.size _), _, h | .agg .min (.abs _), _, h | .agg .min (.strPred ..), _, h
  | .agg .min (.fn ..), _, h | .agg .min .countStar, _, h | .agg .min (.agg ..), _, h
  | .agg .min (.exists _), _, h | .agg .min (.sub _), _, h | .agg .min (.array _), _, h
  | .agg .countStar _, _, h | .agg .count _, _, h | .agg .countDistinct _, _, h
  | .agg .sum _, _, h | .agg .avg _, _, h | .agg .max _, _, h
  | .agg .collect _, _, h | .agg .collectDistinct _, _, h | .agg .collectList _, _, h
  | .countStar, _, h => by simp [gpoReplaceMinDepth] at h
  | .col l p c, e', h => by simp [gpoReplaceMinDepth] at h; subst h; rfl
  | .lit v, e', h => by simp [gpoReplaceMinDepth] at h; subst h; rfl
  | .exists q, e', h => by simp [gpoReplaceMinDepth] at h; subst h; rfl
  | .sub q, e', h => by simp [gpoReplaceMinDepth] at h; subst h; rfl
  | .cmp op a b, e', h => by
    simp only [gpoReplaceMinDepth, bind, Option.bind] at h
    cases ha : gpoReplaceMinDepth S.length a with
    | none => rw [ha] at h; cases h
    | some a' =>
      rw [ha] at h
      cases hb : gpoReplaceMinDepth S.length b with
      | none => rw [hb] at h; cases h
      | some b' =>
        rw [hb] at h; simp only [pure, Option.some.injEq] at h; subst h
        simp only [evalExpr, gpoReplaceMinDepth_sound db S r hmin hdepth a a' ha,
          gpoReplaceMinDepth_sound db S r hmin hdepth b b' hb]
  | .arith op a b, e', h => by
    simp only [gpoReplaceMinDepth, bind, Option.bind] at h
    cases ha : gpoReplaceMinDepth S.length a with
    | none => rw [ha] at h; cases h
    | some a' =>
      rw [ha] at h
      cases hb : gpoReplaceMinDepth S.length b with
      | none => rw [hb] at h; cases h
      | some b' =>
        rw [hb] at h; simp only [pure, Option.some.injEq] at h; subst h
        simp only [evalExpr, gpoReplaceMinDepth_sound db S r hmin hdepth a a' ha,
          gpoReplaceMinDepth_sound db S r hmin hdepth b b' hb]
  | .and a b, e', h => by
    simp only [gpoReplaceMinDepth, bind, Option.bind] at h
    cases ha : gpoReplaceMinDepth S.length a with
    | none => rw [ha] at h; cases h
    | some a' =>
      rw [ha] at h
      cases hb : gpoReplaceMinDepth S.length b with
      | none => rw [hb] at h; cases h
      | some b' =>
        rw [hb] at h; simp only [pure, Option.some.injEq] at h; subst h
        simp only [evalExpr, gpoReplaceMinDepth_sound db S r hmin hdepth a a' ha,
          gpoReplaceMinDepth_sound db S r hmin hdepth b b' hb]
  | .or a b, e', h => by
    simp only [gpoReplaceMinDepth, bind, Option.bind] at h
    cases ha : gpoReplaceMinDepth S.length a with
    | none => rw [ha] at h; cases h
    | some a' =>
      rw [ha] at h
      cases hb : gpoReplaceMinDepth S.length b with
      | none => rw [hb] at h; cases h
      | some b' =>
        rw [hb] at h; simp only [pure, Option.some.injEq] at h; subst h
        simp only [evalExpr, gpoReplaceMinDepth_sound db S r hmin hdepth a a' ha,
          gpoReplaceMinDepth_sound db S r hmin hdepth b b' hb]
  | .not a, e', h => by
    simp only [gpoReplaceMinDepth, bind, Option.bind] at h
    cases ha : gpoReplaceMinDepth S.length a with
    | none => rw [ha] at h; cases h
    | some a' =>
      rw [ha] at h; simp only [pure, Option.some.injEq] at h; subst h
      simp only [evalExpr, gpoReplaceMinDepth_sound db S r hmin hdepth a a' ha]
  | .isNull a, e', h => by
    simp only [gpoReplaceMinDepth, bind, Option.bind] at h
    cases ha : gpoReplaceMinDepth S.length a with
    | none => rw [ha] at h; cases h
    | some a' =>
      rw [ha] at h; simp only [pure, Option.some.injEq] at h; subst h
      simp only [evalExpr, gpoReplaceMinDepth_sound db S r hmin hdepth a a' ha]
  | .isNotNull a, e', h => by
    simp only [gpoReplaceMinDepth, bind, Option.bind] at h
    cases ha : gpoReplaceMinDepth S.length a with
    | none => rw [ha] at h; cases h
    | some a' =>
      rw [ha] at h; simp only [pure, Option.some.injEq] at h; subst h
      simp only [evalExpr, gpoReplaceMinDepth_sound db S r hmin hdepth a a' ha]
  | .size a, e', h => by
    simp only [gpoReplaceMinDepth, bind, Option.bind] at h
    cases ha : gpoReplaceMinDepth S.length a with
    | none => rw [ha] at h; cases h
    | some a' =>
      rw [ha] at h; simp only [pure, Option.some.injEq] at h; subst h
      simp only [evalExpr, gpoReplaceMinDepth_sound db S r hmin hdepth a a' ha]
  | .abs a, e', h => by
    simp only [gpoReplaceMinDepth, bind, Option.bind] at h
    cases ha : gpoReplaceMinDepth S.length a with
    | none => rw [ha] at h; cases h
    | some a' =>
      rw [ha] at h; simp only [pure, Option.some.injEq] at h; subst h
      simp only [evalExpr, gpoReplaceMinDepth_sound db S r hmin hdepth a a' ha]
  | .strPred op a b, e', h => by
    simp only [gpoReplaceMinDepth, bind, Option.bind] at h
    cases ha : gpoReplaceMinDepth S.length a with
    | none => rw [ha] at h; cases h
    | some a' =>
      rw [ha] at h
      cases hb : gpoReplaceMinDepth S.length b with
      | none => rw [hb] at h; cases h
      | some b' =>
        rw [hb] at h; simp only [pure, Option.some.injEq] at h; subst h
        simp only [evalExpr, gpoReplaceMinDepth_sound db S r hmin hdepth a a' ha,
          gpoReplaceMinDepth_sound db S r hmin hdepth b b' hb]
  | .fn nm xs, e', h => by
    simp only [gpoReplaceMinDepth, bind, Option.bind] at h
    cases hxs : gpoReplaceMinDepthList S.length xs with
    | none => rw [hxs] at h; cases h
    | some xs' =>
      rw [hxs] at h; simp only [pure, Option.some.injEq] at h; subst h
      simp only [evalExpr, gpoReplaceMinDepthList_sound db S r hmin hdepth xs xs' hxs]
  | .array xs, e', h => by
    simp only [gpoReplaceMinDepth, bind, Option.bind] at h
    cases hxs : gpoReplaceMinDepthList S.length xs with
    | none => rw [hxs] at h; cases h
    | some xs' =>
      rw [hxs] at h; simp only [pure, Option.some.injEq] at h; subst h
      simp only [evalExpr, gpoReplaceMinDepthList_sound db S r hmin hdepth xs xs' hxs]
  | .caseWhen arms d, e', h => by
    simp only [gpoReplaceMinDepth, bind, Option.bind] at h
    cases ha : gpoReplaceMinDepthArms S.length arms with
    | none => rw [ha] at h; cases h
    | some arms' =>
      rw [ha] at h
      cases hd : gpoReplaceMinDepth S.length d with
      | none => rw [hd] at h; cases h
      | some d' =>
        rw [hd] at h; simp only [pure, Option.some.injEq] at h; subst h
        simp only [evalExpr, gpoReplaceMinDepthArms_sound db S r hmin hdepth arms arms' ha,
          gpoReplaceMinDepth_sound db S r hmin hdepth d d' hd]

private theorem gpoReplaceMinDepthList_sound (db : Tables α) (S : Stack α) (r : Row α)
    (hmin : ∀ x : α, Scalar.min [x] = some x)
    (hdepth : ∃ d : Nat, r "_depth" = some (Scalar.ofNat d)) :
    ∀ (es es' : List Expr), gpoReplaceMinDepthList S.length es = some es' →
      evalValues db (S ++ [[r]]) [[r]] es' = evalValues db (S ++ [[r]]) [[r]] es
  | [], es', h => by simp [gpoReplaceMinDepthList] at h; subst h; rfl
  | e :: es, es', h => by
    simp only [gpoReplaceMinDepthList, bind, Option.bind] at h
    cases he : gpoReplaceMinDepth S.length e with
    | none => rw [he] at h; cases h
    | some e' =>
      rw [he] at h
      cases hes : gpoReplaceMinDepthList S.length es with
      | none => rw [hes] at h; cases h
      | some rest' =>
        rw [hes] at h; simp only [pure, Option.some.injEq] at h; subst h
        simp only [evalValues, gpoReplaceMinDepth_sound db S r hmin hdepth e e' he,
          gpoReplaceMinDepthList_sound db S r hmin hdepth es rest' hes]

private theorem gpoReplaceMinDepthArms_sound (db : Tables α) (S : Stack α) (r : Row α)
    (hmin : ∀ x : α, Scalar.min [x] = some x)
    (hdepth : ∃ d : Nat, r "_depth" = some (Scalar.ofNat d)) :
    ∀ (arms arms' : List (Expr × Expr)), gpoReplaceMinDepthArms S.length arms = some arms' →
      evalArms db (S ++ [[r]]) [[r]] arms' = evalArms db (S ++ [[r]]) [[r]] arms
  | [], arms', h => by simp [gpoReplaceMinDepthArms] at h; subst h; rfl
  | (c, v) :: rest, arms', h => by
    simp only [gpoReplaceMinDepthArms, bind, Option.bind] at h
    cases hc : gpoReplaceMinDepth S.length c with
    | none => rw [hc] at h; cases h
    | some c' =>
      rw [hc] at h
      cases hv : gpoReplaceMinDepth S.length v with
      | none => rw [hv] at h; cases h
      | some v' =>
        rw [hv] at h
        cases hr : gpoReplaceMinDepthArms S.length rest with
        | none => rw [hr] at h; cases h
        | some rest' =>
          rw [hr] at h; simp only [pure, Option.some.injEq] at h; subst h
          simp only [evalArms, gpoReplaceMinDepth_sound db S r hmin hdepth c c' hc,
            gpoReplaceMinDepth_sound db S r hmin hdepth v v' hv,
            gpoReplaceMinDepthArms_sound db S r hmin hdepth rest rest' hr]
end

private theorem gpoReplaceMinDepthItems_sound (db : Tables α) (S : Stack α) (r : Row α)
    (hmin : ∀ x : α, Scalar.min [x] = some x)
    (hdepth : ∃ d : Nat, r "_depth" = some (Scalar.ofNat d)) :
    ∀ {items items' : List (Expr × String)},
      gpoReplaceMinDepthItems S.length items = some items' →
      evalItems db (S ++ [[r]]) [[r]] items' = evalItems db (S ++ [[r]]) [[r]] items
  | [], _, h => by simp [gpoReplaceMinDepthItems] at h; subst h; rfl
  | (e, nm) :: rest, items', h => by
    simp only [gpoReplaceMinDepthItems, bind, Option.bind] at h
    cases he : gpoReplaceMinDepth S.length e with
    | none => rw [he] at h; cases h
    | some e' =>
      rw [he] at h
      cases hr : gpoReplaceMinDepthItems S.length rest with
      | none => rw [hr] at h; cases h
      | some rest' =>
        rw [hr] at h; simp only [pure, Option.some.injEq] at h; subst h
        simp only [evalItems, gpoReplaceMinDepth_sound db S r hmin hdepth e e' he,
          gpoReplaceMinDepthItems_sound db S r hmin hdepth hr]

private theorem gpoBfsDepthReuseSelect_sound (db : Tables α)
    (hmin : ∀ x : α, Scalar.min [x] = some x) (S : Stack α) (q : Select) :
    evalSelect db S (gpoBfsDepthReuseSelect S.length q) = evalSelect db S q := by
  unfold gpoBfsDepthReuseSelect
  split
  · rename_i d items et near far tt tk sk filter ks ord off lim
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
        decide_eq_true_eq] at hcond
      obtain ⟨⟨htk_ne, hnd⟩, hcov⟩ := hcond
      cases ks with
      | nil =>
        cases tk with
        | nil => exact absurd rfl htk_ne
        | cons _ _ => simp [gpoKeysCoverTarget] at hcov
      | cons k ks' =>
      cases hrep : gpoReplaceMinDepthItems S.length items with
      | none => rfl
      | some items' =>
        simp only [evalSelect, evalFroms, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.nil_append, evalItem]
        let raw := evalMinDepthReach (db et) (db tt) near far tk (evalValues db (S ++ [[]]) [] sk)
        let kept := (raw.map fun row => [row]).filter fun lv => holdsAll db (S ++ [lv]) filter
        have hraw_nodup : ((raw.map fun row => [row]).map fun lv =>
            tk.map fun c => lookupCol (S ++ [lv]) S.length 0 ("t." ++ c)).Nodup := by
          change (((evalMinDepthReach (db et) (db tt) near far tk (evalValues db (S ++ [[]]) [] sk)).map
            fun row => [row]).map fun lv => tk.map fun c => lookupCol (S ++ [lv]) S.length 0 ("t." ++ c)).Nodup
          unfold evalMinDepthReach
          split
          · exact .nil
          · let md := minDepthFromN (db et) (db tt) near far tk (evalValues db (S ++ [[]]) [] sk)
              (db et).length
            have hmd_nd : (md.map Prod.fst).Nodup :=
              minDepthFromN_nodup_keys (db et) (db tt) near far tk _ _
            have hmap_eq : (((md.map (minDepthReachRow tk)).map fun row => [row]).map fun lv =>
                tk.map fun c => lookupCol (S ++ [lv]) S.length 0 ("t." ++ c)) = md.map Prod.fst := by
              rw [List.map_map, List.map_map]
              apply List.map_congr_left
              intro kd hkd
              simp only [Function.comp_apply, lookupCol,
                List.getElem?_append_right (Nat.le_refl S.length), Nat.sub_self,
                List.getElem?_cons_zero]
              exact gpoMinDepthReachRow_recover_key hnd
                (gpoMinDepthFromN_key_len _ _ _ _ _ _ _ kd.1 kd.2 hkd)
            rw [hmap_eq]
            exact hmd_nd
        have hkept_tnd : (kept.map fun lv =>
            tk.map fun c => lookupCol (S ++ [lv]) S.length 0 ("t." ++ c)).Nodup :=
          gpoNodup_filter_map _ _ hraw_nodup
        have hkept_knd : (kept.map fun lv => evalKeys db (S ++ [lv]) (k :: ks')).Nodup :=
          gpoNodup_map_of_cover _ _ hkept_tnd (fun lv₁ _ lv₂ _ heq =>
            gpoEvalKeys_eq_of_cover db S tk (k :: ks') hcov lv₁ lv₂ heq)
        have hgrp : (groupBy (fun lv => evalKeys db (S ++ [lv]) (k :: ks')) kept).map (fun g => (g.headD [], g)) =
            kept.map (fun lv => (lv, [lv])) := by
          rw [gpoGroupBy_of_nodup_keys _ kept hkept_knd, List.map_map]
          rfl
        have hout : (kept.map fun lv => (lv, [lv])).map (fun p => evalItems db (S ++ [p.1]) p.2 items') =
            (kept.map fun lv => (lv, [lv])).map (fun p => evalItems db (S ++ [p.1]) p.2 items) := by
          rw [List.map_map, List.map_map]
          apply List.map_congr_left
          intro lv hlv
          have hmem_raw : lv ∈ raw.map (fun row => [row]) := (List.mem_filter.mp hlv).1
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hmem_raw
          have hdepth : ∃ d : Nat, r "_depth" = some (Scalar.ofNat d) := by
            change r ∈ evalMinDepthReach (db et) (db tt) near far tk (evalValues db (S ++ [[]]) [] sk) at hr
            unfold evalMinDepthReach at hr
            split at hr
            · cases hr
            · obtain ⟨kd, _, rfl⟩ := List.mem_map.mp hr
              exact ⟨kd.2, by simp [minDepthReachRow]⟩
          exact gpoReplaceMinDepthItems_sound db S r hmin hdepth hrep
        change window off lim (orderRows ord (if d then uniqueBy id ((kept.map fun lv => (lv, [lv])).map fun p => evalItems db (S ++ [p.1]) p.2 items')
            else (kept.map fun lv => (lv, [lv])).map fun p => evalItems db (S ++ [p.1]) p.2 items')) =
          window off lim (orderRows ord (if d then uniqueBy id (((groupBy (fun lv => evalKeys db (S ++ [lv]) (k :: ks')) kept).map fun g => (g.headD [], g)).map fun p => evalItems db (S ++ [p.1]) p.2 items)
            else ((groupBy (fun lv => evalKeys db (S ++ [lv]) (k :: ks')) kept).map fun g => (g.headD [], g)).map fun p => evalItems db (S ++ [p.1]) p.2 items))
        rw [hgrp, hout]
    · rfl
  · rfl

/-- **Soundness of `bfsDepthReuse`**: eliminating redundant `GROUP BY` + `MIN("_depth")`
over `Item.minDepthReach` preserves `evalQuery db` identically on every database
(given `Scalar.min [x] = some x`). -/
theorem bfsDepthReuse_sound (db : Tables α)
    (hmin : ∀ x : α, Scalar.min [x] = some x) (q : Query) :
    evalQuery db (bfsDepthReuse q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl)
    (fun S q => gpoBfsDepthReuseSelect_sound db hmin S q) [] q

end BfsDepthReuseSound
end BfsDepthReuse

/-! ## Pass 2: `graph.path-mat-elide` (`pathMatElide`) -/

section PathMatElide

/-- Whether an expression materializes a path/edge-list array. -/
private def gpoIsPathArrayExpr : Expr → Bool
  | .array _ => true
  | _ => false

/-- Check whether column `colName` at `(lvl, pos)` is never referenced in `items`, `filter`,
`grp`, or `postFroms`. -/
private def gpoColUnreferenced (lvl pos : Nat) (colName : String)
    (items : List (Expr × String)) (filter : List Expr)
    (grp : Option (List Expr)) (postFroms : List From) : Bool :=
  let pred : Nat → Nat → String → Bool := fun l p c => !(l == lvl && p == pos && c == colName)
  itemsAllCols (some lvl) pred (lvl + 1) items &&
  exprsAllCols (some lvl) pred (lvl + 1) filter &&
  optExprsAllCols (some lvl) pred (lvl + 1) grp &&
  fromsAllCols (some lvl) pred lvl postFroms

/-- Elide unreferenced `.array _` path-materialization columns from the derived table at
position `pos` of `froms` (when all `froms` are plain `.item`s). -/
private def gpoElideDerivedAtPos (lvl pos : Nat) : Select → Select
  | q@(.mk d items froms filter grp ord off lim) =>
    if gpoAllPlainItems froms then
      match froms[pos]? with
      | some (.item (.derived (.mk false innerItems innerFroms innerFilter innerGrp [] innerOff innerLim))) =>
        let post := froms.drop (pos + 1)
        let dropped := (innerItems.filter fun p =>
          gpoIsPathArrayExpr p.1 && gpoColUnreferenced lvl pos p.2 items filter grp post).map Prod.snd
        let pred : Nat → Nat → String → Bool := fun l p c =>
          if l == lvl && p == pos then !dropped.contains c else true
        if !dropped.isEmpty && decide (innerItems.map Prod.snd).Nodup &&
            itemsAllCols (some lvl) pred (lvl + 1) items &&
            exprsAllCols (some lvl) pred (lvl + 1) filter &&
            optExprsAllCols (some lvl) pred (lvl + 1) grp &&
            fromsAllCols (some lvl) pred lvl post then
          let innerItems' := innerItems.filter fun p => !dropped.contains p.2
          let it' := Item.derived (.mk false innerItems' innerFroms innerFilter innerGrp [] innerOff innerLim)
          let froms' := froms.take pos ++ [.item it'] ++ post
          .mk d items froms' filter grp ord off lim
        else q
      | _ => q
    else q
  | q => q

/-- Rewrite an `EXISTS` subquery over a derived table wrapping `Item.minDepthReach`
(carrying path/depth columns unused by the outer `EXISTS` filter) to lower
`Item.minDepthReach` directly to endpoint-only `Item.reach` and drop unreferenced path columns. -/
private def gpoPathMatElideExistsSub (lvl : Nat) (q : Select) : Select :=
  match q with
  | .mk _ _ [.item (.derived (.mk false innerItems [.item (.minDepthReach et near far tt tk sk)]
      innerFilter none [] 0 none))] outerFilter none _ off lim =>
    let allowedInner : List String := tk.map ("t." ++ ·)
    let keptItems := innerItems.filter fun p =>
      !exprsAllCols (some lvl) (fun l pos c => !(l == lvl && pos == 0 && c == p.2)) (lvl + 1) outerFilter
    let keptNames := keptItems.map Prod.snd
    if off == 0 && lim != some 0 &&
        decide (innerItems.map Prod.snd).Nodup &&
        exprsAllCols (some lvl) (onlyColsPred lvl 0 allowedInner) (lvl + 1) innerFilter &&
        itemsAllCols (some lvl) (onlyColsPred lvl 0 allowedInner) (lvl + 1) keptItems &&
        exprsAllCols (some lvl) (onlyColsPred lvl 0 keptNames) (lvl + 1) outerFilter then
      let inner' := Select.mk false keptItems [.item (.reach et near far tt tk sk)]
        innerFilter none [] 0 none
      .mk false [(.lit (.int 1), "one")] [.item (.derived inner')] outerFilter none [] 0 (some 1)
    else q
  | .mk _ _ [.item (.minDepthReach et near far tt tk sk)] filter none _ off lim =>
    if off == 0 && lim != some 0 &&
        exprsAllCols (some lvl) (onlyColsPred lvl 0 (tk.map ("t." ++ ·))) (lvl + 1) filter then
      .mk false [(.lit (.int 1), "one")] [.item (.reach et near far tt tk sk)] filter none [] 0 (some 1)
    else q
  | _ => q

private def gpoPathMatElideExpr (lvl : Nat) : Expr → Expr
  | .exists q => .exists (gpoPathMatElideExistsSub lvl q)
  | .and a b => .and (gpoPathMatElideExpr lvl a) (gpoPathMatElideExpr lvl b)
  | .or a b => .or (gpoPathMatElideExpr lvl a) (gpoPathMatElideExpr lvl b)
  | .not a => .not (gpoPathMatElideExpr lvl a)
  | e => e

private def gpoElideAllPositions (lvl : Nat) : List Nat → Select → Select
  | [], q => q
  | pos :: rest, q => gpoElideAllPositions lvl rest (gpoElideDerivedAtPos lvl pos q)

private def gpoPathMatElideSelect (lvl : Nat) : Select → Select
  | .mk d items froms filter grp ord off lim =>
    let q1 := Select.mk d items froms (filter.map (gpoPathMatElideExpr (lvl + 1))) grp ord off lim
    gpoElideAllPositions lvl (List.range froms.length) q1
  | q => q

/-- **`graph.path-mat-elide`**: elide unreferenced path/edge-list array columns from
derived tables, and inside `EXISTS` over derived tables wrapping `Item.minDepthReach`
whose enclosing filter only reads endpoint columns, lower to endpoint-only `Item.reach`. -/
def pathMatElide (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) gpoPathMatElideSelect 0

private theorem gpoElideDerivedAtPos_outputNames (lvl pos : Nat) (q : Select) :
    (gpoElideDerivedAtPos lvl pos q).outputNames = q.outputNames := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk d items froms filter grp ord off lim =>
    simp only [gpoElideDerivedAtPos]
    split
    · split
      · split <;> rfl
      · rfl
    · rfl

private theorem gpoElideAllPositions_outputNames (lvl : Nat) :
    ∀ (ps : List Nat) (q : Select), (gpoElideAllPositions lvl ps q).outputNames = q.outputNames
  | [], _ => rfl
  | pos :: rest, q => by
    simp only [gpoElideAllPositions, gpoElideAllPositions_outputNames lvl rest,
      gpoElideDerivedAtPos_outputNames]

theorem pathMatElide_outputNames (q : Query) :
    (pathMatElide q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ (fun lvl s => by
    cases s with
    | unionAll _ _ _ => rfl
    | mk d items froms filter grp ord off lim =>
      simp only [gpoPathMatElideSelect]
      rw [gpoElideAllPositions_outputNames]
      rfl) 0 q

section PathMatElideSound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem gpoLookupCell_filter_nodup (db : Tables α) (T : Stack α) (grp : List (Level α))
    (keep : (Expr × String) → Bool) :
    ∀ {items : List (Expr × String)} {c : String},
      (items.map Prod.snd).Nodup →
      (∀ e, (e, c) ∈ items → keep (e, c) = true) →
      lookupCell (evalItems db T grp (items.filter keep)) c =
      lookupCell (evalItems db T grp items) c
  | [], _, _, _ => rfl
  | (e, nm) :: rest, c, hnd, hkeep => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.filter_cons]
    by_cases hnm : nm = c
    · subst hnm
      have hk : keep (e, nm) = true := hkeep e (List.mem_cons_self ..)
      simp [hk, evalItems, lookupCell]
    · have hbeq : (nm == c) = false := beq_false_of_ne hnm
      have hkeep' : ∀ e', (e', c) ∈ rest → keep (e', c) = true :=
        fun e' he' => hkeep e' (List.mem_cons_of_mem _ he')
      split
      · simp only [evalItems, lookupCell, List.find?_cons, hbeq]
        exact gpoLookupCell_filter_nodup db T grp keep hnd.2 hkeep'
      · simp only [evalItems, lookupCell, List.find?_cons, hbeq]
        exact gpoLookupCell_filter_nodup db T grp keep hnd.2 hkeep'

private theorem gpoEvalSelect_filter_items_forall2 (db : Tables α) (S : Stack α)
    (innerItems : List (Expr × String)) (innerFroms : List From) (innerFilter : List Expr)
    (innerGrp : Option (List Expr)) (innerOff : Nat) (innerLim : Option Nat)
    (keep : (Expr × String) → Bool)
    (hnd : (innerItems.map Prod.snd).Nodup)
    (allowed : String → Bool)
    (hkeep : ∀ e c, (e, c) ∈ innerItems → allowed c = true → keep (e, c) = true) :
    Forall2 (fun r₁ r₂ : Row α => ∀ c, allowed c = true → r₁ c = r₂ c)
      ((evalSelect db S (.mk false (innerItems.filter keep) innerFroms innerFilter innerGrp [] innerOff innerLim)).map lookupCell)
      ((evalSelect db S (.mk false innerItems innerFroms innerFilter innerGrp [] innerOff innerLim)).map lookupCell) := by
  cases innerGrp with
  | none =>
    simp only [evalSelect, Bool.false_eq_true, ↓reduceIte, orderRows_nil, gpoWindow_map, List.map_map]
    apply Forall2.of_map
    intro p _ c hc
    exact gpoLookupCell_filter_nodup db (S ++ [p]) [p] keep hnd (fun e he => hkeep e c he hc)
  | some gs =>
    cases gs with
    | nil =>
      simp only [evalSelect, Bool.false_eq_true, ↓reduceIte, orderRows_nil, gpoWindow_map, List.map_map]
      apply Forall2.of_map
      intro p _ c hc
      exact gpoLookupCell_filter_nodup db (S ++ [p.1]) p.2 keep hnd (fun e he => hkeep e c he hc)
    | cons _ _ =>
      simp only [evalSelect, Bool.false_eq_true, ↓reduceIte, orderRows_nil, gpoWindow_map, List.map_map]
      apply Forall2.of_map
      intro p _ c hc
      exact gpoLookupCell_filter_nodup db (S ++ [p.headD []]) p keep hnd (fun e he => hkeep e c he hc)

/-- Stack relation: identical everywhere except at `(lvl, pos)`, where rows agree on
every column `c` satisfying `pred lvl pos c = true`. -/
private def gpoStackAgreePred (lvl pos : Nat) (pred : Nat → Nat → String → Bool)
    (_ : Nat) (S₁ S₂ : Stack α) : Prop :=
  S₁.length = S₂.length ∧ lvl < S₁.length ∧
  (∀ l, l ≠ lvl → S₁[l]? = S₂[l]?) ∧
  ∀ lv₁ lv₂, S₁[lvl]? = some lv₁ → S₂[lvl]? = some lv₂ →
    lv₁.length = lv₂.length ∧
    (∀ p, p ≠ pos → lv₁[p]? = lv₂[p]?) ∧
    (∀ r₁ r₂, lv₁[pos]? = some r₁ → lv₂[pos]? = some r₂ →
      ∀ c, pred lvl pos c = true → r₁ c = r₂ c)

private theorem gpoStackAgreePred_spec (db : Tables α) (lvl pos : Nat)
    (pred : Nat → Nat → String → Bool) :
    MapColsSpec db (some lvl) pred Expr.col
      (fun d S₁ S₂ => if d = lvl then S₁ = S₂ ∧ S₁.length = lvl
        else d > lvl ∧ gpoStackAgreePred lvl pos pred 0 S₁ S₂) where
  push d S₁ S₂ lv h hne := by
    have hd : d ≠ lvl := fun heq => hne (by simp [heq])
    simp only [hd, ↓reduceIte] at h
    have hnd : nextDepth (some lvl) d = d + 1 := rfl
    rw [hnd]
    simp only [show d + 1 ≠ lvl by omega, ↓reduceIte]
    obtain ⟨hgt, hlen, hlt, hother, hlv⟩ := h
    refine ⟨by omega, by simp [hlen], by simp; omega, ?_, ?_⟩
    · intro l hl
      by_cases hlt1 : l < S₁.length
      · rw [List.getElem?_append_left hlt1, List.getElem?_append_left (by omega)]
        exact hother l hl
      · by_cases hlt2 : l < S₁.length + 1
        · have heq : l = S₁.length := by omega
          subst heq; simp [hlen]
        · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
    · intro lv₁ lv₂ h1 h2
      rw [List.getElem?_append_left hlt] at h1
      rw [List.getElem?_append_left (by omega)] at h2
      exact hlv lv₁ lv₂ h1 h2
  onStop d S₁ S₂ h hst := by
    have hd : d = lvl := (by simpa using hst : lvl = d).symm
    subst hd
    simp only [↓reduceIte] at h
    exact h.1
  onCol d S₁ S₂ _ _ l p c h _ hpred := by
    by_cases hd : d = lvl
    · subst hd
      simp only [↓reduceIte] at h
      obtain ⟨rfl, _⟩ := h; rfl
    · simp only [hd, ↓reduceIte] at h
      obtain ⟨_, hlen, hlt, hother, hlv⟩ := h
      simp only [evalExpr, lookupCol]
      by_cases hl : l = lvl
      · subst hl
        cases h1 : S₁[l]? with
        | none => exact absurd (List.getElem?_eq_none_iff.mp h1) (Nat.not_le.mpr hlt)
        | some lv₁ =>
          cases h2 : S₂[l]? with
          | none => exact absurd (List.getElem?_eq_none_iff.mp h2) (Nat.not_le.mpr (by omega))
          | some lv₂ =>
            dsimp only
            obtain ⟨hlen_lv, hpo, hpos⟩ := hlv lv₁ lv₂ h1 h2
            by_cases hp : p = pos
            · subst hp
              cases hr1 : lv₁[p]? with
              | none =>
                cases hr2 : lv₂[p]? with
                | none => rfl
                | some _ =>
                  have := List.getElem?_eq_none_iff.mp hr1
                  have := (List.getElem?_eq_some_iff.mp hr2).1
                  omega
              | some r₁ =>
                cases hr2 : lv₂[p]? with
                | none =>
                  have := (List.getElem?_eq_some_iff.mp hr1).1
                  have := List.getElem?_eq_none_iff.mp hr2
                  omega
                | some r₂ =>
                  dsimp only
                  exact (hpos r₁ r₂ hr1 hr2 c hpred).symm
            · rw [hpo p hp]
      · rw [hother l hl]

private theorem gpoStackAgreePred_snoc (S : Stack α) (pos : Nat)
    (pred : Nat → Nat → String → Bool) (lv₁ lv₂ : Level α)
    (hlen : lv₁.length = lv₂.length)
    (hother : ∀ p, p ≠ pos → lv₁[p]? = lv₂[p]?)
    (hpos : ∀ r₁ r₂, lv₁[pos]? = some r₁ → lv₂[pos]? = some r₂ →
      ∀ c, pred S.length pos c = true → r₁ c = r₂ c) :
    (if S.length + 1 = S.length then S ++ [lv₁] = S ++ [lv₂] ∧ (S ++ [lv₁]).length = S.length
     else S.length + 1 > S.length ∧ gpoStackAgreePred S.length pos pred 0 (S ++ [lv₁]) (S ++ [lv₂])) := by
  have hne : S.length + 1 ≠ S.length := by omega
  simp only [hne, ↓reduceIte]
  refine ⟨by omega, by simp, by simp, ?_, ?_⟩
  · intro l hl
    by_cases hlt : l < S.length
    · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  · intro a b h1 h2
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at h1 h2
    cases h1; cases h2
    exact ⟨hlen, hother, hpos⟩

private theorem gpoElideDerivedAtPos_sound (db : Tables α) (S : Stack α) (pos : Nat) (q : Select) :
    evalSelect db S (gpoElideDerivedAtPos S.length pos q) = evalSelect db S q := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk d items froms filter grp ord off lim =>
    simp only [gpoElideDerivedAtPos]
    split
    · rename_i hplain
      cases hget : froms[pos]? with
      | none => rfl
      | some f =>
        cases f with
        | leftJoin _ _ => rfl
        | item it =>
          cases it with
          | derived inner =>
            cases inner with
            | unionAll _ _ _ => rfl
            | mk idist innerItems innerFroms innerFilter innerGrp innerOrd innerOff innerLim =>
              cases idist with
              | true => rfl
              | false =>
                cases innerOrd with
                | cons _ _ => rfl
                | nil =>
                  dsimp only
                  split
                  · rename_i hcond
                    rcases (Bool.and_eq_true _ _).mp hcond with ⟨hcond1, hpost⟩
                    rcases (Bool.and_eq_true _ _).mp hcond1 with ⟨hcond2, hgrp⟩
                    rcases (Bool.and_eq_true _ _).mp hcond2 with ⟨hcond3, hfilter⟩
                    rcases (Bool.and_eq_true _ _).mp hcond3 with ⟨hcond4, hitems⟩
                    rcases (Bool.and_eq_true _ _).mp hcond4 with ⟨_, hnd_b⟩
                    have hnd : (innerItems.map Prod.snd).Nodup := of_decide_eq_true hnd_b
                    let post := froms.drop (pos + 1)
                    let pre := froms.take pos
                    let dropped := (innerItems.filter fun p =>
                      gpoIsPathArrayExpr p.1 && gpoColUnreferenced S.length pos p.2 items filter grp post).map Prod.snd
                    let pred : Nat → Nat → String → Bool := fun l p c =>
                      if l == S.length && p == pos then !dropped.contains c else true
                    have hpos_lt : pos < froms.length := (List.getElem?_eq_some_iff.mp hget).1
                    have hpre_len : pre.length = pos := by simp [pre, Nat.min_eq_left (Nat.le_of_lt hpos_lt)]
                    have hfroms_eq : froms = pre ++ [.item (.derived (.mk false innerItems innerFroms innerFilter innerGrp [] innerOff innerLim))] ++ post := by
                      have h1 : froms = froms.take pos ++ froms.drop pos := (List.take_append_drop pos froms).symm
                      have h2 : froms.drop pos = froms[pos] :: froms.drop (pos + 1) := List.drop_eq_getElem_cons hpos_lt
                      have h3 : froms[pos] = .item (.derived (.mk false innerItems innerFroms innerFilter innerGrp [] innerOff innerLim)) := by
                        have := List.getElem?_eq_getElem hpos_lt
                        rw [hget] at this
                        exact (Option.some.inj this).symm
                      rw [h1, h2, h3]
                      simp [pre, post]
                    let Rlv : Level α → Level α → Prop := fun a b =>
                      a.length = b.length ∧
                      (∀ p, p ≠ pos → a[p]? = b[p]?) ∧
                      (∀ r₁ r₂, a[pos]? = some r₁ → b[pos]? = some r₂ →
                        ∀ c, (!dropped.contains c) = true → r₁ c = r₂ c)
                    have hinner_f2 : Forall2 (fun r₁ r₂ : Row α => ∀ c, (!dropped.contains c) = true → r₁ c = r₂ c)
                        ((evalSelect db S (.mk false (innerItems.filter fun p => !dropped.contains p.2)
                          innerFroms innerFilter innerGrp [] innerOff innerLim)).map lookupCell)
                        ((evalSelect db S (.mk false innerItems
                          innerFroms innerFilter innerGrp [] innerOff innerLim)).map lookupCell) :=
                      gpoEvalSelect_filter_items_forall2 db S innerItems innerFroms innerFilter innerGrp
                        innerOff innerLim (fun p => !dropped.contains p.2) hnd
                        (fun c => !dropped.contains c) (fun _ _ _ h => h)
                    -- Evaluate `pre`, then the derived item, then `post`
                    have hmid_f2 : ∀ lv ∈ evalFroms db S pre [[]],
                        Forall2 Rlv
                          ((evalItem db S lv (.derived (.mk false (innerItems.filter fun p => !dropped.contains p.2)
                            innerFroms innerFilter innerGrp [] innerOff innerLim))).map fun r => lv ++ [r])
                          ((evalItem db S lv (.derived (.mk false innerItems
                            innerFroms innerFilter innerGrp [] innerOff innerLim))).map fun r => lv ++ [r]) := by
                      intro lv hlv
                      have hlv_len : lv.length = pos := by
                        have hw := evalFroms_width_eq db S pre 0 [[]] (fun x hx => by simp at hx; subst hx; rfl) lv hlv
                        rw [Nat.zero_add, gpoWidth_of_plain (gpoAllPlainItems_take pos hplain), hpre_len] at hw
                        exact hw
                      simp only [evalItem]
                      clear hlv
                      generalize hinner_f2 = hf2
                      revert hf2
                      generalize ((evalSelect db S (.mk false (innerItems.filter fun p => !dropped.contains p.2)
                        innerFroms innerFilter innerGrp [] innerOff innerLim)).map lookupCell) = l₁
                      generalize ((evalSelect db S (.mk false innerItems
                        innerFroms innerFilter innerGrp [] innerOff innerLim)).map lookupCell) = l₂
                      intro hf2
                      induction hf2 with
                      | nil => exact .nil
                      | cons hr _ ih =>
                        refine .cons ⟨by simp, ?_, ?_⟩ ih
                        · intro p hp
                          by_cases hlt : p < lv.length
                          · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
                          · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
                            cases hd : p - lv.length with
                            | zero => omega
                            | succ _ => simp
                        · intro r₁ r₂ h1 h2
                          rw [List.getElem?_append_right (by omega), hlv_len, Nat.sub_self, List.getElem?_cons_zero] at h1 h2
                          cases h1; cases h2
                          exact hr
                    -- Step through `post`
                    have hpost_step : ∀ (fs : List From), gpoAllPlainItems fs = true →
                        fromsAllCols (some S.length) pred S.length fs = true →
                        ∀ acc₁ acc₂, Forall2 Rlv acc₁ acc₂ →
                          (∀ a ∈ acc₁, pos < a.length) →
                          Forall2 Rlv (evalFroms db S fs acc₁) (evalFroms db S fs acc₂) := by
                      intro fs
                      induction fs with
                      | nil => intro _ _ _ _ hacc _; exact hacc
                      | cons f rest ih =>
                        cases f with
                        | leftJoin _ _ => intro h; simp [gpoAllPlainItems] at h
                        | item fit =>
                          intro hfp hfc acc₁ acc₂ hacc hlen_acc
                          simp only [gpoAllPlainItems] at hfp
                          simp only [fromsAllCols, Bool.and_eq_true] at hfc
                          simp only [evalFroms]
                          apply ih hfp hfc.2
                          · clear ih
                            induction hacc with
                            | nil => exact .nil
                            | @cons a b as bs hrel _ ih2 =>
                              simp only [List.flatMap_cons]
                              apply Forall2.append
                              · have hitem_eq : evalItem db S a fit = evalItem db S b fit := by
                                  have hspec := evalItem_mapCols (gpoStackAgreePred_spec db S.length pos pred)
                                    (by simp)
                                    (gpoStackAgreePred_snoc S pos pred a b hrel.1 hrel.2.1 (fun r₁ r₂ hr1 hr2 c hc => by
                                      simp only [pred, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hc
                                      exact hrel.2.2 r₁ r₂ hr1 hr2 c hc))
                                    fit hfc.1
                                  rw [Item.mapCols_id] at hspec
                                  exact hspec.symm
                                rw [hitem_eq]
                                apply Forall2.of_map
                                intro r _
                                refine ⟨by simp [hrel.1], ?_, ?_⟩
                                · intro p hp
                                  by_cases hlt : p < a.length
                                  · rw [List.getElem?_append_left hlt, List.getElem?_append_left (by omega)]
                                    exact hrel.2.1 p hp
                                  · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hrel.1]
                                · intro r₁ r₂ h1 h2
                                  have hlt : pos < a.length := hlen_acc a (List.mem_cons_self ..)
                                  rw [List.getElem?_append_left hlt] at h1
                                  rw [List.getElem?_append_left (by omega)] at h2
                                  exact hrel.2.2 r₁ r₂ h1 h2
                              · exact ih2 (fun x hx => hlen_acc x (List.mem_cons_of_mem _ hx))
                          · intro a ha
                            obtain ⟨x, hx, hax⟩ := List.mem_flatMap.mp ha
                            obtain ⟨r, _, rfl⟩ := List.mem_map.mp hax
                            have := hlen_acc x hx; simp; omega
                    -- Combine `pre`, mid, `post`
                    have hfroms_f2 : Forall2 Rlv
                        (evalFroms db S (pre ++ [.item (.derived (.mk false (innerItems.filter fun p => !dropped.contains p.2)
                          innerFroms innerFilter innerGrp [] innerOff innerLim))] ++ post) [[]])
                        (evalFroms db S froms [[]]) := by
                      have haux : Forall2 Rlv
                          (evalFroms db S (pre ++ [.item (.derived (.mk false (innerItems.filter fun p => !dropped.contains p.2)
                            innerFroms innerFilter innerGrp [] innerOff innerLim))] ++ post) [[]])
                          (evalFroms db S (pre ++ [.item (.derived (.mk false innerItems
                            innerFroms innerFilter innerGrp [] innerOff innerLim))] ++ post) [[]]) := by
                        rw [evalFroms_append, evalFroms_append, evalFroms_append, evalFroms_append]
                        simp only [evalFroms]
                        apply hpost_step post (gpoAllPlainItems_drop (pos + 1) hplain) hpost
                        · exact Forall2.flatMap_same (fun lv hlv => hmid_f2 lv hlv)
                        · intro a ha
                          obtain ⟨lv, hlv, ha'⟩ := List.mem_flatMap.mp ha
                          obtain ⟨r, _, rfl⟩ := List.mem_map.mp ha'
                          have hw := evalFroms_width_eq db S pre 0 [[]] (fun x hx => by simp at hx; subst hx; rfl) lv hlv
                          rw [Nat.zero_add, gpoWidth_of_plain (gpoAllPlainItems_take pos hplain), hpre_len] at hw
                          simp [hw]
                      rw [← hfroms_eq] at haux
                      exact haux
                    -- Show `filter`, `groupBy`, `items` all agree under `Rlv`
                    have hfilt_eq : ∀ a b, Rlv a b → holdsAll db (S ++ [a]) filter = holdsAll db (S ++ [b]) filter := by
                      intro a b hrel
                      rw [holdsAll_eq_evalValues, holdsAll_eq_evalValues]
                      have h := evalValues_mapCols (gpoStackAgreePred_spec db S.length pos pred)
                        (gpoStackAgreePred_snoc S pos pred a b hrel.1 hrel.2.1 (fun r₁ r₂ hr1 hr2 c hc => by
                          simp only [pred, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hc
                          exact hrel.2.2 r₁ r₂ hr1 hr2 c hc))
                        .nil filter hfilter
                      rw [exprsMapCols_id] at h
                      rw [h]
                    have hkept_f2 : Forall2 Rlv
                        ((evalFroms db S (pre ++ [.item (.derived (.mk false (innerItems.filter fun p => !dropped.contains p.2)
                          innerFroms innerFilter innerGrp [] innerOff innerLim))] ++ post) [[]]).filter
                          fun lv => holdsAll db (S ++ [lv]) filter)
                        ((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter) :=
                      Forall2.filter hfilt_eq hfroms_f2
                    have hitems_eq : ∀ a b ga gb, Rlv a b → Forall2 Rlv ga gb →
                        evalItems db (S ++ [a]) ga items = evalItems db (S ++ [b]) gb items := by
                      intro a b ga gb hrel hg
                      have hg' : Forall2 (fun x y => if S.length + 1 = S.length then (S ++ [a]).dropLast ++ [x] = (S ++ [b]).dropLast ++ [y] ∧ ((S ++ [a]).dropLast ++ [x]).length = S.length
                          else S.length + 1 > S.length ∧ gpoStackAgreePred S.length pos pred 0 ((S ++ [a]).dropLast ++ [x]) ((S ++ [b]).dropLast ++ [y])) ga gb :=
                        gpoForall2_imp (fun x y hr => by
                          simpa only [gpoDropLast_append_singleton] using
                            gpoStackAgreePred_snoc S pos pred x y hr.1 hr.2.1 (fun r₁ r₂ hr1 hr2 c hc => by
                              simp only [pred, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hc
                              exact hr.2.2 r₁ r₂ hr1 hr2 c hc)) hg
                      have h := evalItems_mapCols (gpoStackAgreePred_spec db S.length pos pred)
                        (gpoStackAgreePred_snoc S pos pred a b hrel.1 hrel.2.1 (fun r₁ r₂ hr1 hr2 c hc => by
                          simp only [pred, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hc
                          exact hrel.2.2 r₁ r₂ hr1 hr2 c hc))
                        hg' items hitems
                      rw [itemsMapCols_id] at h
                      exact h.symm
                    cases grp with
                    | none =>
                      simp only [evalSelect]
                      have hout_eq :
                          List.map (fun p : Level α × List (Level α) => evalItems db (S ++ [p.1]) p.2 items)
                            (((evalFroms db S (pre ++ [.item (.derived (.mk false (innerItems.filter fun p => !dropped.contains p.2)
                                innerFroms innerFilter innerGrp [] innerOff innerLim))] ++ post) [[]]).filter
                                fun lv => holdsAll db (S ++ [lv]) filter).map fun lv => (lv, [lv])) =
                          List.map (fun p : Level α × List (Level α) => evalItems db (S ++ [p.1]) p.2 items)
                            (((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter).map fun lv => (lv, [lv])) := by
                        rw [List.map_map, List.map_map]
                        exact Forall2.map_eq (fun a b hr => hitems_eq a b [a] [b] hr (.cons hr .nil)) hkept_f2
                      simp only [pre, post, dropped] at hout_eq
                      rw [hout_eq]
                    | some ks =>
                      cases ks with
                      | nil =>
                        simp only [evalSelect]
                        have hout_eq :
                            List.map (fun p : Level α × List (Level α) => evalItems db (S ++ [p.1]) p.2 items)
                              [(((evalFroms db S (pre ++ [.item (.derived (.mk false (innerItems.filter fun p => !dropped.contains p.2)
                                  innerFroms innerFilter innerGrp [] innerOff innerLim))] ++ post) [[]]).filter
                                  fun lv => holdsAll db (S ++ [lv]) filter).headD [],
                                  (evalFroms db S (pre ++ [.item (.derived (.mk false (innerItems.filter fun p => !dropped.contains p.2)
                                  innerFroms innerFilter innerGrp [] innerOff innerLim))] ++ post) [[]]).filter
                                  fun lv => holdsAll db (S ++ [lv]) filter)] =
                            List.map (fun p : Level α × List (Level α) => evalItems db (S ++ [p.1]) p.2 items)
                              [(((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter).headD [],
                                  (evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter)] := by
                          generalize hkept_f2 = hkf
                          revert hkf
                          generalize ((evalFroms db S (pre ++ [.item (.derived (.mk false (innerItems.filter fun p => !dropped.contains p.2)
                              innerFroms innerFilter innerGrp [] innerOff innerLim))] ++ post) [[]]).filter
                              fun lv => holdsAll db (S ++ [lv]) filter) = k₁
                          generalize ((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter) = k₂
                          intro hkf
                          cases hkf with
                          | nil => rfl
                          | cons hr hrest =>
                            simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, List.headD_cons]
                            exact hitems_eq _ _ _ _ hr (.cons hr hrest)
                        simp only [pre, post, dropped] at hout_eq
                        rw [hout_eq]
                      | cons k ks' =>
                        simp only [evalSelect]
                        have hout_eq :
                            List.map (fun p : Level α × List (Level α) => evalItems db (S ++ [p.1]) p.2 items)
                              ((groupBy (fun lv => evalKeys db (S ++ [lv]) (k :: ks'))
                                  ((evalFroms db S (pre ++ [.item (.derived (.mk false (innerItems.filter fun p => !dropped.contains p.2)
                                  innerFroms innerFilter innerGrp [] innerOff innerLim))] ++ post) [[]]).filter
                                  fun lv => holdsAll db (S ++ [lv]) filter)).map fun g => (g.headD [], g)) =
                            List.map (fun p : Level α × List (Level α) => evalItems db (S ++ [p.1]) p.2 items)
                              ((groupBy (fun lv => evalKeys db (S ++ [lv]) (k :: ks'))
                                  ((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter)).map fun g => (g.headD [], g)) := by
                          simp only [optExprsAllCols] at hgrp
                          have hkey_eq : ∀ a b, Rlv a b → evalKeys db (S ++ [a]) (k :: ks') = evalKeys db (S ++ [b]) (k :: ks') := by
                            intro a b hr
                            rw [evalKeys_eq_evalValues, evalKeys_eq_evalValues]
                            have h := evalValues_mapCols (gpoStackAgreePred_spec db S.length pos pred)
                              (gpoStackAgreePred_snoc S pos pred a b hr.1 hr.2.1 (fun r₁ r₂ hr1 hr2 c hc => by
                                simp only [pred, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hc
                                exact hr.2.2 r₁ r₂ hr1 hr2 c hc))
                              .nil (k :: ks') hgrp
                            rw [exprsMapCols_id] at h
                            exact h.symm
                          have hg_f2 := Forall2.groupBy_eq hkept_f2 hkey_eq
                          rw [List.map_map, List.map_map]
                          apply Forall2.map_eq _ hg_f2
                          intro g1 g2 hg
                          cases hg with
                          | nil => rfl
                          | cons hr hrest => exact hitems_eq _ _ _ _ hr (.cons hr hrest)
                        simp only [pre, post, dropped] at hout_eq
                        rw [hout_eq]
                  · rfl
          | _ => rfl
    · rfl

private theorem gpoElideAllPositions_sound (db : Tables α) (S : Stack α) :
    ∀ (ps : List Nat) (q : Select),
      evalSelect db S (gpoElideAllPositions S.length ps q) = evalSelect db S q
  | [], _ => rfl
  | pos :: rest, q => by
    simp only [gpoElideAllPositions]
    rw [gpoElideAllPositions_sound db S rest, gpoElideDerivedAtPos_sound]

private theorem gpoIsEmpty_single (db : Tables α) (S : Stack α) (items : List (Expr × String))
    (it : Item) (filter : List Expr) (lim : Option Nat) (hlim : lim ≠ some 0) :
    (evalSelect db S (.mk false items [.item it] filter none [] 0 lim)).isEmpty =
    !(evalItem db S [] it).any (fun r => holdsAll db (S ++ [[r]]) filter) := by
  cases lim with
  | none =>
    apply Bool.eq_iff_iff.mpr
    simp only [evalSelect, evalFroms, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.nil_append, Bool.false_eq_true, ↓reduceIte, orderRows_nil, window, List.drop_zero,
      List.isEmpty_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff,
      Bool.not_eq_true', List.any_eq_false, List.mem_map]
    constructor
    · intro h r hr
      exact h [r] ⟨r, hr, rfl⟩
    · intro hall lv hlv hf
      obtain ⟨r, hr, rfl⟩ := hlv
      exact (hall r hr) hf
  | some n =>
    cases n with
    | zero => exact absurd rfl hlim
    | succ _ =>
      apply Bool.eq_iff_iff.mpr
      simp only [evalSelect, evalFroms, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.nil_append, Bool.false_eq_true, ↓reduceIte, orderRows_nil, window, List.drop_zero,
        List.isEmpty_iff, List.take_eq_nil_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff,
        Bool.not_eq_true', List.any_eq_false, List.mem_map]
      constructor
      · rintro (h | h)
        · exact absurd h (by omega)
        · intro r hr
          exact h [r] ⟨r, hr, rfl⟩
      · intro hall
        right
        intro lv hlv hf
        obtain ⟨r, hr, rfl⟩ := hlv
        exact (hall r hr) hf

private theorem gpoHoldsAll_agree_cols (db : Tables α) (S : Stack α) (allowed : List String)
    (filter : List Expr)
    (hfilter : exprsAllCols (some S.length) (onlyColsPred S.length 0 allowed) (S.length + 1) filter = true)
    (r₁ r₂ : Row α) (hr : ∀ c ∈ allowed, r₁ c = r₂ c) :
    holdsAll db (S ++ [[r₁]]) filter = holdsAll db (S ++ [[r₂]]) filter := by
  have hlv : LevelAgreeAt 0 allowed [r₁] [r₂] :=
    ⟨rfl, fun p hp => by cases p with | zero => exact absurd rfl hp | succ _ => rfl,
     fun r h => by simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; exact ⟨r₂, rfl, hr⟩⟩
  rw [holdsAll_eq_evalValues, holdsAll_eq_evalValues]
  have heq := evalValues_mapCols (stackAgreeAt_spec db S.length 0 allowed)
    (stackAgreeAt_snoc S hlv) .nil filter hfilter
  rw [exprsMapCols_id] at heq
  rw [heq]

private theorem gpoEvalItems_agree_cols (db : Tables α) (S : Stack α) (allowed : List String)
    (items : List (Expr × String))
    (hitems : itemsAllCols (some S.length) (onlyColsPred S.length 0 allowed) (S.length + 1) items = true)
    (r₁ r₂ : Row α) (hr : ∀ c ∈ allowed, r₁ c = r₂ c) :
    evalItems db (S ++ [[r₁]]) [[r₁]] items = evalItems db (S ++ [[r₂]]) [[r₂]] items := by
  have hlv : LevelAgreeAt 0 allowed [r₁] [r₂] :=
    ⟨rfl, fun p hp => by cases p with | zero => exact absurd rfl hp | succ _ => rfl,
     fun r h => by simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; exact ⟨r₂, rfl, hr⟩⟩
  have hsnoc := stackAgreeAt_snoc S hlv
  have hsnoc' : StackAgreeAt S.length 0 allowed (S.length + 1)
      ((S ++ [[r₁]]).dropLast ++ [[r₁]]) ((S ++ [[r₂]]).dropLast ++ [[r₂]]) := by
    simpa only [gpoDropLast_append_singleton] using hsnoc
  have heq := evalItems_mapCols (stackAgreeAt_spec db S.length 0 allowed)
    hsnoc (.cons hsnoc' .nil) items hitems
  rw [itemsMapCols_id] at heq
  exact heq.symm

private theorem gpoPathMatElideExistsSub_isEmpty (db : Tables α) (S : Stack α) (q : Select) :
    (evalSelect db S (gpoPathMatElideExistsSub S.length q)).isEmpty = (evalSelect db S q).isEmpty := by
  unfold gpoPathMatElideExistsSub
  split
  · rename_i d items innerItems et near far tt tk sk innerFilter outerFilter ord off lim
    dsimp only
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq] at hcond
      obtain ⟨⟨⟨⟨⟨rfl, hlim⟩, hnd⟩, hinnerF⟩, hkeptI⟩, houterF⟩ := hcond
      let allowedInner : List String := tk.map ("t." ++ ·)
      let keepFn : (Expr × String) → Bool := fun p =>
        !exprsAllCols (some S.length) (fun l pos c => !(l == S.length && pos == 0 && c == p.2)) (S.length + 1) outerFilter
      let keptItems := innerItems.filter keepFn
      let keptNames := keptItems.map Prod.snd
      let innerOrig := Select.mk false innerItems [.item (.minDepthReach et near far tt tk sk)] innerFilter none [] 0 none
      let innerNew := Select.mk false keptItems [.item (.reach et near far tt tk sk)] innerFilter none [] 0 none
      rw [← evalSelect_isEmpty_simplifyExistsSub db S
        (.mk d items [.item (.derived innerOrig)] outerFilter none ord 0 lim)]
      let lim' := if ([From.item (.derived innerOrig)]).any From.isRecursive then some 1 else none
      have hsimp : simplifyExistsSub (.mk d items [.item (.derived innerOrig)] outerFilter none ord 0 lim) =
          .mk false items [.item (.derived innerOrig)] outerFilter none [] 0 lim' := by
        cases lim with
        | none => rfl
        | some n => cases n with | zero => exact absurd rfl hlim | succ _ => rfl
      have hlim'_ne : lim' ≠ some 0 := by
        simp only [lim']
        split <;> decide
      rw [hsimp, gpoIsEmpty_single db S _ _ _ (some 1) (by decide), gpoIsEmpty_single db S _ _ _ lim' hlim'_ne]
      congr 1
      simp only [evalItem, innerOrig, innerNew, evalSelect, evalFroms, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.nil_append, Bool.false_eq_true, ↓reduceIte,
        orderRows_nil, window, List.drop_zero, List.map_map]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_map, List.mem_filter, Function.comp_apply]
      have hmin_reach : ∀ r, r ∈ evalMinDepthReach (db et) (db tt) near far tk (evalValues db (S ++ [[]]) [] sk) →
          ∃ r' ∈ evalReach (db et) (db tt) near far tk (evalValues db (S ++ [[]]) [] sk),
            ∀ c ∈ allowedInner, r c = r' c := by
        intro r hr
        unfold evalMinDepthReach at hr
        split at hr
        · cases hr
        · rename_i hsrc
          obtain ⟨⟨k, dep⟩, hmem, rfl⟩ := List.mem_map.mp hr
          have hk_in : k ∈ (minDepthFromN (db et) (db tt) near far tk _ (db et).length).map Prod.fst :=
            List.mem_map.mpr ⟨(k, dep), hmem, rfl⟩
          have hk_reach := (minDepthFromN_keys_mem_iff_reachFromN (db et) (db tt) near far tk _ (db et).length k).mp hk_in
          refine ⟨reachRow tk k, ?_, ?_⟩
          · unfold evalReach; rw [if_neg hsrc]; exact List.mem_map.mpr ⟨k, hk_reach, rfl⟩
          · intro c hc
            obtain ⟨c', _, rfl⟩ := List.mem_map.mp hc
            simp [minDepthReachRow, gpoTAppend_ne_depth]
      have hreach_min : ∀ r', r' ∈ evalReach (db et) (db tt) near far tk (evalValues db (S ++ [[]]) [] sk) →
          ∃ r ∈ evalMinDepthReach (db et) (db tt) near far tk (evalValues db (S ++ [[]]) [] sk),
            ∀ c ∈ allowedInner, r c = r' c := by
        intro r' hr'
        unfold evalReach at hr'
        split at hr'
        · cases hr'
        · rename_i hsrc
          obtain ⟨k, hk_reach, rfl⟩ := List.mem_map.mp hr'
          have hk_in := (minDepthFromN_keys_mem_iff_reachFromN (db et) (db tt) near far tk _ (db et).length k).mpr hk_reach
          obtain ⟨⟨k', dep⟩, hmem, hk_eq⟩ := List.mem_map.mp hk_in
          simp only at hk_eq; subst hk_eq
          refine ⟨minDepthReachRow tk (k', dep), ?_, ?_⟩
          · unfold evalMinDepthReach; rw [if_neg hsrc]; exact List.mem_map.mpr ⟨(k', dep), hmem, rfl⟩
          · intro c hc
            obtain ⟨c', _, rfl⟩ := List.mem_map.mp hc
            simp [minDepthReachRow, gpoTAppend_ne_depth]
      have hcell_agree : ∀ r₁ r₂, (∀ c ∈ allowedInner, r₁ c = r₂ c) →
          holdsAll db (S ++ [[lookupCell (evalItems db (S ++ [[r₂]]) [[r₂]] keptItems)]]) outerFilter =
          holdsAll db (S ++ [[lookupCell (evalItems db (S ++ [[r₁]]) [[r₁]] innerItems)]]) outerFilter := by
        intro r₁ r₂ hag
        have heq1 : evalItems db (S ++ [[r₂]]) [[r₂]] keptItems = evalItems db (S ++ [[r₁]]) [[r₁]] keptItems :=
          (gpoEvalItems_agree_cols db S allowedInner keptItems hkeptI r₁ r₂ hag).symm
        rw [heq1]
        apply gpoHoldsAll_agree_cols db S keptNames outerFilter houterF
        intro c hc
        have hkeep_c : ∀ e, (e, c) ∈ innerItems → keepFn (e, c) = true := by
          intro e he
          obtain ⟨p, hp, hpc⟩ := List.mem_map.mp hc
          have hp_f := List.mem_filter.mp hp
          have hpeq : p = (e, c) := by
            have hunique : ∀ {xs : List (Expr × String)}, (xs.map Prod.snd).Nodup →
                ∀ {p₁ p₂ : Expr × String}, p₁ ∈ xs → p₂ ∈ xs → p₁.2 = p₂.2 → p₁ = p₂ := by
              intro xs
              induction xs with
              | nil => intro _ _ _ h; cases h
              | cons x rest ih =>
                intro hnd' p₁ p₂ h1 h2 heq2
                simp only [List.map_cons, List.nodup_cons] at hnd'
                rcases List.mem_cons.mp h1 with rfl | h1' <;>
                rcases List.mem_cons.mp h2 with rfl | h2'
                · rfl
                · exact absurd (heq2 ▸ List.mem_map.mpr ⟨p₂, h2', rfl⟩) hnd'.1
                · exact absurd (heq2.symm ▸ List.mem_map.mpr ⟨p₁, h1', rfl⟩) hnd'.1
                · exact ih hnd'.2 h1' h2' heq2
            exact hunique hnd hp_f.1 he hpc
          rw [← hpeq]; exact hp_f.2
        exact gpoLookupCell_filter_nodup db (S ++ [[r₁]]) [[r₁]] keepFn hnd hkeep_c
      constructor
      · rintro ⟨row, ⟨lv, ⟨⟨r', hr', rfl⟩, hif⟩, rfl⟩, hof⟩
        obtain ⟨r, hr, hag⟩ := hreach_min r' hr'
        refine ⟨lookupCell (evalItems db (S ++ [[r]]) [[r]] innerItems),
          ⟨[r], ⟨⟨r, hr, rfl⟩, ?_⟩, rfl⟩, ?_⟩
        · rw [gpoHoldsAll_agree_cols db S allowedInner innerFilter hinnerF r r' hag]; exact hif
        · rw [← hcell_agree r r' hag]; exact hof
      · rintro ⟨row, ⟨lv, ⟨⟨r, hr, rfl⟩, hif⟩, rfl⟩, hof⟩
        obtain ⟨r', hr', hag⟩ := hmin_reach r hr
        refine ⟨lookupCell (evalItems db (S ++ [[r']]) [[r']] keptItems),
          ⟨[r'], ⟨⟨r', hr', rfl⟩, ?_⟩, rfl⟩, ?_⟩
        · rw [← gpoHoldsAll_agree_cols db S allowedInner innerFilter hinnerF r r' hag]; exact hif
        · rw [hcell_agree r r' hag]; exact hof
    · rfl
  · rename_i d items et near far tt tk sk filter ord off lim
    exact evalSelect_minDepthToReachSub_isEmpty db S
      (.mk d items [.item (.minDepthReach et near far tt tk sk)] filter none ord off lim)
  · rfl

private theorem gpoPathMatElideExpr_sound (db : Tables α) (S : Stack α) :
    ∀ e : Expr, evalExpr db S [] (gpoPathMatElideExpr S.length e) = evalExpr db S [] e
  | .exists q => by simp only [gpoPathMatElideExpr, evalExpr, gpoPathMatElideExistsSub_isEmpty]
  | .and a b => by
    simp only [gpoPathMatElideExpr, evalExpr, gpoPathMatElideExpr_sound db S a,
      gpoPathMatElideExpr_sound db S b]
  | .or a b => by
    simp only [gpoPathMatElideExpr, evalExpr, gpoPathMatElideExpr_sound db S a,
      gpoPathMatElideExpr_sound db S b]
  | .not a => by simp only [gpoPathMatElideExpr, evalExpr, gpoPathMatElideExpr_sound db S a]
  | .col .. | .lit _ | .cmp .. | .arith .. | .isNull _ | .isNotNull _
  | .caseWhen .. | .size _ | .abs _ | .strPred .. | .fn .. | .countStar
  | .agg .. | .sub _ | .array _ => rfl

private theorem gpoHoldsAll_pathMatElide (db : Tables α) (S : Stack α) :
    ∀ fs : List Expr, holdsAll db S (fs.map (gpoPathMatElideExpr S.length)) = holdsAll db S fs
  | [] => rfl
  | f :: rest => by
    simp only [List.map_cons, holdsAll, gpoPathMatElideExpr_sound, gpoHoldsAll_pathMatElide db S rest]

private theorem gpoPathMatElideSelect_sound (db : Tables α) (S : Stack α) :
    ∀ q : Select, evalSelect db S (gpoPathMatElideSelect S.length q) = evalSelect db S q
  | .mk d items froms filter grp ord off lim => by
    simp only [gpoPathMatElideSelect]
    rw [gpoElideAllPositions_sound]
    have hfilt : (evalFroms db S froms [[]]).filter
          (fun lv => holdsAll db (S ++ [lv]) (filter.map (gpoPathMatElideExpr (S.length + 1)))) =
        (evalFroms db S froms [[]]).filter (fun lv => holdsAll db (S ++ [lv]) filter) := by
      congr 1; funext lv
      have hlen : S.length + 1 = (S ++ [lv]).length := by simp
      rw [hlen, gpoHoldsAll_pathMatElide]
    cases grp with
    | none => simp only [evalSelect, hfilt]
    | some gs =>
      cases gs with
      | nil => simp only [evalSelect, hfilt]
      | cons _ _ => simp only [evalSelect, hfilt]
  | .unionAll _ _ _ => rfl

/-- **Soundness of `pathMatElide`**: eliding unreferenced path-materialization array columns
from derived tables and lowering unused-depth/path `EXISTS` over `minDepthReach` to `reach`
preserves `evalQuery db` identically on every database (unconditionally!). -/
theorem pathMatElide_sound (db : Tables α) (q : Query) :
    evalQuery db (pathMatElide q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl)
    (fun S q => gpoPathMatElideSelect_sound db S q) [] q

end PathMatElideSound
end PathMatElide

/-! ## Pass 3: `graph.shortest-fixed-length` (`shortestFixedLengthToJoin` & `shortestFixedLengthOneHop`) -/

section ShortestFixedLength

/-- Find a fixed-length equality `_depth = lo` (or `lo = _depth`) for a `minDepthReach`
at some position `pos` of `froms` (when all `froms` are plain `.item`s). -/
private def gpoFindFixedDepthBound (lvl : Nat) (froms : List From) (filter : List Expr) :
    Option (Nat × GraphIR.Lit) :=
  if !gpoAllPlainItems froms then none
  else
    filter.findSome? fun e =>
      match gpoMatchColLitEq lvl e with
      | some (pos, "_depth", v) =>
        match froms[pos]? with
        | some (.item (.minDepthReach ..)) => some (pos, v)
        | _ => none
      | _ => none

/-- Substitute `.col lvl pos "_depth"` with `.lit v` inside `items` and `grp`. -/
private def gpoSubstDepthCol (lvl pos : Nat) (v : GraphIR.Lit) : Nat → Nat → String → Expr :=
  fun l p c => if l == lvl && p == pos && c == "_depth" then .lit v else .col l p c

private def gpoShortestFixedSelect (lvl : Nat) : Select → Select
  | .mk d items froms filter grp ord off lim =>
    let filter' := filter.map (minDepthToReachExpr (lvl + 1))
    match grp with
    | some [] => .mk d items froms filter' grp ord off lim
    | _ =>
      match gpoFindFixedDepthBound lvl froms filter' with
      | some (pos, v) =>
        let f := gpoSubstDepthCol lvl pos v
        let items' := itemsMapCols (some lvl) f (lvl + 1) items
        let grp' := grp.map (exprsMapCols (some lvl) f (lvl + 1))
        .mk d items' froms filter' grp' ord off lim
      | none =>
        .mk d items froms filter' grp ord off lim
  | q => q

/-- **`graph.shortest-fixed-length` (`shortestFixedLengthToJoin`)**:
When `Item.minDepthReach` has an exact fixed-length equality bound `_depth = lo` in
`WHERE`, replaces all downstream `"_depth"` reads in `SELECT` and `GROUP BY` with the
constant literal `lo`; and inside `EXISTS` where `"_depth"` is unused, lowers
`Item.minDepthReach` directly to `Item.reach`. -/
def shortestFixedLengthToJoin (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) gpoShortestFixedSelect 0

theorem shortestFixedLengthToJoin_outputNames (q : Query) :
    (shortestFixedLengthToJoin q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ (fun lvl s => by
    cases s with
    | unionAll _ _ _ => rfl
    | mk d items froms filter grp ord off lim =>
      simp only [gpoShortestFixedSelect]
      cases grp with
      | none =>
        cases gpoFindFixedDepthBound lvl froms (filter.map (minDepthToReachExpr (lvl + 1))) with
        | none => rfl
        | some p => simp [Select.outputNames, itemsMapCols_names]
      | some ks =>
        cases ks with
        | nil => rfl
        | cons _ _ =>
          cases gpoFindFixedDepthBound lvl froms (filter.map (minDepthToReachExpr (lvl + 1))) with
          | none => rfl
          | some p => simp [Select.outputNames, itemsMapCols_names]) 0 q

/-- Pairwise equality predicates `aᵢ = bᵢ` for two lists of expressions. -/
private def gpoZipEqExprs : List Expr → List Expr → List Expr
  | [], _ | _, [] => []
  | a :: as, b :: bs => .cmp .eq a b :: gpoZipEqExprs as bs

/-- Rewrite a `SELECT` over `Item.minDepthReach` constrained by `_depth = 1` (`lo = hi = 1`)
into a direct 1-hop `SELECT DISTINCT` edge+target join with constant depth `1`. -/
private def gpoShortestOneHopSelect (lvl : Nat) : Select → Select
  | q@(.mk d items [.item (.minDepthReach et near far tt tk sk)] filter grp ord off lim) =>
    let hasDepthOne := filter.any fun e =>
      match gpoMatchColLitEq lvl e with
      | some (0, "_depth", .int 1) => true
      | _ => false
    let allowedCols := "_depth" :: tk.map ("t." ++ ·)
    if hasDepthOne && !sk.isEmpty && sk.length == near.length &&
        !tk.isEmpty && far.length == tk.length && decide tk.Nodup &&
        exprsAllCols none (fun l _ _ => l < lvl) (lvl + 1) sk &&
        itemsAllCols (some lvl) (onlyColsPred lvl 0 allowedCols) (lvl + 1) items &&
        exprsAllCols (some lvl) (onlyColsPred lvl 0 allowedCols) (lvl + 1) filter &&
        optExprsAllCols (some lvl) (onlyColsPred lvl 0 allowedCols) (lvl + 1) grp then
      let innerItems := tk.map fun c => (.col lvl 1 c, "t." ++ c)
      let innerFilter :=
        gpoZipEqExprs sk (near.map fun c => .col lvl 0 c) ++
        gpoZipEqExprs (far.map fun c => .col lvl 0 c) (tk.map fun c => .col lvl 1 c)
      let inner := Select.mk true innerItems [.item (.table et), .item (.table tt)]
        innerFilter none [] 0 none
      let f := gpoSubstDepthCol lvl 0 (.int 1)
      let items' := itemsMapCols (some lvl) f (lvl + 1) items
      let filter' := exprsMapCols (some lvl) f (lvl + 1) filter
      let grp' := grp.map (exprsMapCols (some lvl) f (lvl + 1))
      .mk d items' [.item (.derived inner)] filter' grp' ord off lim
    else q
  | q => q

/-- **1-hop fixed-length shortest path to direct join** (`lo = hi = 1`):
eliminates `Item.minDepthReach` completely into a direct 1-hop `SELECT DISTINCT` join
over `(edgeTable, targetTable)` with constant depth `1`. -/
def shortestFixedLengthOneHop (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) gpoShortestOneHopSelect 0

theorem shortestFixedLengthOneHop_outputNames (q : Query) :
    (shortestFixedLengthOneHop q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ (fun lvl s => by
    cases s with
    | unionAll _ _ _ => rfl
    | mk d items froms filter grp ord off lim =>
      cases froms with
      | nil => rfl
      | cons f rest =>
        cases rest with
        | cons _ _ => simp [gpoShortestOneHopSelect]
        | nil =>
          cases f with
          | leftJoin _ _ => rfl
          | item it =>
            cases it with
            | minDepthReach _ _ _ _ _ _ =>
              simp only [gpoShortestOneHopSelect]
              split
              · simp [Select.outputNames, itemsMapCols_names]
              · rfl
            | _ => rfl) 0 q

section ShortestFixedLengthSound
variable {α : Type} [Scalar α] [DecidableEq α]

private def gpoDepthConstRel (lvl pos : Nat) (v : GraphIR.Lit) (d : Nat) (S₁ S₂ : Stack α) : Prop :=
  S₁ = S₂ ∧ d > lvl ∧ lvl < S₁.length ∧ lookupCol S₁ lvl pos "_depth" = Scalar.ofLit v

private theorem gpoDepthConstSpec (db : Tables α) (lvl pos : Nat) (v : GraphIR.Lit) :
    MapColsSpec db (some lvl) (fun _ _ _ => true) (gpoSubstDepthCol lvl pos v)
      (gpoDepthConstRel lvl pos v) where
  push d S₁ S₂ lv h _ := by
    obtain ⟨rfl, hgt, hlt, hval⟩ := h
    have hnd : nextDepth (some lvl) d = d + 1 := rfl
    rw [hnd]
    refine ⟨rfl, by omega, by simp; omega, ?_⟩
    unfold lookupCol
    rw [List.getElem?_append_left hlt]
    exact hval
  onStop d _ _ h hst := by
    obtain ⟨_, hgt, _, _⟩ := h
    have hd : lvl = d := by simpa using hst
    omega
  onCol _ S₁ S₂ _ _ l p c h _ _ := by
    obtain ⟨rfl, _, _, hval⟩ := h
    simp only [gpoSubstDepthCol]
    split
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hc
      simp only [evalExpr]
      exact hval.symm
    · rfl

private theorem gpoHoldsAll_mem_eq_lit (db : Tables α) (S : Stack α) (lv : Level α)
    (filter : List Expr) (pos : Nat) (v : GraphIR.Lit)
    (hmem : ∃ e ∈ filter, gpoMatchColLitEq S.length e = some (pos, "_depth", v))
    (hhold : holdsAll db (S ++ [lv]) filter = true) :
    lookupCol (S ++ [lv]) S.length pos "_depth" = Scalar.ofLit v := by
  obtain ⟨e, he, hmatch⟩ := hmem
  rw [holdsAll_all] at hhold
  have htrue := List.all_eq_true.mp hhold e he
  cases e with
  | cmp op a b =>
    cases op with
    | eq =>
      cases a with
      | col l p c =>
        cases b with
        | lit w =>
          simp only [gpoMatchColLitEq] at hmatch
          split at hmatch
          · rename_i hl
            simp only [beq_iff_eq] at hl; subst hl
            cases hmatch
            simp only [evalExpr] at htrue
            obtain ⟨x, hx1, hx2⟩ := (isTrue_cmpCell_eq_iff _ _).mp htrue
            rw [hx1, hx2]
          · cases hmatch
        | _ => simp [gpoMatchColLitEq] at hmatch
      | lit w =>
        cases b with
        | col l p c =>
          simp only [gpoMatchColLitEq] at hmatch
          split at hmatch
          · rename_i hl
            simp only [beq_iff_eq] at hl; subst hl
            cases hmatch
            simp only [evalExpr] at htrue
            obtain ⟨x, hx1, hx2⟩ := (isTrue_cmpCell_eq_iff _ _).mp htrue
            rw [hx2, hx1]
          · cases hmatch
        | _ => simp [gpoMatchColLitEq] at hmatch
      | _ => simp [gpoMatchColLitEq] at hmatch
    | _ => simp [gpoMatchColLitEq] at hmatch
  | _ => simp [gpoMatchColLitEq] at hmatch

mutual
private theorem gpoAllCols_true_expr (stop : Option Nat) (d : Nat) :
    ∀ e : Expr, e.allCols stop (fun _ _ _ => true) d = true
  | .col _ _ _ | .lit _ | .countStar => rfl
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b => by
    simp [Expr.allCols, gpoAllCols_true_expr stop d a, gpoAllCols_true_expr stop d b]
  | .not a | .isNull a | .isNotNull a | .size a | .abs a | .agg _ a => by
    simp [Expr.allCols, gpoAllCols_true_expr stop d a]
  | .caseWhen arms e => by
    simp [Expr.allCols, gpoAllCols_true_arms stop d arms, gpoAllCols_true_expr stop d e]
  | .fn _ xs | .array xs => by
    simp [Expr.allCols, gpoAllCols_true_exprs stop d xs]
  | .exists q | .sub q => by
    simp only [Expr.allCols]
    exact gpoAllCols_true_select stop d q

private theorem gpoAllCols_true_exprs (stop : Option Nat) (d : Nat) :
    ∀ es : List Expr, exprsAllCols stop (fun _ _ _ => true) d es = true
  | [] => rfl
  | e :: es => by
    simp [exprsAllCols, gpoAllCols_true_expr stop d e, gpoAllCols_true_exprs stop d es]

private theorem gpoAllCols_true_arms (stop : Option Nat) (d : Nat) :
    ∀ arms : List (Expr × Expr), armsAllCols stop (fun _ _ _ => true) d arms = true
  | [] => rfl
  | (c, v) :: rest => by
    simp [armsAllCols, gpoAllCols_true_expr stop d c, gpoAllCols_true_expr stop d v,
      gpoAllCols_true_arms stop d rest]

private theorem gpoAllCols_true_exprLists (stop : Option Nat) (d : Nat) :
    ∀ xs : List (List Expr), exprListsAllCols stop (fun _ _ _ => true) d xs = true
  | [] => rfl
  | x :: xs => by
    simp [exprListsAllCols, gpoAllCols_true_exprs stop d x, gpoAllCols_true_exprLists stop d xs]

private theorem gpoAllCols_true_namedExprs (stop : Option Nat) (d : Nat) :
    ∀ xs : List (String × Expr), namedExprsAllCols stop (fun _ _ _ => true) d xs = true
  | [] => rfl
  | (_, e) :: xs => by
    simp [namedExprsAllCols, gpoAllCols_true_expr stop d e, gpoAllCols_true_namedExprs stop d xs]

private theorem gpoAllCols_true_keyFilters (stop : Option Nat) (d : Nat) :
    ∀ xs : List (Nat × Expr), keyFiltersAllCols stop (fun _ _ _ => true) d xs = true
  | [] => rfl
  | (_, e) :: xs => by
    simp [keyFiltersAllCols, gpoAllCols_true_expr stop d e, gpoAllCols_true_keyFilters stop d xs]

private theorem gpoAllCols_true_items (stop : Option Nat) (d : Nat) :
    ∀ xs : List (Expr × String), itemsAllCols stop (fun _ _ _ => true) d xs = true
  | [] => rfl
  | (e, _) :: xs => by
    simp [itemsAllCols, gpoAllCols_true_expr stop d e, gpoAllCols_true_items stop d xs]

private theorem gpoAllCols_true_item (stop : Option Nat) (d : Nat) :
    ∀ i : Item, i.allCols stop (fun _ _ _ => true) d = true
  | .table _ | .windowAgg .. => rfl
  | .unnest e => by simp [Item.allCols, gpoAllCols_true_expr stop (nextDepth stop d) e]
  | .derived q => by
    simp [Item.allCols, gpoAllCols_true_select stop d q]
  | .lateral q => by
    simp only [Item.allCols]
    exact gpoAllCols_true_select stop (nextDepth stop d) q
  | .recTrail _ _ _ _ _ _ _ _ sk sc prior kf => by
    simp [Item.allCols, gpoAllCols_true_exprs stop (nextDepth stop d) sk,
      gpoAllCols_true_namedExprs stop (nextDepth stop d) sc,
      gpoAllCols_true_exprLists stop (nextDepth stop d) prior,
      gpoAllCols_true_keyFilters stop (nextDepth stop d) kf]
  | .magicRecTrail seed _ _ _ _ _ _ _ _ kf => by
    simp [Item.allCols, gpoAllCols_true_keyFilters stop d kf, gpoAllCols_true_select stop d seed]
  | .reach _ _ _ _ _ sk | .minDepthReach _ _ _ _ _ sk => by
    simp [Item.allCols, gpoAllCols_true_exprs stop (nextDepth stop d) sk]

private theorem gpoAllCols_true_itemList (stop : Option Nat) (d : Nat) :
    ∀ is : List Item, itemListAllCols stop (fun _ _ _ => true) d is = true
  | [] => rfl
  | i :: is => by
    simp [itemListAllCols, gpoAllCols_true_item stop d i, gpoAllCols_true_itemList stop d is]

private theorem gpoAllCols_true_froms (stop : Option Nat) (d : Nat) :
    ∀ fs : List From, fromsAllCols stop (fun _ _ _ => true) d fs = true
  | [] => rfl
  | .item i :: fs => by
    simp [fromsAllCols, gpoAllCols_true_item stop d i, gpoAllCols_true_froms stop d fs]
  | .leftJoin is on :: fs => by
    simp [fromsAllCols, gpoAllCols_true_itemList stop d is,
      gpoAllCols_true_expr stop (nextDepth stop d) on, gpoAllCols_true_froms stop d fs]

private theorem gpoAllCols_true_opt (stop : Option Nat) (d : Nat) :
    ∀ o : Option (List Expr), optExprsAllCols stop (fun _ _ _ => true) d o = true
  | none => rfl
  | some es => gpoAllCols_true_exprs stop d es

private theorem gpoAllCols_true_select (stop : Option Nat) (d : Nat) :
    ∀ s : Select, s.allCols stop (fun _ _ _ => true) d = true
  | .mk _ items froms filter grp _ _ _ => by
    simp [Select.allCols, gpoAllCols_true_items stop (nextDepth stop d) items,
      gpoAllCols_true_froms stop d froms, gpoAllCols_true_exprs stop (nextDepth stop d) filter,
      gpoAllCols_true_opt stop (nextDepth stop d) grp]
  | .unionAll _ a b => by
    simp [Select.allCols, gpoAllCols_true_select stop d a, gpoAllCols_true_select stop d b]
end

private theorem gpoShortestFixedSelect_sound (db : Tables α) (S : Stack α) (q : Select) :
    evalSelect db S (gpoShortestFixedSelect S.length q) = evalSelect db S q := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk d items froms filter grp ord off lim =>
    have hfilt_min : (evalFroms db S froms [[]]).filter
          (fun lv => holdsAll db (S ++ [lv]) (filter.map (minDepthToReachExpr (S.length + 1)))) =
        (evalFroms db S froms [[]]).filter (fun lv => holdsAll db (S ++ [lv]) filter) := by
      apply List.filter_congr
      intro lv _
      have hlen : S.length + 1 = (S ++ [lv]).length := by simp
      rw [hlen]
      induction filter with
      | nil => rfl
      | cons f rest ih =>
        simp only [List.map_cons, holdsAll, evalExpr_minDepthToReachExpr, ih]
    simp only [gpoShortestFixedSelect]
    let filter' := filter.map (minDepthToReachExpr (S.length + 1))
    have hcases : ∀ (hgrp_ne : grp ≠ some []),
        evalSelect db S (match gpoFindFixedDepthBound S.length froms filter' with
          | some (pos, v) =>
            let f := gpoSubstDepthCol S.length pos v
            .mk d (itemsMapCols (some S.length) f (S.length + 1) items) froms filter'
              (grp.map (exprsMapCols (some S.length) f (S.length + 1))) ord off lim
          | none => .mk d items froms filter' grp ord off lim) =
        evalSelect db S (.mk d items froms filter grp ord off lim) := by
      intro hgrp_ne
      cases hfind : gpoFindFixedDepthBound S.length froms filter' with
      | none =>
        cases grp with
        | none => simp only [evalSelect, filter', hfilt_min]
        | some gs =>
          cases gs with
          | nil => simp only [evalSelect, filter', hfilt_min]
          | cons _ _ => simp only [evalSelect, filter', hfilt_min]
      | some pv =>
        obtain ⟨pos, v⟩ := pv
        have hmem_eq : ∃ e ∈ filter', gpoMatchColLitEq S.length e = some (pos, "_depth", v) := by
          unfold gpoFindFixedDepthBound at hfind
          split at hfind
          · cases hfind
          · obtain ⟨e, he, hres⟩ := findSome?_some hfind
            cases hm : gpoMatchColLitEq S.length e with
            | none => rw [hm] at hres; cases hres
            | some t =>
              rw [hm] at hres
              obtain ⟨p', c', v'⟩ := t
              by_cases hc : c' = "_depth"
              · subst hc
                change (match froms[p']? with
                  | some (.item (.minDepthReach ..)) => some (p', v')
                  | _ => none) = some (pos, v) at hres
                cases hf : froms[p']? with
                | none => rw [hf] at hres; cases hres
                | some fr =>
                  rw [hf] at hres
                  cases fr with
                  | leftJoin _ _ => cases hres
                  | item it =>
                    cases it with
                    | minDepthReach _ _ _ _ _ _ =>
                      cases hres
                      exact ⟨e, he, hm⟩
                    | _ => cases hres
              · split at hres
                · rename_i heq; cases heq; exact absurd rfl hc
                · cases hres
        let kept := (evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter'
        have hkept_eq : kept = (evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter :=
          hfilt_min
        have hkept_val : ∀ lv ∈ kept, lookupCol (S ++ [lv]) S.length pos "_depth" = Scalar.ofLit v := by
          intro lv hlv
          exact gpoHoldsAll_mem_eq_lit db S lv filter' pos v hmem_eq (List.mem_filter.mp hlv).2
        have hrel : ∀ lv ∈ kept,
            gpoDepthConstRel S.length pos v (S.length + 1) (S ++ [lv]) (S ++ [lv]) :=
          fun lv hlv => ⟨rfl, by omega, by simp, hkept_val lv hlv⟩
        have hitems_eq : ∀ lv ∈ kept, ∀ g : List (Level α), (∀ x ∈ g, x ∈ kept) →
            evalItems db (S ++ [lv]) g (itemsMapCols (some S.length) (gpoSubstDepthCol S.length pos v) (S.length + 1) items) =
            evalItems db (S ++ [lv]) g items := by
          intro lv hlv g hg
          exact evalItems_mapCols (gpoDepthConstSpec db S.length pos v) (hrel lv hlv)
            (Forall2.refl_of_mem g fun x hx => by
              simpa only [gpoDropLast_append_singleton] using hrel x (hg x hx))
            items (gpoAllCols_true_items _ _ items)
        have hout :
            List.map (fun p : Level α × List (Level α) =>
                evalItems db (S ++ [p.1]) p.2 (itemsMapCols (some S.length) (gpoSubstDepthCol S.length pos v) (S.length + 1) items))
              (match grp.map (exprsMapCols (some S.length) (gpoSubstDepthCol S.length pos v) (S.length + 1)) with
                | none => kept.map fun lv => (lv, [lv])
                | some [] => [(kept.headD [], kept)]
                | some ks => (groupBy (fun lv => evalKeys db (S ++ [lv]) ks) kept).map fun g => (g.headD [], g)) =
            List.map (fun p : Level α × List (Level α) => evalItems db (S ++ [p.1]) p.2 items)
              (match grp with
                | none => kept.map fun lv => (lv, [lv])
                | some [] => [(kept.headD [], kept)]
                | some ks => (groupBy (fun lv => evalKeys db (S ++ [lv]) ks) kept).map fun g => (g.headD [], g)) := by
          cases grp with
          | none =>
            simp only [Option.map, List.map_map]
            apply List.map_congr_left
            intro lv hlv
            exact hitems_eq lv hlv [lv] (fun x hx => by simp at hx; subst hx; exact hlv)
          | some ks =>
            cases ks with
            | nil => exact absurd rfl hgrp_ne
            | cons k ks' =>
              simp only [Option.map, exprsMapCols]
              have hgb_eq : groupBy (fun lv => evalKeys db (S ++ [lv])
                    (k.mapCols (some S.length) (gpoSubstDepthCol S.length pos v) (S.length + 1) ::
                     exprsMapCols (some S.length) (gpoSubstDepthCol S.length pos v) (S.length + 1) ks')) kept =
                  groupBy (fun lv => evalKeys db (S ++ [lv]) (k :: ks')) kept := by
                have hkeq : ∀ lv ∈ kept,
                    evalKeys db (S ++ [lv]) (exprsMapCols (some S.length) (gpoSubstDepthCol S.length pos v) (S.length + 1) (k :: ks')) =
                    evalKeys db (S ++ [lv]) (k :: ks') := by
                  intro lv hlv
                  rw [evalKeys_eq_evalValues, evalKeys_eq_evalValues]
                  exact evalValues_mapCols (gpoDepthConstSpec db S.length pos v) (hrel lv hlv) .nil
                    (k :: ks') (gpoAllCols_true_exprs _ _ (k :: ks'))
                have haux : ∀ (n : Nat) (l : List (Level α)), l.length ≤ n → (∀ lv ∈ l, lv ∈ kept) →
                    groupBy (fun lv => evalKeys db (S ++ [lv])
                      (exprsMapCols (some S.length) (gpoSubstDepthCol S.length pos v) (S.length + 1) (k :: ks'))) l =
                    groupBy (fun lv => evalKeys db (S ++ [lv]) (k :: ks')) l := by
                  intro n
                  induction n with
                  | zero =>
                    intro l hlen _
                    cases l with
                    | nil => simp [groupBy]
                    | cons _ _ => simp at hlen
                  | succ n ih =>
                    intro l hlen hsub
                    cases l with
                    | nil => simp [groupBy]
                    | cons x xs =>
                      have hx : x ∈ kept := hsub x (List.mem_cons_self ..)
                      have hf1 : xs.filter (fun y => decide (evalKeys db (S ++ [y])
                            (exprsMapCols (some S.length) (gpoSubstDepthCol S.length pos v) (S.length + 1) (k :: ks')) =
                            evalKeys db (S ++ [x])
                            (exprsMapCols (some S.length) (gpoSubstDepthCol S.length pos v) (S.length + 1) (k :: ks')))) =
                          xs.filter (fun y => decide (evalKeys db (S ++ [y]) (k :: ks') = evalKeys db (S ++ [x]) (k :: ks'))) := by
                        apply List.filter_congr
                        intro y hy
                        rw [hkeq y (hsub y (List.mem_cons_of_mem _ hy)), hkeq x hx]
                      have hf2 : xs.filter (fun y => !decide (evalKeys db (S ++ [y])
                            (exprsMapCols (some S.length) (gpoSubstDepthCol S.length pos v) (S.length + 1) (k :: ks')) =
                            evalKeys db (S ++ [x])
                            (exprsMapCols (some S.length) (gpoSubstDepthCol S.length pos v) (S.length + 1) (k :: ks')))) =
                          xs.filter (fun y => !decide (evalKeys db (S ++ [y]) (k :: ks') = evalKeys db (S ++ [x]) (k :: ks'))) := by
                        apply List.filter_congr
                        intro y hy
                        rw [hkeq y (hsub y (List.mem_cons_of_mem _ hy)), hkeq x hx]
                      rw [groupBy, groupBy, hf1, hf2]
                      congr 1
                      exact ih _ (Nat.le_trans (List.length_filter_le _ _) (by simp at hlen; omega))
                        (fun y hy => hsub y (List.mem_cons_of_mem _ (List.mem_filter.mp hy).1))
                exact haux kept.length kept (Nat.le_refl _) (fun _ h => h)
              rw [hgb_eq, List.map_map, List.map_map]
              apply List.map_congr_left
              intro g hg
              have hmem_g : ∀ x ∈ g, x ∈ kept := by
                have haux : ∀ (n : Nat) (l : List (Level α)) (g : List (Level α)),
                    l.length ≤ n →
                    g ∈ groupBy (fun lv => evalKeys db (S ++ [lv]) (k :: ks')) l → ∀ x ∈ g, x ∈ l := by
                  intro n
                  induction n with
                  | zero =>
                    intro l g hlen hg
                    cases l with
                    | nil => simp [groupBy] at hg
                    | cons _ _ => simp at hlen
                  | succ n ih =>
                    intro l g hlen hg
                    cases l with
                    | nil => simp [groupBy] at hg
                    | cons x xs =>
                      rw [groupBy, List.mem_cons] at hg
                      rcases hg with rfl | hg
                      · intro y hy
                        rcases List.mem_cons.mp hy with rfl | hy
                        · exact List.mem_cons_self ..
                        · exact List.mem_cons_of_mem _ (List.mem_filter.mp hy).1
                      · intro y hy
                        have := ih _ g (Nat.le_trans (List.length_filter_le _ _) (by simp at hlen; omega)) hg y hy
                        exact List.mem_cons_of_mem _ (List.mem_filter.mp this).1
                exact haux kept.length kept g (Nat.le_refl _) hg
              have hne_g : g ≠ [] := by
                have haux : ∀ (n : Nat) (l : List (Level α)) (g : List (Level α)),
                    l.length ≤ n →
                    g ∈ groupBy (fun lv => evalKeys db (S ++ [lv]) (k :: ks')) l → g ≠ [] := by
                  intro n
                  induction n with
                  | zero =>
                    intro l g hlen hg
                    cases l with
                    | nil => simp [groupBy] at hg
                    | cons _ _ => simp at hlen
                  | succ n ih =>
                    intro l g hlen hg
                    cases l with
                    | nil => simp [groupBy] at hg
                    | cons x xs =>
                      rw [groupBy, List.mem_cons] at hg
                      rcases hg with rfl | hg
                      · exact List.cons_ne_nil _ _
                      · exact ih _ g (Nat.le_trans (List.length_filter_le _ _) (by simp at hlen; omega)) hg
                exact haux kept.length kept g (Nat.le_refl _) hg
              cases hg_cases : g with
              | nil => exact absurd hg_cases hne_g
              | cons lv0 rest =>
                have hlv0 : lv0 ∈ kept := hmem_g lv0 (by rw [hg_cases]; exact List.mem_cons_self ..)
                exact hitems_eq lv0 hlv0 (lv0 :: rest) (fun x hx => hmem_g x (by rw [hg_cases]; exact hx))
        simp only [kept] at hout hkept_eq
        cases grp with
        | none =>
          simp only [Option.map] at hout
          simp only [evalSelect, Option.map]
          rw [hout, hkept_eq]
        | some ks =>
          cases ks with
          | nil => exact absurd rfl hgrp_ne
          | cons k ks' =>
            simp only [Option.map, exprsMapCols] at hout
            simp only [evalSelect, Option.map, exprsMapCols]
            rw [hout, hkept_eq]
    cases grp with
    | none => exact hcases (by simp)
    | some ks =>
      cases ks with
      | nil => simp only [evalSelect, hfilt_min]
      | cons _ _ => exact hcases (by simp)

/-- **Soundness of `shortestFixedLengthToJoin`** (unconditional!):
rewriting fixed-length `_depth` reads to constants and unused-depth `EXISTS` over
`Item.minDepthReach` to `Item.reach` preserves `evalQuery db` identically on every database. -/
theorem shortestFixedLengthToJoin_sound (db : Tables α) (q : Query) :
    evalQuery db (shortestFixedLengthToJoin q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl)
    (fun S q => gpoShortestFixedSelect_sound db S q) [] q

end ShortestFixedLengthSound
end ShortestFixedLength

/-! ## Pass 4: `graph.qpp-boundary-predicates` (`qppBoundaryPredCopy`) -/

section QppBoundaryPredCopy

/-- Copy literal equality predicates `n.col = lit` across join equalities `r.col = n.col`
onto variable-length graph items `r` (`reach` / `recTrail` / `magicRecTrail` / `minDepthReach`). -/
private def gpoCopiedBoundaryPreds (lvl : Nat) (froms : List From) (filter : List Expr) : List Expr :=
  if !gpoAllPlainItems froms then []
  else
    let litEqs := filter.filterMap (gpoMatchColLitEq lvl)
    let colEqs := filter.filterMap (gpoMatchColColEq lvl)
    let isVarPos (p : Nat) : Bool :=
      match froms[p]? with
      | some (.item it) => gpoIsVarLenItem it
      | _ => false
    let cands := colEqs.flatMap fun (p1, c1, p2, c2) =>
      let fromLeft :=
        if isVarPos p1 then
          litEqs.filterMap fun (np, nc, v) =>
            if np == p2 && nc == c2 then some (Expr.cmp .eq (.col lvl p1 c1) (.lit v)) else none
        else []
      let fromRight :=
        if isVarPos p2 then
          litEqs.filterMap fun (np, nc, v) =>
            if np == p1 && nc == c1 then some (Expr.cmp .eq (.col lvl p2 c2) (.lit v)) else none
        else []
      fromLeft ++ fromRight
    cands.filter fun e => !filter.any (gpoExprEq e)

/-- Seed `srcKey` expressions `.col lvl nPos nc` directly with `.lit v` when `nPos < rPos`
and `filter` contains `(.col lvl nPos nc) = (.lit v)`. -/
private def gpoSeedExpr (lvl rPos : Nat) (litEqs : List (Nat × String × GraphIR.Lit)) : Expr → Expr
  | .col l p c =>
    if l == lvl && p < rPos then
      match litEqs.find? (fun t => t.1 == p && t.2.1 == c) with
      | some (_, _, v) => .lit v
      | none => .col l p c
    else .col l p c
  | e => e

private def gpoSeedItem (lvl rPos : Nat) (litEqs : List (Nat × String × GraphIR.Lit)) : Item → Item
  | .reach et near far tt tk sk => .reach et near far tt tk (sk.map (gpoSeedExpr lvl rPos litEqs))
  | .minDepthReach et near far tt tk sk =>
    .minDepthReach et near far tt tk (sk.map (gpoSeedExpr lvl rPos litEqs))
  | .recTrail et near far eid tt tk tc minD sk sc prior kf =>
    .recTrail et near far eid tt tk tc minD (sk.map (gpoSeedExpr lvl rPos litEqs)) sc prior kf
  | it => it

private def gpoSeedFroms (lvl : Nat) (litEqs : List (Nat × String × GraphIR.Lit)) :
    Nat → List From → List From
  | _, [] => []
  | pos, .item it :: rest =>
    .item (gpoSeedItem lvl pos litEqs it) :: gpoSeedFroms lvl litEqs (pos + 1) rest
  | pos, .leftJoin is on :: rest =>
    .leftJoin is on :: gpoSeedFroms lvl litEqs (pos + is.length) rest

private def gpoQppBoundarySelect (lvl : Nat) : Select → Select
  | .mk d items froms filter grp ord off lim =>
    let copied := gpoCopiedBoundaryPreds lvl froms filter
    let filter' := filter ++ copied
    let froms' :=
      if gpoAllPlainItems froms then
        gpoSeedFroms lvl (filter'.filterMap (gpoMatchColLitEq lvl)) 0 froms
      else froms
    .mk d items froms' filter' grp ord off lim
  | q => q

/-- **`graph.qpp-boundary-predicates` (`qppBoundaryPredCopy`)**:
Copies single-node equality predicates `a.id = lit` across boundary joins `r.col = a.id`
onto variable-length graph items `r` (`reach` / `recTrail` / `magicRecTrail` / `minDepthReach`)
and seeds `srcKey` directly with `lit` when `srcKey` references `a.id`. -/
def qppBoundaryPredCopy (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) gpoQppBoundarySelect 0

theorem qppBoundaryPredCopy_outputNames (q : Query) :
    (qppBoundaryPredCopy q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ (fun _ s => by cases s <;> rfl) 0 q

section QppBoundaryPredCopySound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem gpoMatchColLitEq_holds (db : Tables α) (S : Stack α) (lv : Level α)
    (e : Expr) (p : Nat) (c : String) (v : GraphIR.Lit)
    (hm : gpoMatchColLitEq S.length e = some (p, c, v))
    (ht : isTrue (evalExpr db (S ++ [lv]) [] e) = true) :
    ∃ x, lookupCol (S ++ [lv]) S.length p c = some x ∧ Scalar.ofLit v = some x := by
  cases e with
  | cmp op a b =>
    cases op with
    | eq =>
      cases a with
      | col l1 p1 c1 =>
        cases b with
        | lit w =>
          simp only [gpoMatchColLitEq] at hm
          split at hm
          · rename_i hl; simp only [beq_iff_eq] at hl; subst hl; cases hm
            exact (isTrue_cmpCell_eq_iff _ _).mp ht
          · cases hm
        | _ => simp [gpoMatchColLitEq] at hm
      | lit w =>
        cases b with
        | col l2 p2 c2 =>
          simp only [gpoMatchColLitEq] at hm
          split at hm
          · rename_i hl; simp only [beq_iff_eq] at hl; subst hl; cases hm
            obtain ⟨x, hx1, hx2⟩ := (isTrue_cmpCell_eq_iff _ _).mp ht
            exact ⟨x, hx2, hx1⟩
          · cases hm
        | _ => simp [gpoMatchColLitEq] at hm
      | _ => simp [gpoMatchColLitEq] at hm
    | _ => simp [gpoMatchColLitEq] at hm
  | _ => simp [gpoMatchColLitEq] at hm

private theorem gpoMatchColColEq_holds (db : Tables α) (S : Stack α) (lv : Level α)
    (e : Expr) (p1 : Nat) (c1 : String) (p2 : Nat) (c2 : String)
    (hm : gpoMatchColColEq S.length e = some (p1, c1, p2, c2))
    (ht : isTrue (evalExpr db (S ++ [lv]) [] e) = true) :
    ∃ x, lookupCol (S ++ [lv]) S.length p1 c1 = some x ∧
         lookupCol (S ++ [lv]) S.length p2 c2 = some x := by
  cases e with
  | cmp op a b =>
    cases op with
    | eq =>
      cases a with
      | col l1 pa ca =>
        cases b with
        | col l2 pb cb =>
          simp only [gpoMatchColColEq] at hm
          split at hm
          · rename_i hl
            simp only [Bool.and_eq_true, beq_iff_eq] at hl
            obtain ⟨rfl, rfl⟩ := hl
            cases hm
            exact (isTrue_cmpCell_eq_iff _ _).mp ht
          · cases hm
        | _ => simp [gpoMatchColColEq] at hm
      | _ => simp [gpoMatchColColEq] at hm
    | _ => simp [gpoMatchColColEq] at hm
  | _ => simp [gpoMatchColColEq] at hm

private theorem gpoHoldsAll_copied_eq (db : Tables α) (S : Stack α) (lv : Level α)
    (froms : List From) (filter : List Expr) :
    holdsAll db (S ++ [lv]) (filter ++ gpoCopiedBoundaryPreds S.length froms filter) =
    holdsAll db (S ++ [lv]) filter := by
  rw [holdsAll_append]
  cases hf : holdsAll db (S ++ [lv]) filter with
  | false => rfl
  | true =>
    simp only [Bool.true_and]
    rw [holdsAll_all, List.all_eq_true]
    intro e he
    unfold gpoCopiedBoundaryPreds at he
    split at he
    · cases he
    · have hmem := (List.mem_filter.mp he).1
      rw [List.mem_flatMap] at hmem
      obtain ⟨⟨p1, c1, p2, c2⟩, hceq, hcand⟩ := hmem
      rw [List.mem_filterMap] at hceq
      obtain ⟨ec, hec_mem, hec_match⟩ := hceq
      have hec_true : isTrue (evalExpr db (S ++ [lv]) [] ec) = true := by
        rw [holdsAll_all] at hf; exact List.all_eq_true.mp hf ec hec_mem
      obtain ⟨xc, hxc1, hxc2⟩ := gpoMatchColColEq_holds db S lv ec p1 c1 p2 c2 hec_match hec_true
      rw [List.mem_append] at hcand
      rcases hcand with hl | hr
      · split at hl
        · rw [List.mem_filterMap] at hl
          obtain ⟨⟨np, nc, v⟩, hleq, hres⟩ := hl
          by_cases hnp : np = p2 ∧ nc = c2
          · obtain ⟨rfl, rfl⟩ := hnp
            simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, Option.some.injEq] at hres
            subst hres
            rw [List.mem_filterMap] at hleq
            obtain ⟨el, hel_mem, hel_match⟩ := hleq
            have hel_true : isTrue (evalExpr db (S ++ [lv]) [] el) = true := by
              rw [holdsAll_all] at hf; exact List.all_eq_true.mp hf el hel_mem
            obtain ⟨xl, hxl1, hxl2⟩ := gpoMatchColLitEq_holds db S lv el np nc v hel_match hel_true
            have hxeq : xc = xl := Option.some.inj (hxc2.symm.trans hxl1)
            subst hxeq
            simp only [evalExpr]
            exact (isTrue_cmpCell_eq_iff _ _).mpr ⟨xc, hxc1, hxl2⟩
          · have hf' : (np == p2 && nc == c2) = false := by
              cases h1 : (np == p2) <;> cases h2 : (nc == c2) <;> simp_all
            simp [hf'] at hres
        · cases hl
      · split at hr
        · rw [List.mem_filterMap] at hr
          obtain ⟨⟨np, nc, v⟩, hleq, hres⟩ := hr
          by_cases hnp : np = p1 ∧ nc = c1
          · obtain ⟨rfl, rfl⟩ := hnp
            simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, Option.some.injEq] at hres
            subst hres
            rw [List.mem_filterMap] at hleq
            obtain ⟨el, hel_mem, hel_match⟩ := hleq
            have hel_true : isTrue (evalExpr db (S ++ [lv]) [] el) = true := by
              rw [holdsAll_all] at hf; exact List.all_eq_true.mp hf el hel_mem
            obtain ⟨xl, hxl1, hxl2⟩ := gpoMatchColLitEq_holds db S lv el np nc v hel_match hel_true
            have hxeq : xc = xl := Option.some.inj (hxc1.symm.trans hxl1)
            subst hxeq
            simp only [evalExpr]
            exact (isTrue_cmpCell_eq_iff _ _).mpr ⟨xc, hxc2, hxl2⟩
          · have hf' : (np == p1 && nc == c1) = false := by
              cases h1 : (np == p1) <;> cases h2 : (nc == c1) <;> simp_all
            simp [hf'] at hres
        · cases hr

/-- A prefix `lv` of length `pos` satisfies all literal equalities in `litEqs` whose
position is `< pos`. -/
private def gpoPrefixSatisfies (_db : Tables α) (S : Stack α)
    (litEqs : List (Nat × String × GraphIR.Lit)) (lv : Level α) : Prop :=
  ∀ t ∈ litEqs, t.1 < lv.length →
    lookupCol (S ++ [lv]) S.length t.1 t.2.1 = Scalar.ofLit t.2.2

private theorem gpoSeedExpr_eq (db : Tables α) (S : Stack α) (lv : Level α)
    (litEqs : List (Nat × String × GraphIR.Lit))
    (hsat : gpoPrefixSatisfies db S litEqs lv) (e : Expr) :
    evalExpr db (S ++ [lv]) [] (gpoSeedExpr S.length lv.length litEqs e) =
    evalExpr db (S ++ [lv]) [] e := by
  cases e with
  | col l p c =>
    simp only [gpoSeedExpr]
    split
    · rename_i hlp
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hlp
      obtain ⟨rfl, hp⟩ := hlp
      cases hf : litEqs.find? (fun t => t.1 == p && t.2.1 == c) with
      | none => rfl
      | some t =>
        have ht_mem := List.mem_of_find?_eq_some hf
        have ht_pred := List.find?_some hf
        simp only [Bool.and_eq_true, beq_iff_eq] at ht_pred
        obtain ⟨hp_eq, hc_eq⟩ := ht_pred
        have hval := hsat t ht_mem (by omega)
        rw [hp_eq, hc_eq] at hval
        simp only [evalExpr]
        exact hval.symm
    · rfl
  | _ => rfl

private theorem gpoSeedValues_eq (db : Tables α) (S : Stack α) (lv : Level α)
    (litEqs : List (Nat × String × GraphIR.Lit))
    (hsat : gpoPrefixSatisfies db S litEqs lv) :
    ∀ sk : List Expr,
      evalValues db (S ++ [lv]) [] (sk.map (gpoSeedExpr S.length lv.length litEqs)) =
      evalValues db (S ++ [lv]) [] sk
  | [] => rfl
  | e :: es => by
    simp only [List.map_cons, evalValues, gpoSeedExpr_eq db S lv litEqs hsat e,
      gpoSeedValues_eq db S lv litEqs hsat es]

private theorem gpoSeedItem_eq (db : Tables α) (S : Stack α) (lv : Level α)
    (litEqs : List (Nat × String × GraphIR.Lit))
    (hsat : gpoPrefixSatisfies db S litEqs lv) (it : Item) :
    evalItem db S lv (gpoSeedItem S.length lv.length litEqs it) = evalItem db S lv it := by
  cases it with
  | reach et near far tt tk sk =>
    simp only [gpoSeedItem, evalItem, gpoSeedValues_eq db S lv litEqs hsat sk]
  | minDepthReach et near far tt tk sk =>
    simp only [gpoSeedItem, evalItem, gpoSeedValues_eq db S lv litEqs hsat sk]
  | recTrail et near far eid tt tk tc minD sk sc prior kf =>
    simp only [gpoSeedItem, evalItem, gpoSeedValues_eq db S lv litEqs hsat sk]
  | _ => rfl

private theorem gpoFilter_evalFroms_seed (db : Tables α) (S : Stack α)
    (filter : List Expr) :
    ∀ (fs : List From) (pos : Nat) (acc : List (Level α)),
      gpoAllPlainItems fs = true →
      (∀ lv ∈ acc, lv.length = pos) →
      (evalFroms db S (gpoSeedFroms S.length (filter.filterMap (gpoMatchColLitEq S.length)) pos fs) acc).filter
        (fun lv => holdsAll db (S ++ [lv]) filter) =
      (evalFroms db S fs acc).filter (fun lv => holdsAll db (S ++ [lv]) filter)
  | [], _, acc, _, _ => rfl
  | .leftJoin _ _ :: _, _, _, h, _ => by simp [gpoAllPlainItems] at h
  | .item it :: rest, pos, acc, hplain, hlen => by
    simp only [gpoAllPlainItems] at hplain
    let litEqs := filter.filterMap (gpoMatchColLitEq S.length)
    simp only [gpoSeedFroms, evalFroms]
    rw [gpoFilter_evalFroms_seed db S filter rest (pos + 1) _ hplain (fun lv hlv => by
      obtain ⟨a, ha, hmem⟩ := List.mem_flatMap.mp hlv
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hmem
      simp [hlen a ha])]
    rw [evalFroms_flatMap, evalFroms_flatMap, List.filter_flatMap, List.filter_flatMap]
    rw [List.flatMap_assoc, List.flatMap_assoc]
    apply flatMap_congr'
    intro a ha
    have ha_len : a.length = pos := hlen a ha
    by_cases hsat : gpoPrefixSatisfies db S litEqs a
    · rw [← ha_len, gpoSeedItem_eq db S a litEqs hsat it]
    · have hbad : ∃ t ∈ litEqs, t.1 < a.length ∧ lookupCol (S ++ [a]) S.length t.1 t.2.1 ≠ Scalar.ofLit t.2.2 := by
        unfold gpoPrefixSatisfies at hsat
        exact Classical.byContradiction fun hne =>
          hsat fun t ht hlt => Classical.byContradiction fun hne2 => hne ⟨t, ht, hlt, hne2⟩
      obtain ⟨t, ht_mem, ht_lt, ht_ne⟩ := hbad
      have hkill : ∀ (rows : List (Row α)),
          ((rows.map fun row => a ++ [row]).flatMap fun lv =>
            (evalFroms db S rest [lv]).filter fun lv' => holdsAll db (S ++ [lv']) filter) = [] := by
        intro rows
        rw [List.flatMap_eq_nil_iff]
        intro lv hlv
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hlv
        rw [List.filter_eq_nil_iff]
        intro lv' hlv' hhold
        obtain ⟨ext, rfl, _⟩ := evalFroms_prefix db S rest (a ++ [r]) lv' hlv'
        obtain ⟨e, he_mem, he_match⟩ := List.mem_filterMap.mp ht_mem
        have he_true : isTrue (evalExpr db (S ++ [a ++ [r] ++ ext]) [] e) = true := by
          rw [holdsAll_all] at hhold; exact List.all_eq_true.mp hhold e he_mem
        obtain ⟨x, hx1, hx2⟩ := gpoMatchColLitEq_holds db S (a ++ [r] ++ ext) e t.1 t.2.1 t.2.2 he_match he_true
        have hlook : lookupCol (S ++ [a ++ [r] ++ ext]) S.length t.1 t.2.1 =
            lookupCol (S ++ [a]) S.length t.1 t.2.1 := by
          simp only [lookupCol, List.getElem?_append_right (Nat.le_refl S.length), Nat.sub_self,
            List.getElem?_cons_zero, List.append_assoc, List.getElem?_append_left ht_lt]
        rw [hlook] at hx1
        exact ht_ne (hx1.trans hx2.symm)
      rw [hkill, hkill]

private theorem gpoQppBoundarySelect_sound (db : Tables α) (S : Stack α) (q : Select) :
    evalSelect db S (gpoQppBoundarySelect S.length q) = evalSelect db S q := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk d items froms filter grp ord off lim =>
    let copied := gpoCopiedBoundaryPreds S.length froms filter
    let filter' := filter ++ copied
    have hkept : (evalFroms db S (if gpoAllPlainItems froms then
            gpoSeedFroms S.length (filter'.filterMap (gpoMatchColLitEq S.length)) 0 froms else froms) [[]]).filter
          (fun lv => holdsAll db (S ++ [lv]) filter') =
        (evalFroms db S froms [[]]).filter (fun lv => holdsAll db (S ++ [lv]) filter) := by
      split
      · rename_i hplain
        rw [gpoFilter_evalFroms_seed db S filter' froms 0 [[]] hplain
          (fun lv hlv => by simp at hlv; subst hlv; rfl)]
        apply List.filter_congr
        intro lv _
        exact gpoHoldsAll_copied_eq db S lv froms filter
      · apply List.filter_congr
        intro lv _
        exact gpoHoldsAll_copied_eq db S lv froms filter
    simp only [filter', copied] at hkept
    cases grp with
    | none => simp only [gpoQppBoundarySelect, evalSelect, hkept]
    | some gs =>
      cases gs with
      | nil => simp only [gpoQppBoundarySelect, evalSelect, hkept]
      | cons _ _ => simp only [gpoQppBoundarySelect, evalSelect, hkept]

/-- **Soundness of `qppBoundaryPredCopy`** (strictly unconditional!):
copying juxtaposed boundary equality predicates onto variable-length graph items and
seeding `srcKey` directly preserves `evalQuery db` identically on every database. -/
theorem qppBoundaryPredCopy_sound (db : Tables α) (q : Query) :
    evalQuery db (qppBoundaryPredCopy q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl)
    (fun S q => gpoQppBoundarySelect_sound db S q) [] q

end QppBoundaryPredCopySound
end QppBoundaryPredCopy

/-! ## Pass 5: `graph.qpp-to-varexpand` (`QppPattern`, `qppToVarExpand`) -/

section QppToVarExpand

/-- Traversal direction of a single-edge quantified path pattern. -/
inductive QppDir where
  | forward
  | backward
  deriving Repr, DecidableEq

/-- A single-edge quantified path pattern `((a)-[r:TYPE WHERE edgePred]->(b)){lo, hi}`
over relational edge and target tables. -/
structure QppPattern where
  edgeTable : String
  srcCols : List String
  dstCols : List String
  edgeIdCols : List String
  targetTable : String
  targetKey : List String
  srcKey : List Expr
  dir : QppDir := .forward
  minHops : Nat := 1
  maxHops : Option Nat := none
  edgeFilter : Option Expr := none
  interiorVarsUsed : Bool := false
  distinctEndpoints : Bool := true

/-- Oriented near-side edge columns respecting `p.dir`. -/
def QppPattern.nearCols (p : QppPattern) : List String :=
  match p.dir with
  | .forward => p.srcCols
  | .backward => p.dstCols

/-- Oriented far-side edge columns respecting `p.dir`. -/
def QppPattern.farCols (p : QppPattern) : List String :=
  match p.dir with
  | .forward => p.dstCols
  | .backward => p.srcCols

/-- **`graph.qpp-to-varexpand`**: lower an eligible single-edge quantified path pattern
with unused interior group variables directly to `Sql.Item.reach` (for distinct-endpoint
`*1..` semantics) or `Sql.Item.recTrail` (for edge-distinct trail `*lo..` semantics). -/
def qppToVarExpand (p : QppPattern) : Option Item :=
  if p.interiorVarsUsed || p.edgeFilter.isSome || p.maxHops.isSome then
    none
  else if p.distinctEndpoints then
    if p.minHops == 1 then
      some (.reach p.edgeTable p.nearCols p.farCols p.targetTable p.targetKey p.srcKey)
    else none
  else
    some (.recTrail p.edgeTable p.nearCols p.farCols p.edgeIdCols
      p.targetTable p.targetKey p.targetKey p.minHops p.srcKey [] [] [])

section QppSemantics
variable {α : Type} [Scalar α] [DecidableEq α]

/-- Helper: iterate a function `f` exactly `n` times starting from `x`. -/
private def gpoIterateN {β : Type} (f : β → β) : Nat → β → β
  | 0, x => x
  | n + 1, x => f (gpoIterateN f n x)

/-- Iterated fixed-point QPP semantics for a single-edge quantified path pattern:
seeds the 1-hop frontier from `srcKey`, iterates the monotone 1-hop expansion operator
`reachStep` for `(db p.edgeTable).length` steps to reach the least fixed point, and
materializes each reached endpoint key as a row. -/
def evalQppFixedPoint (db : Tables α) (S : Stack α) (lv : Level α) (p : QppPattern) : List (Row α) :=
  let src := evalValues db (S ++ [lv]) [] p.srcKey
  if src.any Option.isNone || src.isEmpty then []
  else
    let edges := db p.edgeTable
    let targets := db p.targetTable
    let hop1 := uniqueBy id (edges.flatMap fun er =>
      if keyEq src (p.nearCols.map er) then
        (targets.filter fun tr => keyEq (p.farCols.map er) (p.targetKey.map tr)).map (p.targetKey.map)
      else [])
    let reached := gpoIterateN (reachStep edges targets p.nearCols p.farCols p.targetKey) edges.length hop1
    reached.map (reachRow p.targetKey)

private theorem gpoIterate_reachStep_eq_reachFromN (edges targets : List (Row α))
    (near far tk : List String) (src : List (Option α)) :
    ∀ n : Nat,
      gpoIterateN (reachStep edges targets near far tk) n
        (uniqueBy id (edges.flatMap fun er =>
          if keyEq src (near.map er) then
            (targets.filter fun tr => keyEq (far.map er) (tk.map tr)).map (tk.map)
          else [])) =
      reachFromN edges targets near far tk src n
  | 0 => rfl
  | n + 1 => by
    simp only [gpoIterateN, reachFromN, gpoIterate_reachStep_eq_reachFromN edges targets near far tk src n]

/-- **Soundness of `qppToVarExpand`**: when a distinct-endpoint QPP lowers to `item`,
evaluating `item` via `evalItem` produces the exact same rows (in identical order and
multiplicity) as the iterated fixed-point QPP semantics `evalQppFixedPoint`. -/
theorem qppToVarExpand_sound (db : Tables α) (S : Stack α) (lv : Level α)
    (p : QppPattern) (item : Item)
    (hdist : p.distinctEndpoints = true)
    (h : qppToVarExpand p = some item) :
    evalItem db S lv item = evalQppFixedPoint db S lv p := by
  simp only [qppToVarExpand, hdist, ↓reduceIte] at h
  split at h
  · cases h
  · split at h
    · cases h
      simp only [evalItem, evalReach, evalQppFixedPoint]
      split
      · rfl
      · rw [gpoIterate_reachStep_eq_reachFromN]
    · cases h

/-- Mathematical graph-walk characterization of `evalQppFixedPoint`:
for non-null, non-empty `srcKey`, a row `r` is produced by `evalQppFixedPoint` iff it is
`reachRow p.targetKey v` for some vertex key `v` reachable via a `ReachWalk` of length `≥ 1`. -/
theorem evalQppFixedPoint_mem_iff_walk (db : Tables α) (S : Stack α) (lv : Level α)
    (p : QppPattern)
    (hsrc : !((evalValues db (S ++ [lv]) [] p.srcKey).any Option.isNone ||
              (evalValues db (S ++ [lv]) [] p.srcKey).isEmpty) = true)
    (r : Row α) :
    r ∈ evalQppFixedPoint db S lv p ↔
      ∃ v, r = reachRow p.targetKey v ∧
        ∃ d, ReachWalk (db p.edgeTable) (db p.targetTable) p.nearCols p.farCols p.targetKey
          (evalValues db (S ++ [lv]) [] p.srcKey) v d := by
  have hcond : ((evalValues db (S ++ [lv]) [] p.srcKey).any Option.isNone ||
      (evalValues db (S ++ [lv]) [] p.srcKey).isEmpty) = false := by
    cases hb : ((evalValues db (S ++ [lv]) [] p.srcKey).any Option.isNone ||
      (evalValues db (S ++ [lv]) [] p.srcKey).isEmpty) <;> simp [hb] at hsrc ⊢
  unfold evalQppFixedPoint
  dsimp only
  rw [hcond]
  simp only [Bool.false_eq_true, ↓reduceIte, gpoIterate_reachStep_eq_reachFromN, List.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hv_md := (minDepthFromN_keys_mem_iff_reachFromN (db p.edgeTable) (db p.targetTable)
      p.nearCols p.farCols p.targetKey _ (db p.edgeTable).length v).mpr hv
    obtain ⟨⟨v', d⟩, hmem, hv_eq⟩ := List.mem_map.mp hv_md
    simp only at hv_eq; subst hv_eq
    have ⟨_, _, hw, _⟩ := (minDepthFromN_sound (db p.edgeTable) (db p.targetTable)
      p.nearCols p.farCols p.targetKey _ (db p.edgeTable).length v' d).mp hmem
    exact ⟨v', rfl, d, hw⟩
  · rintro ⟨v, rfl, d, hw⟩
    obtain ⟨d', _, hd'_edges, hw'⟩ := shortest_walk_le_edges (db p.edgeTable) (db p.targetTable)
      p.nearCols p.farCols p.targetKey _ v d hw
    have hex : ∃ d₀ ≤ d', ReachWalk (db p.edgeTable) (db p.targetTable) p.nearCols p.farCols
        p.targetKey (evalValues db (S ++ [lv]) [] p.srcKey) v d₀ ∧
        ∀ d₁ < d₀, ¬ ReachWalk (db p.edgeTable) (db p.targetTable) p.nearCols p.farCols
          p.targetKey (evalValues db (S ++ [lv]) [] p.srcKey) v d₁ := by
      refine Nat.strongRecOn d' (fun m ih hwm => ?_) hw'
      by_cases hmin : ∀ d₁ < m, ¬ ReachWalk (db p.edgeTable) (db p.targetTable) p.nearCols p.farCols
          p.targetKey (evalValues db (S ++ [lv]) [] p.srcKey) v d₁
      · exact ⟨m, Nat.le_refl m, hwm, hmin⟩
      · have hlt : ∃ d₁ < m, ReachWalk (db p.edgeTable) (db p.targetTable) p.nearCols p.farCols
            p.targetKey (evalValues db (S ++ [lv]) [] p.srcKey) v d₁ :=
          Classical.byContradiction fun hne => hmin fun d₁ hd₁ hw₁ => hne ⟨d₁, hd₁, hw₁⟩
        obtain ⟨d₁, hd₁, hw₁⟩ := hlt
        obtain ⟨d₀, hd₀_le, hw₀, hmin₀⟩ := ih d₁ hd₁ hw₁
        exact ⟨d₀, Nat.le_trans hd₀_le (Nat.le_of_lt hd₁), hw₀, hmin₀⟩
    obtain ⟨d₀, hd₀_le, hw₀, hmin₀⟩ := hex
    have hmem : (v, d₀) ∈ minDepthFromN (db p.edgeTable) (db p.targetTable)
        p.nearCols p.farCols p.targetKey (evalValues db (S ++ [lv]) [] p.srcKey) (db p.edgeTable).length :=
      (minDepthFromN_sound _ _ _ _ _ _ _ v d₀).mpr ⟨hw₀.pos, by omega, hw₀, hmin₀⟩
    have hv_in : v ∈ (minDepthFromN (db p.edgeTable) (db p.targetTable)
        p.nearCols p.farCols p.targetKey _ (db p.edgeTable).length).map Prod.fst :=
      List.mem_map.mpr ⟨(v, d₀), hmem, rfl⟩
    exact ⟨v, (minDepthFromN_keys_mem_iff_reachFromN _ _ _ _ _ _ _ v).mp hv_in, rfl⟩

end QppSemantics
end QppToVarExpand

end CypherLean.Sql

