import CypherLean.Sql

/-!
# Generic SQL IR Traversals and Soundness Combinators

Centralizes the three structural traversal patterns over the nested mutual
inductive `Sql.{Expr, Item, From, Select}` so optimizer passes and framing
proofs do not repeat 12-way mutual recursions or 10-tuple inductions:

1. **`allCols` + `mapCols` + `eval_mapCols`**:
   Simultaneously proves column-rewriting soundness (`shiftDown`, `remap`,
   `liftInner`, `substCnt`, ...) and stack-agreement framing (`noLevel`,
   `noCol`, `noColNames`, `onlyKey`, `scoped`, ... — via `f := Expr.col`).
   Depth `d` always tracks the length of the stack `S` at each evaluation site.

2. **`transformBottomUp` + `eval_transformBottomUp`**:
   Bottom-up rewrite over all `Expr`, `Item`, `From`, `Select` nodes with local
   hooks `onItem : Nat → Item → Item` and `onSelect : Nat → Select → Select`.

3. **`transformDerived` + `evalSelect_transformDerived`**:
   Bottom-up rewrite descending only through `UNION ALL` and `.derived` FROM
   items, with local hook `onSelect : Select → Select`.
-/

namespace CypherLean.Sql

open CypherLean

set_option linter.unusedSectionVars false

/-! ## Helpers for `evalSelect` congruence -/

section Helpers
variable {α : Type} [Scalar α] [DecidableEq α]

theorem evalSelect_mk_congr (db : Tables α)
    (S S' : Stack α) (d : Bool) (items items' : List (Expr × String))
    (froms froms' : List From) (filter filter' : List Expr)
    (grp grp' : Option (List Expr))
    (ord : List (Nat × GraphIR.SortDir × GraphIR.NullsOrder))
    (off : Nat) (lim : Option Nat)
    (hkept :
      (evalFroms db S froms [[]]).filter (fun cur => holdsAll db (S ++ [cur]) filter) =
      (evalFroms db S' froms' [[]]).filter (fun cur => holdsAll db (S' ++ [cur]) filter'))
    (hgrp : ∀ kept : List (Level α),
      (match grp with
        | none => kept.map fun cur => (cur, [cur])
        | some [] => [(kept.headD [], kept)]
        | some ks => (groupBy (fun cur => evalKeys db (S ++ [cur]) ks) kept).map
            fun (g : List (Level α)) => (g.headD [], g)) =
      (match grp' with
        | none => kept.map fun cur => (cur, [cur])
        | some [] => [(kept.headD [], kept)]
        | some ks => (groupBy (fun cur => evalKeys db (S' ++ [cur]) ks) kept).map
            fun (g : List (Level α)) => (g.headD [], g)))
    (hitems : ∀ (p : Level α × List (Level α)),
      evalItems db (S ++ [p.1]) p.2 items = evalItems db (S' ++ [p.1]) p.2 items') :
    evalSelect db S (.mk d items froms filter grp ord off lim) =
    evalSelect db S' (.mk d items' froms' filter' grp' ord off lim) := by
  unfold evalSelect
  rw [hkept]
  apply congrArg (fun out => window off lim (orderRows ord (if d then uniqueBy id out else out)))
  have hg := hgrp ((evalFroms db S' froms' [[]]).filter fun cur => holdsAll db (S' ++ [cur]) filter')
  exact (congrArg (List.map fun p => evalItems db (S ++ [p.1]) p.2 items) hg).trans
    (List.map_congr_left fun p _ => hitems p)

end Helpers

/-! ## 1. Generic column predicate (`allCols`) and column rewriter (`mapCols`) -/

/-- Advance depth only when `stop` is active (`some _`); when `stop = none`, depth stays `0`
definitionally across every nested `Select` and `LATERAL`. -/
abbrev nextDepth (stop : Option Nat) (d : Nat) : Nat :=
  match stop with
  | none => 0
  | some _ => d + 1

mutual
def Expr.allCols (stop : Option Nat) (p : Nat → Nat → String → Bool) (d : Nat) : Expr → Bool
  | .col l pos c => p l pos c
  | .lit _ | .countStar => true
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b =>
    a.allCols stop p d && b.allCols stop p d
  | .not a | .isNull a | .isNotNull a | .size a | .abs a | .agg _ a => a.allCols stop p d
  | .caseWhen arms e => armsAllCols stop p d arms && e.allCols stop p d
  | .array xs | .fn _ xs => exprsAllCols stop p d xs
  | .exists q | .sub q => q.allCols stop p d

def armsAllCols (stop : Option Nat) (p : Nat → Nat → String → Bool) (d : Nat) :
    List (Expr × Expr) → Bool
  | [] => true
  | (c, v) :: rest => c.allCols stop p d && v.allCols stop p d && armsAllCols stop p d rest

def exprsAllCols (stop : Option Nat) (p : Nat → Nat → String → Bool) (d : Nat) : List Expr → Bool
  | [] => true
  | e :: rest => e.allCols stop p d && exprsAllCols stop p d rest

def exprListsAllCols (stop : Option Nat) (p : Nat → Nat → String → Bool) (d : Nat) :
    List (List Expr) → Bool
  | [] => true
  | xs :: rest => exprsAllCols stop p d xs && exprListsAllCols stop p d rest

def namedExprsAllCols (stop : Option Nat) (p : Nat → Nat → String → Bool) (d : Nat) :
    List (String × Expr) → Bool
  | [] => true
  | (_, e) :: rest => e.allCols stop p d && namedExprsAllCols stop p d rest

def keyFiltersAllCols (stop : Option Nat) (p : Nat → Nat → String → Bool) (d : Nat) :
    List (Nat × Expr) → Bool
  | [] => true
  | (_, e) :: rest => e.allCols stop p d && keyFiltersAllCols stop p d rest

def itemsAllCols (stop : Option Nat) (p : Nat → Nat → String → Bool) (d : Nat) :
    List (Expr × String) → Bool
  | [] => true
  | (e, _) :: rest => e.allCols stop p d && itemsAllCols stop p d rest

def Item.allCols (stop : Option Nat) (p : Nat → Nat → String → Bool) (d : Nat) : Item → Bool
  | .table _ | .windowAgg .. => true
  | .derived q => (stop == some d) || q.allCols stop p d
  | .lateral q => q.allCols stop p (nextDepth stop d)
  | .unnest e => e.allCols stop p (nextDepth stop d)
  | .reach _ _ _ _ _ sk => exprsAllCols stop p (nextDepth stop d) sk
  | .minDepthReach _ _ _ _ _ sk => exprsAllCols stop p (nextDepth stop d) sk
  | .recTrail _ _ _ _ _ _ _ _ sk sc prior kf =>
    exprsAllCols stop p (nextDepth stop d) sk && namedExprsAllCols stop p (nextDepth stop d) sc &&
    exprListsAllCols stop p (nextDepth stop d) prior && keyFiltersAllCols stop p (nextDepth stop d) kf
  | .magicRecTrail seed _ _ _ _ _ _ _ _ kf =>
    (stop == some d) || (seed.allCols stop p d && keyFiltersAllCols stop p d kf)

def itemListAllCols (stop : Option Nat) (p : Nat → Nat → String → Bool) (d : Nat) :
    List Item → Bool
  | [] => true
  | i :: rest => i.allCols stop p d && itemListAllCols stop p d rest

def fromsAllCols (stop : Option Nat) (p : Nat → Nat → String → Bool) (d : Nat) : List From → Bool
  | [] => true
  | .item i :: rest => i.allCols stop p d && fromsAllCols stop p d rest
  | .leftJoin is on :: rest =>
    itemListAllCols stop p d is && on.allCols stop p (nextDepth stop d) && fromsAllCols stop p d rest

def optExprsAllCols (stop : Option Nat) (p : Nat → Nat → String → Bool) (d : Nat) :
    Option (List Expr) → Bool
  | none => true
  | some ks => exprsAllCols stop p d ks

def Select.allCols (stop : Option Nat) (p : Nat → Nat → String → Bool) (d : Nat) : Select → Bool
  | .mk _ items froms filter grp _ _ _ =>
    (stop == some d) || (itemsAllCols stop p (nextDepth stop d) items && fromsAllCols stop p d froms &&
      exprsAllCols stop p (nextDepth stop d) filter && optExprsAllCols stop p (nextDepth stop d) grp)
  | .unionAll _ a b => a.allCols stop p d && b.allCols stop p d
end

@[simp] theorem Expr.allCols_col (stop : Option Nat) (p : Nat → Nat → String → Bool) (d l pos : Nat) (c : String) :
    (Expr.col l pos c).allCols stop p d = p l pos c := rfl
@[simp] theorem Expr.allCols_lit (stop : Option Nat) (p : Nat → Nat → String → Bool) (d : Nat) (v : GraphIR.Lit) :
    (Expr.lit v).allCols stop p d = true := rfl
@[simp] theorem Expr.allCols_countStar (stop : Option Nat) (p : Nat → Nat → String → Bool) (d : Nat) :
    Expr.countStar.allCols stop p d = true := rfl
@[simp] theorem exprsAllCols_nil (stop : Option Nat) (p : Nat → Nat → String → Bool) (d : Nat) :
    exprsAllCols stop p d [] = true := rfl
@[simp] theorem exprsAllCols_cons (stop : Option Nat) (p : Nat → Nat → String → Bool) (d : Nat) (e : Expr) (rest : List Expr) :
    exprsAllCols stop p d (e :: rest) = (e.allCols stop p d && exprsAllCols stop p d rest) := rfl
@[simp] theorem itemsAllCols_nil (stop : Option Nat) (p : Nat → Nat → String → Bool) (d : Nat) :
    itemsAllCols stop p d [] = true := rfl
@[simp] theorem itemsAllCols_cons (stop : Option Nat) (p : Nat → Nat → String → Bool) (d : Nat) (e : Expr) (n : String) (rest : List (Expr × String)) :
    itemsAllCols stop p d ((e, n) :: rest) = (e.allCols stop p d && itemsAllCols stop p d rest) := rfl
@[simp] theorem optExprsAllCols_none (stop : Option Nat) (p : Nat → Nat → String → Bool) (d : Nat) :
    optExprsAllCols stop p d none = true := rfl
@[simp] theorem optExprsAllCols_some (stop : Option Nat) (p : Nat → Nat → String → Bool) (d : Nat) (ks : List Expr) :
    optExprsAllCols stop p d (some ks) = exprsAllCols stop p d ks := rfl
@[simp] theorem Select.allCols_mk_none (p : Nat → Nat → String → Bool) (d : Nat) (dis : Bool)
    (items : List (Expr × String)) (froms : List From) (filter : List Expr)
    (grp : Option (List Expr)) (ord : List (Nat × GraphIR.SortDir × GraphIR.NullsOrder))
    (off : Nat) (lim : Option Nat) :
    (Select.mk dis items froms filter grp ord off lim).allCols none p d =
      (itemsAllCols none p 0 items && fromsAllCols none p d froms &&
        exprsAllCols none p 0 filter && optExprsAllCols none p 0 grp) := rfl

/-! ### Scope predicate (`scoped`) as an instance of `allCols`

`scoped k w d e`: every reference in `e` to query level `k` names a FROM
position below `w`. `d` is the level at which `e` is evaluated. A derived
table evaluated at level `k` has its own level `k`, so it cannot see the
outer one and is not inspected. -/

abbrev scopedPred (k w : Nat) (l p : Nat) (_ : String) : Bool := l != k || p < w

abbrev Expr.scoped (k w d : Nat) (e : Expr) : Bool := e.allCols (some k) (scopedPred k w) (d + 1)
abbrev armsScoped (k w d : Nat) (arms : List (Expr × Expr)) : Bool := armsAllCols (some k) (scopedPred k w) (d + 1) arms
abbrev exprsScoped (k w d : Nat) (xs : List Expr) : Bool := exprsAllCols (some k) (scopedPred k w) (d + 1) xs
abbrev exprListsScoped (k w d : Nat) (xss : List (List Expr)) : Bool := exprListsAllCols (some k) (scopedPred k w) (d + 1) xss
abbrev namedExprsScoped (k w d : Nat) (xs : List (String × Expr)) : Bool := namedExprsAllCols (some k) (scopedPred k w) (d + 1) xs
abbrev keyFiltersScoped (k w d : Nat) (kf : List (Nat × Expr)) : Bool := keyFiltersAllCols (some k) (scopedPred k w) (d + 1) kf
abbrev itemsScoped (k w d : Nat) (its : List (Expr × String)) : Bool := itemsAllCols (some k) (scopedPred k w) (d + 1) its
abbrev Item.scoped (k w d : Nat) (i : Item) : Bool := i.allCols (some k) (scopedPred k w) d
abbrev itemListScoped (k w d : Nat) (is : List Item) : Bool := itemListAllCols (some k) (scopedPred k w) d is
abbrev fromsScoped (k w d : Nat) (fs : List From) : Bool := fromsAllCols (some k) (scopedPred k w) d fs
abbrev Select.scoped (k w d : Nat) (q : Select) : Bool := q.allCols (some k) (scopedPred k w) d

mutual
def Expr.mapCols (stop : Option Nat) (f : Nat → Nat → String → Expr) (d : Nat) : Expr → Expr
  | .col l pos c => f l pos c
  | .lit v => .lit v
  | .countStar => .countStar
  | .cmp op a b => .cmp op (a.mapCols stop f d) (b.mapCols stop f d)
  | .arith op a b => .arith op (a.mapCols stop f d) (b.mapCols stop f d)
  | .and a b => .and (a.mapCols stop f d) (b.mapCols stop f d)
  | .or a b => .or (a.mapCols stop f d) (b.mapCols stop f d)
  | .strPred op a b => .strPred op (a.mapCols stop f d) (b.mapCols stop f d)
  | .not a => .not (a.mapCols stop f d)
  | .isNull a => .isNull (a.mapCols stop f d)
  | .isNotNull a => .isNotNull (a.mapCols stop f d)
  | .size a => .size (a.mapCols stop f d)
  | .abs a => .abs (a.mapCols stop f d)
  | .agg fn a => .agg fn (a.mapCols stop f d)
  | .caseWhen arms e => .caseWhen (armsMapCols stop f d arms) (e.mapCols stop f d)
  | .array xs => .array (exprsMapCols stop f d xs)
  | .fn n xs => .fn n (exprsMapCols stop f d xs)
  | .exists q => .exists (q.mapCols stop f d)
  | .sub q => .sub (q.mapCols stop f d)

def armsMapCols (stop : Option Nat) (f : Nat → Nat → String → Expr) (d : Nat) :
    List (Expr × Expr) → List (Expr × Expr)
  | [] => []
  | (c, v) :: rest => (c.mapCols stop f d, v.mapCols stop f d) :: armsMapCols stop f d rest

def exprsMapCols (stop : Option Nat) (f : Nat → Nat → String → Expr) (d : Nat) :
    List Expr → List Expr
  | [] => []
  | e :: rest => e.mapCols stop f d :: exprsMapCols stop f d rest

def exprListsMapCols (stop : Option Nat) (f : Nat → Nat → String → Expr) (d : Nat) :
    List (List Expr) → List (List Expr)
  | [] => []
  | xs :: rest => exprsMapCols stop f d xs :: exprListsMapCols stop f d rest

def namedExprsMapCols (stop : Option Nat) (f : Nat → Nat → String → Expr) (d : Nat) :
    List (String × Expr) → List (String × Expr)
  | [] => []
  | (n, e) :: rest => (n, e.mapCols stop f d) :: namedExprsMapCols stop f d rest

def keyFiltersMapCols (stop : Option Nat) (f : Nat → Nat → String → Expr) (d : Nat) :
    List (Nat × Expr) → List (Nat × Expr)
  | [] => []
  | (idx, e) :: rest => (idx, e.mapCols stop f d) :: keyFiltersMapCols stop f d rest

def itemsMapCols (stop : Option Nat) (f : Nat → Nat → String → Expr) (d : Nat) :
    List (Expr × String) → List (Expr × String)
  | [] => []
  | (e, n) :: rest => (e.mapCols stop f d, n) :: itemsMapCols stop f d rest

def Item.mapCols (stop : Option Nat) (f : Nat → Nat → String → Expr) (d : Nat) : Item → Item
  | .table n => .table n
  | .windowAgg tbl pc wf wa => .windowAgg tbl pc wf wa
  | .derived q => if stop == some d then .derived q else .derived (q.mapCols stop f d)
  | .lateral q => .lateral (q.mapCols stop f (nextDepth stop d))
  | .unnest e => .unnest (e.mapCols stop f (nextDepth stop d))
  | .reach et near far tt tk sk => .reach et near far tt tk (exprsMapCols stop f (nextDepth stop d) sk)
  | .minDepthReach et near far tt tk sk => .minDepthReach et near far tt tk (exprsMapCols stop f (nextDepth stop d) sk)
  | .recTrail et near far eid tt tk tc md sk sc prior kf =>
    .recTrail et near far eid tt tk tc md
      (exprsMapCols stop f (nextDepth stop d) sk) (namedExprsMapCols stop f (nextDepth stop d) sc)
      (exprListsMapCols stop f (nextDepth stop d) prior) (keyFiltersMapCols stop f (nextDepth stop d) kf)
  | .magicRecTrail seed et near far eid tt tk tc md kf =>
    if stop == some d then .magicRecTrail seed et near far eid tt tk tc md kf
    else .magicRecTrail (seed.mapCols stop f d) et near far eid tt tk tc md
      (keyFiltersMapCols stop f d kf)

def itemListMapCols (stop : Option Nat) (f : Nat → Nat → String → Expr) (d : Nat) :
    List Item → List Item
  | [] => []
  | i :: rest => i.mapCols stop f d :: itemListMapCols stop f d rest

def fromsMapCols (stop : Option Nat) (f : Nat → Nat → String → Expr) (d : Nat) :
    List From → List From
  | [] => []
  | .item i :: rest => .item (i.mapCols stop f d) :: fromsMapCols stop f d rest
  | .leftJoin is on :: rest =>
    .leftJoin (itemListMapCols stop f d is) (on.mapCols stop f (nextDepth stop d)) :: fromsMapCols stop f d rest

def optExprsMapCols (stop : Option Nat) (f : Nat → Nat → String → Expr) (d : Nat) :
    Option (List Expr) → Option (List Expr)
  | none => none
  | some ks => some (exprsMapCols stop f d ks)

def Select.mapCols (stop : Option Nat) (f : Nat → Nat → String → Expr) (d : Nat) : Select → Select
  | .mk dis items froms filter grp ord off lim =>
    if stop == some d then .mk dis items froms filter grp ord off lim
    else .mk dis (itemsMapCols stop f (nextDepth stop d) items) (fromsMapCols stop f d froms)
      (exprsMapCols stop f (nextDepth stop d) filter) (optExprsMapCols stop f (nextDepth stop d) grp) ord off lim
  | .unionAll names a b => .unionAll names (a.mapCols stop f d) (b.mapCols stop f d)
end

theorem itemsMapCols_names (stop : Option Nat) (f : Nat → Nat → String → Expr) (d : Nat) :
    ∀ its : List (Expr × String), (itemsMapCols stop f d its).map Prod.snd = its.map Prod.snd
  | [] => rfl
  | (_, _) :: rest => by simp [itemsMapCols, itemsMapCols_names stop f d rest]

theorem itemListMapCols_length (stop : Option Nat) (f : Nat → Nat → String → Expr) (d : Nat) :
    ∀ is : List Item, (itemListMapCols stop f d is).length = is.length
  | [] => rfl
  | _ :: rest => by simp [itemListMapCols, itemListMapCols_length stop f d rest]

theorem itemListMapCols_map_nullRow {α : Type} (stop : Option Nat)
    (f : Nat → Nat → String → Expr) (d : Nat) :
    ∀ is : List Item, (itemListMapCols stop f d is).map (fun _ => nullRow (α := α)) =
      is.map (fun _ => nullRow (α := α))
  | [] => rfl
  | _ :: rest => by simp [itemListMapCols, itemListMapCols_map_nullRow stop f d rest]

theorem Select.mapCols_outputNames (stop : Option Nat) (f : Nat → Nat → String → Expr) (d : Nat) :
    ∀ q : Select, (q.mapCols stop f d).outputNames = q.outputNames
  | .mk .. => by
    unfold Select.mapCols
    split <;> simp [Select.outputNames, itemsMapCols_names]
  | .unionAll .. => by simp [Select.mapCols, Select.outputNames]

mutual
theorem Expr.mapCols_id (stop : Option Nat) (d : Nat) : ∀ e : Expr, e.mapCols stop Expr.col d = e
  | .col .. | .lit _ | .countStar => rfl
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b => by
    simp [Expr.mapCols, a.mapCols_id stop d, b.mapCols_id stop d]
  | .not a | .isNull a | .isNotNull a | .size a | .abs a | .agg _ a => by
    simp [Expr.mapCols, a.mapCols_id stop d]
  | .caseWhen arms e => by simp [Expr.mapCols, armsMapCols_id stop d arms, e.mapCols_id stop d]
  | .array xs | .fn _ xs => by simp [Expr.mapCols, exprsMapCols_id stop d xs]
  | .exists q | .sub q => by simp [Expr.mapCols, q.mapCols_id stop d]

theorem armsMapCols_id (stop : Option Nat) (d : Nat) :
    ∀ arms : List (Expr × Expr), armsMapCols stop Expr.col d arms = arms
  | [] => rfl
  | (c, v) :: rest => by simp [armsMapCols, c.mapCols_id stop d, v.mapCols_id stop d, armsMapCols_id stop d rest]

theorem exprsMapCols_id (stop : Option Nat) (d : Nat) :
    ∀ xs : List Expr, exprsMapCols stop Expr.col d xs = xs
  | [] => rfl
  | e :: rest => by simp [exprsMapCols, e.mapCols_id stop d, exprsMapCols_id stop d rest]

theorem exprListsMapCols_id (stop : Option Nat) (d : Nat) :
    ∀ xss : List (List Expr), exprListsMapCols stop Expr.col d xss = xss
  | [] => rfl
  | xs :: rest => by simp [exprListsMapCols, exprsMapCols_id stop d xs, exprListsMapCols_id stop d rest]

theorem namedExprsMapCols_id (stop : Option Nat) (d : Nat) :
    ∀ xs : List (String × Expr), namedExprsMapCols stop Expr.col d xs = xs
  | [] => rfl
  | (_, e) :: rest => by simp [namedExprsMapCols, e.mapCols_id stop d, namedExprsMapCols_id stop d rest]

theorem keyFiltersMapCols_id (stop : Option Nat) (d : Nat) :
    ∀ kf : List (Nat × Expr), keyFiltersMapCols stop Expr.col d kf = kf
  | [] => rfl
  | (_, e) :: rest => by simp [keyFiltersMapCols, e.mapCols_id stop d, keyFiltersMapCols_id stop d rest]

theorem itemsMapCols_id (stop : Option Nat) (d : Nat) :
    ∀ its : List (Expr × String), itemsMapCols stop Expr.col d its = its
  | [] => rfl
  | (e, _) :: rest => by simp [itemsMapCols, e.mapCols_id stop d, itemsMapCols_id stop d rest]

theorem Item.mapCols_id (stop : Option Nat) (d : Nat) : ∀ i : Item, i.mapCols stop Expr.col d = i
  | .table _ | .windowAgg .. => rfl
  | .derived q => by simp [Item.mapCols, q.mapCols_id stop d]
  | .lateral q => by simp [Item.mapCols, q.mapCols_id stop (nextDepth stop d)]
  | .unnest e => by simp [Item.mapCols, e.mapCols_id stop (nextDepth stop d)]
  | .reach _ _ _ _ _ sk => by simp [Item.mapCols, exprsMapCols_id stop (nextDepth stop d) sk]
  | .minDepthReach _ _ _ _ _ sk => by simp [Item.mapCols, exprsMapCols_id stop (nextDepth stop d) sk]
  | .recTrail _ _ _ _ _ _ _ _ sk sc prior kf => by
    simp [Item.mapCols, exprsMapCols_id stop (nextDepth stop d) sk, namedExprsMapCols_id stop (nextDepth stop d) sc,
      exprListsMapCols_id stop (nextDepth stop d) prior, keyFiltersMapCols_id stop (nextDepth stop d) kf]
  | .magicRecTrail seed _ _ _ _ _ _ _ _ kf => by
    simp [Item.mapCols, seed.mapCols_id stop d, keyFiltersMapCols_id stop d kf]

theorem itemListMapCols_id (stop : Option Nat) (d : Nat) :
    ∀ is : List Item, itemListMapCols stop Expr.col d is = is
  | [] => rfl
  | i :: rest => by simp [itemListMapCols, i.mapCols_id stop d, itemListMapCols_id stop d rest]

theorem fromsMapCols_id (stop : Option Nat) (d : Nat) :
    ∀ fs : List From, fromsMapCols stop Expr.col d fs = fs
  | [] => rfl
  | .item i :: rest => by simp [fromsMapCols, i.mapCols_id stop d, fromsMapCols_id stop d rest]
  | .leftJoin is on :: rest => by
    simp [fromsMapCols, itemListMapCols_id stop d is, on.mapCols_id stop (nextDepth stop d), fromsMapCols_id stop d rest]

theorem optExprsMapCols_id (stop : Option Nat) (d : Nat) :
    ∀ opt : Option (List Expr), optExprsMapCols stop Expr.col d opt = opt
  | none => rfl
  | some ks => by simp [optExprsMapCols, exprsMapCols_id stop d ks]

theorem Select.mapCols_id (stop : Option Nat) (d : Nat) :
    ∀ q : Select, q.mapCols stop Expr.col d = q
  | .mk _ items froms filter grp _ _ _ => by
    simp [Select.mapCols, itemsMapCols_id stop (nextDepth stop d) items, fromsMapCols_id stop d froms,
      exprsMapCols_id stop (nextDepth stop d) filter, optExprsMapCols_id stop (nextDepth stop d) grp]
  | .unionAll _ a b => by simp [Select.mapCols, a.mapCols_id stop d, b.mapCols_id stop d]
end

/-! ### Master soundness theorem for `mapCols` (and `allCols` framing) -/

section MapColsSound
variable {α : Type} [Scalar α] [DecidableEq α]

/-- Hypotheses relating stacks `S1` (original) and `S2` (mapped) under `mapCols`. -/
structure MapColsSpec (db : Tables α) (stop : Option Nat) (p : Nat → Nat → String → Bool)
    (f : Nat → Nat → String → Expr) (R : Nat → Stack α → Stack α → Prop) : Prop where
  push : ∀ d S1 S2 lv, R d S1 S2 → (stop == some d) ≠ true → R (nextDepth stop d) (S1 ++ [lv]) (S2 ++ [lv])
  onStop : ∀ d S1 S2, R d S1 S2 → (stop == some d) = true → S1 = S2
  onCol : ∀ d S1 S2 grp1 grp2 l pos c,
    R d S1 S2 →
    Forall2 (fun l1 l2 => R d (S1.dropLast ++ [l1]) (S2.dropLast ++ [l2])) grp1 grp2 →
    p l pos c = true →
    evalExpr db S2 grp2 (f l pos c) = lookupCol S1 l pos c

mutual
theorem evalExpr_mapCols {db : Tables α} {stop : Option Nat} {p : Nat → Nat → String → Bool}
    {f : Nat → Nat → String → Expr} {R : Nat → Stack α → Stack α → Prop}
    (hs : MapColsSpec db stop p f R) {d : Nat} {S1 S2 : Stack α} {grp1 grp2 : List (Level α)}
    (hR : R d S1 S2)
    (hgrp : Forall2 (fun l1 l2 => R d (S1.dropLast ++ [l1]) (S2.dropLast ++ [l2])) grp1 grp2) :
    ∀ e : Expr, e.allCols stop p d = true →
      evalExpr db S2 grp2 (e.mapCols stop f d) = evalExpr db S1 grp1 e
  | .col l pos c, h => by
    simp only [Expr.allCols] at h
    simp only [Expr.mapCols, evalExpr]
    exact hs.onCol d S1 S2 grp1 grp2 l pos c hR hgrp h
  | .lit _, _ => rfl
  | .countStar, _ => by
    simp only [Expr.mapCols, evalExpr, Forall2.length hgrp]
  | .cmp _ a b, h | .arith _ a b, h | .and a b, h | .or a b, h | .strPred _ a b, h => by
    simp only [Expr.allCols, Bool.and_eq_true] at h
    simp only [Expr.mapCols, evalExpr,
      evalExpr_mapCols hs hR hgrp a h.1, evalExpr_mapCols hs hR hgrp b h.2]
  | .not a, h | .isNull a, h | .isNotNull a, h | .size a, h | .abs a, h => by
    simp only [Expr.allCols] at h
    simp only [Expr.mapCols, evalExpr, evalExpr_mapCols hs hR hgrp a h]
  | .caseWhen arms e, h => by
    simp only [Expr.allCols, Bool.and_eq_true] at h
    simp only [Expr.mapCols, evalExpr,
      evalArms_mapCols hs hR hgrp arms h.1, evalExpr_mapCols hs hR hgrp e h.2]
  | .array xs, h | .fn _ xs, h => by
    simp only [Expr.allCols] at h
    simp only [Expr.mapCols, evalExpr, evalValues_mapCols hs hR hgrp xs h]
  | .agg fn a, h => by
    simp only [Expr.allCols] at h
    simp only [Expr.mapCols, evalExpr]
    congr 1
    exact (Forall2.map_eq (R := fun l1 l2 => R d (S1.dropLast ++ [l1]) (S2.dropLast ++ [l2]))
      (fun l1 l2 hl => (evalExpr_mapCols hs hl .nil a h).symm) hgrp).symm
  | .exists q, h => by
    simp only [Expr.allCols] at h
    simp only [Expr.mapCols, evalExpr, evalSelect_mapCols hs hR q h]
  | .sub q, h => by
    simp only [Expr.allCols] at h
    simp only [Expr.mapCols, evalExpr, evalSelect_mapCols hs hR q h]

theorem evalArms_mapCols {db : Tables α} {stop : Option Nat} {p : Nat → Nat → String → Bool}
    {f : Nat → Nat → String → Expr} {R : Nat → Stack α → Stack α → Prop}
    (hs : MapColsSpec db stop p f R) {d : Nat} {S1 S2 : Stack α} {grp1 grp2 : List (Level α)}
    (hR : R d S1 S2)
    (hgrp : Forall2 (fun l1 l2 => R d (S1.dropLast ++ [l1]) (S2.dropLast ++ [l2])) grp1 grp2) :
    ∀ arms : List (Expr × Expr), armsAllCols stop p d arms = true →
      evalArms db S2 grp2 (armsMapCols stop f d arms) = evalArms db S1 grp1 arms
  | [], _ => rfl
  | (c, v) :: rest, h => by
    simp only [armsAllCols, Bool.and_eq_true] at h
    simp only [armsMapCols, evalArms,
      evalExpr_mapCols hs hR hgrp c h.1.1, evalExpr_mapCols hs hR hgrp v h.1.2,
      evalArms_mapCols hs hR hgrp rest h.2]

theorem evalValues_mapCols {db : Tables α} {stop : Option Nat} {p : Nat → Nat → String → Bool}
    {f : Nat → Nat → String → Expr} {R : Nat → Stack α → Stack α → Prop}
    (hs : MapColsSpec db stop p f R) {d : Nat} {S1 S2 : Stack α} {grp1 grp2 : List (Level α)}
    (hR : R d S1 S2)
    (hgrp : Forall2 (fun l1 l2 => R d (S1.dropLast ++ [l1]) (S2.dropLast ++ [l2])) grp1 grp2) :
    ∀ xs : List Expr, exprsAllCols stop p d xs = true →
      evalValues db S2 grp2 (exprsMapCols stop f d xs) = evalValues db S1 grp1 xs
  | [], _ => rfl
  | e :: rest, h => by
    simp only [exprsAllCols, Bool.and_eq_true] at h
    simp only [exprsMapCols, evalValues,
      evalExpr_mapCols hs hR hgrp e h.1, evalValues_mapCols hs hR hgrp rest h.2]

theorem evalValueLists_mapCols {db : Tables α} {stop : Option Nat} {p : Nat → Nat → String → Bool}
    {f : Nat → Nat → String → Expr} {R : Nat → Stack α → Stack α → Prop}
    (hs : MapColsSpec db stop p f R) {d : Nat} {S1 S2 : Stack α} {grp1 grp2 : List (Level α)}
    (hR : R d S1 S2)
    (hgrp : Forall2 (fun l1 l2 => R d (S1.dropLast ++ [l1]) (S2.dropLast ++ [l2])) grp1 grp2) :
    ∀ xss : List (List Expr), exprListsAllCols stop p d xss = true →
      evalValueLists db S2 grp2 (exprListsMapCols stop f d xss) = evalValueLists db S1 grp1 xss
  | [], _ => rfl
  | xs :: rest, h => by
    simp only [exprListsAllCols, Bool.and_eq_true] at h
    simp only [exprListsMapCols, evalValueLists,
      evalValues_mapCols hs hR hgrp xs h.1, evalValueLists_mapCols hs hR hgrp rest h.2]

theorem evalNamedExprs_mapCols {db : Tables α} {stop : Option Nat} {p : Nat → Nat → String → Bool}
    {f : Nat → Nat → String → Expr} {R : Nat → Stack α → Stack α → Prop}
    (hs : MapColsSpec db stop p f R) {d : Nat} {S1 S2 : Stack α} {grp1 grp2 : List (Level α)}
    (hR : R d S1 S2)
    (hgrp : Forall2 (fun l1 l2 => R d (S1.dropLast ++ [l1]) (S2.dropLast ++ [l2])) grp1 grp2) :
    ∀ xs : List (String × Expr), namedExprsAllCols stop p d xs = true →
      evalNamedExprs db S2 grp2 (namedExprsMapCols stop f d xs) = evalNamedExprs db S1 grp1 xs
  | [], _ => rfl
  | (_, e) :: rest, h => by
    simp only [namedExprsAllCols, Bool.and_eq_true] at h
    simp only [namedExprsMapCols, evalNamedExprs,
      evalExpr_mapCols hs hR hgrp e h.1, evalNamedExprs_mapCols hs hR hgrp rest h.2]

theorem evalKeyFilters_mapCols {db : Tables α} {stop : Option Nat} {p : Nat → Nat → String → Bool}
    {f : Nat → Nat → String → Expr} {R : Nat → Stack α → Stack α → Prop}
    (hs : MapColsSpec db stop p f R) {d : Nat} {S1 S2 : Stack α} {grp1 grp2 : List (Level α)}
    (hR : R d S1 S2)
    (hgrp : Forall2 (fun l1 l2 => R d (S1.dropLast ++ [l1]) (S2.dropLast ++ [l2])) grp1 grp2) :
    ∀ kf : List (Nat × Expr), keyFiltersAllCols stop p d kf = true →
      evalKeyFilters db S2 grp2 (keyFiltersMapCols stop f d kf) = evalKeyFilters db S1 grp1 kf
  | [], _ => rfl
  | (_, e) :: rest, h => by
    simp only [keyFiltersAllCols, Bool.and_eq_true] at h
    simp only [keyFiltersMapCols, evalKeyFilters,
      evalExpr_mapCols hs hR hgrp e h.1, evalKeyFilters_mapCols hs hR hgrp rest h.2]

theorem evalItems_mapCols {db : Tables α} {stop : Option Nat} {p : Nat → Nat → String → Bool}
    {f : Nat → Nat → String → Expr} {R : Nat → Stack α → Stack α → Prop}
    (hs : MapColsSpec db stop p f R) {d : Nat} {S1 S2 : Stack α} {grp1 grp2 : List (Level α)}
    (hR : R d S1 S2)
    (hgrp : Forall2 (fun l1 l2 => R d (S1.dropLast ++ [l1]) (S2.dropLast ++ [l2])) grp1 grp2) :
    ∀ its : List (Expr × String), itemsAllCols stop p d its = true →
      evalItems db S2 grp2 (itemsMapCols stop f d its) = evalItems db S1 grp1 its
  | [], _ => rfl
  | (e, _) :: rest, h => by
    simp only [itemsAllCols, Bool.and_eq_true] at h
    simp only [itemsMapCols, evalItems,
      evalExpr_mapCols hs hR hgrp e h.1, evalItems_mapCols hs hR hgrp rest h.2]

theorem evalItem_mapCols {db : Tables α} {stop : Option Nat} {p : Nat → Nat → String → Bool}
    {f : Nat → Nat → String → Expr} {R : Nat → Stack α → Stack α → Prop}
    (hs : MapColsSpec db stop p f R) {d : Nat} {S1 S2 : Stack α} {lv1 lv2 : Level α}
    (hR : R d S1 S2) (hSlv : R (nextDepth stop d) (S1 ++ [lv1]) (S2 ++ [lv2])) :
    ∀ it : Item, it.allCols stop p d = true →
      evalItem db S2 lv2 (it.mapCols stop f d) = evalItem db S1 lv1 it
  | .table _, _ | .windowAgg .., _ => rfl
  | .derived q, h => by
    simp only [Item.allCols, Bool.or_eq_true] at h
    simp only [Item.mapCols]
    by_cases hst : (stop == some d) = true
    · rw [if_pos hst, hs.onStop d S1 S2 hR hst]; rfl
    · rw [if_neg hst]
      have hq : q.allCols stop p d = true := by rcases h with h | h; exact absurd h hst; exact h
      simp only [evalItem, evalSelect_mapCols hs hR q hq]
  | .lateral q, h => by
    simp only [Item.allCols] at h
    simp only [Item.mapCols, evalItem, evalSelect_mapCols hs hSlv q h]
  | .unnest e, h => by
    simp only [Item.allCols] at h
    simp only [Item.mapCols, evalItem, evalExpr_mapCols hs hSlv .nil e h]
  | .reach _ _ _ _ _ sk, h => by
    simp only [Item.allCols] at h
    simp only [Item.mapCols, evalItem, evalValues_mapCols hs hSlv .nil sk h]
  | .minDepthReach _ _ _ _ _ sk, h => by
    simp only [Item.allCols] at h
    simp only [Item.mapCols, evalItem, evalValues_mapCols hs hSlv .nil sk h]
  | .recTrail _ _ _ _ _ _ _ _ sk sc prior kf, h => by
    simp only [Item.allCols, Bool.and_eq_true] at h
    simp only [Item.mapCols, evalItem,
      evalValues_mapCols hs hSlv .nil sk h.1.1.1,
      evalNamedExprs_mapCols hs hSlv .nil sc h.1.1.2,
      evalValueLists_mapCols hs hSlv .nil prior h.1.2,
      evalKeyFilters_mapCols hs hSlv .nil kf h.2]
  | .magicRecTrail seed _ _ _ _ _ _ _ _ kf, h => by
    simp only [Item.allCols, Bool.or_eq_true, Bool.and_eq_true] at h
    simp only [Item.mapCols]
    by_cases hst : (stop == some d) = true
    · rw [if_pos hst, hs.onStop d S1 S2 hR hst]; rfl
    · rw [if_neg hst]
      have h' : seed.allCols stop p d = true ∧ keyFiltersAllCols stop p d kf = true := by
        rcases h with h | h; exact absurd h hst; exact h
      simp only [evalItem, evalSelect_mapCols hs hR seed h'.1,
        evalKeyFilters_mapCols hs hR .nil kf h'.2]

theorem crossItems_mapCols {db : Tables α} {stop : Option Nat} {p : Nat → Nat → String → Bool}
    {f : Nat → Nat → String → Expr} {R : Nat → Stack α → Stack α → Prop}
    (hs : MapColsSpec db stop p f R) {d : Nat} {S1 S2 : Stack α} (hR : R d S1 S2) (hns : (stop == some d) ≠ true) :
    ∀ (is : List Item) (acc : List (Level α)), itemListAllCols stop p d is = true →
      crossItems db S2 (itemListMapCols stop f d is) acc = crossItems db S1 is acc
  | [], _, _ => rfl
  | i :: rest, acc, h => by
    simp only [itemListAllCols, Bool.and_eq_true] at h
    simp only [itemListMapCols, crossItems]
    have hstep : (acc.flatMap fun lv => (evalItem db S2 lv (i.mapCols stop f d)).map fun row => lv ++ [row]) =
        (acc.flatMap fun lv => (evalItem db S1 lv i).map fun row => lv ++ [row]) := by
      congr 1; funext lv
      rw [evalItem_mapCols hs hR (hs.push d S1 S2 lv hR hns) i h.1]
    rw [hstep]
    exact crossItems_mapCols hs hR hns rest _ h.2

theorem evalFroms_mapCols {db : Tables α} {stop : Option Nat} {p : Nat → Nat → String → Bool}
    {f : Nat → Nat → String → Expr} {R : Nat → Stack α → Stack α → Prop}
    (hs : MapColsSpec db stop p f R) {d : Nat} {S1 S2 : Stack α} (hR : R d S1 S2) (hns : (stop == some d) ≠ true) :
    ∀ (fs : List From) (acc : List (Level α)), fromsAllCols stop p d fs = true →
      evalFroms db S2 (fromsMapCols stop f d fs) acc = evalFroms db S1 fs acc
  | [], _, _ => rfl
  | .item i :: rest, acc, h => by
    simp only [fromsAllCols, Bool.and_eq_true] at h
    simp only [fromsMapCols, evalFroms]
    have hstep : (acc.flatMap fun lv => (evalItem db S2 lv (i.mapCols stop f d)).map fun row => lv ++ [row]) =
        (acc.flatMap fun lv => (evalItem db S1 lv i).map fun row => lv ++ [row]) := by
      congr 1; funext lv
      rw [evalItem_mapCols hs hR (hs.push d S1 S2 lv hR hns) i h.1]
    rw [hstep]
    exact evalFroms_mapCols hs hR hns rest _ h.2
  | .leftJoin is on :: rest, acc, h => by
    simp only [fromsAllCols, Bool.and_eq_true] at h
    simp only [fromsMapCols, evalFroms]
    have hstep : (acc.flatMap fun lv =>
          let ms := (crossItems db S2 (itemListMapCols stop f d is) [lv]).filter fun lv' =>
            isTrue (evalExpr db (S2 ++ [lv']) [] (on.mapCols stop f (nextDepth stop d)))
          if ms.isEmpty then [lv ++ (itemListMapCols stop f d is).map fun _ => nullRow] else ms) =
        (acc.flatMap fun lv =>
          let ms := (crossItems db S1 is [lv]).filter fun lv' => isTrue (evalExpr db (S1 ++ [lv']) [] on)
          if ms.isEmpty then [lv ++ is.map fun _ => nullRow] else ms) := by
      congr 1; funext lv
      rw [crossItems_mapCols hs hR hns is [lv] h.1.1, itemListMapCols_map_nullRow]
      have hfilt : ((crossItems db S1 is [lv]).filter fun lv' =>
            isTrue (evalExpr db (S2 ++ [lv']) [] (on.mapCols stop f (nextDepth stop d)))) =
          ((crossItems db S1 is [lv]).filter fun lv' => isTrue (evalExpr db (S1 ++ [lv']) [] on)) :=
        List.filter_congr fun lv' _ =>
          congrArg isTrue (evalExpr_mapCols hs (hs.push d S1 S2 lv' hR hns) .nil on h.1.2)
      rw [hfilt]
    rw [hstep]
    exact evalFroms_mapCols hs hR hns rest _ h.2

theorem evalSelect_mapCols {db : Tables α} {stop : Option Nat} {p : Nat → Nat → String → Bool}
    {f : Nat → Nat → String → Expr} {R : Nat → Stack α → Stack α → Prop}
    (hs : MapColsSpec db stop p f R) {d : Nat} {S1 S2 : Stack α} (hR : R d S1 S2) :
    ∀ q : Select, q.allCols stop p d = true →
      evalSelect db S2 (q.mapCols stop f d) = evalSelect db S1 q
  | .mk dis items froms filter grp ord off lim, h => by
    simp only [Select.allCols, Bool.or_eq_true, Bool.and_eq_true] at h
    simp only [Select.mapCols]
    by_cases hst : (stop == some d) = true
    · rw [if_pos hst, hs.onStop d S1 S2 hR hst]
    · rw [if_neg hst]
      have h' : ((itemsAllCols stop p (nextDepth stop d) items = true ∧ fromsAllCols stop p d froms = true) ∧
          exprsAllCols stop p (nextDepth stop d) filter = true) ∧ optExprsAllCols stop p (nextDepth stop d) grp = true := by
        rcases h with h | h; exact absurd h hst; exact h
      refine evalSelect_mk_congr db S2 S1 dis _ _ _ _ _ _ _ _ ord off lim ?_ ?_ ?_
      · rw [evalFroms_mapCols hs hR hst froms [[]] h'.1.1.2]
        apply List.filter_congr; intro cur _
        rw [holdsAll_eq_evalValues, holdsAll_eq_evalValues,
          evalValues_mapCols hs (hs.push d S1 S2 cur hR hst) .nil filter h'.1.2]
      · intro kept
        cases grp with
        | none => rfl
        | some ks =>
          cases ks with
          | nil => rfl
          | cons k ks' =>
            simp only [optExprsAllCols] at h'
            simp only [optExprsMapCols, exprsMapCols]
            have hkeys : (fun cur => evalKeys db (S2 ++ [cur]) (k.mapCols stop f (nextDepth stop d) :: exprsMapCols stop f (nextDepth stop d) ks')) =
                (fun cur => evalKeys db (S1 ++ [cur]) (k :: ks')) := by
              funext cur
              rw [evalKeys_eq_evalValues, evalKeys_eq_evalValues]
              exact evalValues_mapCols hs (hs.push d S1 S2 cur hR hst) .nil (k :: ks') h'.2
            rw [hkeys]
      · intro pr
        have hgrp : Forall2 (fun l1 l2 => R (nextDepth stop d) ((S1 ++ [pr.1]).dropLast ++ [l1]) ((S2 ++ [pr.1]).dropLast ++ [l2])) pr.2 pr.2 :=
          Forall2.refl_of_mem pr.2 fun lv _ => by
            simp only [List.dropLast_concat]
            exact hs.push d S1 S2 lv hR hst
        exact evalItems_mapCols hs (hs.push d S1 S2 pr.1 hR hst) hgrp items h'.1.1.1
  | .unionAll names a b, h => by
    simp only [Select.allCols, Bool.and_eq_true] at h
    simp only [Select.mapCols, evalSelect,
      evalSelect_mapCols hs hR a h.1, evalSelect_mapCols hs hR b h.2]
end

/-- Construct a `MapColsSpec` for pure stack-agreement framing (`f := Expr.col`). -/
theorem MapColsSpec.of_col {db : Tables α} {stop : Option Nat} {p : Nat → Nat → String → Bool}
    {R : Nat → Stack α → Stack α → Prop}
    (hpush : ∀ d S1 S2 lv, R d S1 S2 → (stop == some d) ≠ true → R (nextDepth stop d) (S1 ++ [lv]) (S2 ++ [lv]))
    (hstop : ∀ d S1 S2, R d S1 S2 → (stop == some d) = true → S1 = S2)
    (hcol : ∀ d S1 S2 l pos c, R d S1 S2 → p l pos c = true → lookupCol S2 l pos c = lookupCol S1 l pos c) :
    MapColsSpec db stop p Expr.col R :=
  ⟨hpush, hstop, fun d S1 S2 _ _ l pos c hR _ hp => hcol d S1 S2 l pos c hR hp⟩

/-- Convenience corollary for pure stack-agreement framing (`f := Expr.col`). -/
theorem evalExpr_allCols_congr {db : Tables α} {stop : Option Nat} {p : Nat → Nat → String → Bool}
    {R : Nat → Stack α → Stack α → Prop}
    (hpush : ∀ d S1 S2 lv, R d S1 S2 → R (nextDepth stop d) (S1 ++ [lv]) (S2 ++ [lv]))
    (hstop : ∀ d S1 S2, R d S1 S2 → (stop == some d) = true → S1 = S2)
    (hcol : ∀ d S1 S2 l pos c, R d S1 S2 → p l pos c = true → lookupCol S2 l pos c = lookupCol S1 l pos c)
    {d : Nat} {S1 S2 : Stack α} {grp1 grp2 : List (Level α)}
    (hR : R d S1 S2)
    (hgrp : Forall2 (fun l1 l2 => R d (S1.dropLast ++ [l1]) (S2.dropLast ++ [l2])) grp1 grp2)
    (e : Expr) (h : e.allCols stop p d = true) :
    evalExpr db S2 grp2 e = evalExpr db S1 grp1 e := by
  simpa only [e.mapCols_id stop d] using
    evalExpr_mapCols (MapColsSpec.of_col (fun d S1 S2 lv hR _ => hpush d S1 S2 lv hR) hstop hcol) hR hgrp e h

theorem evalSelect_allCols_congr {db : Tables α} {stop : Option Nat} {p : Nat → Nat → String → Bool}
    {R : Nat → Stack α → Stack α → Prop}
    (hpush : ∀ d S1 S2 lv, R d S1 S2 → R (nextDepth stop d) (S1 ++ [lv]) (S2 ++ [lv]))
    (hstop : ∀ d S1 S2, R d S1 S2 → (stop == some d) = true → S1 = S2)
    (hcol : ∀ d S1 S2 l pos c, R d S1 S2 → p l pos c = true → lookupCol S2 l pos c = lookupCol S1 l pos c)
    {d : Nat} {S1 S2 : Stack α} (hR : R d S1 S2)
    (q : Select) (h : q.allCols stop p d = true) :
    evalSelect db S2 q = evalSelect db S1 q := by
  simpa only [q.mapCols_id stop d] using
    evalSelect_mapCols (MapColsSpec.of_col (fun d S1 S2 lv hR _ => hpush d S1 S2 lv hR) hstop hcol) hR q h

theorem evalItem_allCols_congr {db : Tables α} {stop : Option Nat} {p : Nat → Nat → String → Bool}
    {R : Nat → Stack α → Stack α → Prop}
    (hpush : ∀ d S1 S2 lv, R d S1 S2 → R (nextDepth stop d) (S1 ++ [lv]) (S2 ++ [lv]))
    (hstop : ∀ d S1 S2, R d S1 S2 → (stop == some d) = true → S1 = S2)
    (hcol : ∀ d S1 S2 l pos c, R d S1 S2 → p l pos c = true → lookupCol S2 l pos c = lookupCol S1 l pos c)
    {d : Nat} {S1 S2 : Stack α} {lv1 lv2 : Level α}
    (hR : R d S1 S2) (hSlv : R (nextDepth stop d) (S1 ++ [lv1]) (S2 ++ [lv2]))
    (it : Item) (h : it.allCols stop p d = true) :
    evalItem db S2 lv2 it = evalItem db S1 lv1 it := by
  simpa only [it.mapCols_id stop d] using
    evalItem_mapCols (MapColsSpec.of_col (fun d S1 S2 lv hR _ => hpush d S1 S2 lv hR) hstop hcol) hR hSlv it h

theorem evalItems_allCols_congr {db : Tables α} {stop : Option Nat} {p : Nat → Nat → String → Bool}
    {R : Nat → Stack α → Stack α → Prop}
    (hpush : ∀ d S1 S2 lv, R d S1 S2 → R (nextDepth stop d) (S1 ++ [lv]) (S2 ++ [lv]))
    (hstop : ∀ d S1 S2, R d S1 S2 → (stop == some d) = true → S1 = S2)
    (hcol : ∀ d S1 S2 l pos c, R d S1 S2 → p l pos c = true → lookupCol S2 l pos c = lookupCol S1 l pos c)
    {d : Nat} {S1 S2 : Stack α} {grp1 grp2 : List (Level α)}
    (hR : R d S1 S2)
    (hgrp : Forall2 (fun l1 l2 => R d (S1.dropLast ++ [l1]) (S2.dropLast ++ [l2])) grp1 grp2)
    (its : List (Expr × String)) (h : itemsAllCols stop p d its = true) :
    evalItems db S2 grp2 its = evalItems db S1 grp1 its := by
  simpa only [itemsMapCols_id stop d its] using
    evalItems_mapCols (MapColsSpec.of_col (fun d S1 S2 lv hR _ => hpush d S1 S2 lv hR) hstop hcol) hR hgrp its h

theorem evalValues_allCols_congr {db : Tables α} {stop : Option Nat} {p : Nat → Nat → String → Bool}
    {R : Nat → Stack α → Stack α → Prop}
    (hpush : ∀ d S1 S2 lv, R d S1 S2 → R (nextDepth stop d) (S1 ++ [lv]) (S2 ++ [lv]))
    (hstop : ∀ d S1 S2, R d S1 S2 → (stop == some d) = true → S1 = S2)
    (hcol : ∀ d S1 S2 l pos c, R d S1 S2 → p l pos c = true → lookupCol S2 l pos c = lookupCol S1 l pos c)
    {d : Nat} {S1 S2 : Stack α} {grp1 grp2 : List (Level α)}
    (hR : R d S1 S2)
    (hgrp : Forall2 (fun l1 l2 => R d (S1.dropLast ++ [l1]) (S2.dropLast ++ [l2])) grp1 grp2)
    (xs : List Expr) (h : exprsAllCols stop p d xs = true) :
    evalValues db S2 grp2 xs = evalValues db S1 grp1 xs := by
  simpa only [exprsMapCols_id stop d xs] using
    evalValues_mapCols (MapColsSpec.of_col (fun d S1 S2 lv hR _ => hpush d S1 S2 lv hR) hstop hcol) hR hgrp xs h

end MapColsSound

/-! ## 2. Generic bottom-up AST transformer (`transformBottomUp`) -/

mutual
def Expr.transformBottomUp (onItem : Nat → Item → Item) (onSelect : Nat → Select → Select)
    (lvl : Nat) : Expr → Expr
  | .col l p c => .col l p c
  | .lit v => .lit v
  | .countStar => .countStar
  | .cmp op a b => .cmp op (a.transformBottomUp onItem onSelect lvl) (b.transformBottomUp onItem onSelect lvl)
  | .arith op a b => .arith op (a.transformBottomUp onItem onSelect lvl) (b.transformBottomUp onItem onSelect lvl)
  | .and a b => .and (a.transformBottomUp onItem onSelect lvl) (b.transformBottomUp onItem onSelect lvl)
  | .or a b => .or (a.transformBottomUp onItem onSelect lvl) (b.transformBottomUp onItem onSelect lvl)
  | .strPred op a b => .strPred op (a.transformBottomUp onItem onSelect lvl) (b.transformBottomUp onItem onSelect lvl)
  | .not a => .not (a.transformBottomUp onItem onSelect lvl)
  | .isNull a => .isNull (a.transformBottomUp onItem onSelect lvl)
  | .isNotNull a => .isNotNull (a.transformBottomUp onItem onSelect lvl)
  | .size a => .size (a.transformBottomUp onItem onSelect lvl)
  | .abs a => .abs (a.transformBottomUp onItem onSelect lvl)
  | .agg fn a => .agg fn (a.transformBottomUp onItem onSelect lvl)
  | .caseWhen arms e =>
    .caseWhen (armsTransformBottomUp onItem onSelect lvl arms) (e.transformBottomUp onItem onSelect lvl)
  | .array xs => .array (exprsTransformBottomUp onItem onSelect lvl xs)
  | .fn n xs => .fn n (exprsTransformBottomUp onItem onSelect lvl xs)
  | .exists q => .exists (q.transformBottomUp onItem onSelect lvl)
  | .sub q => .sub (q.transformBottomUp onItem onSelect lvl)

def armsTransformBottomUp (onItem : Nat → Item → Item) (onSelect : Nat → Select → Select)
    (lvl : Nat) : List (Expr × Expr) → List (Expr × Expr)
  | [] => []
  | (c, v) :: rest =>
    (c.transformBottomUp onItem onSelect lvl, v.transformBottomUp onItem onSelect lvl) ::
      armsTransformBottomUp onItem onSelect lvl rest

def exprsTransformBottomUp (onItem : Nat → Item → Item) (onSelect : Nat → Select → Select)
    (lvl : Nat) : List Expr → List Expr
  | [] => []
  | e :: rest => e.transformBottomUp onItem onSelect lvl :: exprsTransformBottomUp onItem onSelect lvl rest

def exprListsTransformBottomUp (onItem : Nat → Item → Item) (onSelect : Nat → Select → Select)
    (lvl : Nat) : List (List Expr) → List (List Expr)
  | [] => []
  | xs :: rest => exprsTransformBottomUp onItem onSelect lvl xs :: exprListsTransformBottomUp onItem onSelect lvl rest

def namedExprsTransformBottomUp (onItem : Nat → Item → Item) (onSelect : Nat → Select → Select)
    (lvl : Nat) : List (String × Expr) → List (String × Expr)
  | [] => []
  | (n, e) :: rest => (n, e.transformBottomUp onItem onSelect lvl) :: namedExprsTransformBottomUp onItem onSelect lvl rest

def keyFiltersTransformBottomUp (onItem : Nat → Item → Item) (onSelect : Nat → Select → Select)
    (lvl : Nat) : List (Nat × Expr) → List (Nat × Expr)
  | [] => []
  | (idx, e) :: rest => (idx, e.transformBottomUp onItem onSelect lvl) :: keyFiltersTransformBottomUp onItem onSelect lvl rest

def itemsTransformBottomUp (onItem : Nat → Item → Item) (onSelect : Nat → Select → Select)
    (lvl : Nat) : List (Expr × String) → List (Expr × String)
  | [] => []
  | (e, n) :: rest => (e.transformBottomUp onItem onSelect lvl, n) :: itemsTransformBottomUp onItem onSelect lvl rest

def Item.transformBottomUp (onItem : Nat → Item → Item) (onSelect : Nat → Select → Select)
    (lvl : Nat) : Item → Item
  | .table n => onItem lvl (.table n)
  | .windowAgg tbl pc wf wa => onItem lvl (.windowAgg tbl pc wf wa)
  | .derived q => onItem lvl (.derived (q.transformBottomUp onItem onSelect lvl))
  | .lateral q => onItem lvl (.lateral (q.transformBottomUp onItem onSelect (lvl + 1)))
  | .unnest e => onItem lvl (.unnest (e.transformBottomUp onItem onSelect (lvl + 1)))
  | .reach et near far tt tk sk =>
    onItem lvl (.reach et near far tt tk (exprsTransformBottomUp onItem onSelect (lvl + 1) sk))
  | .minDepthReach et near far tt tk sk =>
    onItem lvl (.minDepthReach et near far tt tk (exprsTransformBottomUp onItem onSelect (lvl + 1) sk))
  | .recTrail et near far eid tt tk tc md sk sc prior kf =>
    onItem lvl (.recTrail et near far eid tt tk tc md
      (exprsTransformBottomUp onItem onSelect (lvl + 1) sk)
      (namedExprsTransformBottomUp onItem onSelect (lvl + 1) sc)
      (exprListsTransformBottomUp onItem onSelect (lvl + 1) prior)
      (keyFiltersTransformBottomUp onItem onSelect (lvl + 1) kf))
  | .magicRecTrail seed et near far eid tt tk tc md kf =>
    onItem lvl (.magicRecTrail (seed.transformBottomUp onItem onSelect lvl) et near far eid tt tk tc md
      (keyFiltersTransformBottomUp onItem onSelect lvl kf))

def itemListTransformBottomUp (onItem : Nat → Item → Item) (onSelect : Nat → Select → Select)
    (lvl : Nat) : List Item → List Item
  | [] => []
  | i :: rest => i.transformBottomUp onItem onSelect lvl :: itemListTransformBottomUp onItem onSelect lvl rest

def fromsTransformBottomUp (onItem : Nat → Item → Item) (onSelect : Nat → Select → Select)
    (lvl : Nat) : List From → List From
  | [] => []
  | .item i :: rest => .item (i.transformBottomUp onItem onSelect lvl) :: fromsTransformBottomUp onItem onSelect lvl rest
  | .leftJoin is on :: rest =>
    .leftJoin (itemListTransformBottomUp onItem onSelect lvl is)
      (on.transformBottomUp onItem onSelect (lvl + 1)) ::
      fromsTransformBottomUp onItem onSelect lvl rest

def optExprsTransformBottomUp (onItem : Nat → Item → Item) (onSelect : Nat → Select → Select)
    (lvl : Nat) : Option (List Expr) → Option (List Expr)
  | none => none
  | some ks => some (exprsTransformBottomUp onItem onSelect lvl ks)

def Select.transformBottomUp (onItem : Nat → Item → Item) (onSelect : Nat → Select → Select)
    (lvl : Nat) : Select → Select
  | .mk d items froms filter grp ord off lim =>
    onSelect lvl (.mk d
      (itemsTransformBottomUp onItem onSelect (lvl + 1) items)
      (fromsTransformBottomUp onItem onSelect lvl froms)
      (exprsTransformBottomUp onItem onSelect (lvl + 1) filter)
      (optExprsTransformBottomUp onItem onSelect (lvl + 1) grp) ord off lim)
  | .unionAll names a b =>
    .unionAll names (a.transformBottomUp onItem onSelect lvl) (b.transformBottomUp onItem onSelect lvl)
end

theorem itemsTransformBottomUp_names (onItem : Nat → Item → Item) (onSelect : Nat → Select → Select)
    (lvl : Nat) :
    ∀ its : List (Expr × String), (itemsTransformBottomUp onItem onSelect lvl its).map Prod.snd = its.map Prod.snd
  | [] => rfl
  | (_, _) :: rest => by simp [itemsTransformBottomUp, itemsTransformBottomUp_names onItem onSelect lvl rest]

theorem itemListTransformBottomUp_map_nullRow {α : Type} (onItem : Nat → Item → Item)
    (onSelect : Nat → Select → Select) (lvl : Nat) :
    ∀ is : List Item,
      (itemListTransformBottomUp onItem onSelect lvl is).map (fun _ => nullRow (α := α)) =
        is.map (fun _ => nullRow (α := α))
  | [] => rfl
  | _ :: rest => by simp [itemListTransformBottomUp, itemListTransformBottomUp_map_nullRow onItem onSelect lvl rest]

theorem Select.transformBottomUp_outputNames (onItem : Nat → Item → Item)
    (onSelect : Nat → Select → Select)
    (hnames : ∀ lvl q, (onSelect lvl q).outputNames = q.outputNames) (lvl : Nat) :
    ∀ q : Select, (q.transformBottomUp onItem onSelect lvl).outputNames = q.outputNames
  | .mk .. => by
    rw [Select.transformBottomUp, hnames]
    simp [Select.outputNames, itemsTransformBottomUp_names]
  | .unionAll .. => by simp [Select.transformBottomUp, Select.outputNames]

section TransformBottomUpSound
variable {α : Type} [Scalar α] [DecidableEq α]

mutual
theorem evalExpr_transformBottomUp {db : Tables α}
    {onItem : Nat → Item → Item} {onSelect : Nat → Select → Select}
    (honItem : ∀ (S : Stack α) (cur : Level α) (it : Item),
      evalItem db S cur (onItem S.length it) = evalItem db S cur it)
    (honSelect : ∀ (S : Stack α) (q : Select),
      evalSelect db S (onSelect S.length q) = evalSelect db S q)
    (S : Stack α) (grp : List (Level α)) (hne : S ≠ [] ∨ grp = []) :
    ∀ e : Expr, evalExpr db S grp (e.transformBottomUp onItem onSelect S.length) = evalExpr db S grp e
  | .col .. | .lit _ | .countStar => rfl
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b => by
    simp only [Expr.transformBottomUp, evalExpr,
      evalExpr_transformBottomUp honItem honSelect S grp hne a,
      evalExpr_transformBottomUp honItem honSelect S grp hne b]
  | .not a | .isNull a | .isNotNull a | .size a | .abs a => by
    simp only [Expr.transformBottomUp, evalExpr,
      evalExpr_transformBottomUp honItem honSelect S grp hne a]
  | .caseWhen arms e => by
    simp only [Expr.transformBottomUp, evalExpr,
      evalArms_transformBottomUp honItem honSelect S grp hne arms,
      evalExpr_transformBottomUp honItem honSelect S grp hne e]
  | .array xs | .fn _ xs => by
    simp only [Expr.transformBottomUp, evalExpr,
      evalValues_transformBottomUp honItem honSelect S grp hne xs]
  | .agg fn a => by
    simp only [Expr.transformBottomUp, evalExpr]
    congr 1
    rcases hne with hSne | rfl
    · apply List.map_congr_left; intro x _
      have hlen : S.length = (S.dropLast ++ [x]).length := by
        cases hS : S with
        | nil => exact absurd hS hSne
        | cons _ _ => simp
      rw [hlen]
      exact evalExpr_transformBottomUp honItem honSelect (S.dropLast ++ [x]) [] (Or.inr rfl) a
    · rfl
  | .exists q => by
    simp only [Expr.transformBottomUp, evalExpr, evalSelect_transformBottomUp honItem honSelect S q]
  | .sub q => by
    simp only [Expr.transformBottomUp, evalExpr, evalSelect_transformBottomUp honItem honSelect S q]

theorem evalArms_transformBottomUp {db : Tables α}
    {onItem : Nat → Item → Item} {onSelect : Nat → Select → Select}
    (honItem : ∀ (S : Stack α) (cur : Level α) (it : Item),
      evalItem db S cur (onItem S.length it) = evalItem db S cur it)
    (honSelect : ∀ (S : Stack α) (q : Select),
      evalSelect db S (onSelect S.length q) = evalSelect db S q)
    (S : Stack α) (grp : List (Level α)) (hne : S ≠ [] ∨ grp = []) :
    ∀ arms : List (Expr × Expr),
      evalArms db S grp (armsTransformBottomUp onItem onSelect S.length arms) = evalArms db S grp arms
  | [] => rfl
  | (c, v) :: rest => by
    simp only [armsTransformBottomUp, evalArms,
      evalExpr_transformBottomUp honItem honSelect S grp hne c,
      evalExpr_transformBottomUp honItem honSelect S grp hne v,
      evalArms_transformBottomUp honItem honSelect S grp hne rest]

theorem evalValues_transformBottomUp {db : Tables α}
    {onItem : Nat → Item → Item} {onSelect : Nat → Select → Select}
    (honItem : ∀ (S : Stack α) (cur : Level α) (it : Item),
      evalItem db S cur (onItem S.length it) = evalItem db S cur it)
    (honSelect : ∀ (S : Stack α) (q : Select),
      evalSelect db S (onSelect S.length q) = evalSelect db S q)
    (S : Stack α) (grp : List (Level α)) (hne : S ≠ [] ∨ grp = []) :
    ∀ xs : List Expr,
      evalValues db S grp (exprsTransformBottomUp onItem onSelect S.length xs) = evalValues db S grp xs
  | [] => rfl
  | e :: rest => by
    simp only [exprsTransformBottomUp, evalValues,
      evalExpr_transformBottomUp honItem honSelect S grp hne e,
      evalValues_transformBottomUp honItem honSelect S grp hne rest]

theorem evalValueLists_transformBottomUp {db : Tables α}
    {onItem : Nat → Item → Item} {onSelect : Nat → Select → Select}
    (honItem : ∀ (S : Stack α) (cur : Level α) (it : Item),
      evalItem db S cur (onItem S.length it) = evalItem db S cur it)
    (honSelect : ∀ (S : Stack α) (q : Select),
      evalSelect db S (onSelect S.length q) = evalSelect db S q)
    (S : Stack α) (grp : List (Level α)) (hne : S ≠ [] ∨ grp = []) :
    ∀ xss : List (List Expr),
      evalValueLists db S grp (exprListsTransformBottomUp onItem onSelect S.length xss) =
        evalValueLists db S grp xss
  | [] => rfl
  | xs :: rest => by
    simp only [exprListsTransformBottomUp, evalValueLists,
      evalValues_transformBottomUp honItem honSelect S grp hne xs,
      evalValueLists_transformBottomUp honItem honSelect S grp hne rest]

theorem evalNamedExprs_transformBottomUp {db : Tables α}
    {onItem : Nat → Item → Item} {onSelect : Nat → Select → Select}
    (honItem : ∀ (S : Stack α) (cur : Level α) (it : Item),
      evalItem db S cur (onItem S.length it) = evalItem db S cur it)
    (honSelect : ∀ (S : Stack α) (q : Select),
      evalSelect db S (onSelect S.length q) = evalSelect db S q)
    (S : Stack α) (grp : List (Level α)) (hne : S ≠ [] ∨ grp = []) :
    ∀ xs : List (String × Expr),
      evalNamedExprs db S grp (namedExprsTransformBottomUp onItem onSelect S.length xs) =
        evalNamedExprs db S grp xs
  | [] => rfl
  | (_, e) :: rest => by
    simp only [namedExprsTransformBottomUp, evalNamedExprs,
      evalExpr_transformBottomUp honItem honSelect S grp hne e,
      evalNamedExprs_transformBottomUp honItem honSelect S grp hne rest]

theorem evalKeyFilters_transformBottomUp {db : Tables α}
    {onItem : Nat → Item → Item} {onSelect : Nat → Select → Select}
    (honItem : ∀ (S : Stack α) (cur : Level α) (it : Item),
      evalItem db S cur (onItem S.length it) = evalItem db S cur it)
    (honSelect : ∀ (S : Stack α) (q : Select),
      evalSelect db S (onSelect S.length q) = evalSelect db S q)
    (S : Stack α) (grp : List (Level α)) (hne : S ≠ [] ∨ grp = []) :
    ∀ kf : List (Nat × Expr),
      evalKeyFilters db S grp (keyFiltersTransformBottomUp onItem onSelect S.length kf) =
        evalKeyFilters db S grp kf
  | [] => rfl
  | (_, e) :: rest => by
    simp only [keyFiltersTransformBottomUp, evalKeyFilters,
      evalExpr_transformBottomUp honItem honSelect S grp hne e,
      evalKeyFilters_transformBottomUp honItem honSelect S grp hne rest]

theorem evalItems_transformBottomUp {db : Tables α}
    {onItem : Nat → Item → Item} {onSelect : Nat → Select → Select}
    (honItem : ∀ (S : Stack α) (cur : Level α) (it : Item),
      evalItem db S cur (onItem S.length it) = evalItem db S cur it)
    (honSelect : ∀ (S : Stack α) (q : Select),
      evalSelect db S (onSelect S.length q) = evalSelect db S q)
    (S : Stack α) (grp : List (Level α)) (hne : S ≠ [] ∨ grp = []) :
    ∀ its : List (Expr × String),
      evalItems db S grp (itemsTransformBottomUp onItem onSelect S.length its) =
        evalItems db S grp its
  | [] => rfl
  | (e, _) :: rest => by
    simp only [itemsTransformBottomUp, evalItems,
      evalExpr_transformBottomUp honItem honSelect S grp hne e,
      evalItems_transformBottomUp honItem honSelect S grp hne rest]

theorem evalItem_transformBottomUp {db : Tables α}
    {onItem : Nat → Item → Item} {onSelect : Nat → Select → Select}
    (honItem : ∀ (S : Stack α) (cur : Level α) (it : Item),
      evalItem db S cur (onItem S.length it) = evalItem db S cur it)
    (honSelect : ∀ (S : Stack α) (q : Select),
      evalSelect db S (onSelect S.length q) = evalSelect db S q)
    (S : Stack α) (cur : Level α) :
    ∀ it : Item, evalItem db S cur (it.transformBottomUp onItem onSelect S.length) = evalItem db S cur it
  | .table n => honItem S cur (.table n)
  | .derived q => by
    rw [Item.transformBottomUp, honItem]
    simp only [evalItem, evalSelect_transformBottomUp honItem honSelect S q]
  | .lateral q => by
    rw [Item.transformBottomUp, honItem]
    have hlen : S.length + 1 = (S ++ [cur]).length := by simp
    simp only [evalItem, hlen, evalSelect_transformBottomUp honItem honSelect (S ++ [cur]) q]
  | .unnest e => by
    rw [Item.transformBottomUp, honItem]
    have hlen : S.length + 1 = (S ++ [cur]).length := by simp
    simp only [evalItem, hlen, evalExpr_transformBottomUp honItem honSelect (S ++ [cur]) [] (Or.inr rfl) e]
  | .reach et near far tt tk sk => by
    rw [Item.transformBottomUp, honItem]
    have hlen : S.length + 1 = (S ++ [cur]).length := by simp
    simp only [evalItem, hlen, evalValues_transformBottomUp honItem honSelect (S ++ [cur]) [] (Or.inr rfl) sk]
  | .minDepthReach et near far tt tk sk => by
    rw [Item.transformBottomUp, honItem]
    have hlen : S.length + 1 = (S ++ [cur]).length := by simp
    simp only [evalItem, hlen, evalValues_transformBottomUp honItem honSelect (S ++ [cur]) [] (Or.inr rfl) sk]
  | .windowAgg tbl pc wf wa => by
    rw [Item.transformBottomUp, honItem]
  | .recTrail et near far eid tt tk tc md sk sc prior kf => by
    rw [Item.transformBottomUp, honItem]
    have hlen : S.length + 1 = (S ++ [cur]).length := by simp
    simp only [evalItem, hlen,
      evalValues_transformBottomUp honItem honSelect (S ++ [cur]) [] (Or.inr rfl) sk,
      evalNamedExprs_transformBottomUp honItem honSelect (S ++ [cur]) [] (Or.inr rfl) sc,
      evalValueLists_transformBottomUp honItem honSelect (S ++ [cur]) [] (Or.inr rfl) prior,
      evalKeyFilters_transformBottomUp honItem honSelect (S ++ [cur]) [] (Or.inr rfl) kf]
  | .magicRecTrail seed et near far eid tt tk tc md kf => by
    rw [Item.transformBottomUp, honItem]
    simp only [evalItem,
      evalSelect_transformBottomUp honItem honSelect S seed,
      evalKeyFilters_transformBottomUp honItem honSelect S [] (Or.inr rfl) kf]

theorem crossItems_transformBottomUp {db : Tables α}
    {onItem : Nat → Item → Item} {onSelect : Nat → Select → Select}
    (honItem : ∀ (S : Stack α) (cur : Level α) (it : Item),
      evalItem db S cur (onItem S.length it) = evalItem db S cur it)
    (honSelect : ∀ (S : Stack α) (q : Select),
      evalSelect db S (onSelect S.length q) = evalSelect db S q)
    (S : Stack α) :
    ∀ (is : List Item) (acc : List (Level α)),
      crossItems db S (itemListTransformBottomUp onItem onSelect S.length is) acc =
        crossItems db S is acc
  | [], _ => rfl
  | i :: rest, acc => by
    simp only [itemListTransformBottomUp, crossItems]
    have hstep : (acc.flatMap fun lv => (evalItem db S lv (i.transformBottomUp onItem onSelect S.length)).map fun row => lv ++ [row]) =
        (acc.flatMap fun lv => (evalItem db S lv i).map fun row => lv ++ [row]) := by
      congr 1; funext lv
      rw [evalItem_transformBottomUp honItem honSelect S lv i]
    rw [hstep]
    exact crossItems_transformBottomUp honItem honSelect S rest _

theorem evalFroms_transformBottomUp {db : Tables α}
    {onItem : Nat → Item → Item} {onSelect : Nat → Select → Select}
    (honItem : ∀ (S : Stack α) (cur : Level α) (it : Item),
      evalItem db S cur (onItem S.length it) = evalItem db S cur it)
    (honSelect : ∀ (S : Stack α) (q : Select),
      evalSelect db S (onSelect S.length q) = evalSelect db S q)
    (S : Stack α) :
    ∀ (fs : List From) (acc : List (Level α)),
      evalFroms db S (fromsTransformBottomUp onItem onSelect S.length fs) acc =
        evalFroms db S fs acc
  | [], _ => rfl
  | .item i :: rest, acc => by
    simp only [fromsTransformBottomUp, evalFroms]
    have hstep : (acc.flatMap fun lv => (evalItem db S lv (i.transformBottomUp onItem onSelect S.length)).map fun row => lv ++ [row]) =
        (acc.flatMap fun lv => (evalItem db S lv i).map fun row => lv ++ [row]) := by
      congr 1; funext lv
      rw [evalItem_transformBottomUp honItem honSelect S lv i]
    rw [hstep]
    exact evalFroms_transformBottomUp honItem honSelect S rest _
  | .leftJoin is on :: rest, acc => by
    simp only [fromsTransformBottomUp, evalFroms]
    have hstep : (acc.flatMap fun lv =>
          let ms := (crossItems db S (itemListTransformBottomUp onItem onSelect S.length is) [lv]).filter fun lv' =>
            isTrue (evalExpr db (S ++ [lv']) [] (on.transformBottomUp onItem onSelect (S.length + 1)))
          if ms.isEmpty then [lv ++ (itemListTransformBottomUp onItem onSelect S.length is).map fun _ => nullRow] else ms) =
        (acc.flatMap fun lv =>
          let ms := (crossItems db S is [lv]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)
          if ms.isEmpty then [lv ++ is.map fun _ => nullRow] else ms) := by
      congr 1; funext lv
      rw [crossItems_transformBottomUp honItem honSelect S is [lv], itemListTransformBottomUp_map_nullRow]
      have hfilt : ((crossItems db S is [lv]).filter fun lv' =>
            isTrue (evalExpr db (S ++ [lv']) [] (on.transformBottomUp onItem onSelect (S.length + 1)))) =
          ((crossItems db S is [lv]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)) :=
        List.filter_congr fun lv' _ => by
          have hlen : S.length + 1 = (S ++ [lv']).length := by simp
          rw [hlen]
          exact congrArg isTrue (evalExpr_transformBottomUp honItem honSelect (S ++ [lv']) [] (Or.inr rfl) on)
      rw [hfilt]
    rw [hstep]
    exact evalFroms_transformBottomUp honItem honSelect S rest _

theorem evalSelect_transformBottomUp {db : Tables α}
    {onItem : Nat → Item → Item} {onSelect : Nat → Select → Select}
    (honItem : ∀ (S : Stack α) (cur : Level α) (it : Item),
      evalItem db S cur (onItem S.length it) = evalItem db S cur it)
    (honSelect : ∀ (S : Stack α) (q : Select),
      evalSelect db S (onSelect S.length q) = evalSelect db S q)
    (S : Stack α) :
    ∀ q : Select, evalSelect db S (q.transformBottomUp onItem onSelect S.length) = evalSelect db S q
  | .mk d items froms filter grp ord off lim => by
    rw [Select.transformBottomUp, honSelect]
    refine evalSelect_mk_congr db S S d _ _ _ _ _ _ _ _ ord off lim ?_ ?_ ?_
    · rw [evalFroms_transformBottomUp honItem honSelect S froms [[]]]
      apply List.filter_congr; intro cur _
      have hlen : S.length + 1 = (S ++ [cur]).length := by simp
      rw [holdsAll_eq_evalValues, holdsAll_eq_evalValues, hlen,
        evalValues_transformBottomUp honItem honSelect (S ++ [cur]) [] (Or.inr rfl) filter]
    · intro kept
      cases grp with
      | none => rfl
      | some ks =>
        cases ks with
        | nil => rfl
        | cons k ks' =>
          simp only [optExprsTransformBottomUp, exprsTransformBottomUp]
          have hkeys : (fun cur => evalKeys db (S ++ [cur])
                (k.transformBottomUp onItem onSelect (S.length + 1) ::
                  exprsTransformBottomUp onItem onSelect (S.length + 1) ks')) =
              (fun cur => evalKeys db (S ++ [cur]) (k :: ks')) := by
            funext cur
            have hlen : S.length + 1 = (S ++ [cur]).length := by simp
            rw [evalKeys_eq_evalValues, evalKeys_eq_evalValues, hlen]
            exact evalValues_transformBottomUp honItem honSelect (S ++ [cur]) [] (Or.inr rfl) (k :: ks')
          rw [hkeys]
    · intro pr
      have hlen : S.length + 1 = (S ++ [pr.1]).length := by simp
      rw [hlen]
      exact evalItems_transformBottomUp honItem honSelect (S ++ [pr.1]) pr.2 (Or.inl (by simp)) items
  | .unionAll names a b => by
    simp only [Select.transformBottomUp, evalSelect,
      evalSelect_transformBottomUp honItem honSelect S a,
      evalSelect_transformBottomUp honItem honSelect S b]
end

end TransformBottomUpSound

/-! ## 3. Generic derived-subquery bottom-up transformer (`transformDerived`) -/

mutual
def fromsTransformDerived (onSelect : Select → Select) : List From → List From
  | [] => []
  | .item (.derived q) :: rest => .item (.derived (q.transformDerived onSelect)) :: fromsTransformDerived onSelect rest
  | .item i :: rest => .item i :: fromsTransformDerived onSelect rest
  | .leftJoin is on :: rest => .leftJoin (itemListTransformDerived onSelect is) on :: fromsTransformDerived onSelect rest

def itemListTransformDerived (onSelect : Select → Select) : List Item → List Item
  | [] => []
  | .derived q :: rest => .derived (q.transformDerived onSelect) :: itemListTransformDerived onSelect rest
  | i :: rest => i :: itemListTransformDerived onSelect rest

def Select.transformDerived (onSelect : Select → Select) : Select → Select
  | .mk d items froms filter grp ord off lim =>
    onSelect (.mk d items (fromsTransformDerived onSelect froms) filter grp ord off lim)
  | .unionAll names a b =>
    .unionAll names (a.transformDerived onSelect) (b.transformDerived onSelect)
end

theorem itemListTransformDerived_map_nullRow {α : Type} (onSelect : Select → Select) :
    ∀ is : List Item,
      (itemListTransformDerived onSelect is).map (fun _ => nullRow (α := α)) =
        is.map (fun _ => nullRow (α := α))
  | [] => rfl
  | .derived _ :: rest => by simp [itemListTransformDerived, itemListTransformDerived_map_nullRow onSelect rest]
  | .table _ :: rest | .windowAgg .. :: rest | .lateral _ :: rest | .unnest _ :: rest | .reach .. :: rest
  | .minDepthReach .. :: rest | .recTrail .. :: rest | .magicRecTrail .. :: rest => by
    simp [itemListTransformDerived, itemListTransformDerived_map_nullRow onSelect rest]

theorem Select.transformDerived_outputNames (onSelect : Select → Select)
    (hnames : ∀ q, (onSelect q).outputNames = q.outputNames) :
    ∀ q : Select, (q.transformDerived onSelect).outputNames = q.outputNames
  | .mk .. => by rw [Select.transformDerived, hnames]; rfl
  | .unionAll .. => rfl

section TransformDerivedSound
variable {α : Type} [Scalar α] [DecidableEq α]

mutual
theorem crossItems_transformDerived {db : Tables α} {onSelect : Select → Select}
    (hon : ∀ q, evalSelect db [] (onSelect q) = evalSelect db [] q) :
    ∀ (is : List Item) (acc : List (Level α)),
      crossItems db [] (itemListTransformDerived onSelect is) acc = crossItems db [] is acc
  | [], _ => rfl
  | .derived q :: rest, acc => by
    simp only [itemListTransformDerived, crossItems, evalItem,
      evalSelect_transformDerived hon q]
    exact crossItems_transformDerived hon rest _
  | .table _ :: rest, acc | .windowAgg .. :: rest, acc | .lateral _ :: rest, acc | .unnest _ :: rest, acc | .reach .. :: rest, acc
  | .minDepthReach .. :: rest, acc | .recTrail .. :: rest, acc | .magicRecTrail .. :: rest, acc => by
    simp only [itemListTransformDerived, crossItems]
    exact crossItems_transformDerived hon rest _

theorem evalFroms_transformDerived {db : Tables α} {onSelect : Select → Select}
    (hon : ∀ q, evalSelect db [] (onSelect q) = evalSelect db [] q) :
    ∀ (fs : List From) (acc : List (Level α)),
      evalFroms db [] (fromsTransformDerived onSelect fs) acc = evalFroms db [] fs acc
  | [], _ => rfl
  | .item (.derived q) :: rest, acc => by
    simp only [fromsTransformDerived, evalFroms, evalItem,
      evalSelect_transformDerived hon q]
    exact evalFroms_transformDerived hon rest _
  | .item (.table _) :: rest, acc | .item (.windowAgg ..) :: rest, acc | .item (.lateral _) :: rest, acc | .item (.unnest _) :: rest, acc
  | .item (.reach ..) :: rest, acc | .item (.minDepthReach ..) :: rest, acc
  | .item (.recTrail ..) :: rest, acc | .item (.magicRecTrail ..) :: rest, acc => by
    simp only [fromsTransformDerived, evalFroms]
    exact evalFroms_transformDerived hon rest _
  | .leftJoin is on :: rest, acc => by
    simp only [fromsTransformDerived, evalFroms]
    have hstep : (acc.flatMap fun lv =>
          let ms := (crossItems db [] (itemListTransformDerived onSelect is) [lv]).filter fun lv' =>
            isTrue (evalExpr db ([] ++ [lv']) [] on)
          if ms.isEmpty then [lv ++ (itemListTransformDerived onSelect is).map fun _ => nullRow] else ms) =
        (acc.flatMap fun lv =>
          let ms := (crossItems db [] is [lv]).filter fun lv' => isTrue (evalExpr db ([] ++ [lv']) [] on)
          if ms.isEmpty then [lv ++ is.map fun _ => nullRow] else ms) := by
      congr 1; funext lv
      rw [crossItems_transformDerived hon is [lv], itemListTransformDerived_map_nullRow]
    rw [hstep]
    exact evalFroms_transformDerived hon rest _

theorem evalSelect_transformDerived {db : Tables α} {onSelect : Select → Select}
    (hon : ∀ q, evalSelect db [] (onSelect q) = evalSelect db [] q) :
    ∀ q : Select, evalSelect db [] (q.transformDerived onSelect) = evalSelect db [] q
  | .mk d items froms filter grp ord off lim => by
    rw [Select.transformDerived, hon]
    refine evalSelect_mk_congr db [] [] d _ _ _ _ _ _ _ _ ord off lim ?_ (fun _ => rfl) (fun _ => rfl)
    rw [evalFroms_transformDerived hon froms [[]]]
  | .unionAll names a b => by
    simp only [Select.transformDerived, evalSelect,
      evalSelect_transformDerived hon a, evalSelect_transformDerived hon b]
end

end TransformDerivedSound

/-! ## 4. Flat-expression combinators (`flatAll`, `flatCollect`, `flatMapCols`)

For expressions with no subqueries (`.exists` / `.sub`), structural recursion
over `Expr`, `List (Expr × Expr)`, and `List Expr` suffices directly without
`Nat.strongRecOn`. -/

/-- How `flatAll` handles `.countStar` and `.agg`. -/
inductive AggMode where
  | recurse  -- check aggregate body (e.g. `Expr.flat`, `Expr.noPosFrom`)
  | skip     -- accept `.agg` without checking body (e.g. `Expr.noBareCol` on empty group)
  | reject   -- reject `.countStar` and `.agg` (e.g. `Expr.liftable`)

mutual
def Expr.flatAll (agg : AggMode) (p : Nat → Nat → String → Bool) : Expr → Bool
  | .col l pos c => p l pos c
  | .lit _ => true
  | .countStar => match agg with | .reject => false | _ => true
  | .agg _ a => match agg with | .recurse => a.flatAll agg p | .skip => true | .reject => false
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b =>
    a.flatAll agg p && b.flatAll agg p
  | .not a | .isNull a | .isNotNull a | .size a | .abs a => a.flatAll agg p
  | .caseWhen arms e => armsFlatAll agg p arms && e.flatAll agg p
  | .array xs | .fn _ xs => exprsFlatAll agg p xs
  | .exists _ | .sub _ => false

def armsFlatAll (agg : AggMode) (p : Nat → Nat → String → Bool) : List (Expr × Expr) → Bool
  | [] => true
  | (c, v) :: rest => c.flatAll agg p && v.flatAll agg p && armsFlatAll agg p rest

def exprsFlatAll (agg : AggMode) (p : Nat → Nat → String → Bool) : List Expr → Bool
  | [] => true
  | e :: rest => e.flatAll agg p && exprsFlatAll agg p rest
end

@[simp] theorem exprsFlatAll_nil (agg : AggMode) (p : Nat → Nat → String → Bool) :
    exprsFlatAll agg p [] = true := rfl
@[simp] theorem exprsFlatAll_cons (agg : AggMode) (p : Nat → Nat → String → Bool)
    (e : Expr) (rest : List Expr) :
    exprsFlatAll agg p (e :: rest) = (e.flatAll agg p && exprsFlatAll agg p rest) := rfl

mutual
theorem Expr.flatAll_mono {agg : AggMode} {p q : Nat → Nat → String → Bool}
    (hpq : ∀ l pos c, p l pos c = true → q l pos c = true) :
    ∀ e : Expr, e.flatAll agg p = true → e.flatAll agg q = true
  | .col l pos c, h => hpq l pos c h
  | .lit _, _ => rfl
  | .countStar, h => h
  | .agg _ a, h => by
    cases agg with
    | recurse => exact a.flatAll_mono hpq h
    | skip => rfl
    | reject => exact h
  | .cmp _ a b, h | .arith _ a b, h | .and a b, h | .or a b, h | .strPred _ a b, h => by
    simp only [Expr.flatAll, Bool.and_eq_true] at h ⊢
    exact ⟨a.flatAll_mono hpq h.1, b.flatAll_mono hpq h.2⟩
  | .not a, h | .isNull a, h | .isNotNull a, h | .size a, h | .abs a, h =>
    a.flatAll_mono hpq h
  | .caseWhen arms e, h => by
    simp only [Expr.flatAll, Bool.and_eq_true] at h ⊢
    exact ⟨armsFlatAll_mono hpq arms h.1, e.flatAll_mono hpq h.2⟩
  | .array xs, h | .fn _ xs, h => exprsFlatAll_mono hpq xs h
  | .exists _, h | .sub _, h => h

theorem armsFlatAll_mono {agg : AggMode} {p q : Nat → Nat → String → Bool}
    (hpq : ∀ l pos c, p l pos c = true → q l pos c = true) :
    ∀ arms : List (Expr × Expr), armsFlatAll agg p arms = true → armsFlatAll agg q arms = true
  | [], _ => rfl
  | (c, v) :: rest, h => by
    simp only [armsFlatAll, Bool.and_eq_true] at h ⊢
    exact ⟨⟨c.flatAll_mono hpq h.1.1, v.flatAll_mono hpq h.1.2⟩, armsFlatAll_mono hpq rest h.2⟩

theorem exprsFlatAll_mono {agg : AggMode} {p q : Nat → Nat → String → Bool}
    (hpq : ∀ l pos c, p l pos c = true → q l pos c = true) :
    ∀ xs : List Expr, exprsFlatAll agg p xs = true → exprsFlatAll agg q xs = true
  | [], _ => rfl
  | e :: rest, h => by
    simp only [exprsFlatAll, Bool.and_eq_true] at h ⊢
    exact ⟨e.flatAll_mono hpq h.1, exprsFlatAll_mono hpq rest h.2⟩
end

mutual
def Expr.flatCollect {β : Type} (f : Nat → Nat → String → List β) : Expr → List β
  | .col l pos c => f l pos c
  | .lit _ | .countStar | .exists _ | .sub _ => []
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b =>
    a.flatCollect f ++ b.flatCollect f
  | .not a | .isNull a | .isNotNull a | .size a | .abs a | .agg _ a => a.flatCollect f
  | .caseWhen arms e => armsFlatCollect f arms ++ e.flatCollect f
  | .array xs | .fn _ xs => exprsFlatCollect f xs

def armsFlatCollect {β : Type} (f : Nat → Nat → String → List β) : List (Expr × Expr) → List β
  | [] => []
  | (c, v) :: rest => c.flatCollect f ++ v.flatCollect f ++ armsFlatCollect f rest

def exprsFlatCollect {β : Type} (f : Nat → Nat → String → List β) : List Expr → List β
  | [] => []
  | e :: rest => e.flatCollect f ++ exprsFlatCollect f rest
end

abbrev Expr.flatCols (e : Expr) : List (Nat × Nat × String) :=
  e.flatCollect fun l pos c => [(l, pos, c)]
abbrev armsFlatCols (arms : List (Expr × Expr)) : List (Nat × Nat × String) :=
  armsFlatCollect (fun l pos c => [(l, pos, c)]) arms
abbrev exprsFlatCols (xs : List Expr) : List (Nat × Nat × String) :=
  exprsFlatCollect (fun l pos c => [(l, pos, c)]) xs

mutual
theorem mem_flatCollect_of_mem_flatCols {β : Type} {f : Nat → Nat → String → List β} :
    ∀ (e : Expr) {l pos : Nat} {c : String} {x : β},
      (l, pos, c) ∈ e.flatCols → x ∈ f l pos c → x ∈ e.flatCollect f
  | .col .., _, _, _, _, hm, hx => by
    simp only [Expr.flatCols, Expr.flatCollect, List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl, rfl⟩ := hm; exact hx
  | .lit _, _, _, _, _, hm, _ | .countStar, _, _, _, _, hm, _
  | .exists _, _, _, _, _, hm, _ | .sub _, _, _, _, _, hm, _ => by
    simp [Expr.flatCols, Expr.flatCollect] at hm
  | .cmp _ a b, _, _, _, _, hm, hx | .arith _ a b, _, _, _, _, hm, hx
  | .and a b, _, _, _, _, hm, hx | .or a b, _, _, _, _, hm, hx | .strPred _ a b, _, _, _, _, hm, hx => by
    simp only [Expr.flatCols, Expr.flatCollect, List.mem_append] at hm ⊢
    exact hm.elim (fun h => .inl (mem_flatCollect_of_mem_flatCols a h hx))
      (fun h => .inr (mem_flatCollect_of_mem_flatCols b h hx))
  | .not a, _, _, _, _, hm, hx | .isNull a, _, _, _, _, hm, hx | .isNotNull a, _, _, _, _, hm, hx
  | .size a, _, _, _, _, hm, hx | .abs a, _, _, _, _, hm, hx | .agg _ a, _, _, _, _, hm, hx =>
    mem_flatCollect_of_mem_flatCols a hm hx
  | .caseWhen arms e, _, _, _, _, hm, hx => by
    simp only [Expr.flatCols, Expr.flatCollect, List.mem_append] at hm ⊢
    exact hm.elim (fun h => .inl (mem_armsFlatCollect_of_mem_armsFlatCols arms h hx))
      (fun h => .inr (mem_flatCollect_of_mem_flatCols e h hx))
  | .array xs, _, _, _, _, hm, hx | .fn _ xs, _, _, _, _, hm, hx =>
    mem_exprsFlatCollect_of_mem_exprsFlatCols xs hm hx

theorem mem_armsFlatCollect_of_mem_armsFlatCols {β : Type} {f : Nat → Nat → String → List β} :
    ∀ (arms : List (Expr × Expr)) {l pos : Nat} {c : String} {x : β},
      (l, pos, c) ∈ armsFlatCols arms → x ∈ f l pos c → x ∈ armsFlatCollect f arms
  | [], _, _, _, _, hm, _ => by simp [armsFlatCols, armsFlatCollect] at hm
  | (cond, val) :: rest, _, _, _, _, hm, hx => by
    simp only [armsFlatCols, armsFlatCollect, List.mem_append] at hm ⊢
    rcases hm with (h | h) | h
    · exact .inl (.inl (mem_flatCollect_of_mem_flatCols cond h hx))
    · exact .inl (.inr (mem_flatCollect_of_mem_flatCols val h hx))
    · exact .inr (mem_armsFlatCollect_of_mem_armsFlatCols rest h hx)

theorem mem_exprsFlatCollect_of_mem_exprsFlatCols {β : Type} {f : Nat → Nat → String → List β} :
    ∀ (xs : List Expr) {l pos : Nat} {c : String} {x : β},
      (l, pos, c) ∈ exprsFlatCols xs → x ∈ f l pos c → x ∈ exprsFlatCollect f xs
  | [], _, _, _, _, hm, _ => by simp [exprsFlatCols, exprsFlatCollect] at hm
  | e :: rest, _, _, _, _, hm, hx => by
    simp only [exprsFlatCols, exprsFlatCollect, List.mem_append] at hm ⊢
    exact hm.elim (fun h => .inl (mem_flatCollect_of_mem_flatCols e h hx))
      (fun h => .inr (mem_exprsFlatCollect_of_mem_exprsFlatCols rest h hx))
end

mutual
def Expr.flatMapCols (f : Nat → Nat → String → Expr) : Expr → Expr
  | .col l pos c => f l pos c
  | .lit v => .lit v
  | .countStar => .countStar
  | .cmp op a b => .cmp op (a.flatMapCols f) (b.flatMapCols f)
  | .arith op a b => .arith op (a.flatMapCols f) (b.flatMapCols f)
  | .and a b => .and (a.flatMapCols f) (b.flatMapCols f)
  | .or a b => .or (a.flatMapCols f) (b.flatMapCols f)
  | .strPred op a b => .strPred op (a.flatMapCols f) (b.flatMapCols f)
  | .not a => .not (a.flatMapCols f)
  | .isNull a => .isNull (a.flatMapCols f)
  | .isNotNull a => .isNotNull (a.flatMapCols f)
  | .size a => .size (a.flatMapCols f)
  | .abs a => .abs (a.flatMapCols f)
  | .agg fn a => .agg fn (a.flatMapCols f)
  | .caseWhen arms e => .caseWhen (armsFlatMapCols f arms) (e.flatMapCols f)
  | .array xs => .array (exprsFlatMapCols f xs)
  | .fn n xs => .fn n (exprsFlatMapCols f xs)
  | .exists q => .exists q
  | .sub q => .sub q

def armsFlatMapCols (f : Nat → Nat → String → Expr) : List (Expr × Expr) → List (Expr × Expr)
  | [] => []
  | (c, v) :: rest => (c.flatMapCols f, v.flatMapCols f) :: armsFlatMapCols f rest

def exprsFlatMapCols (f : Nat → Nat → String → Expr) : List Expr → List Expr
  | [] => []
  | e :: rest => e.flatMapCols f :: exprsFlatMapCols f rest
end

mutual
theorem Expr.flatMapCols_id : ∀ e : Expr, e.flatMapCols Expr.col = e
  | .col .. | .lit _ | .countStar | .exists _ | .sub _ => rfl
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b => by
    simp [Expr.flatMapCols, a.flatMapCols_id, b.flatMapCols_id]
  | .not a | .isNull a | .isNotNull a | .size a | .abs a | .agg _ a => by
    simp [Expr.flatMapCols, a.flatMapCols_id]
  | .caseWhen arms e => by simp [Expr.flatMapCols, armsFlatMapCols_id arms, e.flatMapCols_id]
  | .array xs | .fn _ xs => by simp [Expr.flatMapCols, exprsFlatMapCols_id xs]

theorem armsFlatMapCols_id : ∀ arms : List (Expr × Expr), armsFlatMapCols Expr.col arms = arms
  | [] => rfl
  | (c, v) :: rest => by simp [armsFlatMapCols, c.flatMapCols_id, v.flatMapCols_id, armsFlatMapCols_id rest]

theorem exprsFlatMapCols_id : ∀ xs : List Expr, exprsFlatMapCols Expr.col xs = xs
  | [] => rfl
  | e :: rest => by simp [exprsFlatMapCols, e.flatMapCols_id, exprsFlatMapCols_id rest]
end

section FlatMapColsSound
variable {α : Type} [Scalar α] [DecidableEq α]

mutual
theorem evalExpr_flatMapCols {db : Tables α} {agg : AggMode} {p : Nat → Nat → String → Bool}
    {f : Nat → Nat → String → Expr} {R : Stack α → Stack α → Prop} {Q : Nat → Nat → String → Prop}
    (hcol : ∀ (S1 S2 : Stack α) (grp2 : List (Level α)) (l pos : Nat) (c : String),
      R S1 S2 → p l pos c = true → Q l pos c →
      evalExpr db S2 grp2 (f l pos c) = lookupCol S1 l pos c)
    {S1 S2 : Stack α} {grp1 grp2 : List (Level α)}
    (hR : R S1 S2)
    (hgrp : Forall2 (fun l1 l2 => R (S1.dropLast ++ [l1]) (S2.dropLast ++ [l2])) grp1 grp2)
    (hskip : agg = .skip → grp1 = [] ∧ grp2 = []) :
    ∀ e : Expr, e.flatAll agg p = true →
      (∀ l pos c, (l, pos, c) ∈ e.flatCols → Q l pos c) →
      evalExpr db S2 grp2 (e.flatMapCols f) = evalExpr db S1 grp1 e
  | .col l pos c, hp, hQ =>
    hcol S1 S2 grp2 l pos c hR hp (hQ l pos c (by simp [Expr.flatCols, Expr.flatCollect]))
  | .lit _, _, _ => rfl
  | .countStar, hp, _ => by
    cases agg with
    | reject => simp [Expr.flatAll] at hp
    | recurse | skip => simp only [Expr.flatMapCols, evalExpr, Forall2.length hgrp]
  | .cmp _ a b, hp, hQ | .arith _ a b, hp, hQ | .and a b, hp, hQ
  | .or a b, hp, hQ | .strPred _ a b, hp, hQ => by
    simp only [Expr.flatAll, Bool.and_eq_true] at hp
    simp only [Expr.flatMapCols, evalExpr,
      evalExpr_flatMapCols hcol hR hgrp hskip a hp.1
        (fun l pos c hm => hQ l pos c (by simp [Expr.flatCols, Expr.flatCollect, hm])),
      evalExpr_flatMapCols hcol hR hgrp hskip b hp.2
        (fun l pos c hm => hQ l pos c (by simp [Expr.flatCols, Expr.flatCollect, hm]))]
  | .not a, hp, hQ | .isNull a, hp, hQ | .isNotNull a, hp, hQ
  | .size a, hp, hQ | .abs a, hp, hQ => by
    simp only [Expr.flatAll] at hp
    simp only [Expr.flatMapCols, evalExpr, evalExpr_flatMapCols hcol hR hgrp hskip a hp hQ]
  | .caseWhen arms e, hp, hQ => by
    simp only [Expr.flatAll, Bool.and_eq_true] at hp
    simp only [Expr.flatMapCols, evalExpr,
      evalArms_flatMapCols hcol hR hgrp hskip arms hp.1
        (fun l pos c hm => hQ l pos c (by simp [Expr.flatCols, Expr.flatCollect, hm])),
      evalExpr_flatMapCols hcol hR hgrp hskip e hp.2
        (fun l pos c hm => hQ l pos c (by simp [Expr.flatCols, Expr.flatCollect, hm]))]
  | .array xs, hp, hQ | .fn _ xs, hp, hQ => by
    simp only [Expr.flatAll] at hp
    simp only [Expr.flatMapCols, evalExpr, evalValues_flatMapCols hcol hR hgrp hskip xs hp hQ]
  | .agg fn a, hp, hQ => by
    cases agg with
    | reject => simp [Expr.flatAll] at hp
    | skip =>
      obtain ⟨rfl, rfl⟩ := hskip rfl
      rfl
    | recurse =>
      simp only [Expr.flatAll] at hp
      simp only [Expr.flatMapCols, evalExpr]
      congr 1
      exact (Forall2.map_eq (R := fun l1 l2 => R (S1.dropLast ++ [l1]) (S2.dropLast ++ [l2]))
        (fun l1 l2 hl => (evalExpr_flatMapCols hcol hl .nil (by intro h; cases h) a hp hQ).symm) hgrp).symm
  | .exists _, hp, _ | .sub _, hp, _ => by simp [Expr.flatAll] at hp

theorem evalArms_flatMapCols {db : Tables α} {agg : AggMode} {p : Nat → Nat → String → Bool}
    {f : Nat → Nat → String → Expr} {R : Stack α → Stack α → Prop} {Q : Nat → Nat → String → Prop}
    (hcol : ∀ (S1 S2 : Stack α) (grp2 : List (Level α)) (l pos : Nat) (c : String),
      R S1 S2 → p l pos c = true → Q l pos c →
      evalExpr db S2 grp2 (f l pos c) = lookupCol S1 l pos c)
    {S1 S2 : Stack α} {grp1 grp2 : List (Level α)}
    (hR : R S1 S2)
    (hgrp : Forall2 (fun l1 l2 => R (S1.dropLast ++ [l1]) (S2.dropLast ++ [l2])) grp1 grp2)
    (hskip : agg = .skip → grp1 = [] ∧ grp2 = []) :
    ∀ arms : List (Expr × Expr), armsFlatAll agg p arms = true →
      (∀ l pos c, (l, pos, c) ∈ armsFlatCols arms → Q l pos c) →
      evalArms db S2 grp2 (armsFlatMapCols f arms) = evalArms db S1 grp1 arms
  | [], _, _ => rfl
  | (c, v) :: rest, hp, hQ => by
    simp only [armsFlatAll, Bool.and_eq_true] at hp
    simp only [armsFlatMapCols, evalArms,
      evalExpr_flatMapCols hcol hR hgrp hskip c hp.1.1
        (fun l pos col hm => hQ l pos col (by simp [armsFlatCols, armsFlatCollect, hm])),
      evalExpr_flatMapCols hcol hR hgrp hskip v hp.1.2
        (fun l pos col hm => hQ l pos col (by simp [armsFlatCols, armsFlatCollect, hm])),
      evalArms_flatMapCols hcol hR hgrp hskip rest hp.2
        (fun l pos col hm => hQ l pos col (by simp [armsFlatCols, armsFlatCollect, hm]))]

theorem evalValues_flatMapCols {db : Tables α} {agg : AggMode} {p : Nat → Nat → String → Bool}
    {f : Nat → Nat → String → Expr} {R : Stack α → Stack α → Prop} {Q : Nat → Nat → String → Prop}
    (hcol : ∀ (S1 S2 : Stack α) (grp2 : List (Level α)) (l pos : Nat) (c : String),
      R S1 S2 → p l pos c = true → Q l pos c →
      evalExpr db S2 grp2 (f l pos c) = lookupCol S1 l pos c)
    {S1 S2 : Stack α} {grp1 grp2 : List (Level α)}
    (hR : R S1 S2)
    (hgrp : Forall2 (fun l1 l2 => R (S1.dropLast ++ [l1]) (S2.dropLast ++ [l2])) grp1 grp2)
    (hskip : agg = .skip → grp1 = [] ∧ grp2 = []) :
    ∀ xs : List Expr, exprsFlatAll agg p xs = true →
      (∀ l pos c, (l, pos, c) ∈ exprsFlatCols xs → Q l pos c) →
      evalValues db S2 grp2 (exprsFlatMapCols f xs) = evalValues db S1 grp1 xs
  | [], _, _ => rfl
  | e :: rest, hp, hQ => by
    simp only [exprsFlatAll, Bool.and_eq_true] at hp
    simp only [exprsFlatMapCols, evalValues,
      evalExpr_flatMapCols hcol hR hgrp hskip e hp.1
        (fun l pos c hm => hQ l pos c (by simp [exprsFlatCols, exprsFlatCollect, hm])),
      evalValues_flatMapCols hcol hR hgrp hskip rest hp.2
        (fun l pos c hm => hQ l pos c (by simp [exprsFlatCols, exprsFlatCollect, hm]))]
end

theorem evalExpr_flatAll_congr {db : Tables α} {p : Nat → Nat → String → Bool}
    {S1 S2 : Stack α}
    (hcol : ∀ l pos c, p l pos c = true → lookupCol S2 l pos c = lookupCol S1 l pos c)
    (e : Expr) (hp : e.flatAll .recurse p = true) :
    evalExpr db S2 [] e = evalExpr db S1 [] e := by
  simpa only [e.flatMapCols_id] using
    evalExpr_flatMapCols (db := db) (f := Expr.col) (R := fun A B => A = S1 ∧ B = S2) (Q := fun _ _ _ => True)
      (fun _ _ _ l pos c hAB hp' _ => by rcases hAB with ⟨rfl, rfl⟩; exact hcol l pos c hp')
      ⟨rfl, rfl⟩ .nil (by intro h; cases h) e hp (fun _ _ _ _ => trivial)

end FlatMapColsSound

mutual
theorem Expr.flatAll_flatMapCols {agg : AggMode} {p q : Nat → Nat → String → Bool}
    {f : Nat → Nat → String → Expr}
    (hcol : ∀ l pos c, p l pos c = true → (f l pos c).flatAll .recurse q = true) :
    ∀ e : Expr, e.flatAll agg p = true → agg ≠ .skip → (e.flatMapCols f).flatAll .recurse q = true
  | .col l pos c, h, _ => hcol l pos c h
  | .lit _, _, _ => rfl
  | .countStar, _, _ => rfl
  | .agg _ a, h, hns => by
    cases agg with
    | recurse => exact a.flatAll_flatMapCols hcol h hns
    | skip => exact absurd rfl hns
    | reject => simp [Expr.flatAll] at h
  | .cmp _ a b, h, hns | .arith _ a b, h, hns | .and a b, h, hns
  | .or a b, h, hns | .strPred _ a b, h, hns => by
    simp only [Expr.flatAll, Bool.and_eq_true] at h
    simp only [Expr.flatMapCols, Expr.flatAll, Bool.and_eq_true]
    exact ⟨a.flatAll_flatMapCols hcol h.1 hns, b.flatAll_flatMapCols hcol h.2 hns⟩
  | .not a, h, hns | .isNull a, h, hns | .isNotNull a, h, hns | .size a, h, hns | .abs a, h, hns =>
    a.flatAll_flatMapCols hcol h hns
  | .caseWhen arms e, h, hns => by
    simp only [Expr.flatAll, Bool.and_eq_true] at h
    simp only [Expr.flatMapCols, Expr.flatAll, Bool.and_eq_true]
    exact ⟨armsFlatAll_flatMapCols hcol arms h.1 hns, e.flatAll_flatMapCols hcol h.2 hns⟩
  | .array xs, h, hns | .fn _ xs, h, hns => exprsFlatAll_flatMapCols hcol xs h hns
  | .exists _, h, _ | .sub _, h, _ => by simp [Expr.flatAll] at h

theorem armsFlatAll_flatMapCols {agg : AggMode} {p q : Nat → Nat → String → Bool}
    {f : Nat → Nat → String → Expr}
    (hcol : ∀ l pos c, p l pos c = true → (f l pos c).flatAll .recurse q = true) :
    ∀ arms : List (Expr × Expr), armsFlatAll agg p arms = true → agg ≠ .skip →
      armsFlatAll .recurse q (armsFlatMapCols f arms) = true
  | [], _, _ => rfl
  | (c, v) :: rest, h, hns => by
    simp only [armsFlatAll, Bool.and_eq_true] at h
    simp only [armsFlatMapCols, armsFlatAll, Bool.and_eq_true]
    exact ⟨⟨c.flatAll_flatMapCols hcol h.1.1 hns, v.flatAll_flatMapCols hcol h.1.2 hns⟩,
      armsFlatAll_flatMapCols hcol rest h.2 hns⟩

theorem exprsFlatAll_flatMapCols {agg : AggMode} {p q : Nat → Nat → String → Bool}
    {f : Nat → Nat → String → Expr}
    (hcol : ∀ l pos c, p l pos c = true → (f l pos c).flatAll .recurse q = true) :
    ∀ xs : List Expr, exprsFlatAll agg p xs = true → agg ≠ .skip →
      exprsFlatAll .recurse q (exprsFlatMapCols f xs) = true
  | [], _, _ => rfl
  | e :: rest, h, hns => by
    simp only [exprsFlatAll, Bool.and_eq_true] at h
    simp only [exprsFlatMapCols, exprsFlatAll, Bool.and_eq_true]
    exact ⟨e.flatAll_flatMapCols hcol h.1 hns, exprsFlatAll_flatMapCols hcol rest h.2 hns⟩
end

end CypherLean.Sql
