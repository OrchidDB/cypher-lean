import CypherLean.Proof.HopWitness

/-!
# Parallel relationships survive compilation (a concrete check)

Two `KNOWS` rows, ids 100 and 101, both run from person 1 to person 2. The
lowerer accepts `MATCH (a:Person)-[:KNOWS]->(b:Person) RETURN b.name AS name`,
and the SQL IR it emits returns person 2's name twice. A set-based model would
give one row. `hop_sql_parallel` proves the general case.
-/

namespace CypherLean.HopExample

open GraphIR Sql

/-- A small integer + array scalar domain, enough to run the example. -/
inductive Val where
  | i (n : Int)
  | s (str : String)
  | a (xs : List (Option Val))

mutual
def Val.decEq : (x y : Val) → Decidable (x = y)
  | .i m, .i n => match Int.decEq m n with
    | .isTrue h => .isTrue (by subst h; rfl)
    | .isFalse h => .isFalse (by intro e; cases e; exact h rfl)
  | .s m, .s n => match String.decEq m n with
    | .isTrue h => .isTrue (by subst h; rfl)
    | .isFalse h => .isFalse (by intro e; cases e; exact h rfl)
  | .a xs, .a ys => match Val.decEqList xs ys with
    | .isTrue h => .isTrue (by subst h; rfl)
    | .isFalse h => .isFalse (by intro e; cases e; exact h rfl)
  | .i _, .s _ | .i _, .a _ | .s _, .i _ | .s _, .a _ | .a _, .i _ | .a _, .s _ =>
    .isFalse (by intro e; cases e)

def Val.decEqOpt : (x y : Option Val) → Decidable (x = y)
  | none, none => .isTrue rfl
  | some x, some y => match Val.decEq x y with
    | .isTrue h => .isTrue (by subst h; rfl)
    | .isFalse h => .isFalse (by intro e; cases e; exact h rfl)
  | none, some _ => .isFalse (by intro e; cases e)
  | some _, none => .isFalse (by intro e; cases e)

def Val.decEqList : (xs ys : List (Option Val)) → Decidable (xs = ys)
  | [], [] => .isTrue rfl
  | x :: xs, y :: ys => match Val.decEqOpt x y, Val.decEqList xs ys with
    | .isTrue h1, .isTrue h2 => .isTrue (by subst h1; subst h2; rfl)
    | .isFalse h1, _ => .isFalse (by intro e; cases e; exact h1 rfl)
    | _, .isFalse h2 => .isFalse (by intro e; cases e; exact h2 rfl)
  | [], _ :: _ => .isFalse (by intro e; cases e)
  | _ :: _, [] => .isFalse (by intro e; cases e)
end

instance : DecidableEq Val := Val.decEq

instance : Scalar Val where
  ofLit
    | .int i => some (.i i)
    | .bool b => some (.i (if b then 1 else 0))
    | .string str => some (.s str)
    | _ => none
  ofBool b := .i (if b then 1 else 0)
  truth
    | .i x => some (x != 0)
    | _ => none
  ofNat n := .i n
  compare
    | .i x, .i y => some (Ord.compare x y)
    | _, _ => none
  order
    | .i x, .i y => Ord.compare x y
    | .s x, .s y => Ord.compare x y
    | .i _, _ => .lt
    | _, .i _ => .gt
    | .s _, .a _ => .lt
    | .a _, .s _ => .gt
    | .a _, .a _ => .eq
  arith
    | .add, .i x, .i y => some (.i (x + y))
    | .sub, .i x, .i y => some (.i (x - y))
    | .mul, .i x, .i y => some (.i (x * y))
    | .div, .i x, .i y => if y = 0 then none else some (.i (x / y))
    | .mod, .i x, .i y => if y = 0 then none else some (.i (x % y))
    | _, _, _ => none
  sum xs := .i (xs.foldl (fun acc v => match v with | .i x => acc + x | _ => acc) 0)
  avg _ := none
  min _ := none
  max _ := none
  mkList xs := .a (xs.map some)
  nullableList xs := .a xs
  elements
    | .a xs => xs
    | _ => []
  size _ := none
  abs
    | .i x => some (.i x.natAbs)
    | _ => none
  cypherEq x y := some (decide (x = y))
  equiv x y := decide (x = y)
  neg
    | .i x => some (.i (-x))
    | _ => none
  strPred _ _ _ := none
  evalFn _ _ := none
  truth_ofBool b := by cases b <;> rfl
  ofLit_null := rfl
  ofLit_bool b := by cases b <;> rfl
  ofLit_zero := rfl
  ofLit_one := rfl
  ofLit_int_isSome _ := rfl
  ofLit_string_isSome _ := rfl
  ofLit_int_inj _ _ _ h₁ h₂ := by cases h₁; cases h₂; rfl
  ofLit_string_inj _ _ _ h₁ h₂ := by cases h₁; cases h₂; rfl
  nullableList_inj _ _ h := by cases h; rfl
  compare_ofNat_zero n := by
    cases n with
    | zero => rfl
    | succ k =>
      change some (compare ((k + 1 : Nat) : Int) (0 : Int)) = some .gt
      simp [compare, compareOfLessAndEq]
      split
      · omega
      · split
        · omega
        · rfl

def person : NodeMapping := ⟨"Person", "person", ["id"], [("name", "name")], none⟩
def knows : EdgeMapping := ⟨"KNOWS", "knows", "Person", "Person", ["src"], ["dst"], ["kid"], [], false, false⟩

def mapping : Mapping :=
  ⟨[person], [knows], [],
    [{ name := "person", columns := [⟨"id", .int64, false, none⟩, ⟨"name", .int64, true, none⟩] },
     { name := "knows", columns := [⟨"kid", .int64, false, none⟩, ⟨"src", .int64, false, none⟩, ⟨"dst", .int64, false, none⟩] }],
    [], [], []⟩

def personRow (id name : Int) : Row Val := fun c =>
  if c = "id" then some (.i id) else if c = "name" then some (.i name) else none

def knowsRow (kid src dst : Int) : Row Val := fun c =>
  if c = "kid" then some (.i kid) else if c = "src" then some (.i src) else if c = "dst" then some (.i dst) else none

/-- Persons 1 and 2; two parallel `KNOWS` relationships from 1 to 2. -/
def db : Tables Val := fun t =>
  if t = "person" then [personRow 1 10, personRow 2 20]
  else if t = "knows" then [knowsRow 100 1 2, knowsRow 101 1 2]
  else []

def policy : Policy := ⟨.cypher, .rowSet, .bag, .nullOnMissing, .null⟩

def plan : Plan :=
  hopPlan policy "g" "a" "b" .out (.allOf ["Person"]) (.allOf ["KNOWS"]) (.allOf ["Person"]) "name" "name"

/-- The query the lowerer emits: `person ⋈ knows ⋈ person` on the key columns. -/
def query : Sql.Query := hopQuery person person knows .out "name" "name"

theorem emits_join : lowerQuery mapping plan.root = .ok (["name"], query) :=
  hop_lowerQuery (.inl rfl) policy (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

-- The PostgreSQL output check runs at build time; it is not proved. `checkOutput`
-- is defined by well-founded recursion, which the kernel does not unfold.
#eval show IO Unit from do
  unless (Sql.checkOutput mapping query).toBool do
    throw (IO.userError "checkOutput rejected the hop query")

theorem compiles_with_duplicate (hc : Sql.checkOutput mapping query = .ok ()) :
    lowerPlan mapping plan = .ok query :=
  hop_lowerPlan (.inl rfl) rfl (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc

/-- Both parallel relationships survive: person 2's name appears twice. -/
theorem sql_keeps_duplicate : evalQuery db query = [[("name", some (.i 20))], [("name", some (.i 20))]] := by
  decide +kernel

theorem graph_semantics_agrees :
    run (graphOf mapping db) plan = some [[("name", .scalar (.i 20))], [("name", .scalar (.i 20))]] := by
  rfl

/-- The general witness count says the same: two witnesses carry the value 20. -/
theorem two_witnesses :
    (hopWitnesses (graphOf mapping db) .out (.allOf ["Person"]) (.allOf ["KNOWS"]) (.allOf ["Person"])).countP
      (fun w => hopValue "name" w == .scalar (.i 20)) = 2 := by
  decide +kernel

end CypherLean.HopExample
