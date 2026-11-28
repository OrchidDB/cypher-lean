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

/-- A small integer scalar domain, enough to run the example. -/
instance : Scalar Int where
  ofLit
    | .int i => some i
    | .bool b => some (if b then 1 else 0)
    | _ => none
  ofBool b := if b then 1 else 0
  truth x := some (x != 0)
  ofNat n := n
  compare x y := some (Ord.compare x y)
  order x y := Ord.compare x y
  arith
    | .add, x, y => some (x + y)
    | .sub, x, y => some (x - y)
    | .mul, x, y => some (x * y)
    | .div, x, y => if y = 0 then none else some (x / y)
    | .mod, x, y => if y = 0 then none else some (x % y)
    | .pow, _, _ => none
  sum xs := xs.foldl (· + ·) 0
  avg _ := none
  min _ := none
  max _ := none
  mkList _ := 0
  nullableList _ := 0
  elements _ := []
  size _ := none
  abs x := some x.natAbs
  cypherEq x y := some (decide (x = y))
  equiv x y := decide (x = y)
  neg x := some (-x)
  strPred _ _ _ := none
  evalFn _ _ := none
  truth_ofBool b := by cases b <;> rfl
  ofLit_null := rfl
  ofLit_bool b := by cases b <;> rfl
  ofLit_zero := rfl

def person : NodeMapping := ⟨"Person", "person", ["id"], [("name", "name")]⟩
def knows : EdgeMapping := ⟨"KNOWS", "knows", "Person", "Person", ["src"], ["dst"], ["kid"], []⟩

def mapping : Mapping :=
  ⟨[person], [knows], [],
    [⟨"person", [⟨"id", .int64, false⟩, ⟨"name", .int64, true⟩]⟩,
     ⟨"knows", [⟨"kid", .int64, false⟩, ⟨"src", .int64, false⟩, ⟨"dst", .int64, false⟩]⟩],
    [], [], []⟩

def personRow (id name : Int) : Row Int := fun c =>
  if c = "id" then some id else if c = "name" then some name else none

def knowsRow (kid src dst : Int) : Row Int := fun c =>
  if c = "kid" then some kid else if c = "src" then some src else if c = "dst" then some dst else none

/-- Persons 1 and 2; two parallel `KNOWS` relationships from 1 to 2. -/
def db : Tables Int := fun t =>
  if t = "person" then [personRow 1 10, personRow 2 20]
  else if t = "knows" then [knowsRow 100 1 2, knowsRow 101 1 2]
  else []

def policy : Policy := ⟨.cypher, .rowSet, .bag, .nullOnMissing, .null⟩

def plan : Plan :=
  hopPlan policy "g" "a" "b" .out (.allOf ["Person"]) (.allOf ["KNOWS"]) (.allOf ["Person"]) "name" "name"

/-- The query the lowerer emits: `person ⋈ knows ⋈ person` on the key columns. -/
def query : Sql.Query := hopQuery person person knows .out "name" "name"

theorem emits_join : lowerQuery mapping plan.root = .ok (["name"], query) :=
  hop_lowerQuery (.inl rfl) policy (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

-- The PostgreSQL output check runs at build time; it is not proved. `checkOutput`
-- is defined by well-founded recursion, which the kernel does not unfold.
#eval show IO Unit from do
  unless (Sql.checkOutput mapping query).toBool do
    throw (IO.userError "checkOutput rejected the hop query")

theorem compiles_with_duplicate (hc : Sql.checkOutput mapping query = .ok ()) :
    lowerPlan mapping plan = .ok query :=
  hop_lowerPlan (.inl rfl) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc

/-- Both parallel relationships survive: person 2's name appears twice. -/
theorem sql_keeps_duplicate : evalQuery db query = [[("name", some 20)], [("name", some 20)]] := by
  decide +kernel

theorem graph_semantics_agrees :
    run (graphOf mapping db) plan = some [[("name", .scalar 20)], [("name", .scalar 20)]] := by
  rfl

/-- The general witness count says the same: two witnesses carry the value 20. -/
theorem two_witnesses :
    (hopWitnesses (graphOf mapping db) .out (.allOf ["Person"]) (.allOf ["KNOWS"]) (.allOf ["Person"])).countP
      (fun w => hopValue "name" w == .scalar 20) = 2 := by
  decide +kernel

end CypherLean.HopExample
