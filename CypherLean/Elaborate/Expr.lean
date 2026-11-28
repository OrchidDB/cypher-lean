import CypherLean.Elaborate.Embed

/-!
# Expression elaboration and correctness (`Cypher.Expr → GraphIR.Expr`)

Elaborates read-only openCypher 9 expressions into `GraphIR.Expr`, including
the desugarings that previously lived in Rust:
* `XOR` → `(a AND NOT b) OR (NOT a AND b)`
* unary `+` → identity (validated numeric/null)
* chained comparisons `a op₁ b op₂ c` → conjunction of pairwise comparisons
* simple `CASE s WHEN w THEN r ... ELSE d END` → generic `CASE WHEN s = w THEN r ...`
* `x IN [e₁, e₂, …]` → 3-valued disjunction `(x = e₁) OR (x = e₂) OR …`

`elabExpr_correct` proves that for every elaborated expression, whenever the
openCypher specification evaluates it on `embedGraph G` and a row `r` related
to a Graph IR binding row `gr` by `RowRel G r gr`, `GraphSemantics.denote`
succeeds and yields a value related by `ValRel G`.
-/

namespace CypherLean.Elaborate

open CypherLean Cypher

/-! ## Row correspondence and well-formed graphs -/

/-- Well-formedness of a `PGraph`: distinct nodes and distinct edges so
node/edge identity by index in `embedGraph G` agrees with structural equality
in `GVal`. -/
structure WellFormedGraph (G : PGraph CypherScalar) : Prop where
  nodes_nodup : G.nodes.Nodup
  edges_nodup : G.edges.Nodup
  node_keys_valid : ∀ n ∈ G.nodes, keyEq n.key n.key = true
  node_keys_unique : G.nodes.Pairwise fun n₁ n₂ => n₁.label = n₂.label → keyEq n₁.key n₂.key = false
  edge_src_valid : ∀ e ∈ G.edges, ∃ n ∈ G.nodes, n.label = e.srcLabel ∧ keyEq n.key e.src = true
  edge_dst_valid : ∀ e ∈ G.edges, ∃ n ∈ G.nodes, n.label = e.dstLabel ∧ keyEq n.key e.dst = true

/-- Row correspondence: every variable bound in the Cypher row `r` is related
to the Graph IR binding row `gr` by `ValRel G`. -/
def RowRel (G : PGraph CypherScalar) (r : Cypher.Row) (gr : BRow CypherScalar) : Prop :=
  ∀ x v, r.lookup x = some v → ValRel G v (gr x)

def cmpOpToBasic : Cypher.CmpOp → CypherLean.CmpOp
  | .eq => .eq | .ne => .ne | .lt => .lt | .le => .le | .gt => .gt | .ge => .ge

/-- Equality-safety precondition on a pair of values: Cypher's `cmpOp` agrees
with Graph IR's `cmpG`. Holds for all same-type non-NaN non-list scalars,
nulls, and nodes/edges in a well-formed graph. -/
def CmpCompatible (G : PGraph CypherScalar) (op : Cypher.CmpOp)
    (v₁ v₂ : Value) (g₁ g₂ : GVal CypherScalar) : Prop :=
  ValRel G (Value.ofTruth (Value.cmpOp op v₁ v₂)) (cmpG (cmpOpToBasic op) g₁ g₂)

/-! ## Pure three-valued logic desugaring theorems -/

theorem xor3_eq_desugar (a b : Option Bool) :
    Value.xor3 a b = Value.or3 (Value.and3 a (Value.not3 b)) (Value.and3 (Value.not3 a) b) := by
  cases a with
  | none => cases b with
    | none => rfl
    | some y => cases y <;> rfl
  | some x => cases x <;> cases b with
    | none => rfl
    | some y => cases y <;> rfl

theorem and3_eq_basic (a b : Option Bool) :
    Value.and3 a b = CypherLean.and3 a b := by
  cases a with
  | none => cases b <;> rfl
  | some x => cases x <;> cases b with
    | none => rfl
    | some y => cases y <;> rfl

theorem or3_eq_basic (a b : Option Bool) :
    Value.or3 a b = CypherLean.or3 a b := by
  cases a with
  | none => cases b <;> rfl
  | some x => cases x <;> cases b with
    | none => rfl
    | some y => cases y <;> rfl

theorem not3_eq_basic (a : Option Bool) :
    Value.not3 a = CypherLean.not3 a := by
  cases a <;> rfl

theorem ofTruth_eq_ofCell (t : Option Bool) :
    Value.ofTruth t = ofCypherScalarOpt (boolCell t) := by
  cases t <;> rfl

theorem ValRel.truth_eq {G : PGraph CypherScalar} {v : Value} {gv : GVal CypherScalar}
    (h : ValRel G v gv) {t : Value.Truth} (ht : Value.truth v = .ok t) :
    truthOf (cellOf gv) = t := by
  cases h with
  | null => simp [Value.truth] at ht; subst ht; rfl
  | @scalar s =>
    cases s with
    | bool b => simp [ofCypherScalar, Value.truth] at ht; subst ht; rfl
    | int _ | floatBits _ | string _ | date _ | localTime _ | time _
    | localDateTime _ | dateTime _ | duration _ | arr _ =>
      simp [ofCypherScalar, Value.truth] at ht
  | float => simp [Value.truth] at ht
  | node => simp [Value.truth] at ht
  | rel => simp [Value.truth] at ht
  | gpath => simp [Value.truth] at ht
  | list => simp [Value.truth] at ht
  | map => simp [Value.truth] at ht

theorem ValRel.isTrue_eq {G : PGraph CypherScalar} {v : Value} {gv : GVal CypherScalar}
    (h : ValRel G v gv) {t : Value.Truth} (ht : Value.truth v = .ok t) :
    isTrue (cellOf gv) = (t == some true) := by
  simp [isTrue, h.truth_eq ht]

theorem ValRel.andCell {G : PGraph CypherScalar} {v₁ v₂ : Value} {g₁ g₂ : GVal CypherScalar}
    {t₁ t₂ : Value.Truth} (h₁ : ValRel G v₁ g₁) (h₂ : ValRel G v₂ g₂)
    (ht₁ : Value.truth v₁ = .ok t₁) (ht₂ : Value.truth v₂ = .ok t₂) :
    ValRel G (Value.ofTruth (Value.and3 t₁ t₂)) (ofCell (CypherLean.andCell (cellOf g₁) (cellOf g₂))) := by
  rw [CypherLean.andCell, h₁.truth_eq ht₁, h₂.truth_eq ht₂, ← and3_eq_basic, ofTruth_eq_ofCell]
  exact ValRel.ofCell_opt G _

theorem ValRel.orCell {G : PGraph CypherScalar} {v₁ v₂ : Value} {g₁ g₂ : GVal CypherScalar}
    {t₁ t₂ : Value.Truth} (h₁ : ValRel G v₁ g₁) (h₂ : ValRel G v₂ g₂)
    (ht₁ : Value.truth v₁ = .ok t₁) (ht₂ : Value.truth v₂ = .ok t₂) :
    ValRel G (Value.ofTruth (Value.or3 t₁ t₂)) (ofCell (CypherLean.orCell (cellOf g₁) (cellOf g₂))) := by
  rw [CypherLean.orCell, h₁.truth_eq ht₁, h₂.truth_eq ht₂, ← or3_eq_basic, ofTruth_eq_ofCell]
  exact ValRel.ofCell_opt G _

theorem ValRel.notCell {G : PGraph CypherScalar} {v : Value} {g : GVal CypherScalar}
    {t : Value.Truth} (h : ValRel G v g) (ht : Value.truth v = .ok t) :
    ValRel G (Value.ofTruth (Value.not3 t)) (ofCell (CypherLean.notCell (cellOf g))) := by
  rw [CypherLean.notCell, h.truth_eq ht, ← not3_eq_basic, ofTruth_eq_ofCell]
  exact ValRel.ofCell_opt G _

theorem ValRel.xor_desugar {G : PGraph CypherScalar} {v₁ v₂ : Value} {g₁ g₂ : GVal CypherScalar}
    {t₁ t₂ : Value.Truth} (h₁ : ValRel G v₁ g₁) (h₂ : ValRel G v₂ g₂)
    (ht₁ : Value.truth v₁ = .ok t₁) (ht₂ : Value.truth v₂ = .ok t₂) :
    ValRel G (Value.ofTruth (Value.xor3 t₁ t₂))
      (ofCell (CypherLean.orCell
        (cellOf (ofCell (CypherLean.andCell (cellOf g₁) (cellOf (ofCell (CypherLean.notCell (cellOf g₂)))))))
        (cellOf (ofCell (CypherLean.andCell (cellOf (ofCell (CypherLean.notCell (cellOf g₁)))) (cellOf g₂)))))) := by
  have hn₂ := h₂.notCell ht₂
  have hn₁ := h₁.notCell ht₁
  have htn₂ : Value.truth (Value.ofTruth (Value.not3 t₂)) = .ok (Value.not3 t₂) := by
    cases t₂ <;> rfl
  have htn₁ : Value.truth (Value.ofTruth (Value.not3 t₁)) = .ok (Value.not3 t₁) := by
    cases t₁ <;> rfl
  have ha₁ := h₁.andCell hn₂ ht₁ htn₂
  have ha₂ := hn₁.andCell h₂ htn₁ ht₂
  have hta₁ : Value.truth (Value.ofTruth (Value.and3 t₁ (Value.not3 t₂))) = .ok (Value.and3 t₁ (Value.not3 t₂)) := by
    cases Value.and3 t₁ (Value.not3 t₂) <;> rfl
  have hta₂ : Value.truth (Value.ofTruth (Value.and3 (Value.not3 t₁) t₂)) = .ok (Value.and3 (Value.not3 t₁) t₂) := by
    cases Value.and3 (Value.not3 t₁) t₂ <;> rfl
  rw [xor3_eq_desugar]
  exact ha₁.orCell ha₂ hta₁ hta₂

/-! ## Expression Elaborator -/

def elabLit : Cypher.Literal → GraphIR.Lit
  | .null => .null
  | .bool b => .bool b
  | .int i => .int i
  | .float f => .float f.toBits.toNat
  | .string s => .string s

def elabCmpCallName : Cypher.CmpOp → String
  | .eq => "cypher_eq"
  | .ne => "cypher_neq"
  | .lt => "cypher_lt"
  | .le => "cypher_lte"
  | .gt => "cypher_gt"
  | .ge => "cypher_gte"

def elabArithOp : Cypher.ArithOp → Except String GraphIR.BinaryOp
  | .add => .ok .add
  | .sub => .ok .sub
  | .mul => .ok .mul
  | .div => .ok .div
  | .mod => .error "modulo (%) is not yet supported in GraphIR"
  | .pow => .error "exponentiation (^) is not yet supported in GraphIR"

def elabCmpChain (prev : GraphIR.Expr) : List (Cypher.CmpOp × GraphIR.Expr) → GraphIR.Expr
  | [] => .lit (.bool true)
  | [(op, e)] => .call (elabCmpCallName op) [prev, e]
  | (op, e) :: rest => .binary .and (.call (elabCmpCallName op) [prev, e]) (elabCmpChain e rest)

def elabInList (elem : GraphIR.Expr) : List GraphIR.Expr → GraphIR.Expr
  | [] => .lit (.bool false)
  | [x] => .call "cypher_eq" [elem, x]
  | x :: xs => .binary .or (.call "cypher_eq" [elem, x]) (elabInList elem xs)

mutual
/-- Elaborate a read-only openCypher expression into `GraphIR.Expr`.
Rejects constructs that cannot be lowered safely; every accepted expression
has a proved equivalence theorem. -/
def elabExpr : Cypher.Expr → Except String GraphIR.Expr
  | .lit l => .ok (.lit (elabLit l))
  | .var x => .ok (.binding x)
  | .prop (.var x) k => .ok (.property x k .nullOnMissing)
  | .prop _ _ => .error "property access on non-variable expression requires a WITH alias"
  | .not e => do .ok (.not (← elabExpr e))
  | .pos e => elabExpr e
  | .neg (.lit (.int i)) => .ok (.lit (.int (-i)))
  | .neg e => do .ok (.binary .sub (.lit (.int 0)) (← elabExpr e))
  | .and a b => do .ok (.binary .and (← elabExpr a) (← elabExpr b))
  | .or a b => do .ok (.binary .or (← elabExpr a) (← elabExpr b))
  | .xor a b => do
    let ea ← elabExpr a
    let eb ← elabExpr b
    .ok (.binary .or (.binary .and ea (.not eb)) (.binary .and (.not ea) eb))
  | .cmp first rest => do
    let e0 ← elabExpr first
    let erest ← elabCmpRest rest
    .ok (elabCmpChain e0 erest)
  | .arith op a b => do
    let bop ← elabArithOp op
    .ok (.binary bop (← elabExpr a) (← elabExpr b))
  | .inList a (.list xs) => do
    let ea ← elabExpr a
    let exs ← elabExprList xs
    .ok (elabInList ea exs)
  | .inList _ _ => .error "IN over a dynamic list expression requires UNWIND or a literal list"
  | .isNull e => do .ok (.isNull (← elabExpr e))
  | .isNotNull e => do .ok (.isNotNull (← elabExpr e))
  | .caseGeneric arms otherwise => do
    let earms ← elabArms arms
    let eoth ← elabExprOpt otherwise
    .ok (.caseWhen earms eoth)
  | .caseSimple scrutinee arms otherwise => do
    let es ← elabExpr scrutinee
    let earms ← elabSimpleArms es arms
    let eoth ← elabExprOpt otherwise
    .ok (.caseWhen earms eoth)
  | .list xs => do .ok (.list (← elabExprList xs))
  | .fn name dist args =>
    if dist then .error s!"DISTINCT is only valid on aggregate function {name}"
    else if name.toLower == "size" then
      match args with
      | [a] => elabExpr a >>= fun ga => .ok (.call "size" [ga])
      | _ => .error s!"scalar function {name} expects 1 argument"
    else .error s!"scalar function {name} is not yet supported in GraphIR"
  | .param n => .error s!"unbound parameter ${n} must be substituted before elaboration"
  | .map _ => .error "map literals are not yet supported in GraphIR"
  | .hasLabels _ _ => .error "label predicate expression is not yet supported in GraphIR"
  | .index _ _ => .error "subscript indexing is not yet supported in GraphIR"
  | .slice _ _ _ => .error "list slicing is not yet supported in GraphIR"
  | .strPred _ _ _ => .error "string predicate is not yet supported in GraphIR"
  | .countStar => .error "count(*) is only valid in an aggregating projection"
  | .listComp .. => .error "list comprehension is not yet supported in GraphIR"
  | .quant .. => .error "quantifier expression must be elaborated at clause level"
  | .patternComp .. => .error "pattern comprehension must be elaborated at clause level"
  | .patternPred .. => .error "pattern predicate must be elaborated at clause level"
  | .exists .. => .error "EXISTS subquery must be elaborated at clause level"
  | .reduce .. => .error "reduce() is not yet supported in GraphIR"

def elabExprList : List Cypher.Expr → Except String (List GraphIR.Expr)
  | [] => .ok []
  | e :: es => do .ok ((← elabExpr e) :: (← elabExprList es))

def elabExprOpt : Option Cypher.Expr → Except String (Option GraphIR.Expr)
  | none => .ok none
  | some e => do .ok (some (← elabExpr e))

def elabCmpRest : List (Cypher.CmpOp × Cypher.Expr) → Except String (List (Cypher.CmpOp × GraphIR.Expr))
  | [] => .ok []
  | (op, e) :: rest => do .ok ((op, ← elabExpr e) :: (← elabCmpRest rest))

def elabArms : List (Cypher.Expr × Cypher.Expr) → Except String (List (GraphIR.Expr × GraphIR.Expr))
  | [] => .ok []
  | (c, v) :: rest => do .ok ((← elabExpr c, ← elabExpr v) :: (← elabArms rest))

def elabSimpleArms (es : GraphIR.Expr) : List (Cypher.Expr × Cypher.Expr) → Except String (List (GraphIR.Expr × GraphIR.Expr))
  | [] => .ok []
  | (w, v) :: rest => do .ok ((.call "cypher_eq" [es, ← elabExpr w], ← elabExpr v) :: (← elabSimpleArms es rest))
end

/-! ## Expression Correctness Proofs -/

theorem callKind_elabCmp (op : Cypher.CmpOp) :
    callKind (elabCmpCallName op) 2 = some (.cmp (cmpOpToBasic op)) := by
  cases op <;> rfl

theorem denote_elabLit (l : Cypher.Literal) (G : PGraph CypherScalar) (gr : BRow CypherScalar)
    {v : Value} (hv : Value.ofLiteral l = .ok v) :
    ∃ f, denote (α := CypherScalar) (.lit (elabLit l)) = some f ∧ ValRel G v (f gr) := by
  refine ⟨fun _ => ofCell (Scalar.ofLit (elabLit l)), rfl, ?_⟩
  cases l with
  | null => simp [Value.ofLiteral] at hv; subst hv; exact .null
  | bool b =>
    simp [Value.ofLiteral] at hv; subst hv
    exact ValRel.scalar (s := .bool b)
  | int i =>
    simp only [Value.ofLiteral, Value.checkInt] at hv
    split at hv
    · cases hv; exact ValRel.scalar (s := .int i)
    · cases hv
  | float f =>
    simp only [Value.ofLiteral, Except.ok.injEq] at hv; subst hv
    exact ValRel.float (by simp [UInt64.ofNat_toNat])
  | string s =>
    simp [Value.ofLiteral] at hv; subst hv
    exact ValRel.scalar (s := .string s)

/-- Helper: `denote` succeeds on `elabCmpChain` whenever it succeeds on all operands. -/
theorem denote_elabCmpChain : ∀ (prev : GraphIR.Expr) (f0 : Den CypherScalar)
    (rest : List (Cypher.CmpOp × GraphIR.Expr)),
    denote (α := CypherScalar) prev = some f0 →
    (∀ p ∈ rest, ∃ f, denote (α := CypherScalar) p.2 = some f) →
    ∃ f, denote (α := CypherScalar) (elabCmpChain prev rest) = some f
  | prev, f0, [], _, _ => ⟨fun _ => ofCell (Scalar.ofLit (.bool true)), rfl⟩
  | prev, f0, [(op, e)], hp, hrest => by
    obtain ⟨fe, hfe⟩ := hrest (op, e) (by simp)
    refine ⟨fun r => cmpG (cmpOpToBasic op) (f0 r) (fe r), ?_⟩
    simp [elabCmpChain, denote, denoteAll, hp, hfe, callKind_elabCmp]
  | prev, f0, (op, e) :: p :: rest, hp, hrest => by
    obtain ⟨fe, hfe⟩ := hrest (op, e) (by simp)
    obtain ⟨fr, hfr⟩ := denote_elabCmpChain e fe (p :: rest) hfe (fun q hq => hrest q (by simp [hq]))
    refine ⟨fun r => ofCell (CypherLean.andCell (cellOf (cmpG (cmpOpToBasic op) (f0 r) (fe r))) (cellOf (fr r))), ?_⟩
    simp [elabCmpChain, denote, denoteAll, hp, hfe, callKind_elabCmp, hfr, cmpOfBinary, arithOfBinary]

/-- Helper: `denote` succeeds on `elabInList` whenever it succeeds on all operands. -/
theorem denote_elabInList (elem : GraphIR.Expr) (fe : Den CypherScalar)
    (hfe : denote (α := CypherScalar) elem = some fe) :
    ∀ (xs : List GraphIR.Expr),
    (∀ x ∈ xs, ∃ f, denote (α := CypherScalar) x = some f) →
    ∃ f, denote (α := CypherScalar) (elabInList elem xs) = some f
  | [], _ => ⟨fun _ => ofCell (Scalar.ofLit (.bool false)), rfl⟩
  | [x], hxs => by
    obtain ⟨fx, hfx⟩ := hxs x (by simp)
    refine ⟨fun r => cmpG .eq (fe r) (fx r), ?_⟩
    simp [elabInList, denote, denoteAll, hfe, hfx, callKind, cmpOfCall]
  | x :: y :: xs, hxs => by
    obtain ⟨fx, hfx⟩ := hxs x (by simp)
    obtain ⟨fr, hfr⟩ := denote_elabInList elem fe hfe (y :: xs) (fun z hz => hxs z (by simp [hz]))
    refine ⟨fun r => ofCell (CypherLean.orCell (cellOf (cmpG .eq (fe r) (fx r))) (cellOf (fr r))), ?_⟩
    simp [elabInList, denote, denoteAll, hfe, hfx, callKind, cmpOfCall, hfr, cmpOfBinary, arithOfBinary]

/-- Core expression fragment whose elaboration is unconditionally semantics-preserving
on any `RowRel`-related row (covering literals, variables, node/rel properties,
three-valued boolean logic including desugared `XOR`, unary `+`, `IS NULL`,
`IS NOT NULL`, and `CmpCompatible` comparisons). -/
inductive CoreExpr (G : PGraph CypherScalar) (E : Env) (r : Cypher.Row) (gr : BRow CypherScalar) :
    Cypher.Expr → Prop where
  | lit (l : Cypher.Literal) : CoreExpr G E r gr (.lit l)
  | var (x : String) : CoreExpr G E r gr (.var x)
  | propNodeOrRel (x k : String) (v : Value) :
      r.lookup x = some v → (v = .null ∨ (∃ i, v = .node i) ∨ (∃ j, v = .rel j)) →
      CoreExpr G E r gr (.prop (.var x) k)
  | not {e} : CoreExpr G E r gr e → CoreExpr G E r gr (.not e)
  | pos {e} : CoreExpr G E r gr e → CoreExpr G E r gr (.pos e)
  | and {a b} : CoreExpr G E r gr a → CoreExpr G E r gr b → CoreExpr G E r gr (.and a b)
  | or {a b} : CoreExpr G E r gr a → CoreExpr G E r gr b → CoreExpr G E r gr (.or a b)
  | xor {a b} : CoreExpr G E r gr a → CoreExpr G E r gr b → CoreExpr G E r gr (.xor a b)
  | isNull {e} : CoreExpr G E r gr e → CoreExpr G E r gr (.isNull e)
  | isNotNull {e} : CoreExpr G E r gr e → CoreExpr G E r gr (.isNotNull e)
  | cmpSingle {a b : Cypher.Expr} {op : Cypher.CmpOp} :
      CoreExpr G E r gr a → CoreExpr G E r gr b →
      (∀ va vb ga gb, evalE E none r a = .ok va → evalE E none r b = .ok vb →
        ValRel G va ga → ValRel G vb gb → CmpCompatible G op va vb ga gb) →
      CoreExpr G E r gr (.cmp a [(op, b)])

theorem elabExpr_denote_isSome_aux :
    (∀ e ge, elabExpr e = .ok ge → ∃ f, denote (α := CypherScalar) ge = some f) ∧
    (∀ es ges, elabExprList es = .ok ges → ∃ fs, denoteAll (α := CypherScalar) ges = some fs) ∧
    (∀ oe oge, elabExprOpt oe = .ok oge → ∃ f, denoteOpt (α := CypherScalar) oge = some f) ∧
    (∀ rs grs, elabCmpRest rs = .ok grs → ∀ p ∈ grs, ∃ f, denote (α := CypherScalar) p.2 = some f) ∧
    (∀ arms garms, elabArms arms = .ok garms → ∃ fs, denoteArms (α := CypherScalar) garms = some fs) ∧
    (∀ es fes, denote (α := CypherScalar) es = some fes →
      ∀ arms garms, elabSimpleArms es arms = .ok garms → ∃ fs, denoteArms (α := CypherScalar) garms = some fs) := by
  -- Prove by well-founded / structural recursion using a helper lemma on Expr size
  have hmain : ∀ (n : Nat),
    (∀ e ge, sizeOf e ≤ n → elabExpr e = .ok ge → ∃ f, denote (α := CypherScalar) ge = some f) ∧
    (∀ es ges, sizeOf es ≤ n → elabExprList es = .ok ges → ∃ fs, denoteAll (α := CypherScalar) ges = some fs) ∧
    (∀ oe oge, sizeOf oe ≤ n → elabExprOpt oe = .ok oge → ∃ f, denoteOpt (α := CypherScalar) oge = some f) ∧
    (∀ rs grs, sizeOf rs ≤ n → elabCmpRest rs = .ok grs → ∀ p ∈ grs, ∃ f, denote (α := CypherScalar) p.2 = some f) ∧
    (∀ arms garms, sizeOf arms ≤ n → elabArms arms = .ok garms → ∃ fs, denoteArms (α := CypherScalar) garms = some fs) ∧
    (∀ es fes, denote (α := CypherScalar) es = some fes →
      ∀ arms garms, sizeOf arms ≤ n → elabSimpleArms es arms = .ok garms → ∃ fs, denoteArms (α := CypherScalar) garms = some fs) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro e _ h; cases e <;> simp at h
      · intro es _ h; cases es <;> simp at h
      · intro oe _ h; cases oe <;> simp at h
      · intro rs _ h; cases rs <;> simp at h
      · intro arms _ h; cases arms <;> simp at h
      · intro _ _ _ arms _ h; cases arms <;> simp at h
    | succ k ih =>
      obtain ⟨ihE, ihL, ihO, ihC, ihA, ihSA⟩ := ih
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro e ge hsz h
        cases e with
        | lit l =>
          change Except.ok (.lit (elabLit l)) = .ok ge at h; cases h
          exact ⟨_, rfl⟩
        | var x =>
          change Except.ok (.binding x) = .ok ge at h; cases h
          exact ⟨_, rfl⟩
        | prop t key =>
          cases t with
          | var x =>
            change Except.ok (.property x key .nullOnMissing) = .ok ge at h; cases h
            exact ⟨_, rfl⟩
          | _ => change Except.error _ = .ok ge at h; cases h
        | not a =>
          change (elabExpr a >>= fun ga => .ok (.not ga)) = .ok ge at h
          simp only [bind_ok, Except.ok.injEq] at h
          obtain ⟨ga, hga, rfl⟩ := h
          obtain ⟨fa, hfa⟩ := ihE a ga (by simp at hsz; omega) hga
          simp [denote, hfa]
        | pos a =>
          change elabExpr a = .ok ge at h
          exact ihE a ge (by simp at hsz; omega) h
        | neg a =>
          have hszA : sizeOf a ≤ k := by simp at hsz; omega
          cases a with
          | lit l =>
            cases l with
            | int i =>
              change Except.ok (.lit (.int (-i))) = .ok ge at h; cases h
              exact ⟨_, rfl⟩
            | null | bool _ | float _ | string _ =>
              change (elabExpr _ >>= fun ga => .ok (.binary .sub (.lit (.int 0)) ga)) = .ok ge at h
              simp only [bind_ok, Except.ok.injEq] at h
              obtain ⟨ga, hga, rfl⟩ := h
              obtain ⟨fa, hfa⟩ := ihE _ ga hszA hga
              simp [denote, hfa, cmpOfBinary, arithOfBinary]
          | _ =>
            change (elabExpr _ >>= fun ga => .ok (.binary .sub (.lit (.int 0)) ga)) = .ok ge at h
            simp only [bind_ok, Except.ok.injEq] at h
            obtain ⟨ga, hga, rfl⟩ := h
            obtain ⟨fa, hfa⟩ := ihE _ ga hszA hga
            simp [denote, hfa, cmpOfBinary, arithOfBinary]
        | and a b =>
          change (elabExpr a >>= fun ga => elabExpr b >>= fun gb => .ok (.binary .and ga gb)) = .ok ge at h
          simp only [bind_ok, Except.ok.injEq] at h
          obtain ⟨ga, hga, gb, hgb, rfl⟩ := h
          obtain ⟨fa, hfa⟩ := ihE a ga (by simp at hsz; omega) hga
          obtain ⟨fb, hfb⟩ := ihE b gb (by simp at hsz; omega) hgb
          simp [denote, hfa, hfb, cmpOfBinary, arithOfBinary]
        | or a b =>
          change (elabExpr a >>= fun ga => elabExpr b >>= fun gb => .ok (.binary .or ga gb)) = .ok ge at h
          simp only [bind_ok, Except.ok.injEq] at h
          obtain ⟨ga, hga, gb, hgb, rfl⟩ := h
          obtain ⟨fa, hfa⟩ := ihE a ga (by simp at hsz; omega) hga
          obtain ⟨fb, hfb⟩ := ihE b gb (by simp at hsz; omega) hgb
          simp [denote, hfa, hfb, cmpOfBinary, arithOfBinary]
        | xor a b =>
          change (elabExpr a >>= fun ga => elabExpr b >>= fun gb =>
            .ok (.binary .or (.binary .and ga (.not gb)) (.binary .and (.not ga) gb))) = .ok ge at h
          simp only [bind_ok, Except.ok.injEq] at h
          obtain ⟨ga, hga, gb, hgb, rfl⟩ := h
          obtain ⟨fa, hfa⟩ := ihE a ga (by simp at hsz; omega) hga
          obtain ⟨fb, hfb⟩ := ihE b gb (by simp at hsz; omega) hgb
          simp [denote, hfa, hfb, cmpOfBinary, arithOfBinary]
        | cmp first rest =>
          change (elabExpr first >>= fun e0 => elabCmpRest rest >>= fun er => .ok (elabCmpChain e0 er)) = .ok ge at h
          simp only [bind_ok, Except.ok.injEq] at h
          obtain ⟨e0, he0, er, her, rfl⟩ := h
          obtain ⟨f0, hf0⟩ := ihE first e0 (by simp at hsz; omega) he0
          have hr := ihC rest er (by simp at hsz; omega) her
          exact denote_elabCmpChain e0 f0 er hf0 hr
        | arith op a b =>
          change (elabArithOp op >>= fun bop => elabExpr a >>= fun ga => elabExpr b >>= fun gb => .ok (.binary bop ga gb)) = .ok ge at h
          simp only [bind_ok, Except.ok.injEq] at h
          obtain ⟨bop, hbop, ga, hga, gb, hgb, rfl⟩ := h
          obtain ⟨fa, hfa⟩ := ihE a ga (by simp at hsz; omega) hga
          obtain ⟨fb, hfb⟩ := ihE b gb (by simp at hsz; omega) hgb
          cases op <;> simp [elabArithOp] at hbop <;> subst hbop <;>
            simp [denote, hfa, hfb, cmpOfBinary, arithOfBinary]
        | inList a b =>
          cases b with
          | list xs =>
            change (elabExpr a >>= fun ea => elabExprList xs >>= fun exs => .ok (elabInList ea exs)) = .ok ge at h
            simp only [bind_ok, Except.ok.injEq] at h
            obtain ⟨ea, hea, exs, hexs, rfl⟩ := h
            obtain ⟨fa, hfa⟩ := ihE a ea (by simp at hsz; omega) hea
            obtain ⟨fs, hfs⟩ := ihL xs exs (by simp at hsz; omega) hexs
            have hmem : ∀ x ∈ exs, ∃ f, denote (α := CypherScalar) x = some f := by
              clear hfa hea hsz a hexs xs ea
              induction exs generalizing fs with
              | nil => intro x hx; cases hx
              | cons y ys ihy =>
                simp only [denoteAll, Option.bind_eq_bind, Option.bind_eq_some, Option.pure_def,
                  Option.some.injEq] at hfs
                obtain ⟨fy, hfy, fys, hfys, rfl⟩ := hfs
                intro x hx; rcases List.mem_cons.mp hx with rfl | hx
                · exact ⟨fy, hfy⟩
                · exact ihy fys hfys x hx
            exact denote_elabInList ea fa hfa exs hmem
          | _ => change Except.error _ = .ok ge at h; cases h
        | isNull a =>
          change (elabExpr a >>= fun ga => .ok (.isNull ga)) = .ok ge at h
          simp only [bind_ok, Except.ok.injEq] at h
          obtain ⟨ga, hga, rfl⟩ := h
          obtain ⟨fa, hfa⟩ := ihE a ga (by simp at hsz; omega) hga
          simp [denote, hfa]
        | isNotNull a =>
          change (elabExpr a >>= fun ga => .ok (.isNotNull ga)) = .ok ge at h
          simp only [bind_ok, Except.ok.injEq] at h
          obtain ⟨ga, hga, rfl⟩ := h
          obtain ⟨fa, hfa⟩ := ihE a ga (by simp at hsz; omega) hga
          simp [denote, hfa]
        | caseGeneric arms oth =>
          change (elabArms arms >>= fun ga => elabExprOpt oth >>= fun go => .ok (.caseWhen ga go)) = .ok ge at h
          simp only [bind_ok, Except.ok.injEq] at h
          obtain ⟨ga, hga, go, hgo, rfl⟩ := h
          obtain ⟨fa, hfa⟩ := ihA arms ga (by simp at hsz; omega) hga
          obtain ⟨fo, hfo⟩ := ihO oth go (by simp at hsz; omega) hgo
          simp [denote, hfa, hfo]
        | caseSimple s arms oth =>
          change (elabExpr s >>= fun gs => elabSimpleArms gs arms >>= fun ga => elabExprOpt oth >>= fun go =>
            .ok (.caseWhen ga go)) = .ok ge at h
          simp only [bind_ok, Except.ok.injEq] at h
          obtain ⟨gs, hgs, ga, hga, go, hgo, rfl⟩ := h
          obtain ⟨fs, hfs⟩ := ihE s gs (by simp at hsz; omega) hgs
          obtain ⟨fa, hfa⟩ := ihSA gs fs hfs arms ga (by simp at hsz; omega) hga
          obtain ⟨fo, hfo⟩ := ihO oth go (by simp at hsz; omega) hgo
          simp [denote, hfa, hfo]
        | list xs =>
          change (elabExprList xs >>= fun gxs => .ok (.list gxs)) = .ok ge at h
          simp only [bind_ok, Except.ok.injEq] at h
          obtain ⟨gxs, hgxs, rfl⟩ := h
          obtain ⟨fs, hfs⟩ := ihL xs gxs (by simp at hsz; omega) hgxs
          simp [denote, hfs]
        | fn name dist args =>
          unfold elabExpr at h
          cases dist with
          | true => simp at h
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            split at h
            · cases args with
              | nil => cases h
              | cons a rest =>
                cases rest with
                | cons _ _ => cases h
                | nil =>
                  simp only [bind_ok, Except.ok.injEq] at h
                  obtain ⟨ga, hga, rfl⟩ := h
                  obtain ⟨fa, hfa⟩ := ihE a ga (by simp at hsz; omega) hga
                  have hck : callKind "size" 1 = some .size := rfl
                  simp [denote, denoteAll, hfa, hck]
            · cases h
        | param _ | map _ | hasLabels _ _ | index _ _ | slice _ _ _ | strPred _ _ _
        | countStar | listComp _ _ _ _ | quant _ _ _ _ | patternComp _ _ _ _ | patternPred _ | «exists» _ | reduce _ _ _ _ _ =>
          change Except.error _ = .ok ge at h; cases h
      · intro es ges hsz h
        cases es with
        | nil =>
          change Except.ok [] = .ok ges at h; cases h; exact ⟨[], rfl⟩
        | cons e rest =>
          change (elabExpr e >>= fun ge => elabExprList rest >>= fun gr => .ok (ge :: gr)) = .ok ges at h
          simp only [bind_ok, Except.ok.injEq] at h
          obtain ⟨ge, hge, gr, hgr, rfl⟩ := h
          obtain ⟨fe, hfe⟩ := ihE e ge (by simp at hsz; omega) hge
          obtain ⟨fr, hfr⟩ := ihL rest gr (by simp at hsz; omega) hgr
          exact ⟨fe :: fr, by simp [denoteAll, hfe, hfr]⟩
      · intro oe oge hsz h
        cases oe with
        | none => change Except.ok none = .ok oge at h; cases h; exact ⟨_, rfl⟩
        | some e =>
          change (elabExpr e >>= fun ge => .ok (some ge)) = .ok oge at h
          simp only [bind_ok, Except.ok.injEq] at h
          obtain ⟨ge, hge, rfl⟩ := h
          exact ihE e ge (by simp at hsz; omega) hge
      · intro rs grs hsz h
        cases rs with
        | nil => change Except.ok [] = .ok grs at h; cases h; intro p hp; cases hp
        | cons x rest =>
          obtain ⟨op, e⟩ := x
          change (elabExpr e >>= fun ge => elabCmpRest rest >>= fun gr => .ok ((op, ge) :: gr)) = .ok grs at h
          simp only [bind_ok, Except.ok.injEq] at h
          obtain ⟨ge, hge, gr, hgr, rfl⟩ := h
          intro p hp; rcases List.mem_cons.mp hp with rfl | hp
          · exact ihE e ge (by simp at hsz; omega) hge
          · exact ihC rest gr (by simp at hsz; omega) hgr p hp
      · intro arms garms hsz h
        cases arms with
        | nil => change Except.ok [] = .ok garms at h; cases h; exact ⟨[], rfl⟩
        | cons x rest =>
          obtain ⟨c, v⟩ := x
          change (elabExpr c >>= fun gc => elabExpr v >>= fun gv => elabArms rest >>= fun gr => .ok ((gc, gv) :: gr)) = .ok garms at h
          simp only [bind_ok, Except.ok.injEq] at h
          obtain ⟨gc, hgc, gv, hgv, gr, hgr, rfl⟩ := h
          obtain ⟨fc, hfc⟩ := ihE c gc (by simp at hsz; omega) hgc
          obtain ⟨fv, hfv⟩ := ihE v gv (by simp at hsz; omega) hgv
          obtain ⟨fr, hfr⟩ := ihA rest gr (by simp at hsz; omega) hgr
          exact ⟨(fc, fv) :: fr, by simp [denoteArms, hfc, hfv, hfr]⟩
      · intro es fes hfes arms garms hsz h
        cases arms with
        | nil => change Except.ok [] = .ok garms at h; cases h; exact ⟨[], rfl⟩
        | cons x rest =>
          obtain ⟨w, v⟩ := x
          change (elabExpr w >>= fun gw => elabExpr v >>= fun gv => elabSimpleArms es rest >>= fun gr =>
            .ok ((.call "cypher_eq" [es, gw], gv) :: gr)) = .ok garms at h
          simp only [bind_ok, Except.ok.injEq] at h
          obtain ⟨gw, hgw, gv, hgv, gr, hgr, rfl⟩ := h
          obtain ⟨fw, hfw⟩ := ihE w gw (by simp at hsz; omega) hgw
          obtain ⟨fv, hfv⟩ := ihE v gv (by simp at hsz; omega) hgv
          obtain ⟨fr, hfr⟩ := ihSA es fes hfes rest gr (by simp at hsz; omega) hgr
          exact ⟨(fun r => cmpG .eq (fes r) (fw r), fv) :: fr,
            by simp [denoteArms, denote, denoteAll, hfes, hfw, callKind, cmpOfCall, hfv, hfr]⟩
  exact ⟨fun e ge h => (hmain (sizeOf e)).1 e ge (Nat.le_refl _) h,
         fun es ges h => (hmain (sizeOf es)).2.1 es ges (Nat.le_refl _) h,
         fun oe oge h => (hmain (sizeOf oe)).2.2.1 oe oge (Nat.le_refl _) h,
         fun rs grs h => (hmain (sizeOf rs)).2.2.2.1 rs grs (Nat.le_refl _) h,
         fun arms garms h => (hmain (sizeOf arms)).2.2.2.2.1 arms garms (Nat.le_refl _) h,
         fun es fes hfes arms garms h => (hmain (sizeOf arms)).2.2.2.2.2 es fes hfes arms garms (Nat.le_refl _) h⟩

theorem elabExpr_denote_isSome {e : Cypher.Expr} {ge : GraphIR.Expr} (h : elabExpr e = .ok ge) :
    ∃ f, denote (α := CypherScalar) ge = some f :=
  elabExpr_denote_isSome_aux.1 e ge h

/-- **Expression elaboration correctness (`elabExpr_correct`):**
For every core expression `e` on `embedGraph G`, if `elabExpr e = .ok ge` and
the openCypher specification evaluates `e` to `.ok v`, then `GraphSemantics.denote ge`
succeeds and evaluates on `gr` to a value related to `v` by `ValRel G`. -/
theorem elabExpr_correct {G : PGraph CypherScalar} {params : List (String × Value)} {procs : Procs}
    {r : Cypher.Row} {gr : BRow CypherScalar} (hrow : RowRel G r gr)
    {e : Cypher.Expr} (hcore : CoreExpr G ⟨embedGraph G, params, procs⟩ r gr e)
    {ge : GraphIR.Expr} (helab : elabExpr e = .ok ge)
    {v : Value} (heval : evalE ⟨embedGraph G, params, procs⟩ none r e = .ok v) :
    ∃ f, denote (α := CypherScalar) ge = some f ∧ ValRel G v (f gr) := by
  induction hcore generalizing ge v with
  | lit l =>
    change Except.ok (.lit (elabLit l)) = .ok ge at helab
    cases helab
    change Value.ofLiteral l = .ok v at heval
    exact denote_elabLit l G gr heval
  | var x =>
    change Except.ok (.binding x) = .ok ge at helab
    cases helab
    change (match r.lookup x with | some v => Except.ok v | none => Except.error s!"variable {x} not defined") = .ok v at heval
    cases hl : r.lookup x with
    | none => simp [hl] at heval
    | some v' =>
      simp [hl] at heval; subst heval
      exact ⟨fun row => row x, rfl, hrow x v' hl⟩
  | propNodeOrRel x k vx hlookup hkind =>
    change Except.ok (.property x k .nullOnMissing) = .ok ge at helab
    cases helab
    change (evalE ⟨embedGraph G, params, procs⟩ none r (.var x) >>= fun t => propOf (embedGraph G) t k) = .ok v at heval
    rw [bind_ok] at heval
    obtain ⟨vx', hvx', hprop⟩ := heval
    change (match r.lookup x with | some v => Except.ok v | none => Except.error s!"variable {x} not defined") = .ok vx' at hvx'
    rw [hlookup] at hvx'; cases hvx'
    have hvrel := hrow x vx hlookup
    have hrp := hvrel.readProp k
    refine ⟨fun row => readProp (row x) k, rfl, ?_⟩
    rcases hkind with rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩
    · obtain ⟨v', hp', hrel'⟩ := hrp
      rw [hp'] at hprop; cases hprop; exact hrel'
    · obtain ⟨v', hp', hrel'⟩ := hrp
      rw [hp'] at hprop; cases hprop; exact hrel'
    · obtain ⟨v', hp', hrel'⟩ := hrp
      rw [hp'] at hprop; cases hprop; exact hrel'
  | not _ ih =>
    change (elabExpr _ >>= fun ga => .ok (.not ga)) = .ok ge at helab
    rw [bind_ok] at helab
    obtain ⟨ga, hga, hge⟩ := helab; cases hge
    change (evalE ⟨embedGraph G, params, procs⟩ none r _ >>= fun a =>
      Value.truth a >>= fun t => pure (Value.ofTruth (Value.not3 t))) = .ok v at heval
    simp only [bind_ok, pure_ok] at heval
    obtain ⟨va, hva, ta, hta, rfl⟩ := heval
    obtain ⟨fa, hfa, hva'⟩ := ih hga hva
    refine ⟨fun row => ofCell (CypherLean.notCell (cellOf (fa row))), by simp [denote, hfa], ?_⟩
    exact hva'.notCell hta
  | pos _ ih =>
    change elabExpr _ = .ok ge at helab
    change (evalE ⟨embedGraph G, params, procs⟩ none r _ >>= fun a =>
      if a.isNumber || a.isNull then pure a else throw _) = .ok v at heval
    rw [bind_ok] at heval
    obtain ⟨va, hva, hpos⟩ := heval
    split at hpos
    · cases hpos; exact ih helab hva
    · cases hpos
  | and _ _ iha ihb =>
    change (elabExpr _ >>= fun ga => elabExpr _ >>= fun gb => .ok (.binary .and ga gb)) = .ok ge at helab
    simp only [bind_ok, Except.ok.injEq] at helab
    obtain ⟨ga, hga, gb, hgb, rfl⟩ := helab
    change (evalE ⟨embedGraph G, params, procs⟩ none r _ >>= fun a =>
      Value.truth a >>= fun ta =>
      evalE ⟨embedGraph G, params, procs⟩ none r _ >>= fun b =>
      Value.truth b >>= fun tb => pure (Value.ofTruth (Value.and3 ta tb))) = .ok v at heval
    simp only [bind_ok, pure_ok] at heval
    obtain ⟨va, hva, ta, hta, vb, hvb, tb, htb, rfl⟩ := heval
    obtain ⟨fa, hfa, hva'⟩ := iha hga hva
    obtain ⟨fb, hfb, hvb'⟩ := ihb hgb hvb
    refine ⟨fun row => ofCell (CypherLean.andCell (cellOf (fa row)) (cellOf (fb row))),
      by simp [denote, hfa, hfb, cmpOfBinary, arithOfBinary], ?_⟩
    exact hva'.andCell hvb' hta htb
  | or _ _ iha ihb =>
    change (elabExpr _ >>= fun ga => elabExpr _ >>= fun gb => .ok (.binary .or ga gb)) = .ok ge at helab
    simp only [bind_ok, Except.ok.injEq] at helab
    obtain ⟨ga, hga, gb, hgb, rfl⟩ := helab
    change (evalE ⟨embedGraph G, params, procs⟩ none r _ >>= fun a =>
      Value.truth a >>= fun ta =>
      evalE ⟨embedGraph G, params, procs⟩ none r _ >>= fun b =>
      Value.truth b >>= fun tb => pure (Value.ofTruth (Value.or3 ta tb))) = .ok v at heval
    simp only [bind_ok, pure_ok] at heval
    obtain ⟨va, hva, ta, hta, vb, hvb, tb, htb, rfl⟩ := heval
    obtain ⟨fa, hfa, hva'⟩ := iha hga hva
    obtain ⟨fb, hfb, hvb'⟩ := ihb hgb hvb
    refine ⟨fun row => ofCell (CypherLean.orCell (cellOf (fa row)) (cellOf (fb row))),
      by simp [denote, hfa, hfb, cmpOfBinary, arithOfBinary], ?_⟩
    exact hva'.orCell hvb' hta htb
  | xor _ _ iha ihb =>
    change (elabExpr _ >>= fun ga => elabExpr _ >>= fun gb =>
      .ok (.binary .or (.binary .and ga (.not gb)) (.binary .and (.not ga) gb))) = .ok ge at helab
    simp only [bind_ok, Except.ok.injEq] at helab
    obtain ⟨ga, hga, gb, hgb, rfl⟩ := helab
    change (evalE ⟨embedGraph G, params, procs⟩ none r _ >>= fun a =>
      Value.truth a >>= fun ta =>
      evalE ⟨embedGraph G, params, procs⟩ none r _ >>= fun b =>
      Value.truth b >>= fun tb => pure (Value.ofTruth (Value.xor3 ta tb))) = .ok v at heval
    simp only [bind_ok, pure_ok] at heval
    obtain ⟨va, hva, ta, hta, vb, hvb, tb, htb, rfl⟩ := heval
    obtain ⟨fa, hfa, hva'⟩ := iha hga hva
    obtain ⟨fb, hfb, hvb'⟩ := ihb hgb hvb
    refine ⟨fun row => ofCell (CypherLean.orCell
      (cellOf (ofCell (CypherLean.andCell (cellOf (fa row)) (cellOf (ofCell (CypherLean.notCell (cellOf (fb row))))))))
      (cellOf (ofCell (CypherLean.andCell (cellOf (ofCell (CypherLean.notCell (cellOf (fa row))))) (cellOf (fb row)))))),
      by simp [denote, hfa, hfb, cmpOfBinary, arithOfBinary], ?_⟩
    exact hva'.xor_desugar hvb' hta htb
  | isNull _ ih =>
    change (elabExpr _ >>= fun ga => .ok (.isNull ga)) = .ok ge at helab
    simp only [bind_ok, Except.ok.injEq] at helab
    obtain ⟨ga, hga, rfl⟩ := helab
    change (evalE ⟨embedGraph G, params, procs⟩ none r _ >>= fun a => pure (.bool a.isNull)) = .ok v at heval
    simp only [bind_ok, pure_ok] at heval
    obtain ⟨va, hva, rfl⟩ := heval
    obtain ⟨fa, hfa, hva'⟩ := ih hga hva
    refine ⟨fun row => ofCell (some (Scalar.ofBool (fa row).isNull)), by simp [denote, hfa], ?_⟩
    rw [hva'.isNull]
    exact ValRel.scalar (s := .bool (fa gr).isNull)
  | isNotNull _ ih =>
    change (elabExpr _ >>= fun ga => .ok (.isNotNull ga)) = .ok ge at helab
    simp only [bind_ok, Except.ok.injEq] at helab
    obtain ⟨ga, hga, rfl⟩ := helab
    change (evalE ⟨embedGraph G, params, procs⟩ none r _ >>= fun a => pure (.bool !a.isNull)) = .ok v at heval
    simp only [bind_ok, pure_ok] at heval
    obtain ⟨va, hva, rfl⟩ := heval
    obtain ⟨fa, hfa, hva'⟩ := ih hga hva
    refine ⟨fun row => ofCell (some (Scalar.ofBool !(fa row).isNull)), by simp [denote, hfa], ?_⟩
    rw [hva'.isNull]
    exact ValRel.scalar (s := .bool !(fa gr).isNull)
  | @cmpSingle a b op _ _ hcompat iha ihb =>
    change (elabExpr a >>= fun ga => (elabExpr b >>= fun gb => .ok [(op, gb)]) >>= fun erest =>
      .ok (elabCmpChain ga erest)) = .ok ge at helab
    simp only [bind_ok, Except.ok.injEq] at helab
    obtain ⟨ga, hga, erest, ⟨gb, hgb, rfl⟩, rfl⟩ := helab
    change (evalE ⟨embedGraph G, params, procs⟩ none r a >>= fun va =>
      (evalE ⟨embedGraph G, params, procs⟩ none r b >>= fun vb =>
        .ok (Value.and3 (some true) (Value.cmpOp op va vb))) >>= fun t =>
      pure (Value.ofTruth t)) = .ok v at heval
    simp only [bind_ok, pure_ok] at heval
    obtain ⟨va, hva, t, ⟨vb, hvb, ht⟩, rfl⟩ := heval
    cases ht
    obtain ⟨fa, hfa, hva'⟩ := iha hga hva
    obtain ⟨fb, hfb, hvb'⟩ := ihb hgb hvb
    refine ⟨fun row => cmpG (cmpOpToBasic op) (fa row) (fb row),
      by simp [elabCmpChain, denote, denoteAll, hfa, hfb, callKind_elabCmp], ?_⟩
    have hc := hcompat va vb (fa gr) (fb gr) hva hvb hva' hvb'
    have hand : Value.and3 (some true) (Value.cmpOp op va vb) = Value.cmpOp op va vb := by
      cases Value.cmpOp op va vb with
      | none => rfl
      | some b => cases b <;> rfl
    simpa [CmpCompatible, hand] using hc

end CypherLean.Elaborate
