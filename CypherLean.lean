import CypherLean.GraphIR
import CypherLean.Basic
import CypherLean.Mapping
import CypherLean.GraphSemantics
import CypherLean.Sql
import CypherLean.Lower
import CypherLean.Compile
import CypherLean.FFI
import CypherLean.Proof.Scope
import CypherLean.Proof.Frag
import CypherLean.Proof.Agrees
import CypherLean.Proof.Expr
import CypherLean.Proof.Sim
import CypherLean.Proof.Ops
import CypherLean.Proof.Optional
import CypherLean.Proof.Exists
import CypherLean.Proof.Quant
import CypherLean.Proof.Lists
import CypherLean.Proof.Group
import CypherLean.Proof.Aggregate
import CypherLean.Proof.Hop
import CypherLean.Proof.Expand
import CypherLean.Proof.Computed
import CypherLean.Proof.Ranked
import CypherLean.Proof.VarHop
import CypherLean.Proof.ExpandMain
import CypherLean.Proof.Undirected
import CypherLean.Proof.Main
import CypherLean.Proof.Return
import CypherLean.Proof.Plan
import CypherLean.Proof.Output
import CypherLean.Proof.ColumnScan
import CypherLean.Proof.HopWitness
import CypherLean.Proof.HopExample
import CypherLean.Proof.OptionalWitness
import CypherLean.Proof.OptionalExample
import CypherLean.Proof.FilterSwap
import CypherLean.Proof.FilterSwapExample
import CypherLean.Cypher.Run
import CypherLean.Elaborate.Embed
import CypherLean.Elaborate.Expr
import CypherLean.Elaborate.Query
import CypherLean.Elaborate.Clauses
import CypherLean.Proof.WellFormed
import CypherLean.Elaborate.Hop
import CypherLean.Proof.Recursive
import CypherLean.Proof.ArrayMembership
import CypherLean.Proof.SplitTrail
import CypherLean.Optimize.Rewrite
import CypherLean.Optimize.RecTrailReduce
import CypherLean.Optimize.Decorrelate
import CypherLean.Optimize.CountDecorrelate
import CypherLean.Optimize.PullupDecorrelate
import CypherLean.Optimize.UnionPullup
import CypherLean.Optimize.RecPushdown
import CypherLean.Optimize.MagicSets
import CypherLean.Optimize.InnerJoin
import CypherLean.Optimize.JoinElim
import CypherLean.Optimize.OuterToInner
import CypherLean.Optimize.ExistsSemijoin
import CypherLean.Optimize.OptionalElim
import CypherLean.Optimize.HistoryElide
import CypherLean.Optimize.Pipeline
import CypherLean.Proof.EndToEnd
import CypherLean.Proof.Completeness

/-!
# What is proved

OrchidDB parses Cypher and produces Graph IR in Rust. Lean decodes the plan
and lowers it to SQL IR. For every accepted plan and database satisfying the
mapping's key discipline, `compile_verified` proves that the two evaluators
agree on the result rows, their multiplicities and their modeled order. The
query also has the declared output names and a static result contract.

The Graph IR mirror, frontend semantics and native bridge are outside the
lowering proof.
-/
