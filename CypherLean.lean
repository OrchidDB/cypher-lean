import CypherLean.GraphIR
import CypherLean.Basic
import CypherLean.Mapping
import CypherLean.Statistics
import CypherLean.Optimize.Cost
import CypherLean.GraphSemantics
import CypherLean.Sql
import CypherLean.Lower
import CypherLean.Compile
import CypherLean.Frontend
import CypherLean.SExpr
import CypherLean.Render
import CypherLean.Sql.Values
import CypherLean.Sql.Portable
import CypherLean.Sql.Dml
import CypherLean.Sql.RenderDml
import CypherLean.Elaborate.Gremlin
import CypherLean.Elaborate.Sparql
import CypherLean.Cypher.Parser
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
import CypherLean.Elaborate.Existence
import CypherLean.Elaborate.Clauses
import CypherLean.Proof.WellFormed
import CypherLean.Elaborate.Hop
import CypherLean.Elaborate.Trail
import CypherLean.Proof.Recursive
import CypherLean.Proof.ArrayMembership
import CypherLean.Proof.SplitTrail
import CypherLean.Optimize.Rewrite
import CypherLean.Optimize.ConstProp
import CypherLean.Optimize.ReachDistinct
import CypherLean.Optimize.ReverseMagic
import CypherLean.Optimize.DerivedFlatten
import CypherLean.Optimize.CasePredicateInvert
import CypherLean.Optimize.ColumnPrune
import CypherLean.Optimize.RecTrailReduce
import CypherLean.Optimize.Decorrelate
import CypherLean.Optimize.CountDecorrelate
import CypherLean.Optimize.SubqueryDecorrelate
import CypherLean.Optimize.PullupDecorrelate
import CypherLean.Optimize.UnionPullup
import CypherLean.Optimize.RecPushdown
import CypherLean.Optimize.MagicSets
import CypherLean.Optimize.InnerJoin
import CypherLean.Optimize.JoinElim
import CypherLean.Optimize.LeftJoinElim
import CypherLean.Optimize.DistinctTopK
import CypherLean.Optimize.OuterToInner
import CypherLean.Optimize.ExistsSemijoin
import CypherLean.Optimize.OptionalElim
import CypherLean.Optimize.HistoryElide
import CypherLean.Optimize.LateMaterialize
import CypherLean.Optimize.GroupByElim
import CypherLean.Optimize.EmptyUnionElim
import CypherLean.Optimize.SemiJoinReduce
import CypherLean.Optimize.ExprSimplify
import CypherLean.Optimize.NotNullFold
import CypherLean.Optimize.LeftJoinPushdown
import CypherLean.Optimize.ShortestPath
import CypherLean.Optimize.CaseSimplify
import CypherLean.Optimize.SortElim
import CypherLean.Optimize.SetOpFlatten
import CypherLean.Optimize.WindowRewrite
import CypherLean.Optimize.ArithCastCse
import CypherLean.Optimize.AggPullupOrExpand
import CypherLean.Optimize.OuterReorder
import CypherLean.Optimize.GraphOpt
import CypherLean.Optimize.SubqPullout
import CypherLean.Optimize.JoinDerive
import CypherLean.Optimize.SetOpDistribute
import CypherLean.Optimize.Pipeline
import CypherLean.Optimize.Hints
import CypherLean.Proof.EndToEnd
import CypherLean.Proof.Completeness
import CypherLean.Elaborate.MoreClauses
import CypherLean.Elaborate.Order
import CypherLean.Proof.CompletenessWide
import CypherLean.Proof.SchemaConstraints
import CypherLean.Proof.TemporalLaws
import CypherLean.Proof.ValueLaws
import CypherLean.MappedResults
import CypherLean.Materialize.FlinkIR
import CypherLean.Materialize.Split
import CypherLean.Materialize.RenderFlink
import CypherLean.Materialize.Proof
import CypherLean.Materialize.FlinkDag
import CypherLean.Materialize.RenderDag
import CypherLean.Materialize.DagProof
import CypherLean.Materialize.Analyze
import CypherLean.Materialize.MultiWay
import CypherLean.Materialize.StreamOpt

/-!
# What is proved

The Lean CLI parses Cypher, elaborates it to Graph IR, lowers and optimizes
the plan, and generates PostgreSQL text. For accepted Graph IR plans and
databases satisfying the mapping's key discipline, `compile_verified`
proves that the modeled evaluators agree on result names and rows, including
their multiplicities and modeled order.

The lowering proof starts at Graph IR. The Cypher elaboration theorems cover
the core fragment described in `CypherLean.Proof.EndToEnd`.
-/
