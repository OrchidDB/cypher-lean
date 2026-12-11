import CypherLean.Optimize.CteOpt.Base
import CypherLean.Optimize.CteOpt.Inline
import CypherLean.Optimize.CteOpt.Reuse
import CypherLean.Optimize.CteOpt.PredPush
import CypherLean.Optimize.CteOpt.Prune
import CypherLean.Optimize.CteOpt.ScanReuse

/-!
# Certified Non-Recursive CTE Optimizations (`CteOpt`)

Re-exports the non-recursive CTE plan layer (`Base`) and five formally verified
CTE optimization passes (`Inline`, `Reuse`, `PredPush`, `Prune`, `ScanReuse`).
-/
