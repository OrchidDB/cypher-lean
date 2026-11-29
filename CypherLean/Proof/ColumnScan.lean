import CypherLean.Proof.Output

namespace CypherLean

open GraphIR Sql

def columnScanPlan (policy : Policy) (graph binding : String) (labels : LabelExpr)
    (property alias : String) (off : Nat) (lim : Option Nat) : Plan :=
  let scan := Node.graphNodeScan graph binding labels
  let project := Node.graphProject .replaceScope [⟨alias, .property binding property .nullOnMissing⟩]
    .propagateError scan
  ⟨policy, .graphReturn [alias] .rowSet (.graphSlice off lim none project)⟩

def columnScanQuery (table column alias : String) (off : Nat) (lim : Option Nat) : Sql.Query :=
  .mk false [(.col 0 0 column, alias)] [.item (.table table)] [] none [] off lim

theorem columnScan_complete {m : Mapping} {nm : NodeMapping} {table : Table} {column : Column}
    {policy : Policy} {graph binding property alias : String} {labels : LabelExpr}
    (hp : policySupported policy)
    (hn : m.nodes.filter (fun n => n.canMatch labels) = [nm])
    (hsub : nm.subtypes = none)
    (hm : nm.properties.filter (·.1 == property) = [(property, column.name)])
    (ht : m.tables.filter (·.name == nm.table) = [table])
    (hc : table.columns.filter (·.name == column.name) = [column])
    (nt : validOutputName nm.table) (nc : validOutputName column.name) (na : validOutputName alias)
    (hntf : m.tableFunctions.find? (·.table == nm.table) = none)
    (off : Nat) (lim : Option Nat) :
    lowerPlan m (columnScanPlan policy graph binding labels property alias off lim) =
      .ok (columnScanQuery nm.table column.name alias off lim) := by
  have hs := columnScan_schema ht hc nt nc na off lim
  simp [lowerPlan, columnScanPlan, columnScanQuery, hp, ensure, lowerQuery, lowerReturn,
    peelSlice, peelSort, peelDistinct, lower, findUnique, hn, labelConds, hsub, projSlot, lowerExpr, propCol,
    hm, ctxLookup, returnItem, Sql.Expr.noAgg, checkOutput, checkTableFnFroms, checkTableFnItem,
    hntf, hs, na, bind, Except.bind, pure, Except.pure]

theorem columnScan_rows {α : Type} [Scalar α] [DecidableEq α] (db : Tables α)
    (table column alias : String) (off : Nat) (lim : Option Nat) :
    evalQuery db (columnScanQuery table column alias off lim) =
      (window off lim (db table)).map (fun row => [(alias, row column)]) := by
  have noSort (rows : List (OutRow α)) : orderRows [] rows = rows := by
    simpa [orderRows, cmpKeys] using sortBy_never rows
  simp [evalQuery, columnScanQuery, evalSelect, evalFroms, evalItem, holdsAll, evalItems,
    evalExpr, lookupCol, noSort, List.map_map, Function.comp_def]
  have keep (xs : List (Level α)) : xs.filter (fun _ => true) = xs :=
    List.filter_eq_self.mpr (fun _ _ => rfl)
  cases lim <;> simp [window, List.map_take, List.map_drop, keep, Function.comp_def]

theorem columnScan_mem {α : Type} [Scalar α] [DecidableEq α] (db : Tables α)
    (table column alias : String) (off : Nat) (lim : Option Nat) (out : OutRow α) :
    out ∈ evalQuery db (columnScanQuery table column alias off lim) ↔
      ∃ row ∈ window off lim (db table), [(alias, row column)] = out := by
  rw [columnScan_rows, List.mem_map]

theorem columnScan_multiplicity {α : Type} [Scalar α] [DecidableEq α] (db : Tables α)
    (table column alias : String) (off : Nat) (lim : Option Nat) (v : Option α) :
    (evalQuery db (columnScanQuery table column alias off lim)).count [(alias, v)] =
      (window off lim (db table)).countP (fun row => row column == v) := by
  rw [columnScan_rows, List.count_eq_countP, List.countP_map]
  congr 1
  funext row
  apply Bool.eq_iff_iff.mpr
  simp [Function.comp_def]

end CypherLean
