import ListedExact
import CostRule

namespace ChiAllReadouts

/-- The dimension and the singleton/neighbor spanning test give every listed optimum. -/
theorem exactListed (r : ChiReadoutUpper.Row) (listed : r ∈ ChiReadoutUpper.catalogue) :
    IsLeast (ChiAllResults.costs r) (ChiCostRule.predicted r.space) := by
  rw [← ChiCostRule.cost r listed]
  exact ChiAllResults.catalogueExact r listed

#print axioms exactListed
end ChiAllReadouts
