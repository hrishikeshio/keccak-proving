import Complete
import CostRule
import MaskKey

namespace ChiAllReadouts

open ChiClosure ChiReadoutUpper

/-- A single formula gives the exact unrestricted program cost for every mask subspace. -/
theorem exact (W : Submodule K State) :
    IsLeast (ChiAllResults.subspaceCosts W) (ChiCostRule.predicted (key W)) := by
  obtain ⟨r, listed, represented, least⟩ := ChiAllResults.exactSubspaces W
  have bit : ∀ v : Word, r.space.getLsbD v.toNat = true ↔ (key W).getLsbD v.toNat = true := by
    intro v
    rw [key_bit]
    have h := represented (ChiCoverage.decode v)
    change r.space.getLsbD (ChiCoverage.encode (ChiCoverage.decode v)).toNat = true ↔ _ at h
    simpa only [ChiCoverage.encode_decode] using h
  have eq : r.space = key W := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    let v : Word := BitVec.ofFin ⟨i,hi⟩
    have same := bit v
    change r.space.getLsbD i = true ↔ (key W).getLsbD i = true at same
    cases hx : r.space.getLsbD i <;> cases hy : (key W).getLsbD i <;> simp_all
  rw [← eq, ← ChiCostRule.cost r listed]
  exact least

#print axioms exact
end ChiAllReadouts
