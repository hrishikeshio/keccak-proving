import ListedExact

namespace ChiAllResults

open ChiClosure ChiBoolean
open ChiReadoutUpper (Row catalogue)

def subspaceCosts (W : Submodule K State) : Set ℕ :=
  {n | ∃ gs : List Signal, gs.length = n ∧ Gates gs ∧
    ∀ m ∈ W, Free gs (ChiRotation.fipsReadout m)}

/-- Every actual GF(2) subspace of FIPS χ masks has a catalogue row with its exact AND cost. -/
theorem exactSubspacesFromCoverage (W : Submodule K State)
    (coverage : ∃ r ∈ catalogue, ∀ m, ChiCoverage.represented r.space m ↔ m ∈ W) :
    ∃ r ∈ catalogue, (∀ m, supports r m ↔ m ∈ W) ∧
      IsLeast (subspaceCosts W) r.gates.length := by
  obtain ⟨r,listed,represented⟩ := coverage
  have same : ∀ m, supports r m ↔ m ∈ W := represented
  refine ⟨r,listed,same,?_⟩
  have eq : subspaceCosts W = costs r := by
    ext n
    simp only [subspaceCosts, costs, Set.mem_ofPred_eq, same]
  rw [eq]
  exact representedExact W r listed represented

#print axioms exactSubspacesFromCoverage
end ChiAllResults
