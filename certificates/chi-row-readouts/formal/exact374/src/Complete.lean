import Assembly
import Coverage

namespace ChiAllResults

open ChiClosure
open ChiReadoutUpper (catalogue)

/-- Every actual GF(2) subspace of FIPS χ masks has a catalogue row with its exact AND cost. -/
theorem exactSubspaces (W : Submodule K State) :
    ∃ r ∈ catalogue, (∀ m, supports r m ↔ m ∈ W) ∧
      IsLeast (subspaceCosts W) r.gates.length :=
  exactSubspacesFromCoverage W (ChiCoverage.complete W)

#print axioms exactSubspaces
end ChiAllResults
