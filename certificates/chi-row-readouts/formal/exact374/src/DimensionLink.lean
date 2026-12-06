import Association
import SpaceLower

namespace ChiAllResults

open ChiClosure ChiBoolean

/-- Dimension lower bound in the same unshifted FIPS input coordinates as the catalogue. -/
theorem submoduleLower (W : Submodule K State) {gs : List Signal} (program : Gates gs)
    (outputs : ∀ m ∈ W, Free gs (ChiRotation.fipsReadout m)) :
    Module.finrank K W ≤ gs.length := by
  let e := ChiRotation.shift (-1)
  have eq (m : State) : ChiHyperplaneLower.readout m =
      ChiRotation.rename e (ChiRotation.fipsReadout m) := by
    funext y
    rw [ChiHyperplaneLower.readout_apply]
    simp [e, ChiRotation.fipsReadout, ChiRotation.rename, ChiRotation.shift, sub_eq_add_neg]
  have h (m : State) (hm : m ∈ W) :
      Free (gs.map (ChiRotation.rename e)) (ChiHyperplaneLower.readout m) := by
    rw [eq]
    exact ChiRotation.free_rename e (outputs m hm)
  simpa using ChiSpaceLower.lower W (ChiRotation.gates_rename e program) h

theorem exactRepresented (es : List (Option Entry))
    (verified : associationCheck ChiReadoutUpper.catalogue es = true)
    (r : ChiReadoutUpper.Row) (listed : r ∈ ChiReadoutUpper.catalogue)
    (W : Submodule K State) (same : ∀ m, supports r m ↔ m ∈ W)
    (rank : Module.finrank K W = dimension r) : IsLeast (costs r) r.gates.length := by
  rcases associationWitness verified r listed with tight | ⟨e,_,checked⟩
  · refine ⟨upper r listed, ?_⟩
    rintro k ⟨gs,rfl,p,outputs⟩
    have lower := submoduleLower W p (fun m hm => outputs m ((same m).mpr hm))
    simpa only [rank, ← tight] using lower
  · exact exactWithEntry r listed e checked

#print axioms exactRepresented
end ChiAllResults
