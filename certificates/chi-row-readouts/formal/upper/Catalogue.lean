import CatalogueData
import Hyperplane

namespace ChiReadoutUpper

def checkRow (r : Row) : Bool :=
  (List.range 32).all (fun m => !r.space.getLsbD m || supports r.gates (BitVec.ofNat 5 m))

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checkedRows : catalogue.all checkRow = true := by decide +kernel

/-- All listed readouts of a catalogue row share its products of input linear forms. -/
theorem catalogueUpper (r : Row) (listed : r ∈ catalogue) :
    ∀ m : Word, r.space.getLsbD m.toNat = true →
      ∃ s < 2^r.gates.length, ∃ affine : Word, ∀ x : Word,
        readout m x = (selectedGates r.gates s x ^^ dot affine x) := by
  intro m member
  have row := List.all_eq_true.mp checkedRows r listed
  have hit := List.all_eq_true.mp row m.toNat (List.mem_range.mpr m.isLt)
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, member, Bool.not_true, Bool.false_or] at hit
  exact supported_circuit _ _ hit

set_option maxRecDepth 4096 in
theorem catalogueCount : catalogue.length = 374 := by rfl

theorem connectedNormalCount :
    ((List.range 31).filter (fun k => connected (BitVec.ofNat 5 (k+1)))).length = 21 := by
  decide +kernel

#print axioms catalogueUpper
#print axioms catalogueCount
#print axioms connectedNormalCount
end ChiReadoutUpper
