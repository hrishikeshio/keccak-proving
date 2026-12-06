import CatalogueData

namespace ChiCostRule

open ChiReadoutUpper

/-- Singletons and sums of two neighboring coordinates, with the five-cycle wrap. -/
def simpleMasks : List Word := [1, 2, 4, 8, 16, 3, 6, 12, 24, 17]

def dimension (key : BitVec 32) : Nat :=
  Nat.log2 (((List.range 32).filter key.getLsbD).length)

def simpleSpan (key : BitVec 32) : List Word :=
  ((simpleMasks.filter (fun w => key.getLsbD w.toNat)).foldl (fun acc w =>
    if acc.contains w then acc else acc ++ acc.map (fun v => v ^^^ w)) [0])

/-- Every member can be obtained by XORing available simple masks. -/
def generated (key : BitVec 32) : Bool :=
  (List.range 32).all fun i => !key.getLsbD i || (simpleSpan key).contains (BitVec.ofNat 5 i)

def predicted (key : BitVec 32) : Nat := dimension key + (if generated key then 0 else 1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem validated :
    catalogue.all (fun r => decide (r.gates.length = predicted r.space)) = true := by decide +kernel

theorem cost (r : Row) (hr : r ∈ catalogue) : r.gates.length = predicted r.space :=
  of_decide_eq_true (List.all_eq_true.mp validated r hr)

#print axioms cost
end ChiCostRule
