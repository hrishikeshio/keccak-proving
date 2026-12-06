import Association

namespace ChiAllResults

open ChiReadoutUpper (Row catalogue)

theorem mem_masks (k : Key) (m : Word) : m ∈ masks k ↔ contains k m = true := by
  unfold masks
  rw [List.mem_filter]
  have listed : m ∈ (List.finRange 32).map word :=
    List.mem_map.mpr ⟨m.toFin,by simp,rfl⟩
  simp [listed]

def shapeCheck (r : Row) : Bool :=
  contains r.space 0 &&
    (masks r.space).all fun a =>
      (masks r.space).all fun b => contains r.space (a ^^^ b)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checkedShapes : catalogue.all shapeCheck = true := by decide +kernel

theorem rowZero (r : Row) (listed : r ∈ catalogue) : contains r.space 0 = true :=
  (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checkedShapes r listed)).1

theorem rowXor (r : Row) (listed : r ∈ catalogue) {a b : Word}
    (ha : contains r.space a = true) (hb : contains r.space b = true) :
    contains r.space (a ^^^ b) = true := by
  have rows := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checkedShapes r listed)).2
  exact List.all_eq_true.mp (List.all_eq_true.mp rows a ((mem_masks _ _).2 ha))
    b ((mem_masks _ _).2 hb)

def keyCost (r : Row) : Nat × Nat := (dimension r, r.gates.length)

def reported : List ((Nat × Nat) × Nat) :=
  [((0,0),1),((1,1),10),((1,2),21),((2,2),35),((2,3),120),
   ((3,3),50),((3,4),105),((4,4),21),((4,5),10),((5,5),1)]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem checkedDistribution :
    let rows := catalogue.map keyCost
    rows.length = 374 ∧
      reported.all (fun p => decide (rows.count p.1 = p.2)) = true ∧
      rows.all (fun p => (reported.map Prod.fst).contains p) = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem distinctKeys : (catalogue.map Row.space).Nodup := by decide +kernel

#print axioms checkedDistribution
#print axioms distinctKeys
end ChiAllResults
