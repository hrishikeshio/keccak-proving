import HyperData

namespace ChiReadoutUpper

def supports (gs : List Gate) (m : Word) : Bool :=
  (List.range (2^gs.length)).any (fun s => decide (selectedCoeffs gs s = edgeForm m))

def interval (start length : Nat) : Word :=
  (List.range length).foldl (fun acc i => acc ||| (1 <<< ((start+i)%5)) ) 0

/-- A nonempty cyclic interval, including the whole 5-cycle. -/
def connected (normal : Word) : Bool :=
  (List.range 5).any (fun start =>
    (List.range 5).any (fun n => decide (interval start (n+1)=normal)))

def checkHyper (n : Nat) : Bool :=
  let gs := hyperGates n
  decide (gs.length ≤ (if connected (BitVec.ofNat 5 n) then 4 else 5)) &&
  (List.range 32).all (fun m =>
    dot (BitVec.ofNat 5 n) (BitVec.ofNat 5 m) || supports gs (BitVec.ofNat 5 m))

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem checkedHyper :
    (List.range 31).all (fun k => checkHyper (k+1)) = true := by decide +kernel

theorem supported_circuit (gs : List Gate) (m : Word) (okay : supports gs m=true) :
    ∃ s < 2^gs.length, ∃ affine : Word, ∀ x : Word,
      readout m x = (selectedGates gs s x ^^ dot affine x) := by
  obtain ⟨s, hs, eq⟩ := List.any_eq_true.mp okay
  have same := of_decide_eq_true eq
  refine ⟨s,List.mem_range.mp hs,selectedAffine gs s ^^^ linearPart m,?_⟩
  intro x
  rw [readout_eq,← same,circuit_eval,dot_xor]
  cases selectedGates gs s x <;> cases dot (selectedAffine gs s) x <;>
    cases dot (linearPart m) x <;> rfl

theorem hyperplane (normal : Word) (nonzero : normal ≠ 0) :
    ∃ gs : List Gate, gs.length ≤ (if connected normal then 4 else 5) ∧
      ∀ m : Word, dot normal m=false →
        ∃ s < 2^gs.length, ∃ affine : Word, ∀ x : Word,
          readout m x = (selectedGates gs s x ^^ dot affine x) := by
  have bound : normal.toNat < 32 := normal.isLt
  have positive : 0 < normal.toNat := by
    by_contra! h
    apply nonzero
    apply BitVec.eq_of_toNat_eq
    exact Nat.eq_zero_of_le_zero h
  have line := List.all_eq_true.mp checkedHyper (normal.toNat-1) (List.mem_range.mpr (by omega))
  rw [show normal.toNat-1+1=normal.toNat by omega] at line
  simp only [checkHyper,Bool.and_eq_true,decide_eq_true_eq,BitVec.ofNat_toNat,BitVec.setWidth_eq] at line
  refine ⟨hyperGates normal.toNat,line.1,?_⟩
  intro m zero
  have hit := List.all_eq_true.mp line.2 m.toNat (List.mem_range.mpr m.isLt)
  simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq,zero,Bool.false_or] at hit
  exact supported_circuit _ _ hit

#print axioms hyperplane
end ChiReadoutUpper
