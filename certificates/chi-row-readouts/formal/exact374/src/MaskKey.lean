import MaskEncoding
import Orbit

namespace ChiAllReadouts

open ChiClosure ChiReadoutUpper

/-- The membership bitset of the output mask subspace, in FIPS bit order. -/
noncomputable def key (W : Submodule K State) : BitVec 32 := by
  classical
  exact (BitVec.ofBoolListLE (List.ofFn fun i : Fin 32 =>
    decide (ChiCoverage.decode (BitVec.ofFin i) ∈ W))).setWidth 32

theorem key_bit (W : Submodule K State) (v : Word) :
    (key W).getLsbD v.toNat = true ↔ ChiCoverage.decode v ∈ W := by
  classical
  let rows := List.ofFn fun i : Fin 32 => decide (ChiCoverage.decode (BitVec.ofFin i) ∈ W)
  have bound : v.toNat < rows.length := by simpa [rows] using v.isLt
  change ((BitVec.ofBoolListLE rows).setWidth 32).getLsbD v.toNat = true ↔ _
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBoolListLE, ← List.getElem_eq_getD (h := bound) false]
  simp only [rows, List.getElem_ofFn, decide_eq_true v.isLt, Bool.true_and]
  exact decide_eq_true_iff

end ChiAllReadouts
