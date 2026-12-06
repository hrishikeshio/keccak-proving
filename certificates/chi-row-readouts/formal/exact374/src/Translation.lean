import ClosureCore

namespace ChiCoverage
open ChiReadoutUpper

private def stride (d : Fin 5) : Nat := 2 ^ d.val

private def pairMask (d : Fin 5) : Packed :=
  if d.val = 0 then 0x55555555
  else if d.val = 1 then 0x33333333
  else if d.val = 2 then 0x0f0f0f0f
  else if d.val = 3 then 0x00ff00ff
  else 0x0000ffff

private def lowRow (d : Fin 5) (i : Nat) : Bool := (i &&& stride d) == 0

private theorem index_select (d : Fin 5) (i : Fin 32) :
    i.val ^^^ stride d =
      (if lowRow d i.val then stride d + i.val else i.val - stride d) := by
  fin_cases d <;> fin_cases i <;> decide +kernel

private theorem branch_select (d : Fin 5) (i : Fin 32) (a b : Bool) :
    (decide (i.val < 32) && !decide (i.val < stride d) &&
      (a && (pairMask d).getLsbD (i.val - stride d)) ||
      b && (pairMask d).getLsbD i.val) =
    (if lowRow d i.val then b else a) := by
  fin_cases d <;> fin_cases i <;> cases a <;> cases b <;> decide +kernel

private theorem swap_bit (d : Fin 5) (p : Packed) (i : Fin 32) :
    (swapPairs (pairMask d) (stride d) p).getLsbD i.val =
      p.getLsbD (i.val ^^^ stride d) := by
  rw [index_select, swapPairs, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
  rw [branch_select]
  split <;> rfl

private def toggle (v : Word) (d : Fin 5) : Word :=
  if v.getLsbD d.val then BitVec.ofNat 5 (stride d) else 0

private def stage (v : Word) (d : Fin 5) (p : Packed) : Packed :=
  if v.getLsbD d.val then swapPairs (pairMask d) (stride d) p else p

private theorem stride_lt (d : Fin 5) : stride d < 32 := by
  fin_cases d <;> decide +kernel

private theorem stage_bit (v : Word) (d : Fin 5) (p : Packed) (i : Word) :
    (stage v d p).getLsbD i.toNat = p.getLsbD (i ^^^ toggle v d).toNat := by
  unfold stage toggle
  split
  · rw [BitVec.toNat_xor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (stride_lt d)]
    exact swap_bit d p i.toFin
  · simp

private theorem toggles (v : Fin 32) :
    toggle (BitVec.ofFin v) 4 ^^^ toggle (BitVec.ofFin v) 3 ^^^
    toggle (BitVec.ofFin v) 2 ^^^ toggle (BitVec.ofFin v) 1 ^^^
    toggle (BitVec.ofFin v) 0 = BitVec.ofFin v := by
  fin_cases v <;> decide +kernel

theorem grow_bit_kernel (p : Packed) (u v : Word) :
    (grow p v).getLsbD u.toNat =
      (p.getLsbD u.toNat || p.getLsbD (u ^^^ v).toNat) := by
  rw [grow, BitVec.getLsbD_or]
  congr 1
  change (stage v 4 (stage v 3 (stage v 2 (stage v 1 (stage v 0 p))))).getLsbD
      u.toNat = _
  simp only [stage_bit, BitVec.xor_assoc]
  have hv := toggles v.toFin
  rw [BitVec.xor_assoc, BitVec.xor_assoc, BitVec.xor_assoc] at hv
  rw [hv]

#print axioms grow_bit_kernel
end ChiCoverage
