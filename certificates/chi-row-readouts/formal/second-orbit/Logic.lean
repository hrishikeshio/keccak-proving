import Numeric
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

namespace ChiClosure11

def pattern (k : Fin 9) : BitVec 512 :=
  match k.val with
  | 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000
  | 5 => 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000
  | 6 => 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000
  | 7 => 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000
  | 8 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000
  | _ => 0

def place {n : Nat} (b : Bool) (v : BitVec n) : BitVec n := if b then v else 0

theorem place_bit {n : Nat} (b : Bool) (v : BitVec n) (i : Nat) :
    (place b v).getLsbD i = (b && v.getLsbD i) := by
  cases b <;> simp [place]

def reconstructed (x : Fin 32) : BitVec 512 :=
  place (((4294967295 : BitVec 32)).getLsbD x.val) (pattern 0) ^^^
  place (((2863311530 : BitVec 32)).getLsbD x.val) (pattern 1) ^^^
  place (((3435973836 : BitVec 32)).getLsbD x.val) (pattern 2) ^^^
  place (((4042322160 : BitVec 32)).getLsbD x.val) (pattern 3) ^^^
  place (((4278255360 : BitVec 32)).getLsbD x.val) (pattern 4) ^^^
  place (((4294901760 : BitVec 32)).getLsbD x.val) (pattern 5) ^^^
  place (((1212696648 : BitVec 32)).getLsbD x.val) (pattern 6) ^^^
  place (((4026593280 : BitVec 32)).getLsbD x.val) (pattern 7) ^^^
  place (((2863267840 : BitVec 32)).getLsbD x.val) (pattern 8)

theorem reconstruct_correct : ∀ x, column x = reconstructed x := by decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 2000000 in

theorem pattern_bit (k : Fin 9) : ∀ i : Fin 512,
    (pattern k).getLsbD i.val = i.val.testBit k.val := by
  fin_cases k <;> decide +kernel


theorem column_bit (x : Fin 32) (i : Fin 512) :
    (column x).getLsbD i.val = (trappedTable i).getLsbD x.val := by
  rw [reconstruct_correct]
  change (reconstructed x).getLsbD i.val =
    (place (i.val.testBit 0) (allOnes) ^^^
     place (i.val.testBit 1) (2863311530 : BitVec 32) ^^^
     place (i.val.testBit 2) (3435973836 : BitVec 32) ^^^
     place (i.val.testBit 3) (4042322160 : BitVec 32) ^^^
     place (i.val.testBit 4) (4278255360 : BitVec 32) ^^^
     place (i.val.testBit 5) (4294901760 : BitVec 32) ^^^
     place (i.val.testBit 6) (1212696648 : BitVec 32) ^^^
     place (i.val.testBit 7) (4026593280 : BitVec 32) ^^^
     place (i.val.testBit 8) (2863267840 : BitVec 32)).getLsbD x.val
  simp only [reconstructed, BitVec.getLsbD_xor, place_bit, pattern_bit, allOnes]
  simp only [Bool.and_comm]
  rfl


set_option maxRecDepth 2048 in
theorem factorsMask_sound {h : BitVec 32} {i : Fin 512}
    (hh : trappedTable i &&& h = h) (rows : List (Fin 32)) :
    (factorsMask h rows).getLsbD i.val = true := by
  induction rows with
  | nil =>
    have hz : (0 : BitVec 512).getLsbD i.val = false := by
      exact BitVec.getLsbD_zero
    rw [factorsMask, BitVec.getLsbD_not, hz]
    simp only [i.isLt, decide_true, Bool.not_false, Bool.and_self]
  | cons x xs ih =>
    unfold factorsMask
    by_cases hx : h.getLsbD x.val
    · have hhx := congrArg (fun b : BitVec 32 => b.getLsbD x.val) hh
      have hxi : (trappedTable i).getLsbD x.val = true := by simpa [hx] using hhx
      rw [ite_eq_left hx, BitVec.getLsbD_and, column_bit, hxi, ih]
      rfl
    · rwa [ite_eq_right hx]


set_option maxRecDepth 2048 in
theorem contains_factor {h i : Fin 512}
    (hh : trappedTable i &&& outsideTable h = outsideTable h) :
    i.val = 1 ∨ i.val = otherIndex h := by
  have hm : (factorBits h).getLsbD i.val = true :=
    factorsMask_sound hh (List.finRange 32)
  have hb := congrArg (fun b : BitVec 512 => b.getLsbD i.val) (mask_bound h)
  have hs : (factorSuperset h).getLsbD i.val = true := by simpa [hm] using hb
  rw [factorSuperset, BitVec.getLsbD_or] at hs
  have hShift : ((1 : BitVec 512) <<< otherIndex h) = BitVec.twoPow 512 (otherIndex h) :=
    (BitVec.twoPow_eq 512 (otherIndex h)).symm
  rw [hShift, BitVec.getLsbD_twoPow] at hs
  have hTwo : (2 : BitVec 512) = BitVec.twoPow 512 1 := by decide +kernel
  rw [hTwo, BitVec.getLsbD_twoPow] at hs
  rw [Bool.or_eq_true] at hs
  rcases hs with hp | hp
  · rw [Bool.and_eq_true] at hp
    exact Or.inl (of_decide_eq_true hp.2).symm
  · rw [Bool.and_eq_true] at hp
    exact Or.inr (of_decide_eq_true hp.2).symm

def detector (f : BitVec 32) : Bool :=
  f.getLsbD 3 ^^ f.getLsbD 1 ^^ f.getLsbD 6 ^^ f.getLsbD 4


theorem detector_trapped : ∀ i, detector (trappedTable i) = false := by decide +kernel

theorem detector_outside : ∀ i, detector (outsideTable i) = true := by decide +kernel


theorem trapped_ne_outside (i h : Fin 512) : trappedTable i ≠ outsideTable h := by
  intro hp
  have he := congrArg detector hp
  rw [detector_trapped, detector_outside] at he
  contradiction

theorem no_product_outside (a b h : Fin 512) :
    trappedTable a &&& trappedTable b ≠ outsideTable h := by
  intro he
  have ha : trappedTable a &&& outsideTable h = outsideTable h := by
    rw [← he, ← BitVec.and_assoc, BitVec.and_self]
  have hb : trappedTable b &&& outsideTable h = outsideTable h := by
    rw [← he, BitVec.and_comm (trappedTable a), ← BitVec.and_assoc, BitVec.and_self]
  obtain ha | ha := contains_factor ha
  · have ha' : a = 1 := Fin.ext ha
    subst a
    have one : trappedTable (1 : Fin 512) = BitVec.allOnes 32 := by decide
    rw [one, BitVec.allOnes_and] at he
    exact trapped_ne_outside b h he
  obtain hb | hb := contains_factor hb
  · have hb' : b = 1 := Fin.ext hb
    subst b
    have one : trappedTable (1 : Fin 512) = BitVec.allOnes 32 := by decide
    rw [one, BitVec.and_allOnes] at he
    exact trapped_ne_outside a h he
  have hab : a = b := Fin.ext (ha.trans hb.symm)
  subst b
  rw [BitVec.and_self] at he
  exact trapped_ne_outside a h he

#print axioms no_product_outside

private theorem basis0_bit : ∀ x : Fin 32, (4294967295 : BitVec 32).getLsbD x.val =
    (true) := by decide +kernel

private theorem basis1_bit : ∀ x : Fin 32, (2863311530 : BitVec 32).getLsbD x.val =
    (x.val.testBit 0) := by decide +kernel

private theorem basis2_bit : ∀ x : Fin 32, (3435973836 : BitVec 32).getLsbD x.val =
    (x.val.testBit 1) := by decide +kernel

private theorem basis3_bit : ∀ x : Fin 32, (4042322160 : BitVec 32).getLsbD x.val =
    (x.val.testBit 2) := by decide +kernel

private theorem basis4_bit : ∀ x : Fin 32, (4278255360 : BitVec 32).getLsbD x.val =
    (x.val.testBit 3) := by decide +kernel

private theorem basis5_bit : ∀ x : Fin 32, (4294901760 : BitVec 32).getLsbD x.val =
    (x.val.testBit 4) := by decide +kernel

private theorem basis6_bit : ∀ x : Fin 32, (1212696648 : BitVec 32).getLsbD x.val =
    ((x.val.testBit 0 && x.val.testBit 1) ^^ (x.val.testBit 1 && x.val.testBit 2)) := by decide +kernel

private theorem basis7_bit : ∀ x : Fin 32, (4026593280 : BitVec 32).getLsbD x.val =
    (x.val.testBit 2 && x.val.testBit 3) := by decide +kernel

private theorem basis8_bit : ∀ x : Fin 32, (2863267840 : BitVec 32).getLsbD x.val =
    (x.val.testBit 4 && x.val.testBit 0) := by decide +kernel

private theorem basis9_bit : ∀ x : Fin 32, (2005436552 : BitVec 32).getLsbD x.val =
    ((x.val.testBit 0 && x.val.testBit 1) ^^ (x.val.testBit 3 && x.val.testBit 4)) := by decide +kernel

/-- For y_j=x_(j+1), the trap quadratic basis is q0+q1, q2, q4.
The outside class adds q0+q3. -/
theorem trapped_coordinates (i : Fin 512) (x : Fin 32) :
    (trappedTable i).getLsbD x.val =
      ((i.val.testBit 0 && (true)) ^^
      (i.val.testBit 1 && (x.val.testBit 0)) ^^
      (i.val.testBit 2 && (x.val.testBit 1)) ^^
      (i.val.testBit 3 && (x.val.testBit 2)) ^^
      (i.val.testBit 4 && (x.val.testBit 3)) ^^
      (i.val.testBit 5 && (x.val.testBit 4)) ^^
      (i.val.testBit 6 && ((x.val.testBit 0 && x.val.testBit 1) ^^ (x.val.testBit 1 && x.val.testBit 2))) ^^
      (i.val.testBit 7 && (x.val.testBit 2 && x.val.testBit 3)) ^^
      (i.val.testBit 8 && (x.val.testBit 4 && x.val.testBit 0))) := by
  change (place (i.val.testBit 0) (4294967295 : BitVec 32) ^^^
    place (i.val.testBit 1) (2863311530 : BitVec 32) ^^^
    place (i.val.testBit 2) (3435973836 : BitVec 32) ^^^
    place (i.val.testBit 3) (4042322160 : BitVec 32) ^^^
    place (i.val.testBit 4) (4278255360 : BitVec 32) ^^^
    place (i.val.testBit 5) (4294901760 : BitVec 32) ^^^
    place (i.val.testBit 6) (1212696648 : BitVec 32) ^^^
    place (i.val.testBit 7) (4026593280 : BitVec 32) ^^^
    place (i.val.testBit 8) (2863267840 : BitVec 32)).getLsbD x.val = _
  simp only [BitVec.getLsbD_xor, place_bit, basis0_bit, basis1_bit, basis2_bit, basis3_bit, basis4_bit, basis5_bit, basis6_bit, basis7_bit, basis8_bit]

theorem outside_coordinates (i : Fin 512) (x : Fin 32) :
    (outsideTable i).getLsbD x.val = ((trappedTable i).getLsbD x.val ^^
      ((x.val.testBit 0 && x.val.testBit 1) ^^ (x.val.testBit 3 && x.val.testBit 4))) := by
  simp only [outsideTable, BitVec.getLsbD_xor, basis9_bit]


#print axioms outside_coordinates
end ChiClosure11
