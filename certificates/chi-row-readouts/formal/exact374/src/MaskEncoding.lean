import CatalogueData
import Mathlib.Algebra.Field.ZMod

namespace ChiCoverage

open ChiReadoutUpper

abbrev Packed := BitVec 32
abbrev K := ZMod 2
abbrev Mask := Fin 5 → K

def bit (a : K) : Bool := decide (a = 1)
def value (a : Bool) : K := if a then 1 else 0

private theorem value_bit (a : K) : value (bit a) = a := by fin_cases a <;> rfl

private theorem bit_add (a b : K) : bit (a+b) = (bit a ^^ bit b) := by
  fin_cases a <;> fin_cases b <;> rfl

def encode (m : Mask) : Word :=
  BitVec.ofBoolListLE [bit (m 0), bit (m 1), bit (m 2), bit (m 3), bit (m 4)]

def decode (w : Word) : Mask := fun i => value (w.getLsbD i.val)

theorem encode_bit (m : Mask) (i : Fin 5) : (encode m).getLsbD i.val = bit (m i) := by
  rw [encode, BitVec.getLsbD_ofBoolListLE]
  fin_cases i <;> rfl

theorem decode_encode (m : Mask) : decode (encode m) = m := by
  funext i
  change value ((encode m).getLsbD i.val) = m i
  rw [encode_bit, value_bit]

private theorem bit_value (b : Bool) : bit (value b) = b := by cases b <;> rfl

theorem encode_decode (w : Word) : encode (decode w) = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [encode_bit (decode w) ⟨i,hi⟩]
  exact bit_value _

theorem encode_add (a b : Mask) : encode (a+b) = encode a ^^^ encode b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_xor, encode_bit (a+b) ⟨i,hi⟩, encode_bit a ⟨i,hi⟩, encode_bit b ⟨i,hi⟩]
  exact bit_add _ _

theorem encode_zero : encode (0 : Mask) = 0 := by decide +kernel

def represented (p : Packed) (m : Mask) : Prop := p.getLsbD (encode m).toNat = true

end ChiCoverage
