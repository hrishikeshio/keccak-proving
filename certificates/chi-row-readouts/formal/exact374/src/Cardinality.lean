import MaskEncoding
import Mathlib.FieldTheory.Finiteness

namespace ChiCoverage

open ChiReadoutUpper

/-- The indicated words in increasing unsigned packed order. -/
def masks (p : Packed) : List Word :=
  ((List.finRange 32).map fun i : Fin 32 => (BitVec.ofFin i : Word)).filter
    (fun v => p.getLsbD v.toNat)

theorem mem_masks (p : Packed) (v : Word) :
    v ∈ masks p ↔ p.getLsbD v.toNat = true := by
  have hv : v ∈ (List.finRange 32).map (fun i => (BitVec.ofFin i : Word)) :=
    List.mem_map.mpr ⟨v.toFin, by simp, rfl⟩
  simp [masks, hv]

theorem masks_nodup (p : Packed) : (masks p).Nodup := by
  apply List.Nodup.filter
  apply List.Nodup.map
  · intro a b h
    exact congrArg BitVec.toFin h
  · exact List.nodup_finRange 32

theorem card_masks {p : Packed} (W : Submodule K Mask)
    (h : ∀ m, represented p m ↔ m ∈ W) :
    (masks p).length = 2 ^ Module.finrank K W := by
  classical
  let e : ↥(masks p).toFinset ≃ W :=
    { toFun := fun v => ⟨decode v.1, (h _).mp (by
        change p.getLsbD (encode (decode v.1)).toNat = true
        rw [encode_decode]
        exact (mem_masks _ _).mp (List.mem_toFinset.mp v.2))⟩
      invFun := fun m => ⟨encode m.1, List.mem_toFinset.mpr
        ((mem_masks _ _).mpr ((h _).mpr m.2))⟩
      left_inv := fun v => Subtype.ext (encode_decode v.1)
      right_inv := fun m => Subtype.ext (decode_encode m.1) }
  calc
    (masks p).length = Fintype.card ↥(masks p).toFinset := by
      rw [Fintype.card_coe, List.toFinset_card_of_nodup (masks_nodup p)]
    _ = Fintype.card W := Fintype.card_congr e
    _ = 2 ^ Module.finrank K W := by
      rw [Module.card_eq_pow_finrank (K := K), ZMod.card]

theorem finrank_masks {p : Packed} (W : Submodule K Mask)
    (h : ∀ m, represented p m ↔ m ∈ W) :
    Nat.log2 (masks p).length = Module.finrank K W := by
  rw [card_masks W h, Nat.log2_two_pow]

#print axioms finrank_masks

end ChiCoverage
