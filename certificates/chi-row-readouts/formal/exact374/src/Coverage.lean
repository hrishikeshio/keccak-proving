import ClosureCheck
import Translation
import Mathlib.Algebra.Field.ZMod

namespace ChiCoverage

open ChiReadoutUpper

private theorem represented_one (m : Mask) : represented 1 m ↔ m = 0 := by
  have h : (1#32).getLsbD (encode m).toNat =
      decide ((encode m).toNat = 0) := by
    have hsmall : 0 < 32 := by decide
    simpa only [decide_eq_true hsmall, Bool.true_and] using
      (BitVec.getLsbD_one (w := 32) (i := (encode m).toNat))
  change (1#32).getLsbD (encode m).toNat = true ↔ m = 0
  rw [h, decide_eq_true_eq]
  constructor
  · intro hzero
    have hz : encode m = 0 := BitVec.eq_of_toNat_eq hzero
    have hg := congrArg decode (hz.trans encode_zero.symm)
    simpa only [decode_encode] using hg
  · rintro rfl
    rw [encode_zero]
    rfl

private theorem represented_grow (p : Packed) (m v : Mask) :
    represented (grow p (encode v)) m ↔ represented p m ∨ represented p (m+v) := by
  simp only [represented, grow_bit_kernel, encode_add, Bool.or_eq_true]

/-- Cover every submodule member in any finite list, retaining only submodule members. -/
private theorem builds (W : Submodule K Mask) (xs : List Mask) :
    ∃ r ∈ catalogue, represented r.space 0 ∧
      (∀ m, represented r.space m → m ∈ W) ∧
      (∀ m ∈ xs, m ∈ W → represented r.space m) := by
  classical
  induction xs with
  | nil =>
    obtain ⟨r, hr, hk⟩ := zero_present
    refine ⟨r, hr, ?_, ?_, by simp⟩
    · rw [hk]; exact (represented_one 0).mpr rfl
    · intro m hm
      rw [hk] at hm
      have he : m = 0 := (represented_one m).mp hm
      exact he ▸ W.zero_mem
  | cons v xs ih =>
    obtain ⟨r, hr, hzero, hsubset, hxs⟩ := ih
    by_cases hv : v ∈ W
    · by_cases hv' : represented r.space v
      · refine ⟨r, hr, hzero, hsubset, ?_⟩
        intro m hm hmw
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact hv'
        · exact hxs m hm' hmw
      · have hfalse : r.space.getLsbD (encode v).toNat = false := by
          cases he : r.space.getLsbD (encode v).toNat
          · rfl
          · exact False.elim (hv' he)
        obtain ⟨s, hs, hk⟩ := step r hr (encode v) hfalse
        refine ⟨s, hs, ?_, ?_, ?_⟩
        · rw [hk, represented_grow]
          exact Or.inl hzero
        · intro m hm
          rw [hk, represented_grow] at hm
          rcases hm with hm | hm
          · exact hsubset m hm
          · have hsub := W.sub_mem (hsubset (m+v) hm) hv
            simpa only [add_sub_cancel_right] using hsub
        · intro m hm hw
          rw [hk, represented_grow]
          rcases List.mem_cons.mp hm with rfl | hm'
          · right
            have hvv : m + m = 0 := by
              funext i
              change m i + m i = 0
              have h2 : (2 : K) = 0 := by decide
              rw [← two_mul, h2, zero_mul]
            rwa [hvv]
          · exact Or.inl (hxs m hm' hw)
    · refine ⟨r, hr, hzero, hsubset, ?_⟩
      intro m hm hmw
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact False.elim (hv hmw)
      · exact hxs m hm' hmw

/-- The catalogue covers every actual submodule of the five-bit mask space. -/
theorem complete (W : Submodule K Mask) :
    ∃ r ∈ catalogue, ∀ m, represented r.space m ↔ m ∈ W := by
  classical
  obtain ⟨r, hr, _, inside, covers⟩ := builds W (Finset.univ : Finset Mask).toList
  exact ⟨r, hr, fun m => ⟨inside m, covers m (by simp)⟩⟩

theorem complete_words (W : Submodule K Mask) :
    ∃ r ∈ catalogue, ∀ v : Word, r.space.getLsbD v.toNat = true ↔ decode v ∈ W := by
  obtain ⟨r, hr, hp⟩ := complete W
  refine ⟨r, hr, fun v => ?_⟩
  have h := hp (decode v)
  simpa only [represented, encode_decode] using h

#print axioms complete
#print axioms complete_words

end ChiCoverage
