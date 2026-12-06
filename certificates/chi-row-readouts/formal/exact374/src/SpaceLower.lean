import HyperplaneLower

namespace ChiSpaceLower

open ChiClosure ChiBoolean ChiHyperplaneLower

private def savedSpace (gs : List Signal) : Submodule K Mask :=
  Submodule.span K (Set.range fun i : Fin gs.length => quad (gs.get i))

private theorem projected_free {gs : List Signal} {f : Signal} (h : Free gs f) :
    quad f ∈ savedSpace gs := by
  induction h with
  | zero => rw [map_zero]; exact (savedSpace gs).zero_mem
  | one =>
    have h1 : quad (1 : Signal) = 0 := by
      funext i
      change (1 : K) - 1 - 1 + 1 = 0
      ring
    rw [h1]
    exact (savedSpace gs).zero_mem
  | input i =>
    have hx : quad (fun y : State => y i) = 0 := by
      funext j
      change (unit j i + unit (j + 1) i) - unit j i - unit (j + 1) i + 0 = 0
      ring
    rw [hx]
    exact (savedSpace gs).zero_mem
  | gate hg =>
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hg
    exact Submodule.subset_span ⟨i, congrArg quad hi⟩
  | xor _ _ fa fb =>
    rw [map_add]
    exact (savedSpace gs).add_mem fa fb

private theorem saved_dimension (gs : List Signal) :
    Module.finrank K (savedSpace gs) ≤ gs.length := by
  classical
  unfold savedSpace
  refine (finrank_span_le_card _).trans ?_
  rw [Set.toFinset_card]
  simpa only [Fintype.card_fin] using
    (Fintype.card_range_le (fun i : Fin gs.length => quad (gs.get i)))

/-- Applies to every subspace of the five actual χ output masks. -/
theorem lower (W : Submodule K Mask) {gs : List Signal} (_program : Gates gs)
    (outputs : ∀ m ∈ W, Free gs (readout m)) :
    Module.finrank K W ≤ gs.length := by
  have h : W ≤ savedSpace gs := by
    intro m hm
    have hp := projected_free (outputs m hm)
    rwa [quad_readout] at hp
  exact (Submodule.finrank_mono h).trans (saved_dimension gs)

theorem free_mono {gs hs : List Signal} (incl : ∀ g ∈ gs, g ∈ hs) {f : Signal}
    (read : Free gs f) : Free hs f := by
  induction read with
  | zero => exact .zero
  | one => exact .one
  | input i => exact .input i
  | gate h => exact .gate (incl _ h)
  | xor _ _ ih jh => exact .xor ih jh

def freeSpace (gs : List Signal) : Submodule K Signal where
  carrier := {f | Free gs f}
  zero_mem' := .zero
  add_mem' := fun ha hb => .xor ha hb
  smul_mem' a _ hf := by
    have binary : ∀ x : K, x = 0 ∨ x = 1 := by decide +kernel
    rcases binary a with rfl | rfl
    · rw [zero_smul]
      exact .zero
    · rwa [one_smul]

/-- Free affine recombination of any family of already exposed signals. -/
theorem free_of_span {gs : List Signal} {R : Set Signal}
    (generators : ∀ f ∈ R, Free gs f) {f : Signal}
    (hf : f ∈ Submodule.span K R) : Free gs f :=
  (Submodule.span_le.mpr generators : Submodule.span K R ≤ freeSpace gs) hf

/-- Append one AND while preserving the old readings and retaining its output. -/
theorem step_with_readout {gs : List Signal} {a b f : Signal}
    (p : Gates gs) (ha : Free gs a) (hb : Free gs b) (h : Free gs f) :
    Gates ((a*b)::gs) ∧ Free ((a*b)::gs) f ∧ Free ((a*b)::gs) (a*b) :=
  ⟨.cons p ha hb, free_mono (fun _ hg => List.mem_cons_of_mem _ hg) h,
    .gate List.mem_cons_self⟩

/-- One extension gate plus a free linear span of previous signals and the new product. -/
theorem step_span {gs : List Signal} {a b : Signal} {R : Set Signal}
    (p : Gates gs) (ha : Free gs a) (hb : Free gs b)
    (generators : ∀ f ∈ R, Free gs f) :
    Gates ((a*b)::gs) ∧
      ∀ f ∈ Submodule.span K (insert (a*b) R), Free ((a*b)::gs) f := by
  refine ⟨.cons p ha hb, fun f hf => free_of_span ?_ hf⟩
  intro r hr
  rcases hr with he | hR
  · subst r
    exact .gate List.mem_cons_self
  · exact free_mono (fun _ hm => List.mem_cons_of_mem _ hm) (generators _ hR)

#print axioms lower
#print axioms step_span

end ChiSpaceLower
