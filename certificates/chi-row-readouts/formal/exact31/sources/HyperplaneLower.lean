import BooleanProgram

namespace ChiHyperplaneLower

open ChiClosure ChiBoolean
open scoped BigOperators

abbrev Mask := Fin 5 → K

/-- One row of FIPS 202 χ. The circuit's y_i is x_(i+1). -/
def chiSignal (i : Fin 5) : Signal := fun y =>
  chi (fun j => y (j - 1)) i

def readout (m : Mask) : Signal :=
  ∑ i : Fin 5, m i • chiSignal i

theorem readout_apply (m : Mask) (y : State) :
    readout m y = ∑ i : Fin 5, m i * chi (fun j => y (j - 1)) i := by
  simp [readout, chiSignal, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- The five adjacent quadratic coefficients in the shifted y coordinates. -/
def quad : Signal →ₗ[K] Mask where
  toFun f i := polar f (unit i) (unit (i + 1))
  map_add' f g := by
    funext i
    simp [polar, Pi.add_apply]
    ring
  map_smul' c f := by
    funext i
    simp [polar, Pi.smul_apply, smul_eq_mul]
    ring

private theorem quad_constant : quad (1 : Signal) = 0 := by
  funext i
  change (1 : K) - 1 - 1 + 1 = 0
  ring

private theorem quad_input (j : Fin 5) : quad (fun y : State => y j) = 0 := by
  funext i
  change (unit i j + unit (i + 1) j) - unit i j - unit (i + 1) j + 0 = 0
  ring

private theorem chi_coeff : ∀ i j : Fin 5,
    quad (chiSignal j) i = (if i = j then 1 else 0) := by decide +kernel

/-- Exact independence of the five χ quadratic parts modulo the affine inputs. -/
theorem quad_readout (m : Mask) : quad (readout m) = m := by
  funext j
  simp [readout, map_sum, chi_coeff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    mul_ite, Finset.sum_ite_eq]

/-- Dot product with the public normal, as a map on output masks. -/
def dot (n : Mask) : Mask →ₗ[K] K where
  toFun m := ∑ i : Fin 5, n i * m i
  map_add' a b := by simp [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c a := by
    change (∑ i : Fin 5, n i * (c * a i)) = c * ∑ i : Fin 5, n i * a i
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem hyperplane_dimension (n : Mask) (hn : n ≠ 0) :
    Module.finrank K (dot n).ker = 4 := by
  have hex : ∃ i, n i ≠ 0 := by
    by_contra h
    apply hn
    funext i
    exact by_contra (fun hi => h ⟨i, hi⟩)
  obtain ⟨i, hi⟩ := hex
  have onto : Function.Surjective (dot n) := by
    intro z
    have binary : ∀ x : K, x = 0 ∨ x = 1 := by decide +kernel
    have hi1 := (binary (n i)).resolve_left hi
    refine ⟨fun j => if j = i then z else 0, ?_⟩
    change (∑ j : Fin 5, n j * (if j = i then z else 0)) = z
    simp [mul_ite, hi1]
  have h := (dot n).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto, finrank_top] at h
  have hK : Module.finrank K K = 1 := by simp
  have hMask : Module.finrank K Mask = 5 := by simp [Mask]
  omega

private def savedSpace (gs : List Signal) : Submodule K Mask :=
  Submodule.span K (Set.range fun i : Fin gs.length => quad (gs.get i))

private theorem projected_free {gs : List Signal} {f : Signal} (h : Free gs f) :
    quad f ∈ savedSpace gs := by
  induction h with
  | zero => simpa only [map_zero] using (savedSpace gs).zero_mem
  | one => rw [quad_constant]; exact (savedSpace gs).zero_mem
  | input i => rw [quad_input]; exact (savedSpace gs).zero_mem
  | gate hg =>
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hg
    exact Submodule.subset_span ⟨i, congrArg quad hi⟩
  | xor _ _ fa fb => rw [map_add]; exact (savedSpace gs).add_mem fa fb

private theorem saved_dimension (gs : List Signal) :
    Module.finrank K (savedSpace gs) ≤ gs.length := by
  classical
  unfold savedSpace
  refine (finrank_span_le_card _).trans ?_
  rw [Set.toFinset_card]
  simpa only [Fintype.card_fin] using
    (Fintype.card_range_le (fun i : Fin gs.length => quad (gs.get i)))

/-- All 31 nonzero normals. Any nested XOR-AND program exposing every mask
orthogonal to the normal uses at least four AND gates. -/
theorem lower (n : Mask) (hn : n ≠ 0) {gs : List Signal}
    (_program : Gates gs)
    (outputs : ∀ m : Mask, dot n m = 0 → Free gs (readout m)) :
    4 ≤ gs.length := by
  have h : (dot n).ker ≤ savedSpace gs := by
    intro m hm
    have hp := projected_free (outputs m (LinearMap.mem_ker.mp hm))
    rwa [quad_readout] at hp
  have hdim := Submodule.finrank_mono h
  rw [hyperplane_dimension n hn] at hdim
  exact hdim.trans (saved_dimension gs)

#print axioms lower

end ChiHyperplaneLower
