import Rotation

namespace ChiLinearGates

open ChiClosure ChiBoolean
open scoped BigOperators

/-- Substitute a new vector of signals for the input wires. -/
def subst (w : State → State) (f : Signal) : Signal := fun y => f (w y)

/-- Any expression formed freely remains free when the available gate list grows. -/
theorem weaken {gs out : List Signal} {f : Signal}
    (h : Free gs f) (included : ∀ g ∈ gs, g ∈ out) : Free out f := by
  induction h with
  | zero => exact .zero
  | one => exact .one
  | input i => exact .input i
  | gate g => exact .gate (included _ g)
  | xor _ _ ih jh => exact .xor ih jh

theorem free_subst (w : State → State) (wires : ∀ i, Free [] (fun y => w y i))
    {gs : List Signal} {f : Signal} (h : Free gs f) :
    Free (gs.map (subst w)) (subst w f) := by
  induction h with
  | zero => exact .zero
  | one => exact .one
  | input i => exact weaken (wires i) (by simp)
  | gate mem => exact .gate (List.mem_map_of_mem mem)
  | xor _ _ ih jh => exact .xor ih jh

theorem gates_subst (w : State → State) (wires : ∀ i, Free [] (fun y => w y i))
    {gs : List Signal} (h : Gates gs) : Gates (gs.map (subst w)) := by
  induction h with
  | nil => exact .nil
  | cons _ a b ih => exact .cons ih (free_subst w wires a) (free_subst w wires b)

private theorem costs_subst_subset {I : Type} (w : State → State)
    (wires : ∀ i, Free [] (fun y => w y i)) (f : I → Signal) :
    ChiRotation.costs f ⊆ ChiRotation.costs (fun i => subst w (f i)) := by
  rintro n ⟨gs,len,pg,read⟩
  exact ⟨gs.map (subst w), by simpa using len, gates_subst w wires pg,
    fun i => free_subst w wires (read i)⟩

/-- An invertible rewiring whose forward and inverse wires are free preserves all costs. -/
theorem costs_free_equiv {I : Type} (w : State ≃ State)
    (forward : ∀ i, Free [] (fun y => w y i))
    (backward : ∀ i, Free [] (fun y => w.symm y i)) (f : I → Signal) :
    ChiRotation.costs (fun i => subst w (f i)) = ChiRotation.costs f := by
  apply Set.Subset.antisymm _ (costs_subst_subset w forward f)
  have h := costs_subst_subset w.symm backward (fun i => subst w (f i))
  have eq : (fun i => subst w.symm (subst w (f i))) = f := by
    funext i y
    exact congrArg (f i) (w.apply_symm_apply y)
  rw [eq] at h
  exact h

private theorem times_wire (c : K) (i : Fin 5) : Free [] (fun y => c * y i) := by
  fin_cases c
  · change Free [] (fun y => (0 : K) * y i)
    rw [show (fun y : State => (0 : K) * y i) = (0 : Signal) by funext y; exact zero_mul _]
    exact .zero
  · change Free [] (fun y => (1 : K) * y i)
    rw [show (fun y : State => (1 : K) * y i) = (fun y => y i) by funext y; exact one_mul _]
    exact .input i

private theorem free_sum {J : Type} (s : Finset J) (f : J → Signal)
    (h : ∀ j ∈ s, Free [] (f j)) : Free [] (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Free.zero : Free [] (0 : Signal))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact .xor (h a (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- Every coordinate of any GF(2)-linear input map is a free XOR of original wires. -/
theorem linear_wires (w : State →ₗ[K] State) (i : Fin 5) : Free [] (fun y => w y i) := by
  let c (j : Fin 5) : K := w (Pi.single j 1) i
  have eq : (fun y => w y i) = ∑ j : Fin 5, (fun y => c j * y j) := by
    funext y
    have decomp : (∑ j : Fin 5, y j • (Pi.single j 1 : State)) = y := by
      funext k
      simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    calc
      w y i = w (∑ j : Fin 5, y j • (Pi.single j 1 : State)) i :=
        congrArg (fun v => w v i) decomp.symm
      _ = _ := by simp [c, Finset.sum_apply, mul_comm]
  rw [eq]
  exact free_sum Finset.univ _ (fun j _ => times_wire (c j) j)

/-- Any invertible GF(2)-linear input map preserves unrestricted XOR-AND costs. -/
theorem costs_linear_equiv {I : Type} (w : State ≃ₗ[K] State) (f : I → Signal) :
    ChiRotation.costs (fun i => subst w (f i)) = ChiRotation.costs f :=
  costs_free_equiv w.toEquiv (linear_wires w.toLinearMap)
    (linear_wires w.symm.toLinearMap) f

#print axioms costs_free_equiv
#print axioms costs_linear_equiv
end ChiLinearGates
