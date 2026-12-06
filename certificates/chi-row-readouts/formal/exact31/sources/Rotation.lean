import BooleanProgram

namespace ChiRotation

open ChiClosure ChiReadoutCost ChiBoolean

/-- Precompose a signal with an arbitrary permutation of the five input wires. -/
def rename (e : Fin 5 ≃ Fin 5) (f : Signal) : Signal :=
  fun y => f (fun i => y (e i))

theorem free_rename (e : Fin 5 ≃ Fin 5) {gs : List Signal} {f : Signal} (h : Free gs f) :
    Free (gs.map (rename e)) (rename e f) := by
  induction h with
  | zero => exact .zero
  | one => exact .one
  | input i => exact .input (e i)
  | gate h => exact .gate (List.mem_map_of_mem h)
  | xor _ _ ih jh => exact .xor ih jh

theorem gates_rename (e : Fin 5 ≃ Fin 5) {gs : List Signal} (h : Gates gs) :
    Gates (gs.map (rename e)) := by
  induction h with
  | nil => exact .nil
  | cons _ a b ih => exact .cons ih (free_rename e a) (free_rename e b)

private theorem undo (e : Fin 5 ≃ Fin 5) (f : Signal) :
    rename e.symm (rename e f) = f := by
  ext y
  simp [rename]

def costs {I : Type} (f : I → Signal) : Set ℕ :=
  {n | ∃ gs : List Signal, gs.length = n ∧ Gates gs ∧ ∀ i, Free gs (f i)}

theorem costs_rename {I : Type} (e : Fin 5 ≃ Fin 5) (f : I → Signal) :
    costs (fun i => rename e (f i)) = costs f := by
  ext n
  constructor
  · rintro ⟨gs,len,p,h⟩
    refine ⟨gs.map (rename e.symm), by simpa using len, gates_rename e.symm p, ?_⟩
    intro i
    simpa only [undo] using free_rename e.symm (h i)
  · rintro ⟨gs,len,p,h⟩
    exact ⟨gs.map (rename e), by simpa using len, gates_rename e p, fun i => free_rename e (h i)⟩

def shift (s : Fin 5) : Fin 5 ≃ Fin 5 where
  toFun i := i+s
  invFun i := i-s
  left_inv i := add_sub_cancel_right i s
  right_inv i := sub_add_cancel i s

/-- FIPS 202 χ on unshifted input, at the four basis readouts for support `{r,r+2}`. -/
def fipsBasis (r : Fin 5) (i : Fin 4) : Signal := fun y =>
  (![chi y (1+r), chi y (3+r), chi y (4+r), chi y r + chi y (2+r)] : Fin 4 → K) i

theorem fipsBasis_rename (r : Fin 5) (i : Fin 4) :
    fipsBasis r i = rename (shift (r+1)) (output i) := by
  funext y
  fin_cases r <;> fin_cases i <;> rfl

/-- The four actual χ basis readouts have exact unrestricted cost five for every cyclic rotation. -/
theorem exactFipsBasis (r : Fin 5) : IsLeast (costs (fipsBasis r)) 5 := by
  have same : fipsBasis r = fun i => rename (shift (r+1)) (output i) :=
    funext (fipsBasis_rename r)
  rw [same, costs_rename]
  exact ChiBoolean.exact

#print axioms costs_rename
#print axioms exactFipsBasis

end ChiRotation
