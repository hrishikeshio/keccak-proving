import Rotations
import SecondCost

namespace ChiSecondOrbit

open ChiClosure ChiBoolean

def basis (r : Fin 5) (j : Fin 4) : Signal := fun y =>
  (![chi y r + chi y (1+r), chi y (2+r), chi y (4+r), chi y r + chi y (3+r)] : Fin 4 → K) j

theorem exactBasis (r : Fin 5) : IsLeast (ChiRotation.costs (basis r)) 5 := by
  have eq : basis r = fun j => ChiRotation.rename (ChiRotation.shift (r+1))
      (ChiSecondCost.secondReadout j) := by
    funext j y
    fin_cases r <;> fin_cases j <;> rfl
  rw [eq,ChiRotation.costs_rename]
  exact ChiSecondCost.exact

def compatible (r : Fin 5) (m : State) := m r = m (1+r) + m (3+r)

def basisMask (r : Fin 5) (j : Fin 4) (i : Fin 5) : K :=
  (![![1,1,0,0,0], ![0,0,1,0,0], ![0,0,0,0,1], ![1,0,0,1,0]] :
    Fin 4 → Fin 5 → K) j (i-r)

private theorem basisPermitted (r : Fin 5) (j : Fin 4) : compatible r (basisMask r j) := by
  unfold compatible
  fin_cases r <;> fin_cases j <;> decide

private theorem basisReadout (r : Fin 5) (j : Fin 4) :
    ChiRotation.fipsReadout (basisMask r j) = basis r j := by
  funext y
  fin_cases r <;> fin_cases j <;>
    simp [ChiRotation.fipsReadout,basis,basisMask,Fin.sum_univ_succ] <;> ring

private theorem decompose (r : Fin 5) (m : State) (h : compatible r m) :
    ChiRotation.fipsReadout m = fun y => m (1+r) * basis r 0 y + m (2+r) * basis r 1 y +
      m (4+r) * basis r 2 y + m (3+r) * basis r 3 y := by
  funext y
  fin_cases r <;> simp [compatible,ChiRotation.fipsReadout,basis,Fin.sum_univ_succ] at h ⊢ <;>
    rw [h] <;> ring

private theorem scale {gs : List Signal} {f : Signal} (h : Free gs f) (c : K) :
    Free gs (fun y => c * f y) := by
  fin_cases c
  · change Free gs (fun y => (0 : K) * f y)
    rw [show (fun y => (0 : K) * f y) = (0 : Signal) by funext y; exact zero_mul _]
    exact .zero
  · change Free gs (fun y => (1 : K) * f y)
    rw [show (fun y => (1 : K) * f y) = f by funext y; exact one_mul _]
    exact h

private theorem spans {gs : List Signal} (r : Fin 5) :
    (∀ j, Free gs (basis r j)) ↔ (∀ m, compatible r m → Free gs (ChiRotation.fipsReadout m)) := by
  constructor
  · intro h m hm
    rw [decompose r m hm]
    exact .xor (.xor (.xor (scale (h 0) _) (scale (h 1) _)) (scale (h 2) _)) (scale (h 3) _)
  · intro h j
    rw [←basisReadout r j]
    exact h _ (basisPermitted r j)

theorem exact (r : Fin 5) : IsLeast
    {n : ℕ | ∃ gs : List Signal, gs.length = n ∧ Gates gs ∧
      ∀ m, compatible r m → Free gs (ChiRotation.fipsReadout m)} 5 := by
  have eq : {n : ℕ | ∃ gs : List Signal, gs.length = n ∧ Gates gs ∧
      ∀ m, compatible r m → Free gs (ChiRotation.fipsReadout m)} = ChiRotation.costs (basis r) := by
    ext n
    simp only [Set.mem_ofPred_eq,ChiRotation.costs,spans]
  rw [eq]
  exact exactBasis r

#print axioms exact
end ChiSecondOrbit
