import Rotation

namespace ChiRotation

open ChiClosure ChiBoolean
open scoped BigOperators

/-- The FIPS readout using an arbitrary five-bit output mask. -/
def fipsReadout (m : State) : Signal := fun y => ∑ i : Fin 5, m i * chi y i

/-- Exactly the masks orthogonal over GF(2) to the normal supported on `r,r+2`. -/
def compatible (r : Fin 5) (m : State) : Prop := m r = m (2+r)

def normal (r : Fin 5) (i : Fin 5) : K := if i = r ∨ i = 2+r then 1 else 0

theorem normal_orthogonal (r : Fin 5) (m : State) :
    (∑ i : Fin 5, normal r i * m i) = 0 ↔ compatible r m := by
  have pair (a b : K) : a+b=0 ↔ a=b := by
    rw [add_eq_zero_iff_eq_neg, ZMod.neg_eq_self_mod_two]
  fin_cases r <;>
    simp [normal, compatible, Fin.sum_univ_succ, pair] <;> exact eq_comm

/-- The masks of the four displayed rotated basis outputs. -/
def basisMask (r : Fin 5) (j : Fin 4) (i : Fin 5) : K :=
  (![![0,1,0,0,0], ![0,0,0,1,0], ![0,0,0,0,1], ![1,0,1,0,0]] :
    Fin 4 → Fin 5 → K) j (i-r)

theorem basisCompatible (r : Fin 5) (j : Fin 4) : compatible r (basisMask r j) := by
  unfold compatible
  fin_cases r <;> fin_cases j <;> rfl

theorem basisReadout (r : Fin 5) (j : Fin 4) : fipsReadout (basisMask r j) = fipsBasis r j := by
  funext y
  fin_cases r <;> fin_cases j <;>
    simp [fipsReadout, basisMask, fipsBasis, Fin.sum_univ_succ] <;> ring

theorem decompose (r : Fin 5) (m : State) (h : compatible r m) :
    fipsReadout m =
      (fun y => m (1+r) * fipsBasis r 0 y + m (3+r) * fipsBasis r 1 y +
        m (4+r) * fipsBasis r 2 y + m r * fipsBasis r 3 y) := by
  funext y
  fin_cases r <;>
    simp [compatible, fipsReadout, fipsBasis, Fin.sum_univ_succ] at h ⊢ <;>
    rw [← h] <;> ring

private theorem scale {gs : List Signal} {f : Signal} (h : Free gs f) (c : K) :
    Free gs (fun y => c * f y) := by
  fin_cases c
  · change Free gs (fun y => (0 : K) * f y)
    rw [show (fun y => (0 : K) * f y) = (0 : Signal) by funext y; exact zero_mul _]
    exact .zero
  · change Free gs (fun y => (1 : K) * f y)
    rw [show (fun y => (1 : K) * f y) = f by funext y; exact one_mul _]
    exact h

theorem allReadouts {gs : List Signal} (r : Fin 5) :
    (∀ j, Free gs (fipsBasis r j)) ↔ (∀ m, compatible r m → Free gs (fipsReadout m)) := by
  constructor
  · intro h m hm
    rw [decompose r m hm]
    exact .xor (.xor (.xor (scale (h 0) _) (scale (h 1) _)) (scale (h 2) _)) (scale (h 3) _)
  · intro h j
    rw [← basisReadout r j]
    exact h _ (basisCompatible r j)

/-- Every cyclic rotation of 00101 defines a full readout hyperplane of exact AND cost five. -/
theorem exactFipsHyperplane (r : Fin 5) : IsLeast
    {n : ℕ | ∃ gs : List Signal, gs.length = n ∧ Gates gs ∧
      ∀ m, compatible r m → Free gs (fipsReadout m)} 5 := by
  have eq : {n : ℕ | ∃ gs : List Signal, gs.length = n ∧ Gates gs ∧
      ∀ m, compatible r m → Free gs (fipsReadout m)} = costs (fipsBasis r) := by
    ext n
    simp only [Set.mem_ofPred_eq, costs, allReadouts]
  rw [eq]
  exact exactFipsBasis r

#print axioms exactFipsHyperplane

end ChiRotation
