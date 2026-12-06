import AllHyperplaneUpper
import HyperplaneLower
import SecondOrbit

namespace ChiExact31

open ChiClosure ChiBoolean
open scoped BigOperators

def orthogonal (n m : State) : Prop := (∑ i : Fin 5, n i * m i) = 0

def costs (normal : State) : Set ℕ :=
  {n | ∃ gs : List Signal, gs.length = n ∧ Gates gs ∧
    ∀ m, orthogonal normal m → Free gs (ChiRotation.fipsReadout m)}

def secondNormal (r : Fin 5) (i : Fin 5) : K :=
  if i = r ∨ i = 1+r ∨ i = 3+r then 1 else 0

private theorem first_orthogonal (r : Fin 5) (m : State) :
    orthogonal (ChiRotation.normal r) m ↔ ChiRotation.compatible r m :=
  ChiRotation.normal_orthogonal r m

private theorem second_orthogonal (r : Fin 5) (m : State) :
    orthogonal (secondNormal r) m ↔ ChiSecondOrbit.compatible r m := by
  have sum : (∑ i : Fin 5, secondNormal r i * m i) = m r + (m (1+r) + m (3+r)) := by
    fin_cases r <;> simp [secondNormal, Fin.sum_univ_succ] <;> ring
  rw [orthogonal, sum, add_eq_zero_iff_eq_neg, ZMod.neg_eq_self_mod_two]
  rfl

private theorem firstExact (r : Fin 5) : IsLeast (costs (ChiRotation.normal r)) 5 := by
  simpa only [costs, first_orthogonal] using ChiRotation.exactFipsHyperplane r

private theorem secondExact (r : Fin 5) : IsLeast (costs (secondNormal r)) 5 := by
  simpa only [costs, second_orthogonal] using ChiSecondOrbit.exact r

private theorem lower (n : State) (nonzero : n ≠ 0) {k : ℕ} (h : k ∈ costs n) : 4 ≤ k := by
  rcases h with ⟨gs,rfl,p,outputs⟩
  let e := ChiRotation.shift (-1)
  have eq (m : State) : ChiHyperplaneLower.readout m =
      ChiRotation.rename e (ChiRotation.fipsReadout m) := by
    funext y
    rw [ChiHyperplaneLower.readout_apply]
    simp [e, ChiRotation.fipsReadout, ChiRotation.rename, ChiRotation.shift, sub_eq_add_neg]
  have point (m : State) (zero : ChiHyperplaneLower.dot n m = 0) :
      Free (gs.map (ChiRotation.rename e)) (ChiHyperplaneLower.readout m) := by
    rw [eq]
    exact ChiRotation.free_rename e (outputs m zero)
  have steps := ChiHyperplaneLower.lower n nonzero (ChiRotation.gates_rename e p) point
  simpa using steps

private def classified (n : State) : Prop :=
  (∀ i : Fin 5, n i = 0) ∨ ChiFipsUpper.connectedNormal n = true ∨
    (∃ r : Fin 5, ∀ i : Fin 5, n i = ChiRotation.normal r i) ∨
    (∃ r : Fin 5, ∀ i : Fin 5, n i = secondNormal r i)

private theorem classifyVector (a b c d e : K) :
    classified (![a,b,c,d,e] : State) := by
  unfold classified
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases e <;> decide +kernel

theorem disconnectedOrbits (n : State) (nonzero : n ≠ 0)
    (disconnected : ChiFipsUpper.connectedNormal n = false) :
    (∃ r : Fin 5, n = ChiRotation.normal r) ∨ (∃ r : Fin 5, n = secondNormal r) := by
  have asVector : (![n 0,n 1,n 2,n 3,n 4] : State) = n := by
    funext i
    fin_cases i <;> rfl
  have h := classifyVector (n 0) (n 1) (n 2) (n 3) (n 4)
  rw [asVector] at h
  rcases h with h | h | ⟨r,h⟩ | ⟨r,h⟩
  · exact (nonzero (funext h)).elim
  · simp [disconnected] at h
  · exact Or.inl ⟨r, funext h⟩
  · exact Or.inr ⟨r, funext h⟩

/-- The exact unrestricted AND count for every nonzero FIPS χ hyperplane normal. -/
theorem exact (n : State) (nonzero : n ≠ 0) :
    IsLeast (costs n) (if ChiFipsUpper.connectedNormal n then 4 else 5) := by
  cases conn : ChiFipsUpper.connectedNormal n
  · simp only [Bool.false_eq_true, ite_false]
    rcases disconnectedOrbits n nonzero conn with ⟨r,rfl⟩ | ⟨r,rfl⟩
    · exact firstExact r
    · exact secondExact r
  · simp only [ite_true]
    obtain ⟨gs,len,program,outputs⟩ := ChiFipsUpper.fipsHyperplaneUpper n nonzero
    have within : gs.length ∈ costs n := ⟨gs,rfl,program,outputs⟩
    have le : gs.length ≤ 4 := by simpa [conn] using len
    have eq : gs.length = 4 := Nat.le_antisymm le (lower n nonzero within)
    refine ⟨?_,fun k hk => lower n nonzero hk⟩
    simpa only [eq] using within

#print axioms disconnectedOrbits
#print axioms exact
end ChiExact31
