import Exact31
import LinearGates

namespace ChiReduction

open ChiClosure ChiBoolean

/-- Interpret a free expression whose listed signals are already available. -/
theorem freeOfAvailable {listed gs : List Signal} {output : Signal}
    (available : ∀ f ∈ listed, Free gs f) (read : Free listed output) :
    Free gs output := by
  induction read with
  | zero => exact .zero
  | one => exact .one
  | input i => exact .input i
  | gate mem => exact available _ mem
  | xor _ _ ih jh => exact .xor ih jh

/-- A paid extension lists the two free operands of each additional AND. -/
abbrev Product := Signal × Signal

def product (p : Product) : Signal := p.1 * p.2

private theorem extendGates {gs : List Signal} (program : Gates gs)
    (extra : List Product)
    (operands : ∀ p ∈ extra, Free [] p.1 ∧ Free [] p.2) :
    Gates (extra.map product ++ gs) := by
  induction extra with
  | nil => exact program
  | cons p ps ih =>
    have tail := ih (fun q inTail => operands q (List.mem_cons_of_mem _ inTail))
    obtain ⟨left, right⟩ := operands p (List.mem_cons_self)
    exact .cons tail (ChiLinearGates.weaken left (by simp))
      (ChiLinearGates.weaken right (by simp))

/-- A program exposing the target signals plus the paid extra products can
compute a transformed hard hyperplane if the supplied free expressions do so. -/
theorem lowerWithFreeInverse (normal : State) (nonzero : normal ≠ 0)
    (hard : ChiFipsUpper.connectedNormal normal = false)
    (w : State ≃ State) (inverse : ∀ i, Free [] (fun y => w.symm y i))
    (target : List Signal) (extra : List Product)
    (operands : ∀ p ∈ extra, Free [] p.1 ∧ Free [] p.2)
    (certificate : ∀ m, ChiExact31.orthogonal normal m →
      Free (target ++ extra.map product)
        (ChiLinearGates.subst w (ChiRotation.fipsReadout m)))
    {gs : List Signal} (program : Gates gs) (outputs : ∀ f ∈ target, Free gs f) :
    5 ≤ gs.length + extra.length := by
  let paid := extra.map product ++ gs
  have paidProgram : Gates paid := extendGates program extra operands
  have available : ∀ f ∈ target ++ extra.map product, Free paid f := by
    intro f membership
    rcases List.mem_append.mp membership with wanted | newGate
    · exact ChiLinearGates.weaken (outputs f wanted) (fun _ h => List.mem_append_right _ h)
    · exact .gate (List.mem_append_left _ newGate)
  let back := paid.map (ChiLinearGates.subst w.symm)
  have backProgram : Gates back := ChiLinearGates.gates_subst w.symm inverse paidProgram
  have completed : back.length ∈ ChiExact31.costs normal := by
    refine ⟨back,rfl,backProgram,?_⟩
    intro m orthogonal
    have read := freeOfAvailable available (certificate m orthogonal)
    have undone := ChiLinearGates.free_subst w.symm inverse read
    have eq : ChiLinearGates.subst w.symm
        (ChiLinearGates.subst w (ChiRotation.fipsReadout m)) = ChiRotation.fipsReadout m := by
      funext y
      exact congrArg (ChiRotation.fipsReadout m) (w.apply_symm_apply y)
    simpa only [eq] using undone
  have least : IsLeast (ChiExact31.costs normal) 5 := by
    simpa [hard] using ChiExact31.exact normal nonzero
  have bound := least.2 completed
  simpa [back, paid, Nat.add_comm] using bound

/-- Hard-hyperplane certificates for invertible GF(2)-linear input changes
lower-bound every arbitrary nested program exposing the target signals. -/
theorem lower (normal : State) (nonzero : normal ≠ 0)
    (hard : ChiFipsUpper.connectedNormal normal = false) (w : State ≃ₗ[K] State)
    (target : List Signal) (extra : List Product)
    (operands : ∀ p ∈ extra, Free [] p.1 ∧ Free [] p.2)
    (certificate : ∀ m, ChiExact31.orthogonal normal m →
      Free (target ++ extra.map product)
        (ChiLinearGates.subst w (ChiRotation.fipsReadout m)))
    {gs : List Signal} (program : Gates gs) (outputs : ∀ f ∈ target, Free gs f) :
    5 ≤ gs.length + extra.length :=
  lowerWithFreeInverse normal nonzero hard w.toEquiv
    (ChiLinearGates.linear_wires w.symm.toLinearMap) target extra operands
    certificate program outputs

#print axioms lower
end ChiReduction
