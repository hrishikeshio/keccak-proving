import Orbit
import Catalogue

namespace ChiCatalogueBridge

open ChiClosure ChiBoolean ChiReadoutUpper
open scoped BigOperators

private def value (b : Bool) : K := if b then 1 else 0

private theorem value_xor (a b : Bool) : value (a ^^ b) = value a + value b := by
  cases a <;> cases b <;> rfl

private theorem value_and (a b : Bool) : value (a && b) = value a * value b := by
  cases a <;> cases b <;> rfl

private theorem value_not (a : Bool) : value (!a) = 1 + value a := by
  cases a <;> rfl

private theorem value_zero (b : Bool) : value b = 0 ↔ b = false := by
  cases b <;> simp [value]

private def pack (y : State) : Word :=
  BitVec.ofBoolListLE [decide (y 0 = 1), decide (y 1 = 1), decide (y 2 = 1),
    decide (y 3 = 1), decide (y 4 = 1)]

private theorem value_encode (a : K) : value (decide (a=1)) = a := by
  fin_cases a <;> rfl

private theorem pack_bit (y : State) (i : Fin 5) : value ((pack y).getLsbD i) = y i := by
  rw [pack, BitVec.getLsbD_ofBoolListLE]
  fin_cases i <;> exact value_encode (y _)

private theorem pack_bit_nat (y : State) (i : Nat) (h : i < 5) :
    value ((pack y).getLsbD i) = y ⟨i,h⟩ :=
  pack_bit y ⟨i,h⟩

private theorem dot_model (n m : State) :
    value (dot (pack n) (pack m)) = ∑ i : Fin 5, n i * m i := by
  simp only [dot, parity, BitVec.getLsbD_and, value_xor, value_and, Fin.sum_univ_succ,
    Fin.sum_univ_zero, add_zero]
  rw [pack_bit_nat n 0 (by decide), pack_bit_nat n 1 (by decide), pack_bit_nat n 2 (by decide),
    pack_bit_nat n 3 (by decide), pack_bit_nat n 4 (by decide),
    pack_bit_nat m 0 (by decide), pack_bit_nat m 1 (by decide), pack_bit_nat m 2 (by decide),
    pack_bit_nat m 3 (by decide), pack_bit_nat m 4 (by decide)]
  simp only [add_assoc]
  rfl

private theorem chi_model (y : State) (i : Fin 5) :
    value (ChiReadoutUpper.chi (pack y) i) = ChiClosure.chi y i := by
  fin_cases i <;>
    simp only [ChiReadoutUpper.chi, ChiClosure.chi, value_xor, value_and, value_not,
      Nat.reduceAdd, Nat.reduceMod, pack_bit_nat y 0 (by decide), pack_bit_nat y 1 (by decide),
      pack_bit_nat y 2 (by decide), pack_bit_nat y 3 (by decide), pack_bit_nat y 4 (by decide)] <;>
    rfl

private theorem chi_model_nat (y : State) (i : Nat) (h : i < 5) :
    value (ChiReadoutUpper.chi (pack y) i) = ChiClosure.chi y ⟨i,h⟩ :=
  chi_model y ⟨i,h⟩

private theorem readout_model (m y : State) :
    value (readout (pack m) (pack y)) = ChiRotation.fipsReadout m y := by
  simp only [readout, value_xor, value_and]
  simp only [ChiRotation.fipsReadout, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
    pack_bit_nat m 0 (by decide), pack_bit_nat m 1 (by decide), pack_bit_nat m 2 (by decide),
    pack_bit_nat m 3 (by decide), pack_bit_nat m 4 (by decide),
    chi_model_nat y 0 (by decide), chi_model_nat y 1 (by decide), chi_model_nat y 2 (by decide),
    chi_model_nat y 3 (by decide), chi_model_nat y 4 (by decide), add_assoc]
  rfl

private def linear (m : Word) : Signal := fun y => value (dot m (pack y))

private def maskedInput (m : Word) (i : Fin 5) : Signal :=
  fun y => value (m.getLsbD i) * y i

private theorem input_free (gs : List Signal) (m : Word) (i : Fin 5) :
    Free gs (maskedInput m i) := by
  cases h : m.getLsbD i
  · have eq : maskedInput m i = 0 := by
      funext y
      unfold maskedInput
      rw [h]
      exact zero_mul (y i)
    rw [eq]
    exact .zero
  · have eq : maskedInput m i = fun y => y i := by
      funext y
      unfold maskedInput
      rw [h]
      exact one_mul (y i)
    rw [eq]
    exact .input i

private theorem linear_free (gs : List Signal) (m : Word) : Free gs (linear m) := by
  have same : linear m = maskedInput m 0 + (maskedInput m 1 +
      (maskedInput m 2 + (maskedInput m 3 + maskedInput m 4))) := by
    funext y
    simp only [linear, dot, parity, BitVec.getLsbD_and, value_xor, value_and,
      pack_bit_nat y 0 (by decide), pack_bit_nat y 1 (by decide), pack_bit_nat y 2 (by decide),
      pack_bit_nat y 3 (by decide), pack_bit_nat y 4 (by decide), add_assoc]
    rfl
  rw [same]
  exact .xor (input_free gs m 0) (.xor (input_free gs m 1)
    (.xor (input_free gs m 2) (.xor (input_free gs m 3) (input_free gs m 4))))

private def gateSignal (g : Gate) : Signal := linear g.1 * linear g.2

private theorem gate_model (g : Gate) (y : State) :
    value (andGate g (pack y)) = gateSignal g y := by
  simp [andGate, gateSignal, linear, value_and]

private theorem gate_list (gs : List Gate) : Gates (gs.map gateSignal) := by
  induction gs with
  | nil => exact .nil
  | cons g gs ih => exact .cons ih (linear_free _ g.1) (linear_free _ g.2)

private theorem selected_free {saved : List Signal} (gs : List Gate)
    (stored : ∀ g ∈ gs, gateSignal g ∈ saved) (s : Nat) :
    Free saved (fun y => value (selectedGates gs s (pack y))) := by
  induction gs generalizing s with
  | nil => exact .zero
  | cons g gs ih =>
    let tail := ih (fun k hk => stored k (List.mem_cons_of_mem _ hk)) (s/2)
    by_cases h : s % 2 = 1
    · have eq : (fun y => value (selectedGates (g::gs) s (pack y))) =
          gateSignal g + (fun y => value (selectedGates gs (s/2) (pack y))) := by
        funext y
        simp [selectedGates, h, value_xor, gate_model]
      rw [eq]
      exact .xor (.gate (stored g (by simp))) tail
    · have eq : (fun y => value (selectedGates (g::gs) s (pack y))) =
          fun y => value (selectedGates gs (s/2) (pack y)) := by
        funext y
        simp [selectedGates, h]
      rw [eq]
      exact tail


end ChiCatalogueBridge

namespace ChiCatalogueBridge

open ChiClosure ChiBoolean ChiReadoutUpper

/-- The five output-mask bits, in the catalogue's FIPS indexing. -/
def encodeMask (m : State) : Word :=
  BitVec.ofBoolListLE [decide (m 0 = 1), decide (m 1 = 1), decide (m 2 = 1),
    decide (m 3 = 1), decide (m 4 = 1)]

/-- One unrestricted Boolean program for the full family of parities in each catalogue row. -/
theorem catalogueProgram (r : Row) (listed : r ∈ catalogue) :
    ∃ gs : List Signal, gs.length = r.gates.length ∧ Gates gs ∧ ∀ m : State,
      r.space.getLsbD (encodeMask m).toNat = true → Free gs (ChiRotation.fipsReadout m) := by
  refine ⟨r.gates.map gateSignal, by rw [List.length_map], gate_list _, ?_⟩
  intro m member
  obtain ⟨s, _, adjust, identity⟩ := catalogueUpper r listed (pack m) member
  have same : ChiRotation.fipsReadout m =
      (fun y => value (selectedGates r.gates s (pack y))) + linear adjust := by
    funext y
    rw [← readout_model, identity, value_xor]
    rfl
  rw [same]
  exact .xor (selected_free _ (fun _ h => List.mem_map_of_mem h) s) (linear_free _ _)

#print axioms catalogueProgram
end ChiCatalogueBridge
