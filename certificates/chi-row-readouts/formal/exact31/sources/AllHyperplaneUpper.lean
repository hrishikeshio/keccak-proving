import Orbit
import Hyperplane

namespace ChiFipsUpper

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

private theorem nonzero_pack (n : State) (nonzero : n ≠ 0) : pack n ≠ 0 := by
  intro h
  apply nonzero
  funext i
  rw [← pack_bit n i, h]
  simp [value]

/-- Recognizes a normal whose nonempty support is a cyclic interval in FIPS coordinates. -/
def connectedNormal (n : State) : Bool := connected (pack n)

private theorem interval_bit (start len i : Fin 5) :
    (interval start.val (len.val+1)).getLsbD i.val =
      (List.range (len.val+1)).any (fun k => decide (i = start + (Fin.ofNat 5 k))) := by
  fin_cases start <;> fin_cases len <;> fin_cases i <;> rfl

/-- The connected case means that the support is an ordinary nonempty cyclic interval. -/
theorem connectedNormal_iff (n : State) :
    connectedNormal n = true ↔ ∃ start len : Fin 5, ∀ i : Fin 5,
      n i ≠ 0 ↔ ∃ k < len.val+1, i = start + Fin.ofNat 5 k := by
  have bit (i : Fin 5) : n i ≠ 0 ↔ (pack n).getLsbD i.val = true := by
    rw [← pack_bit n i, ne_eq, value_zero]
    cases (pack n).getLsbD i.val <;> simp
  have same (start len : Fin 5) :
      (∀ i : Fin 5, n i ≠ 0 ↔ ∃ k < len.val+1, i = start + Fin.ofNat 5 k) ↔
      interval start.val (len.val+1) = pack n := by
    constructor
    · intro h
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      let i : Fin 5 := ⟨k,hk⟩
      have eq : ((pack n).getLsbD i.val = true) ↔
          ((interval start.val (len.val+1)).getLsbD i.val = true) := by
        rw [interval_bit, List.any_eq_true]
        simpa only [List.mem_range, decide_eq_true_eq, ← bit] using h i
      exact (Bool.eq_iff_iff.mpr eq).symm
    · intro h i
      rw [bit, ← h, interval_bit, List.any_eq_true]
      simp only [List.mem_range, decide_eq_true_eq]
  unfold connectedNormal connected
  simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨start, hs, len, hl, h⟩
    exact ⟨⟨start,hs⟩, ⟨len,hl⟩, (same _ _).mpr h⟩
  · rintro ⟨start,len,h⟩
    exact ⟨start.val,start.isLt,len.val,len.isLt,(same _ _).mp h⟩

/-- A common explicit program computes every orthogonal FIPS readout at the stated cost. -/
theorem fipsHyperplaneUpper (n : State) (nonzero : n ≠ 0) :
    ∃ gs : List Signal, gs.length ≤ (if connectedNormal n then 4 else 5) ∧ Gates gs ∧
      ∀ m : State, (∑ i : Fin 5, n i * m i) = 0 → Free gs (ChiRotation.fipsReadout m) := by
  obtain ⟨gs,len,outputs⟩ := hyperplane (pack n) (nonzero_pack n nonzero)
  refine ⟨gs.map gateSignal, by rw [List.length_map]; exact len, gate_list gs, ?_⟩
  intro m orthogonal
  have dot_zero : dot (pack n) (pack m) = false :=
    (value_zero _).mp ((dot_model n m).trans orthogonal)
  obtain ⟨s,_,adjust,identity⟩ := outputs (pack m) dot_zero
  have same : ChiRotation.fipsReadout m =
      (fun y => value (selectedGates gs s (pack y))) + linear adjust := by
    funext y
    rw [← readout_model, identity, value_xor]
    rfl
  rw [same]
  exact .xor (selected_free gs (fun _ h => List.mem_map_of_mem h) s) (linear_free _ _)

#print axioms connectedNormal_iff
#print axioms fipsHyperplaneUpper
end ChiFipsUpper
