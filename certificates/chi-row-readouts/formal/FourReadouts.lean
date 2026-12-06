import Mathlib.Tactic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace ChiClosure

abbrev K := ZMod 2
abbrev State := Fin 5 → K
abbrev Signal := State → K

/-- Coordinates y_i = x_(i+1) of a standard χ row. -/
def form (a : Fin 6 → K) (c : Fin 4 → K) (y : State) : K :=
  a 0 + a 1 * y 0 + a 2 * y 1 + a 3 * y 2 + a 4 * y 3 + a 5 * y 4 +
  c 0 * (y 1 * y 2) + c 1 * (y 3 * y 4) + c 2 * (y 4 * y 0) +
  c 3 * (y 0 * y 1 + y 2 * y 3)

def allowed (f : Signal) : Prop := ∃ a c, f = form a c

def trapped (f : Signal) : Prop := ∃ a c, c 3 = 0 ∧ f = form a c

def unit (i : Fin 5) : State := fun j => if j = i then 1 else 0

def polar (f : Signal) (u v : State) : K :=
  f (u + v) - f u - f v + f 0

private theorem two_zero : (2 : K) = 0 := by decide

private theorem two (u : K) : u + u = 0 := by
  calc
    _ = 2 * u := by ring
    _ = 0 := by rw [two_zero, zero_mul]

/-- Use the outer directions 0 and 3 and the inner directions 1 and 2.
On these five sampled pairs the trapped quadratic terms vanish in both operands. -/
private theorem cross (a b d : Fin 6 → K) (p q c : Fin 4 → K) (hp : p 3 = 0)
    (hq : q 3 = 0) (h : (fun y => form a p y * form b q y) = form d c) :
    c 3 = 0 := by
  have h01 : a 1 * b 2 + a 2 * b 1 = c 3 := by
    calc
      _ = polar (fun y => form a p y * form b q y) (unit 0) (unit 1) := by
        simp [polar, unit, form, hp, hq, Pi.add_apply]
        ring
      _ = polar (form d c) (unit 0) (unit 1) := by rw [h]
      _ = _ := by
        simp [polar, unit, form, Pi.add_apply]
        ring_nf
  have h02 : a 1 * b 3 + a 3 * b 1 = 0 := by
    calc
      _ = polar (fun y => form a p y * form b q y) (unit 0) (unit 2) := by
        simp [polar, unit, form, hp, hq, Pi.add_apply]
        ring
      _ = polar (form d c) (unit 0) (unit 2) := by rw [h]
      _ = _ := by
        simp [polar, unit, form, Pi.add_apply]
        ring_nf
        simp [two_zero]
  have h31 : a 4 * b 2 + a 2 * b 4 = 0 := by
    calc
      _ = polar (fun y => form a p y * form b q y) (unit 3) (unit 1) := by
        simp [polar, unit, form, hp, hq, Pi.add_apply]
        ring
      _ = polar (form d c) (unit 3) (unit 1) := by rw [h]
      _ = _ := by
        simp [polar, unit, form, Pi.add_apply]
        ring_nf
        simp [two_zero]
  have h32 : a 4 * b 3 + a 3 * b 4 = c 3 := by
    calc
      _ = polar (fun y => form a p y * form b q y) (unit 3) (unit 2) := by
        simp [polar, unit, form, hp, hq, Pi.add_apply]
        ring
      _ = polar (form d c) (unit 3) (unit 2) := by rw [h]
      _ = _ := by
        simp [polar, unit, form, Pi.add_apply]
        ring_nf
  have h03 : a 1 * b 4 + a 4 * b 1 = 0 := by
    calc
      _ = polar (fun y => form a p y * form b q y) (unit 0) (unit 3) := by
        simp [polar, unit, form, hp, hq, Pi.add_apply]
        ring
      _ = polar (form d c) (unit 0) (unit 3) := by rw [h]
      _ = _ := by
        simp [polar, unit, form, Pi.add_apply]
        ring_nf
        simp [two_zero]
  have hd : (a 1 * b 2 + a 2 * b 1) * (a 4 * b 3 + a 3 * b 4) -
      (a 1 * b 3 + a 3 * b 1) * (a 4 * b 2 + a 2 * b 4) = 0 := by
    calc
      _ = (a 1 * b 4 + a 4 * b 1) * (a 2 * b 3 + a 3 * b 2) := by
        ring_nf
        simp [sub_eq_add_neg]
      _ = 0 := by rw [h03, zero_mul]
  rw [h01, h32, h02, h31, zero_mul, sub_zero] at hd
  exact (mul_eq_zero.mp hd).elim id id

theorem product_closed {f g : Signal} (hf : trapped f) (hg : trapped g)
    (h : allowed (fun y => f y * g y)) : trapped (fun y => f y * g y) := by
  obtain ⟨a, p, hp, rfl⟩ := hf
  obtain ⟨b, q, hq, rfl⟩ := hg
  obtain ⟨d, c, hc⟩ := h
  exact ⟨d, c, cross a b d p q c hp hq hc, hc⟩


/-- The GF(2) polynomial for a FIPS 202 χ row in unshifted coordinates. -/
def chi (x : State) (i : Fin 5) : K :=
  x i + (1 + x (i + 1)) * x (i + 2)

/-- Four basis readouts of the output mask space perpendicular to 00101.
The input y is shifted by one position, so x_i = y_(i-1). -/
def readouts (y : State) : Fin 4 → K :=
  let x : State := fun i => y (i - 1)
  fun i => match i.val with
  | 0 => chi x 1
  | 1 => chi x 3
  | 2 => chi x 4
  | _ => chi x 0 + chi x 2

theorem readout_coordinates (y : State) :
    readouts y =
      (fun i => match i.val with
      | 0 => y 0 + y 2 + y 1 * y 2
      | 1 => y 2 + y 4 + y 3 * y 4
      | 2 => y 3 + y 0 + y 4 * y 0
      | _ => y 4 + y 3 + (y 0 * y 1 + y 2 * y 3)) := by
  funext i
  fin_cases i
  · change y 0 + (1 + y 1) * y 2 = y 0 + y 2 + y 1 * y 2
    ring
  · change y 2 + (1 + y 3) * y 4 = y 2 + y 4 + y 3 * y 4
    ring
  · change y 3 + (1 + y 4) * y 0 = y 3 + y 0 + y 4 * y 0
    ring
  · change y 4 + (1 + y 0) * y 1 + (y 1 + (1 + y 2) * y 3) =
      y 4 + y 3 + (y 0 * y 1 + y 2 * y 3)
    calc
      _ = y 4 + y 3 + (y 0 * y 1 + y 2 * y 3) + (y 1 + y 1) := by ring
      _ = _ := by rw [two, add_zero]


end ChiClosure

namespace ChiCircuit

open Submodule Module

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- The available linear signals after a sequence of paid binary gates.
Each operand can use any earlier output and any signal from the initial space. -/
inductive Computes (A : Submodule F V) (gate : V → V → V) : ℕ → Submodule F V → Prop
  | initial : Computes A gate 0 A
  | step {n S} (prev : Computes A gate n S) {a b} (ha : a ∈ S) (hb : b ∈ S) :
      Computes A gate (n + 1) (S ⊔ F ∙ gate a b)

variable {A S T W : Submodule F V} {gate : V → V → V} {n : ℕ}

theorem input_le (program : Computes A gate n S) : A ≤ S := by
  induction program with
  | initial => exact le_rfl
  | step _ _ _ ih => exact ih.trans le_sup_left

theorem dimension_bound [FiniteDimensional F V] (program : Computes A gate n S) :
    finrank F S ≤ finrank F A + n := by
  induction program with
  | initial => simp
  | @step n S prev a b ha hb ih =>
    have hd := Submodule.finrank_sup_add_finrank_inf_eq S (F ∙ gate a b)
    have hone : finrank F (F ∙ gate a b) ≤ 1 := by
      by_cases h : gate a b = 0
      · rw [h, Submodule.span_zero_singleton, finrank_bot]
        decide
      · exact (finrank_span_singleton h).le
    omega

theorem stays_in_trap (program : Computes A gate n S) (initial : A ≤ T)
    (closed : ∀ a ∈ T, ∀ b ∈ T, gate a b ∈ W → gate a b ∈ T)
    (inside : S ≤ W) : S ≤ T := by
  induction program with
  | initial => exact initial
  | @step n P prev a b ha hb ih =>
    have hP : P ≤ T := ih (le_sup_left.trans inside)
    have hspan : F ∙ gate a b ≤ W := le_sup_right.trans inside
    have hg : gate a b ∈ W := hspan (Submodule.mem_span_singleton_self _)
    exact sup_le hP ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (closed a (hP ha) b (hP hb) hg))

/-- A rank-tight circuit cannot leave a trap while exposing the larger target. -/
theorem exceeds_dimension [FiniteDimensional F V] (program : Computes A gate n S)
    (initial : A ≤ T) (miss : ¬ W ≤ T)
    (closed : ∀ a ∈ T, ∀ b ∈ T, gate a b ∈ W → gate a b ∈ T)
    (outputs : W ≤ S) :
    finrank F W < finrank F A + n := by
  have hS := dimension_bound program
  have hW := Submodule.finrank_mono outputs
  by_contra h
  have same : W = S := Submodule.eq_of_le_of_finrank_eq outputs (by omega)
  exact miss (outputs.trans (stays_in_trap program initial closed same.ge))

end ChiCircuit

namespace ChiGeometry

open ChiClosure Module

abbrev Coeff := (Fin 6 → K) × (Fin 4 → K)

def encoding : Coeff →ₗ[K] Signal where
  toFun p := form p.1 p.2
  map_add' p q := by
    funext y
    simp [form, Pi.add_apply, add_mul]
    ring
  map_smul' r p := by
    funext y
    simp [form, Pi.smul_apply, smul_eq_mul]
    ring

theorem encoding_injective : Function.Injective encoding := by
  rintro ⟨a,c⟩ ⟨b,d⟩ h
  change form a c = form b d at h
  have ha0 : a 0 = b 0 := by
    simpa [form] using congrFun h (![0, 0, 0, 0, 0] : State)
  have ha1 : a 1 = b 1 := by
    simpa [form, ha0] using congrFun h (![1, 0, 0, 0, 0] : State)
  have ha2 : a 2 = b 2 := by
    simpa [form, ha0] using congrFun h (![0, 1, 0, 0, 0] : State)
  have ha3 : a 3 = b 3 := by
    simpa [form, ha0] using congrFun h (![0, 0, 1, 0, 0] : State)
  have ha4 : a 4 = b 4 := by
    simpa [form, ha0] using congrFun h (![0, 0, 0, 1, 0] : State)
  have ha5 : a 5 = b 5 := by
    simpa [form, ha0] using congrFun h (![0, 0, 0, 0, 1] : State)
  have hc0 : c 0 = d 0 := by
    simpa [form, ha0, ha1, ha2, ha3, ha4, ha5] using congrFun h (![0, 1, 1, 0, 0] : State)
  have hc1 : c 1 = d 1 := by
    simpa [form, ha0, ha1, ha2, ha3, ha4, ha5] using congrFun h (![0, 0, 0, 1, 1] : State)
  have hc2 : c 2 = d 2 := by
    simpa [form, ha0, ha1, ha2, ha3, ha4, ha5] using congrFun h (![1, 0, 0, 0, 1] : State)
  have hc3 : c 3 = d 3 := by
    simpa [form, ha0, ha1, ha2, ha3, ha4, ha5] using congrFun h (![1, 1, 0, 0, 0] : State)
  exact Prod.ext (funext fun i => by fin_cases i <;> assumption)
    (funext fun i => by fin_cases i <;> assumption)

def affEmbedding : (Fin 6 → K) →ₗ[K] Signal :=
  encoding.comp (LinearMap.inl K (Fin 6 → K) (Fin 4 → K))

abbrev inputSpace := LinearMap.range affEmbedding
abbrev targetSpace := LinearMap.range encoding

def trapSpace : Submodule K Signal where
  carrier := {f | trapped f}
  zero_mem' := ⟨0, 0, rfl, by funext y; simp [form]⟩
  add_mem' := by
    rintro _ _ ⟨a,c,hc,rfl⟩ ⟨b,d,hd,rfl⟩
    exact ⟨a+b, c+d, by simp [hc, hd], (encoding.map_add (a,c) (b,d)).symm⟩
  smul_mem' := by
    rintro r _ ⟨a,c,hc,rfl⟩
    exact ⟨r • a, r • c, by simp [hc], (encoding.map_smul r (a,c)).symm⟩

theorem dimensions : finrank K inputSpace = 6 ∧ finrank K targetSpace = 10 := by
  have hA : Function.Injective affEmbedding := by
    intro a b h
    exact congrArg Prod.fst (encoding_injective h)
  constructor
  · rw [LinearMap.finrank_range_of_inj hA, Module.finrank_pi]
    simp
  · rw [LinearMap.finrank_range_of_inj encoding_injective, Module.finrank_prod,
      Module.finrank_pi, Module.finrank_pi]
    simp

theorem input_in_trap : inputSpace ≤ trapSpace := by
  rintro f ⟨a,rfl⟩
  exact ⟨a,0,rfl,rfl⟩

theorem target_escapes : ¬ targetSpace ≤ trapSpace := by
  let c : Fin 4 → K := ![0,0,0,1]
  intro incl
  obtain ⟨a,d,hd,heq⟩ := incl (LinearMap.mem_range_self encoding ((0 : Fin 6 → K),c))
  have eq := encoding_injective (show encoding (0,c) = encoding (a,d) from heq)
  have h3 := congrFun (congrArg Prod.snd eq) 3
  change c 3 = d 3 at h3
  simpa [c, hd] using h3

theorem target_allowed {f : Signal} (hf : f ∈ targetSpace) : allowed f := by
  obtain ⟨⟨a,c⟩,rfl⟩ := hf
  exact ⟨a,c,rfl⟩

end ChiGeometry

namespace ChiReadoutCost

open ChiClosure ChiCircuit ChiGeometry

/-- Available readouts are functions of all five input bits. -/
abbrev output (i : Fin 4) : Signal := fun y => readouts y i

private theorem target_from_outputs {S : Submodule K Signal} (hin : inputSpace ≤ S)
    (hout : ∀ i, output i ∈ S) : targetSpace ≤ S := by
  rintro _ ⟨⟨a,c⟩,rfl⟩
  let b : Fin 6 → K := ![a 0, a 1 - c 0 - c 2, a 2, a 3 - c 0 - c 1,
    a 4 - c 2 - c 3, a 5 - c 1 - c 3]
  have h := S.add_mem (S.add_mem (S.add_mem (S.add_mem
    (hin (LinearMap.mem_range_self affEmbedding b)) (S.smul_mem (c 0) (hout 0)))
    (S.smul_mem (c 1) (hout 1))) (S.smul_mem (c 2) (hout 2))) (S.smul_mem (c 3) (hout 3))
  convert h using 1
  funext y
  change form a c y = form b 0 y + c 0 * readouts y 0 + c 1 * readouts y 1 +
    c 2 * readouts y 2 + c 3 * readouts y 3
  rw [readout_coordinates]
  simp [form, b]
  ring

private theorem lower {S : Submodule K Signal} {n : ℕ}
    (program : Computes inputSpace (· * ·) n S) (hout : ∀ i, output i ∈ S) : 5 ≤ n := by
  have closed : ∀ a ∈ trapSpace, ∀ b ∈ trapSpace, a * b ∈ targetSpace → a * b ∈ trapSpace :=
    fun _ ha _ hb h => product_closed ha hb (target_allowed h)
  have h := exceeds_dimension program input_in_trap target_escapes closed
    (target_from_outputs (input_le program) hout)
  rw [dimensions.1, dimensions.2] at h
  omega

abbrev coordinate (i : Fin 5) : Signal := fun y => y i

private theorem coordinate_mem (i : Fin 5) : coordinate i ∈ inputSpace := by
  refine ⟨Pi.single i.succ 1, ?_⟩
  funext y
  change form (Pi.single i.succ 1) 0 y = y i
  fin_cases i <;> norm_num [form, Pi.single_apply, Fin.succ]

private theorem pay {S : Submodule K Signal} {n : ℕ} (program : Computes inputSpace (· * ·) n S)
    (i j : Fin 5) : ∃ P, Computes inputSpace (· * ·) (n+1) P ∧ S ≤ P ∧
      coordinate i * coordinate j ∈ P := by
  let g := coordinate i * coordinate j
  let P := S ⊔ Submodule.span K {g}
  refine ⟨P, Computes.step program (input_le program (coordinate_mem i))
    (input_le program (coordinate_mem j)), le_sup_left, ?_⟩
  have within : Submodule.span K {g} ≤ P := le_sup_right
  exact within (Submodule.mem_span_singleton_self g)

private theorem upper : ∃ S, Computes inputSpace (· * ·) 5 S ∧ ∀ i, output i ∈ S := by
  obtain ⟨s1,p1,_,h01⟩ := pay (.initial : Computes inputSpace (· * ·) 0 inputSpace) 0 1
  obtain ⟨s2,p2,le12,h12⟩ := pay p1 1 2
  obtain ⟨s3,p3,le23,h23⟩ := pay p2 2 3
  obtain ⟨s4,p4,le34,h34⟩ := pay p3 3 4
  obtain ⟨s5,p5,le45,h40⟩ := pay p4 4 0
  have linear (i : Fin 5) : coordinate i ∈ s5 := input_le p5 (coordinate_mem i)
  have first := le12.trans (le23.trans (le34.trans le45))
  have second := le23.trans (le34.trans le45)
  have third := le34.trans le45
  refine ⟨s5,p5,fun i => ?_⟩
  have formula (j : Fin 4) : output j = fun y =>
      (![y 0 + y 2 + y 1 * y 2, y 2 + y 4 + y 3 * y 4,
        y 3 + y 0 + y 4 * y 0, y 4 + y 3 + (y 0 * y 1 + y 2 * y 3)] : Fin 4 → K) j :=
    by
      funext y
      fin_cases j <;> exact congrFun (readout_coordinates y) _
  rw [formula]
  fin_cases i
  · exact s5.add_mem (s5.add_mem (linear 0) (linear 2)) (second h12)
  · exact s5.add_mem (s5.add_mem (linear 2) (linear 4)) (le45 h34)
  · exact s5.add_mem (s5.add_mem (linear 3) (linear 0)) h40
  · exact s5.add_mem (s5.add_mem (linear 4) (linear 3)) (s5.add_mem (first h01) (third h23))

/-- The four projected Keccak χ readouts have exact unrestricted binary AND cost five. -/
theorem five_and_minimum : IsLeast
    {n : ℕ | ∃ S : Submodule K Signal, Computes inputSpace (· * ·) n S ∧ ∀ i, output i ∈ S} 5 :=
  ⟨upper, fun _ ⟨_,p,h⟩ => lower p h⟩

end ChiReadoutCost

#print axioms ChiReadoutCost.five_and_minimum
