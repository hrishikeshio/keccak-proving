import BooleanProgram
import Geometry11

namespace ChiSecondCost

open ChiClosure11.Functional ChiCircuit ChiGeometry11 ChiBoolean

def secondReadout (i : Fin 4) (y : State) : K :=
  let x : State := fun j => y (j - 1)
  let z := ChiClosure.chi x
  (![z 0 + z 1, z 2, z 4, z 0 + z 3] : Fin 4 → K) i

private theorem pair_zero (k : K) : k + k = 0 := by
  have hh : (2 : K) = 0 := by decide
  calc k + k = 2 * k := by ring
       _ = 0 := by rw [hh,zero_mul]

private theorem coords (i : Fin 4) (y : State) : secondReadout i y =
    (![y 4 + y 1 + y 0 + y 2 + (y 0*y 1 + y 1*y 2),
       y 1 + y 3 + y 2*y 3, y 3 + y 0 + y 4*y 0,
       y 1 + y 2 + (y 0*y 1 + y 3*y 4)] : Fin 4 → K) i := by
  fin_cases i
  · change y 4 + (1+y 0)*y 1 + (y 0 + (1+y 1)*y 2) = _
    simp
    ring
  · change y 1 + (1+y 2)*y 3 = _
    simp
    ring
  · change y 3 + (1+y 4)*y 0 = _
    simp
    ring
  · change y 4 + (1+y 0)*y 1 + (y 2 + (1+y 3)*y 4) = _
    simp
    calc _ = y 1 + y 2 + (y 0*y 1 + y 3*y 4) + (y 4+y 4) := by ring
         _ = _ := by rw [pair_zero,add_zero]

private theorem fromOutputs {S : Submodule K Signal} (hin : inputSpace ≤ S)
    (hout : ∀ i, secondReadout i ∈ S) : targetSpace ≤ S := by
  rintro _ ⟨⟨a,c⟩,rfl⟩
  let b : Fin 6 → K := ![a 0, a 1-c 0-c 2, a 2-c 0-c 1-c 3, a 3-c 0-c 3,
    a 4-c 1-c 2, a 5-c 0]
  have h := S.add_mem (S.add_mem (S.add_mem (S.add_mem
    (hin (LinearMap.mem_range_self affEmbedding b)) (S.smul_mem (c 0) (hout 0)))
    (S.smul_mem (c 1) (hout 1))) (S.smul_mem (c 2) (hout 2))) (S.smul_mem (c 3) (hout 3))
  convert h using 1
  funext y
  change form a c y = form b 0 y + c 0 * secondReadout 0 y + c 1 * secondReadout 1 y +
    c 2 * secondReadout 2 y + c 3 * secondReadout 3 y
  simp [coords,form,core,b]
  ring

private theorem freeIn {gs : List Signal} {S : Submodule K Signal} {f : Signal}
    (inputs : inputSpace ≤ S) (stored : ∀ g ∈ gs, g ∈ S) (permitted : Free gs f) : f ∈ S := by
  induction permitted with
  | zero => exact S.zero_mem
  | one =>
    apply inputs
    refine ⟨![1,0,0,0,0,0], ?_⟩
    funext y
    change form _ 0 y = 1
    simp [form,core]
  | input i =>
    apply inputs
    refine ⟨Pi.single i.succ 1, ?_⟩
    funext y
    change form (Pi.single i.succ 1) 0 y = y i
    fin_cases i <;> norm_num [form,core,Pi.single_apply,Fin.succ]
  | gate h => exact stored _ h
  | xor _ _ ih jh => exact S.add_mem ih jh

private theorem simulates {gs : List Signal} (program : Gates gs) :
    ∃ S, Computes inputSpace (· * ·) gs.length S ∧ ∀ g ∈ gs, g ∈ S := by
  induction program with
  | nil => exact ⟨_,.initial,by simp⟩
  | @cons gs a b prev left right ih =>
    obtain ⟨s,p,mem⟩ := ih
    let t := s ⊔ Submodule.span K {a*b}
    have i : s ≤ t := le_sup_left
    have j : Submodule.span K {a*b} ≤ t := le_sup_right
    refine ⟨t,.step p (freeIn (input_le p) mem left) (freeIn (input_le p) mem right),?_⟩
    intro g inList
    rcases List.mem_cons.mp inList with rfl | rest
    · exact j (Submodule.mem_span_singleton_self _)
    · exact i (mem _ rest)

theorem lower {gs : List Signal} (pg : Gates gs) (read : ∀ i, Free gs (secondReadout i)) :
    5 ≤ gs.length := by
  obtain ⟨s,p,mem⟩ := simulates pg
  have bound := exceeds_dimension p input_in_trap target_escapes
    (fun _ ha _ hb h => product_closed ha hb (target_allowed h))
    (fromOutputs (input_le p) (fun i => freeIn (input_le p) mem (read i)))
  rw [dimensions.1, dimensions.2] at bound
  omega

private abbrev q (i j : Fin 5) : Signal := fun y => y i * y j

theorem upper : ∃ gs : List Signal, gs.length = 5 ∧ Gates gs ∧ ∀ i, Free gs (secondReadout i) := by
  let gs := [q 4 0, q 3 4, q 2 3, q 1 2, q 0 1]
  have add {xs : List Signal} (p : Gates xs) (i j : Fin 5) : Gates (q i j :: xs) :=
    Gates.cons p (.input i) (.input j)
  have pg := add (add (add (add (add .nil 0 1) 1 2) 2 3) 3 4) 4 0
  refine ⟨gs,rfl,pg,fun i => ?_⟩
  have a : Free gs (q 0 1) := .gate (by simp [gs])
  have b : Free gs (q 1 2) := .gate (by simp [gs])
  have c : Free gs (q 2 3) := .gate (by simp [gs])
  have d : Free gs (q 3 4) := .gate (by simp [gs])
  have e : Free gs (q 4 0) := .gate (by simp [gs])
  rw [show secondReadout i = _ from funext (coords i)]
  fin_cases i
  · exact Free.xor (.xor (.xor (.xor (.input 4) (.input 1)) (.input 0)) (.input 2)) (.xor a b)
  · exact Free.xor (.xor (.input 1) (.input 3)) c
  · exact Free.xor (.xor (.input 3) (.input 0)) e
  · exact Free.xor (.xor (.input 1) (.input 2)) (.xor a d)

theorem exact : IsLeast {n : ℕ | ∃ gs : List Signal, gs.length = n ∧ Gates gs ∧
    ∀ i, Free gs (secondReadout i)} 5 := by
  refine ⟨upper, ?_⟩
  rintro _ ⟨gs,rfl,pg,read⟩
  exact lower pg read

end ChiSecondCost
