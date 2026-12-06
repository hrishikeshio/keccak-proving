import Logic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases

namespace ChiClosure11.Functional

abbrev K := ZMod 2
abbrev State := Fin 5 → K
abbrev Signal := State → K

def ofBool (b : Bool) : K := if b then 1 else 0

private theorem field_cases (x : K) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem ofBool_and (a b : Bool) :
    ofBool (a && b) = ofBool a * ofBool b := by
  cases a <;> cases b <;> decide

private theorem ofBool_xor (a b : Bool) :
    ofBool (a ^^ b) = ofBool a + ofBool b := by
  cases a <;> cases b <;> decide

private theorem ofBool_injective : Function.Injective ofBool := by
  intro a b h
  cases a <;> cases b
  · rfl
  · exact False.elim ((by decide : (0 : K) ≠ 1) h)
  · exact False.elim ((by decide : (1 : K) ≠ 0) h)
  · rfl

private theorem ofBool_test (x : K) : ofBool (decide (x = 1)) = x := by
  rcases field_cases x with h | h <;> rw [h] <;> decide

def core (a : Fin 6 → K) (c : Fin 4 → K) (y : State) : K :=
  a 0 + a 1 * y 0 + a 2 * y 1 + a 3 * y 2 + a 4 * y 3 + a 5 * y 4 +
  c 0 * (y 0 * y 1 + y 1 * y 2) + c 1 * (y 2 * y 3) + c 2 * (y 4 * y 0)

def form (a : Fin 6 → K) (c : Fin 4 → K) (y : State) : K :=
  core a c y + c 3 * (y 0 * y 1 + y 3 * y 4)

def allowed (f : Signal) : Prop := ∃ a c, f = form a c
def trapped (f : Signal) : Prop := ∃ a c, c 3 = 0 ∧ f = form a c

def point (x : Fin 32) : State := fun j => ofBool (x.val.testBit j.val)

def codeBits (a : Fin 6 → K) (c : Fin 4 → K) : BitVec 9 :=
  BitVec.ofBoolListLE [decide (a 0 = 1), decide (a 1 = 1), decide (a 2 = 1),
    decide (a 3 = 1), decide (a 4 = 1), decide (a 5 = 1),
    decide (c 0 = 1), decide (c 1 = 1), decide (c 2 = 1)]

def code (a : Fin 6 → K) (c : Fin 4 → K) : Fin 512 := (codeBits a c).toFin

private theorem code_bit (a : Fin 6 → K) (c : Fin 4 → K) (k : Nat) :
    (code a c).val.testBit k =
      [decide (a 0 = 1), decide (a 1 = 1), decide (a 2 = 1), decide (a 3 = 1),
       decide (a 4 = 1), decide (a 5 = 1), decide (c 0 = 1), decide (c 1 = 1),
       decide (c 2 = 1)].getD k false := by
  change (codeBits a c).getLsbD k = _
  unfold codeBits
  rw [BitVec.getLsbD_ofBoolListLE]

private theorem ofBool_true : ofBool true = 1 := rfl

private theorem eval_core (a : Fin 6 → K) (c : Fin 4 → K) (x : Fin 32) :
    ofBool ((trappedTable (code a c)).getLsbD x.val) = core a c (point x) := by
  rw [trapped_coordinates]
  simp only [code_bit, List.getD_cons_zero, List.getD_cons_succ, ofBool_and, ofBool_xor,
    ofBool_test, ofBool_true, core, point, mul_one]
  rfl

private theorem eval_outside (a : Fin 6 → K) (c : Fin 4 → K) (x : Fin 32)
    (hc : c 3 = 1) :
    ofBool ((outsideTable (code a c)).getLsbD x.val) = form a c (point x) := by
  rw [outside_coordinates, ofBool_xor, eval_core]
  simp [form, point, hc, ofBool_and, ofBool_xor]

theorem product_closed {f g : Signal} (hf : trapped f) (hg : trapped g)
    (h : allowed (fun y => f y * g y)) : trapped (fun y => f y * g y) := by
  obtain ⟨a, p, hp, rfl⟩ := hf
  obtain ⟨b, q, hq, rfl⟩ := hg
  obtain ⟨d, c, hc⟩ := h
  refine ⟨d, c, ?_, hc⟩
  rcases field_cases (c 3) with hz | hOne
  · exact hz
  exfalso
  refine no_product_outside (code a p) (code b q) (code d c) ?_
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let x : Fin 32 := ⟨i, hi⟩
  apply ofBool_injective
  change ofBool ((trappedTable (code a p) &&& trappedTable (code b q)).getLsbD x.val) =
    ofBool ((outsideTable (code d c)).getLsbD x.val)
  rw [BitVec.getLsbD_and, ofBool_and, eval_core, eval_core, eval_outside d c x hOne]
  have he := congrFun hc (point x)
  simpa [form, hp, hq] using he

#print axioms product_closed

end ChiClosure11.Functional
