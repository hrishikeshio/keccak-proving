import Mathlib.Tactic


namespace ChiReadoutUpper

abbrev Word := BitVec 5
abbrev Coeff := BitVec 10
abbrev Gate := Word × Word

local instance : Std.Associative (fun (a b : Bool) => a ^^ b) := ⟨Bool.xor_assoc⟩
local instance : Std.Commutative (fun (a b : Bool) => a ^^ b) := ⟨Bool.xor_comm⟩

def parity (x : Word) : Bool :=
  x.getLsbD 0 ^^ x.getLsbD 1 ^^ x.getLsbD 2 ^^ x.getLsbD 3 ^^ x.getLsbD 4

def dot (m x : Word) : Bool := parity (m &&& x)
def andGate (g : Gate) (x : Word) : Bool := dot g.1 x && dot g.2 x
def adjusted (g : Gate) (x : Word) : Bool := andGate g x ^^ dot (g.1 &&& g.2) x

private def cross (g : Gate) (i j : Nat) : Bool :=
  (g.1.getLsbD i && g.2.getLsbD j) ^^ (g.1.getLsbD j && g.2.getLsbD i)

private def bit (i : Nat) (b : Bool) : Coeff := if b then (1 : Coeff) <<< i else 0

def coefficients (g : Gate) : Coeff :=
  bit 0 (cross g 0 1) ||| bit 1 (cross g 0 2) ||| bit 2 (cross g 0 3) |||
  bit 3 (cross g 0 4) ||| bit 4 (cross g 1 2) ||| bit 5 (cross g 1 3) |||
  bit 6 (cross g 1 4) ||| bit 7 (cross g 2 3) ||| bit 8 (cross g 2 4) ||| bit 9 (cross g 3 4)

def edgeForm (m : Word) : Coeff :=
  bit 4 (m.getLsbD 0) ||| bit 7 (m.getLsbD 1) ||| bit 9 (m.getLsbD 2) |||
  bit 3 (m.getLsbD 3) ||| bit 0 (m.getLsbD 4)

private def term (q : Coeff) (x : Word) (k i j : Nat) : Bool :=
  q.getLsbD k && x.getLsbD i && x.getLsbD j

def eval (q : Coeff) (x : Word) : Bool :=
  term q x 0 0 1 ^^ term q x 1 0 2 ^^ term q x 2 0 3 ^^ term q x 3 0 4 ^^
  term q x 4 1 2 ^^ term q x 5 1 3 ^^ term q x 6 1 4 ^^ term q x 7 2 3 ^^
  term q x 8 2 4 ^^ term q x 9 3 4


set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem oneGateTable :
    ∀ (u v x : Word), adjusted (u,v) x = eval (coefficients (u,v)) x := by decide +kernel

theorem oneGate (u v x : Word) : adjusted (u,v) x = eval (coefficients (u,v)) x := oneGateTable u v x

theorem eval_xor (a b : Coeff) (x : Word) : eval (a ^^^ b) x = (eval a x ^^ eval b x) := by
  simp only [eval, term, BitVec.getLsbD_xor, Bool.and_xor_distrib_right]
  ac_rfl

def selectedCoeffs : List Gate → Nat → Coeff
  | [], _ => 0
  | g::gs, s => (if s % 2 = 1 then coefficients g else 0) ^^^ selectedCoeffs gs (s/2)

def selectedGates : List Gate → Nat → Word → Bool
  | [], _, _ => false
  | g::gs, s, x => (if s % 2 = 1 then andGate g x else false) ^^ selectedGates gs (s/2) x

def selectedAffine : List Gate → Nat → Word
  | [], _ => 0
  | g::gs, s => (if s % 2 = 1 then g.1 &&& g.2 else 0) ^^^ selectedAffine gs (s/2)

theorem dot_xor (a b x : Word) : dot (a ^^^ b) x = (dot a x ^^ dot b x) := by
  simp only [dot, parity, BitVec.getLsbD_and, BitVec.getLsbD_xor, Bool.and_xor_distrib_right]
  ac_rfl

private theorem gate_cancel (u v x : Word) :
    andGate (u,v) x = (eval (coefficients (u,v)) x ^^ dot (u &&& v) x) := by
  have h := oneGate u v x
  unfold adjusted at h
  rw [← h]
  simp

theorem circuit_eval (gs : List Gate) (s : Nat) (x : Word) :
    eval (selectedCoeffs gs s) x = (selectedGates gs s x ^^ dot (selectedAffine gs s) x) := by
  induction gs generalizing s with
  | nil => simp [selectedCoeffs,selectedGates,selectedAffine,eval,term,dot,parity]
  | cons g gs ih =>
    rcases g with ⟨u,v⟩
    by_cases low : s % 2 = 1
    · simp only [selectedCoeffs,selectedGates,selectedAffine,ite_eq_left low,eval_xor,dot_xor,ih,
        gate_cancel]
      cases eval (coefficients (u,v)) x <;> cases selectedGates gs (s/2) x <;>
        cases dot (u &&& v) x <;> cases dot (selectedAffine gs (s/2)) x <;> rfl
    · simpa [selectedCoeffs,selectedGates,selectedAffine,low] using ih (s/2)

def chi (x : Word) (i : Nat) : Bool :=
  x.getLsbD i ^^ (!x.getLsbD ((i+1)%5) && x.getLsbD ((i+2)%5))

def readout (m x : Word) : Bool :=
  (m.getLsbD 0 && chi x 0) ^^ (m.getLsbD 1 && chi x 1) ^^
  (m.getLsbD 2 && chi x 2) ^^ (m.getLsbD 3 && chi x 3) ^^ (m.getLsbD 4 && chi x 4)

def linearPart (m : Word) : Word := m ^^^ m.rotateLeft 2


set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem readoutTable :
    ∀ (m x : Word), readout m x = (eval (edgeForm m) x ^^ dot (linearPart m) x) := by decide +kernel

theorem readout_eq (m x : Word) :
    readout m x = (eval (edgeForm m) x ^^ dot (linearPart m) x) := readoutTable m x

end ChiReadoutUpper
