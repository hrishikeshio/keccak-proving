import Semantics

namespace ChiFiniteBridge

open ChiClosure ChiBoolean
open scoped BigOperators

abbrev Word := BitVec 5
abbrev Truth := BitVec 32

def bit (a : K) : Bool := decide (a = 1)
def value (b : Bool) : K := if b then 1 else 0

private theorem value_bit (a : K) : value (bit a) = a := by fin_cases a <;> rfl

private theorem bit_add (a b : K) : bit (a+b) = (bit a ^^ bit b) := by
  fin_cases a <;> fin_cases b <;> rfl

def decode (w : Word) : State := fun i => value (w.getLsbD i.val)

private def encode (y : State) : Word :=
  BitVec.ofBoolListLE [bit (y 0), bit (y 1), bit (y 2), bit (y 3), bit (y 4)]

private theorem decode_encode (y : State) : decode (encode y) = y := by
  funext i
  change value ((encode y).getLsbD i.val) = y i
  rw [encode, BitVec.getLsbD_ofBoolListLE]
  fin_cases i <;> exact value_bit (y _)

private def atRow (i : Fin 32) : Word := ⟨i⟩

/-- Bit x is the value of the signal on the assignment encoded by x. -/
def table (f : Signal) : Truth :=
  (BitVec.ofBoolListLE (List.ofFn fun i : Fin 32 => bit (f (decode (atRow i))))).setWidth 32

private theorem table_bit (f : Signal) (i : Fin 32) :
    (table f).getLsbD i.val = bit (f (decode (atRow i))) := by
  let rows := List.ofFn fun j : Fin 32 => bit (f (decode (atRow j)))
  have inRows : i.val < rows.length := by simp [rows]
  change ((BitVec.ofBoolListLE rows).setWidth 32).getLsbD i.val = _
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBoolListLE,
    ← List.getElem_eq_getD (h := inRows) false]
  simp only [rows, List.getElem_ofFn, decide_eq_true i.isLt, Bool.true_and]

private theorem table_injective : Function.Injective table := by
  intro f g same
  funext y
  let i : Fin 32 := (encode y).toFin
  have same_bit := congrArg (fun t : Truth => t.getLsbD i.val) same
  change (table f).getLsbD i.val = (table g).getLsbD i.val at same_bit
  rw [table_bit, table_bit] at same_bit
  change bit (f (decode (encode y))) = bit (g (decode (encode y))) at same_bit
  rw [decode_encode] at same_bit
  exact (value_bit (f y)).symm.trans ((congrArg value same_bit).trans (value_bit (g y)))

private theorem table_zero : table 0 = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [table_bit 0 ⟨i,hi⟩]
  simp [bit]

private theorem table_xor (a b : Signal) : table (a+b) = table a ^^^ table b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_xor, table_bit (a+b) ⟨i,hi⟩, table_bit a ⟨i,hi⟩,
    table_bit b ⟨i,hi⟩]
  exact bit_add _ _

def readout (mask : Word) : Signal := ChiRotation.fipsReadout (decode mask)
def input (j : Fin 5) : Signal := fun y => y j

def wire (mask : Word) : Signal := fun y => ∑ i : Fin 5, decode mask i * y i

def matrix (rows : Fin 5 → Word) : State →ₗ[K] State where
  toFun y i := wire (rows i) y
  map_add' a b := by
    funext i
    simp [wire, mul_add, Finset.sum_add_distrib]
  map_smul' c y := by
    funext i
    change (∑ j : Fin 5, decode (rows i) j * (c * y j)) =
      c * ∑ j : Fin 5, decode (rows i) j * y j
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem wire_free (mask : Word) : Free [] (wire mask) :=
  ChiLinearGates.linear_wires (matrix (fun _ => mask)) 0

def inverseCheck (rows inverse : Fin 5 → Word) : Bool :=
  (List.finRange 5).all fun i =>
    decide (table (fun y => matrix inverse (matrix rows y) i) = table (input i)) &&
    decide (table (fun y => matrix rows (matrix inverse y) i) = table (input i))

def checkedEquiv (rows inverse : Fin 5 → Word) (passed : inverseCheck rows inverse = true) :
    State ≃ₗ[K] State where
  __ := matrix rows
  invFun := matrix inverse
  left_inv y := by
    funext i
    have h := List.all_eq_true.mp passed i (by simp)
    exact congrFun (table_injective (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1)) y
  right_inv y := by
    funext i
    have h := List.all_eq_true.mp passed i (by simp)
    exact congrFun (table_injective (of_decide_eq_true (Bool.and_eq_true_iff.mp h).2)) y

/-- Select wires by a little-endian integer bitmask. -/
def select {α : Type} (zero : α) (xor : α → α → α) : List α → Nat → α
  | [], _ => zero
  | f :: fs, s =>
      if s % 2 = 1 then xor f (select zero xor fs (s/2)) else select zero xor fs (s/2)

private theorem table_select (fs : List Signal) (s : Nat) :
    table (select 0 (·+·) fs s) = select 0 (·^^^·) (fs.map table) s := by
  induction fs generalizing s with
  | nil => exact table_zero
  | cons f fs ih =>
    by_cases h : s % 2 = 1
    · simp only [select, List.map_cons, ite_eq_left h, table_xor, ih]
    · simp only [select, List.map_cons, ite_eq_right h, ih]

private theorem select_free {gs : List Signal} (fs : List Signal) (s : Nat)
    (available : ∀ f ∈ fs, Free gs f) : Free gs (select 0 (·+·) fs s) := by
  induction fs generalizing s with
  | nil => exact .zero
  | cons f fs ih =>
    have tail := ih (s/2) (fun g hg => available g (List.mem_cons_of_mem f hg))
    by_cases h : s % 2 = 1
    · simpa only [select, ite_eq_left h] using Free.xor (available f List.mem_cons_self) tail
    · simpa only [select, ite_eq_right h] using tail

structure PackedRow where
  normal : Word
  rows : Fin 5 → Word
  inverse : Fin 5 → Word
  basis : List Word
  extra : List (Word × Word)
  selectors : List Nat

def target (r : PackedRow) : List Signal := r.basis.map readout
def operands (r : PackedRow) : List ChiReduction.Product :=
  r.extra.map (fun p => (wire p.1, wire p.2))

def affine : List Signal := [1,input 0,input 1,input 2,input 3,input 4]
def listed (r : PackedRow) : List Signal := target r ++ (operands r).map ChiReduction.product
def wires (r : PackedRow) : List Signal := affine ++ listed r

private theorem affine_free {gs : List Signal} : ∀ f ∈ affine, Free gs f := by
  intro f h
  simp only [affine, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact .one
  all_goals exact .input _

private theorem wires_free (r : PackedRow) : ∀ f ∈ wires r, Free (listed r) f := by
  intro f h
  rcases List.mem_append.mp h with affineMember | savedMember
  · exact affine_free f affineMember
  · exact .gate savedMember

instance (n m : State) : Decidable (ChiExact31.orthogonal n m) :=
  inferInstanceAs (Decidable ((∑ i : Fin 5, n i * m i) = 0))

/-- Checks each selected packed XOR against the corresponding transformed FIPS readout. -/
def outputCheck (r : PackedRow) : Bool :=
  (List.finRange 32).all fun i =>
    let m := atRow i
    !decide (ChiExact31.orthogonal (decode r.normal) (decode m)) ||
      decide (select 0 (·^^^·) ((wires r).map table) (r.selectors.getD i.val 0) =
        table (ChiLinearGates.subst (matrix r.rows) (readout m)))

def check (r : PackedRow) : Bool :=
  decide (r.normal ≠ 0) && !ChiFipsUpper.connectedNormal (decode r.normal) &&
    inverseCheck r.rows r.inverse && outputCheck r

private theorem decode_nonzero {w : Word} (nonzero : w ≠ 0) : decode w ≠ 0 := by
  intro h
  apply nonzero
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have b := congrFun h (⟨i,hi⟩ : Fin 5)
  change value (w.getLsbD i) = 0 at b
  cases hh : w.getLsbD i
  · simp
  · simp [hh, value] at b

private theorem checked_read (r : PackedRow) (passed : outputCheck r = true) (m : State)
    (orthogonal : ChiExact31.orthogonal (decode r.normal) m) :
    Free (listed r) (ChiLinearGates.subst (matrix r.rows) (ChiRotation.fipsReadout m)) := by
  let i : Fin 32 := (encode m).toFin
  have represented : decode (atRow i) = m := decode_encode m
  have hit := List.all_eq_true.mp passed i (by simp)
  have eq : select 0 (·^^^·) ((wires r).map table) (r.selectors.getD i.val 0) =
      table (ChiLinearGates.subst (matrix r.rows) (readout (atRow i))) := by
    have orth : ChiExact31.orthogonal (decode r.normal) (decode (atRow i)) :=
      represented.symm ▸ orthogonal
    simpa only [show decide (ChiExact31.orthogonal (decode r.normal) (decode (atRow i))) =
      true from decide_eq_true orth, Bool.not_true, Bool.false_or, decide_eq_true_eq] using hit
  have matchFn := table_injective ((table_select (wires r) (r.selectors.getD i.val 0)).trans eq)
  have free := select_free (wires r) (r.selectors.getD i.val 0) (wires_free r)
  rw [matchFn] at free
  simpa only [readout, represented] using free

/-- Every accepted packed certificate lower-bounds an arbitrary nested target program. -/
theorem certifiedLower (r : PackedRow) (passed : check r = true) {gs : List Signal}
    (program : Gates gs) (outputs : ∀ f ∈ target r, Free gs f) :
    5 ≤ gs.length + r.extra.length := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at passed
  obtain ⟨⟨⟨nonzero,hard⟩,inv⟩,selects⟩ := passed
  have hardFalse : ChiFipsUpper.connectedNormal (decode r.normal) = false := by
    cases h : ChiFipsUpper.connectedNormal (decode r.normal) <;> simp_all
  have paid := ChiReduction.lower (decode r.normal) (decode_nonzero nonzero) hardFalse
    (checkedEquiv r.rows r.inverse inv) (target r) (operands r) ?_
    (checked_read r selects) program outputs
  · simpa [operands] using paid
  · intro p mem
    obtain ⟨uv, _, rfl⟩ := List.mem_map.mp mem
    exact ⟨wire_free uv.1, wire_free uv.2⟩

#print axioms certifiedLower
end ChiFiniteBridge
