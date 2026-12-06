import CatalogueFips
import FiniteBridge

namespace ChiAllResults

open ChiClosure ChiBoolean
open ChiReadoutUpper (Row catalogue)
open scoped BigOperators

abbrev Word := BitVec 5
abbrev Key := BitVec 32

def contains (key : Key) (w : Word) : Bool := key.getLsbD w.toNat
def word (i : Fin 32) : Word := ⟨i⟩
def masks (key : Key) : List Word :=
  ((List.finRange 32).map word).filter (contains key)

/-- Log of the encoded mask count. It equals finrank for represented submodules. -/
def dimension (r : Row) : Nat := Nat.log2 (masks r.space).length

/-- Greedy independent basis in ascending mask order, matching the certificate convention. -/
def basisFor (key : Key) : List Word :=
  ((masks key).foldl (fun (a : List Word × List Word) w =>
    if a.2.contains w then a else (a.1 ++ [w], a.2 ++ a.2.map (fun x => x ^^^ w)))
    ([],[0])).1

def supports (r : Row) (m : State) : Prop :=
  r.space.getLsbD (ChiCatalogueBridge.encodeMask m).toNat = true

def costs (r : Row) : Set ℕ :=
  {n | ∃ gs : List Signal, gs.length = n ∧ Gates gs ∧
    ∀ m, supports r m → Free gs (ChiRotation.fipsReadout m)}

structure Entry where
  key : Key
  reduction : ChiFiniteBridge.PackedRow
  checked : ChiFiniteBridge.check reduction = true

/-- A validated association uses the exact key and canonical target basis,
checks every basis mask is actually in that row, and matches the paid count. -/
def entryCheck (r : Row) (e : Entry) : Bool :=
  decide (e.key = r.space) &&
  decide (e.reduction.basis = basisFor r.space) &&
  e.reduction.basis.all (contains r.space) &&
  decide (r.gates.length + e.reduction.extra.length = 5) &&
  decide (dimension r < r.gates.length)

theorem entryFacts (r : Row) (e : Entry) (h : entryCheck r e = true) :
    e.key = r.space ∧ e.reduction.basis = basisFor r.space ∧
    (∀ m ∈ e.reduction.basis, contains r.space m = true) ∧
    5 - e.reduction.extra.length = r.gates.length ∧ dimension r < r.gates.length := by
  simp only [entryCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨key,basis⟩,mem⟩,cost⟩,d⟩
  exact ⟨key,basis,List.all_eq_true.mp mem,by omega,d⟩

private theorem encode_bit (m : State) (j : Fin 5) :
    (ChiCatalogueBridge.encodeMask m).getLsbD j.val = decide (m j = 1) := by
  rw [ChiCatalogueBridge.encodeMask, BitVec.getLsbD_ofBoolListLE]
  fin_cases j <;> rfl

private theorem encode_decode (w : Word) :
    ChiCatalogueBridge.encodeMask (ChiFiniteBridge.decode w) = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  rw [encode_bit (ChiFiniteBridge.decode w) (⟨i,h⟩ : Fin 5)]
  change decide (ChiFiniteBridge.value (w.getLsbD i) = 1) = w.getLsbD i
  cases w.getLsbD i <;> rfl
theorem upper (r : Row) (listed : r ∈ catalogue) : r.gates.length ∈ costs r :=
  ChiCatalogueBridge.catalogueProgram r listed

theorem lowerWithEntry (r : Row) (e : Entry) (verified : entryCheck r e = true)
    {n : ℕ} (computes : n ∈ costs r) : r.gates.length ≤ n := by
  obtain ⟨_,_,membership,bound,_⟩ := entryFacts r e verified
  obtain ⟨gs,rfl,program,outputs⟩ := computes
  have targets : ∀ f ∈ ChiFiniteBridge.target e.reduction, Free gs f := by
    intro f mem
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp mem
    apply outputs (ChiFiniteBridge.decode m)
    unfold supports
    rw [encode_decode]
    exact membership m hm
  have cost := ChiFiniteBridge.certifiedLower e.reduction e.checked program targets
  omega

theorem exactWithEntry (r : Row) (listed : r ∈ catalogue) (e : Entry)
    (verified : entryCheck r e = true) : IsLeast (costs r) r.gates.length :=
  ⟨upper r listed, fun _ h => lowerWithEntry r e verified h⟩

/-- Zipping the association with the actual catalogue rules out omitted expensive rows. -/
def associationCheck : List Row → List (Option Entry) → Bool
  | [], [] => true
  | r :: rs, none :: es => decide (r.gates.length = dimension r) && associationCheck rs es
  | r :: rs, some e :: es => entryCheck r e && associationCheck rs es
  | _, _ => false

theorem associationAppend {rs ts : List Row} {es fs : List (Option Entry)}
    (left : associationCheck rs es = true) (right : associationCheck ts fs = true) :
    associationCheck (rs ++ ts) (es ++ fs) = true := by
  induction rs generalizing es with
  | nil =>
    cases es with
    | nil => exact right
    | cons _ _ => simp [associationCheck] at left
  | cons r rs ih =>
    cases es with
    | nil => simp [associationCheck] at left
    | cons e es =>
      cases e <;>
        simp only [List.cons_append, associationCheck, Bool.and_eq_true] at left ⊢ <;>
        exact ⟨left.1, ih left.2⟩

theorem associationSuffix (start size : Nat) {es fs : List (Option Entry)}
    (head : associationCheck ((catalogue.drop start).take size) es = true)
    (tail : associationCheck (catalogue.drop (start+size)) fs = true) :
    associationCheck (catalogue.drop start) (es ++ fs) = true := by
  have eq : (catalogue.drop start).take size ++ catalogue.drop (start+size) =
      catalogue.drop start := by
    rw [← List.drop_drop]
    exact List.take_append_drop _ _
  simpa only [eq] using associationAppend head tail

theorem associationWitness {rs : List Row} {es : List (Option Entry)}
    (verified : associationCheck rs es = true) (r : Row) (listed : r ∈ rs) :
    r.gates.length = dimension r ∨ ∃ e : Entry, some e ∈ es ∧ entryCheck r e = true := by
  induction rs generalizing es with
  | nil => simp at listed
  | cons head rs ih =>
    cases es with
    | nil => simp [associationCheck] at verified
    | cons first es =>
      rcases List.mem_cons.mp listed with rfl | inTail
      · cases first with
        | none =>
          simp only [associationCheck, Bool.and_eq_true, decide_eq_true_eq] at verified
          exact Or.inl verified.1
        | some cert =>
          exact Or.inr ⟨cert,List.mem_cons_self,(Bool.and_eq_true_iff.mp verified).1⟩
      · have tail : associationCheck rs es = true := by
          cases first <;> exact (Bool.and_eq_true_iff.mp verified).2
        rcases ih tail inTail with d | ⟨e,he,check⟩
        · exact Or.inl d
        · exact Or.inr ⟨e,List.mem_cons_of_mem _ he,check⟩

theorem exactExpensive (es : List (Option Entry)) (verified : associationCheck catalogue es = true)
    (r : Row) (listed : r ∈ catalogue) (expensive : dimension r < r.gates.length) :
    IsLeast (costs r) r.gates.length := by
  rcases associationWitness verified r listed with eq | ⟨e,_,ok⟩
  · omega
  · exact exactWithEntry r listed e ok

#print axioms exactExpensive
end ChiAllResults
