import AllResults
import DimensionLink
import Cardinality
import KeyShape

namespace ChiAllResults

open ChiClosure ChiBoolean
open ChiReadoutUpper (Row catalogue)

theorem representedDimension (W : Submodule K State) (r : Row)
    (same : ∀ m, ChiCoverage.represented r.space m ↔ m ∈ W) :
    dimension r = Module.finrank K W := ChiCoverage.finrank_masks W same

theorem representedExact (W : Submodule K State) (r : Row) (listed : r ∈ catalogue)
    (same : ∀ m, ChiCoverage.represented r.space m ↔ m ∈ W) :
    IsLeast (costs r) r.gates.length := by
  have rank : Module.finrank K W = dimension r := (representedDimension W r same).symm
  exact exactRepresented reductions checkedAssociation r listed W same rank

/-- A validated catalogue key is an actual submodule of the FIPS mask space. -/
def rowSubmodule (r : Row) (listed : r ∈ catalogue) : Submodule K State where
  carrier := {m | supports r m}
  zero_mem' := by
    change contains r.space (ChiCoverage.encode 0) = true
    rw [ChiCoverage.encode_zero]
    exact rowZero r listed
  add_mem' := by
    intro a b ha hb
    change contains r.space (ChiCoverage.encode (a+b)) = true
    rw [ChiCoverage.encode_add]
    exact rowXor r listed ha hb
  smul_mem' := by
    intro c m hm
    have binary : ∀ a : K, a = 0 ∨ a = 1 := by decide +kernel
    rcases binary c with rfl | rfl
    · rw [zero_smul]
      exact rowZero r listed
    · rwa [one_smul]

/-- Every listed row has its exact unrestricted gate cost. -/
theorem catalogueExact (r : Row) (listed : r ∈ catalogue) :
    IsLeast (costs r) r.gates.length :=
  representedExact (rowSubmodule r listed) r listed (fun _ => Iff.rfl)

/-- Two listed rows that describe the same family of masks are the same row. -/
theorem uniqueRows (r s : Row) (hr : r ∈ catalogue) (hs : s ∈ catalogue)
    (same : ∀ m, supports r m ↔ supports s m) : r = s := by
  apply List.inj_on_of_nodup_map distinctKeys hr hs
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let w : BitVec 5 := ⟨⟨i,hi⟩⟩
  have point := same (ChiCoverage.decode w)
  change r.space.getLsbD (ChiCoverage.encode (ChiCoverage.decode w)).toNat = true ↔
    s.space.getLsbD (ChiCoverage.encode (ChiCoverage.decode w)).toNat = true at point
  rw [ChiCoverage.encode_decode] at point
  exact Bool.eq_iff_iff.mpr point

#print axioms uniqueRows
#print axioms catalogueExact
end ChiAllResults
