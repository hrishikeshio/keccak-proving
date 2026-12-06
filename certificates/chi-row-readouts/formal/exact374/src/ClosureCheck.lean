import CoverageBatch0
import CoverageBatch1
import CoverageBatch2
import CoverageBatch3
import CoverageBatch4
import CoverageBatch5
import CoverageBatch6
import CoverageBatch7

namespace ChiCoverage

open ChiReadoutUpper

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem checked (b : Fin 94) : checkBlock b = true := by
  fin_cases b
  · exact checked0
  · exact checked1
  · exact checked2
  · exact checked3
  · exact checked4
  · exact checked5
  · exact checked6
  · exact checked7
  · exact checked8
  · exact checked9
  · exact checked10
  · exact checked11
  · exact checked12
  · exact checked13
  · exact checked14
  · exact checked15
  · exact checked16
  · exact checked17
  · exact checked18
  · exact checked19
  · exact checked20
  · exact checked21
  · exact checked22
  · exact checked23
  · exact checked24
  · exact checked25
  · exact checked26
  · exact checked27
  · exact checked28
  · exact checked29
  · exact checked30
  · exact checked31
  · exact checked32
  · exact checked33
  · exact checked34
  · exact checked35
  · exact checked36
  · exact checked37
  · exact checked38
  · exact checked39
  · exact checked40
  · exact checked41
  · exact checked42
  · exact checked43
  · exact checked44
  · exact checked45
  · exact checked46
  · exact checked47
  · exact checked48
  · exact checked49
  · exact checked50
  · exact checked51
  · exact checked52
  · exact checked53
  · exact checked54
  · exact checked55
  · exact checked56
  · exact checked57
  · exact checked58
  · exact checked59
  · exact checked60
  · exact checked61
  · exact checked62
  · exact checked63
  · exact checked64
  · exact checked65
  · exact checked66
  · exact checked67
  · exact checked68
  · exact checked69
  · exact checked70
  · exact checked71
  · exact checked72
  · exact checked73
  · exact checked74
  · exact checked75
  · exact checked76
  · exact checked77
  · exact checked78
  · exact checked79
  · exact checked80
  · exact checked81
  · exact checked82
  · exact checked83
  · exact checked84
  · exact checked85
  · exact checked86
  · exact checked87
  · exact checked88
  · exact checked89
  · exact checked90
  · exact checked91
  · exact checked92
  · exact checked93

private theorem check_catalogue_row (i : Fin catalogue.length) :
    checkAt i.val (catalogue.get i) = true := by
  have hn : i.val < 374 := i.isLt
  let b : Fin 94 := ⟨i.val / 4, by omega⟩
  let j : Fin 4 := ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩
  have h := List.all_eq_true.mp (checked b) j (by simp)
  change (catalogue[4 * b.val + j.val]?).all (checkAt (4 * b.val + j.val)) = true at h
  have he : 4 * b.val + j.val = i.val := by dsimp [b, j]; omega
  rw [he, List.getElem?_eq_getElem i.isLt] at h
  exact h

theorem zero_present : ∃ r ∈ catalogue, r.space = 1 := by
  refine ⟨catalogue.head (by decide), List.head_mem (by decide), ?_⟩
  rfl

theorem step (r : Row) (hr : r ∈ catalogue) (v : Word)
    (hv : r.space.getLsbD v.toNat = false) :
    ∃ s ∈ catalogue, s.space = grow r.space v := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hr
  have hrow := check_catalogue_row i
  rw [hi] at hrow
  have h := List.all_eq_true.mp hrow v.toFin (by simp)
  change (r.space.getLsbD v.toNat ||
    (catalogue[candidate i.val v.toNat]?).any
      (fun s => s.space == grow r.space v)) = true at h
  simp only [hv, Bool.false_or] at h
  cases hs : catalogue[candidate i.val v.toNat]? with
  | none => simp [hs] at h
  | some s =>
    rw [hs] at h
    exact ⟨s, List.mem_of_getElem? hs, beq_iff_eq.mp h⟩

#print axioms checked
#print axioms step

end ChiCoverage
