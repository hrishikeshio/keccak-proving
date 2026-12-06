import Functional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace ChiGeometry11

open ChiClosure11.Functional Module

abbrev Coeff := (Fin 6 → K) × (Fin 4 → K)

def encoding : Coeff →ₗ[K] Signal where
  toFun p := form p.1 p.2
  map_add' p q := by
    funext y
    simp [form, core, Pi.add_apply, add_mul]
    ring
  map_smul' r p := by
    funext y
    simp [form, core, Pi.smul_apply, smul_eq_mul]
    ring

theorem encoding_injective : Function.Injective encoding := by
  rintro ⟨a,c⟩ ⟨b,d⟩ h
  change form a c = form b d at h
  have ha0 : a 0 = b 0 := by
    simpa [form, core] using congrFun h (![0, 0, 0, 0, 0] : State)
  have ha1 : a 1 = b 1 := by
    simpa [form, core, ha0] using congrFun h (![1, 0, 0, 0, 0] : State)
  have ha2 : a 2 = b 2 := by
    simpa [form, core, ha0] using congrFun h (![0, 1, 0, 0, 0] : State)
  have ha3 : a 3 = b 3 := by
    simpa [form, core, ha0] using congrFun h (![0, 0, 1, 0, 0] : State)
  have ha4 : a 4 = b 4 := by
    simpa [form, core, ha0] using congrFun h (![0, 0, 0, 1, 0] : State)
  have ha5 : a 5 = b 5 := by
    simpa [form, core, ha0] using congrFun h (![0, 0, 0, 0, 1] : State)
  have hc0 : c 0 = d 0 := by
    simpa [form, core, ha0, ha1, ha2, ha3, ha4, ha5] using congrFun h (![0, 1, 1, 0, 0] : State)
  have hc1 : c 1 = d 1 := by
    simpa [form, core, ha0, ha1, ha2, ha3, ha4, ha5] using congrFun h (![0, 0, 1, 1, 0] : State)
  have hc2 : c 2 = d 2 := by
    simpa [form, core, ha0, ha1, ha2, ha3, ha4, ha5] using congrFun h (![1, 0, 0, 0, 1] : State)
  have hc3 : c 3 = d 3 := by
    simpa [form, core, ha0, ha1, ha2, ha3, ha4, ha5] using congrFun h (![0, 0, 0, 1, 1] : State)
  exact Prod.ext (funext fun i => by fin_cases i <;> assumption)
    (funext fun i => by fin_cases i <;> assumption)

def affEmbedding : (Fin 6 → K) →ₗ[K] Signal :=
  encoding.comp (LinearMap.inl K (Fin 6 → K) (Fin 4 → K))

abbrev inputSpace := LinearMap.range affEmbedding
abbrev targetSpace := LinearMap.range encoding

def trapSpace : Submodule K Signal where
  carrier := {f | trapped f}
  zero_mem' := ⟨0, 0, rfl, by funext y; simp [form, core]⟩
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
  simp [c, hd] at h3

theorem target_allowed {f : Signal} (hf : f ∈ targetSpace) : allowed f := by
  obtain ⟨⟨a,c⟩,rfl⟩ := hf
  exact ⟨a,c,rfl⟩

end ChiGeometry11
