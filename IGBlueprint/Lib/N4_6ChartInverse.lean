import IGBlueprint.Lib.N4_6ChartMeas

/-! A jointly Borel chart, injective on each of its Borel-observed domains,
has a jointly Borel inverse there. Outside that domain the inverse can take
an arbitrary fixed default value. -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N4_6ChartInverse

/-- Partial inversion of a random injective chart is Borel. By tagging the
unused part of each domain separately, the joint forward map is globally
injective and Lusin–Souslin supplies its measurable inverse. -/
theorem exists_measurable_chart_inverse {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [Nonempty Ω] {U : Ω → Set ℂ} {Φ : Ω → ℂ → ℂ}
    (hD : MeasurableSet {p : Ω × ℂ | p.2 ∈ U p.1})
    (hm : Measurable fun p : Ω × ℂ => Φ p.1 p.2) (hi : ∀ ω, InjOn (Φ ω) (U ω)) :
    ∃ Ψ : Ω → ℂ → ℂ, Measurable (fun p : Ω × ℂ => Ψ p.1 p.2) ∧
      ∀ ω z, z ∈ U ω → Ψ ω (Φ ω z) = z := by
  let F (p : Ω × ℂ) : Ω × ℂ × Bool :=
    if p.2 ∈ U p.1 then (p.1,Φ p.1 p.2,true) else (p.1,p.2,false)
  have hF : Measurable F := Measurable.ite hD
    (measurable_fst.prodMk (hm.prodMk measurable_const))
    (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  have hFi : Function.Injective F := by
    intro p q he
    rcases p with ⟨ω,z⟩
    rcases q with ⟨ω',z'⟩
    by_cases hz : z ∈ U ω <;> by_cases hz' : z' ∈ U ω'
    · simp only [F,hz,hz',if_true,Prod.mk.injEq,and_true] at he
      obtain ⟨hω,hφ⟩ := he
      subst ω'
      exact Prod.ext rfl (hi _ hz hz' hφ)
    · simp [F,hz,hz'] at he
    · simp [F,hz,hz'] at he
    · simpa [F,hz,hz'] using he
  let e := hF.measurableEmbedding hFi
  let Ψ (ω : Ω) (z : ℂ) := (e.invFun (ω,z,true)).2
  have hm' : Measurable (fun p : Ω × ℂ => (p.1,p.2,true)) :=
    measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
  refine ⟨Ψ,measurable_snd.comp (e.measurable_invFun.comp hm'),?_⟩
  intro ω z hz
  have hFz : F (ω,z) = (ω,Φ ω z,true) := by simp [F,hz]
  change (e.invFun (ω,Φ ω z,true)).2 = z
  rw [← hFz,e.leftInverse_invFun (ω,z)]

end IGBlueprint.Lib.N4_6ChartInverse
