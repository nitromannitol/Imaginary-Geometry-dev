import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N14_1

/-- Extend an existing realization by a second experiment that reads the same
observation. Absolute continuity of the observation laws suffices. The
original marginal is exact and the added marginal is absolutely continuous
with respect to its prescribed law. -/
theorem exists_common_observation {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [StandardBorelSpace Y] [Nonempty Y] [MeasurableEq Z]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    (f : X → Z) (hf : Measurable f) (g : Y → Z) (hg : Measurable g)
    (hobs : μ.map f ≪ ν.map g) :
    ∃ J : Measure (X × Y), IsProbabilityMeasure J ∧ J.map Prod.fst = μ ∧
      J.map Prod.snd ≪ ν ∧ ∀ᵐ z ∂J, f z.1 = g z.2 := by
  let Ψ := fun y => (g y,y)
  have hΨ : Measurable Ψ := hg.prodMk measurable_id
  let Q := ν.map Ψ
  haveI : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hΨ.aemeasurable).2 inferInstance
  let K := Q.condKernel
  haveI : IsMarkovKernel K := inferInstanceAs (IsMarkovKernel Q.condKernel)
  have hQfst : Q.fst = ν.map g := by
    change (ν.map Ψ).map Prod.fst = _
    rw [Measure.map_map measurable_fst hΨ]
    rfl
  have hQsnd : Q.map Prod.snd = ν := by
    rw [show Q = ν.map Ψ from rfl,Measure.map_map measurable_snd hΨ]
    exact Measure.map_id
  let J := μ ⊗ₘ (K.comap f hf)
  let Φ := fun z : X × Y => (f z.1,z.2)
  have hΦ : Measurable Φ := (hf.comp measurable_fst).prodMk measurable_snd
  have hJ : J.map Φ = (μ.map f) ⊗ₘ K := by
    ext S hS
    rw [Measure.map_apply hΦ hS,show J = μ ⊗ₘ (K.comap f hf) from rfl,
      Measure.compProd_apply (hΦ hS),Measure.compProd_apply hS,
      lintegral_map (Kernel.measurable_kernel_prodMk_left (κ := K) hS) hf]
    refine lintegral_congr fun x => ?_
    rw [Kernel.comap_apply]
    rfl
  have hQ : J.map Φ ≪ Q := by
    rw [hJ,← Q.disintegrate K,hQfst]
    exact hobs.compProd_left K
  have hright : J.map Prod.snd ≪ ν := by
    rw [← hQsnd,← show (J.map Φ).map Prod.snd = J.map Prod.snd from
      (Measure.map_map measurable_snd hΦ).trans rfl]
    exact hQ.map measurable_snd
  have hE : MeasurableSet {z : Z × Y | z.1 = g z.2} :=
    measurableSet_eq_fun measurable_fst (hg.comp measurable_snd)
  have hQae : ∀ᵐ z ∂Q, z.1 = g z.2 := (ae_map_iff hΨ.aemeasurable hE).2 (ae_of_all _ fun _ => rfl)
  refine ⟨J,inferInstanceAs (IsProbabilityMeasure (μ ⊗ₘ K.comap f hf)),Measure.fst_compProd μ _,hright,?_⟩
  exact ae_of_ae_map hΦ.aemeasurable (hQ.ae_le hQae)

end IGBlueprint.Lib.N14_1
