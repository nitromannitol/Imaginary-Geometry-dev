import IGBlueprint.Lib.N77_1FinPairMea

/-!
# Node 77.1, mixtures: one disintegration for all parameters

`null_bind`: a set which is null for the components of a mixture is null for the mixture if it is measurable up to null sets.
`given_bind`: a common disintegration of the components is a disintegration of the mixture. `exists_common`: if a statistic of the first
variable reads the parameter, then the components have a common disintegration. `ae_fibre`: a.s. relations hold in the fibres.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N77_1Fin
open IGBlueprint IGBlueprint.Lib

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

/-- **Null sets of a mixture.** -/
theorem null_bind {η : Measure ℝ} {Q : ℝ → Measure X} (hQ : Measurable Q) {q : X → Prop} (hq : NullMeasurableSet {x | q x} (Measure.bind η Q))
    (h : ∀ᵐ β ∂η, ∀ᵐ x ∂Q β, q x) : ∀ᵐ x ∂Measure.bind η Q, q x := by
  obtain ⟨T,hT,hTm,hTe⟩ := hq.compl.exists_measurable_subset_ae_eq
  have h1 : Measure.bind η Q T = 0 := by
    rw [Measure.bind_apply hTm hQ.aemeasurable]
    refine (lintegral_eq_zero_iff ((Measure.measurable_coe hTm).comp hQ)).2 ?_
    filter_upwards [h] with β hβ
    exact measure_mono_null hT hβ
  show Measure.bind η Q {x | q x}ᶜ = 0
  rw [←measure_congr hTe,h1]

theorem prob_bind {η : Measure ℝ} [IsProbabilityMeasure η] {Q : ℝ → Measure X} (hQ : Measurable Q) (h : ∀ β, IsProbabilityMeasure (Q β)) :
    IsProbabilityMeasure (Measure.bind η Q) := ⟨by
  rw [Measure.bind_apply MeasurableSet.univ hQ.aemeasurable]
  simp⟩

theorem given_bind {η : Measure ℝ} {Q : ℝ → Measure (X × Y)} (hQ : Measurable Q)
    {K : X → Measure Y} (hK : Measurable K) (hKp : ∀ a, IsProbabilityMeasure (K a)) (h : ∀ β, Given (Q β) Prod.fst Prod.snd K) :
    Given (Measure.bind η Q) Prod.fst Prod.snd K := by
  refine ⟨measurable_fst.aemeasurable,measurable_snd.aemeasurable,hK.aemeasurable,ae_of_all _ hKp,fun A B hA hB => ?_⟩
  have hS : MeasurableSet {x : X × Y | x.1 ∈ A ∧ x.2 ∈ B} := (measurable_fst hA).inter (measurable_snd hB)
  have hf : Measurable fun x : X × Y => K x.1 B := (Measure.measurable_coe hB).comp (hK.comp measurable_fst)
  rw [Measure.bind_apply hS hQ.aemeasurable,←lintegral_indicator (measurable_fst hA),
    Measure.lintegral_bind hQ.aemeasurable (hf.indicator (measurable_fst hA)).aemeasurable]
  refine lintegral_congr fun β => ?_
  rw [lintegral_indicator (measurable_fst hA)]
  exact (h β).2.2.2.2 A B hA hB

/-- **A common disintegration.** -/
theorem exists_common [StandardBorelSpace X] [StandardBorelSpace Y] [Nonempty Y] {Q : ℝ → Measure (X × Y)} (hQ : Measurable Q)
    (hp : ∀ β, IsProbabilityMeasure (Q β)) {W : X → ℝ} (hW : Measurable W) (h : ∀ β, ∀ᵐ x ∂Q β, W x.1 = β) :
    ∃ K : Kernel X Y, IsMarkovKernel K ∧ ∀ β, Given (Q β) Prod.fst Prod.snd K := by
  let κ : Kernel ℝ (X × Y) := ⟨Q,hQ⟩
  have : IsMarkovKernel κ := ⟨hp⟩
  let K : Kernel X Y := κ.condKernel.comap (fun a => (W a,a)) (hW.prodMk measurable_id)
  refine ⟨K,inferInstance,fun β => ?_⟩
  have := hp β
  have h1 : Q β = (κ.fst β) ⊗ₘ (κ.condKernel.comap (Prod.mk β) measurable_prodMk_left) := by
    have h2 := DFunLike.congr_fun (κ.disintegrate κ.condKernel) β
    rw [show Q β = κ β from rfl,←h2]
    ext s hs
    rw [Kernel.compProd_apply hs,Measure.compProd_apply hs]
    rfl
  have h3 : Given (Q β) (fun x => (id x).1) (fun x => (id x).2) (κ.condKernel.comap (Prod.mk β) measurable_prodMk_left) :=
    N29_8Plane.given_of_disint measurable_id (by rw [Measure.map_id]; exact h1)
  refine N73_1Fin.given_push h3 measurable_id (EventuallyEq.refl _ _) K.measurable (fun _ => inferInstance) ?_
  filter_upwards [h β] with x hx
  show κ.condKernel (W x.1,x.1) = κ.condKernel (β,x.1)
  rw [hx]

/-- **Almost sure relations in the fibres.** -/
theorem ae_fibre [StandardBorelSpace X] [StandardBorelSpace Y] {P : Measure (X × Y)} [IsProbabilityMeasure P] {K : X → Measure Y}
    (h : Given P Prod.fst Prod.snd K) {q : X × Y → Prop} (hq : ∀ᵐ x ∂P, q x) : ∀ᵐ x ∂P, ∀ᵐ B ∂K x.1, q (x.1,B) := by
  have h1 := given_fibre (c := id) (d := id) measurable_id measurable_id (N24_2Fin.stdAe_std P) h (E := univ) MeasurableSet.univ
    (fun _ _ => rfl) (ae_of_all _ fun _ => mem_univ _) (q := fun a b => q (a,b)) hq
  exact h1.mono fun x hx => hx.2.mono fun y hy => hy.2

end IGBlueprint.Lib.N77_1Fin
