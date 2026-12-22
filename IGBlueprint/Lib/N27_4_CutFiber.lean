import IGBlueprint.Laws
import IGBlueprint.Lib.N1_1Cond
import Mathlib.Probability.Kernel.CondDistrib

/-!
# Node 27.4: null events by conditioning on the past of a cut

* `given_map_iff`: a conditional law can be checked on the source of a random variable or on its law.
* `ae_not_of_given`: let `K` be the conditional law of `G` given `F`. If for each value `x` with the
  property `Γ` the event `N` forces `G` into a `K x`-null set on `F = x`, then almost surely `N` does
  not happen together with `Γ (F ω)`. Neither `Γ` nor the null sets have to be measurable; only `N` is
  null-measurable. This allows a choice of the cut that depends on the past without a measurable rule.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib

theorem given_congr {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Ω} {F F' : Ω → X} {G G' : Ω → Y} {K : X → Measure Y}
    (h : Given P F G K) (hF : F =ᵐ[P] F') (hG : G =ᵐ[P] G') : Given P F' G' K := by
  have hmap : P.map F = P.map F' := Measure.map_congr hF
  refine ⟨h.1.congr hF, h.2.1.congr hG, hmap ▸ h.2.2.1, hmap ▸ h.2.2.2.1, fun A B hA hB => ?_⟩
  have h1 : P {ω | F' ω ∈ A ∧ G' ω ∈ B} = P {ω | F ω ∈ A ∧ G ω ∈ B} := by
    refine measure_congr ?_
    filter_upwards [hF, hG] with ω h1 h2
    change (F' ω ∈ A ∧ G' ω ∈ B) = (F ω ∈ A ∧ G ω ∈ B)
    rw [h1, h2]
  have h2 : (F' ⁻¹' A : Set Ω) =ᵐ[P] (F ⁻¹' A : Set Ω) := by
    filter_upwards [hF] with ω h1
    change (F' ω ∈ A) = (F ω ∈ A)
    rw [h1]
  rw [h1, h.2.2.2.2 A B hA hB, setLIntegral_congr h2]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hF] with ω h1
  rw [h1]

theorem given_map_iff {Ω Ω' X Y : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace X]
    [MeasurableSpace Y] {P : Measure Ω} {T : Ω → Ω'} (hT : AEMeasurable T P) {F : Ω' → X}
    {G : Ω' → Y} (hF : AEMeasurable F (P.map T)) (hG : AEMeasurable G (P.map T))
    {K : X → Measure Y} :
    Given (P.map T) F G K ↔ Given P (F ∘ T) (G ∘ T) K := by
  have hmap : (P.map T).map F = P.map (F ∘ T) :=
    AEMeasurable.map_map_of_aemeasurable hF hT
  have hl : ∀ (A : Set X) (B : Set Y), MeasurableSet A → MeasurableSet B →
      (P.map T) {y | F y ∈ A ∧ G y ∈ B} = P {ω | (F ∘ T) ω ∈ A ∧ (G ∘ T) ω ∈ B} :=
    fun A B hA hB => Measure.map_apply₀ hT
      ((hF.nullMeasurableSet_preimage hA).inter (hG.nullMeasurableSet_preimage hB))
  have hr : AEMeasurable K ((P.map T).map F) → ∀ (A : Set X) (B : Set Y), MeasurableSet A →
      MeasurableSet B → ∫⁻ y in F ⁻¹' A, K (F y) B ∂(P.map T) =
        ∫⁻ ω in (F ∘ T) ⁻¹' A, K ((F ∘ T) ω) B ∂P := fun hK A B hA hB => by
    have hKB : AEMeasurable (A.indicator fun x => K x B) ((P.map T).map F) :=
      ((Measure.measurable_coe hB).comp_aemeasurable hK).indicator hA
    rw [← lintegral_indicator₀ (hF.nullMeasurableSet_preimage hA),
      ← lintegral_indicator₀ ((hF.comp_aemeasurable hT).nullMeasurableSet_preimage hA)]
    exact lintegral_map' (f := fun y => (F ⁻¹' A).indicator (fun y => K (F y) B) y)
      (hKB.comp_aemeasurable hF) hT
  constructor
  · intro h
    refine ⟨hF.comp_aemeasurable hT, hG.comp_aemeasurable hT, hmap ▸ h.2.2.1, hmap ▸ h.2.2.2.1,
      fun A B hA hB => ?_⟩
    rw [← hl A B hA hB, h.2.2.2.2 A B hA hB, hr h.2.2.1 A B hA hB]
  · intro h
    have hK : AEMeasurable K ((P.map T).map F) := by rw [hmap]; exact h.2.2.1
    refine ⟨hF, hG, hK, by rw [hmap]; exact h.2.2.2.1, fun A B hA hB => ?_⟩
    rw [hl A B hA hB, h.2.2.2.2 A B hA hB, hr hK A B hA hB]

/-- A property that holds almost surely holds almost surely in almost every fiber of `F`. -/
theorem ae_ae_condDistrib_id {Ω X : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace X] {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X} (hF : AEMeasurable F P)
    {p : Ω → Prop} (h : ∀ᵐ ω ∂P, p ω) :
    ∀ᵐ x ∂P.map F, ∀ᵐ ω ∂condDistrib id F P x, p ω := by
  have h1 : ((P.map F) ⊗ₘ condDistrib id F P).map Prod.snd = P := by
    rw [compProd_map_condDistrib hF aemeasurable_id,
      AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (hF.prodMk aemeasurable_id)]
    exact Measure.map_id
  have h2 : ∀ᵐ z ∂(P.map F) ⊗ₘ condDistrib id F P, p z.2 := by
    refine ae_of_ae_map measurable_snd.aemeasurable ?_
    rw [h1]
    exact h
  exact Measure.ae_ae_of_ae_compProd h2

/-- The fiber of `F` over `x` carries the conditional law, read through an injective code of the
values. -/
theorem ae_condDistrib_id_eq {Ω X Z : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace X] [MeasurableSpace Z] [StandardBorelSpace Z] {P : Measure Ω}
    [IsFiniteMeasure P] {F : Ω → X} (hF : Measurable F) {g : X → Z} (hg : Measurable g)
    (hgi : Function.Injective g) :
    ∀ᵐ x ∂P.map F, ∀ᵐ ω ∂condDistrib id F P x, F ω = x := by
  have hm : MeasurableSet {z : X × Ω | g (F z.2) = g z.1} :=
    measurableSet_eq_fun (hg.comp (hF.comp measurable_snd)) (hg.comp measurable_fst)
  have h1 : ∀ᵐ z ∂P.map (fun ω => (F ω, id ω)), g (F z.2) = g z.1 := by
    rw [ae_map_iff (hF.prodMk measurable_id).aemeasurable hm]
    exact ae_of_all _ fun ω => rfl
  rw [← compProd_map_condDistrib hF.aemeasurable aemeasurable_id] at h1
  filter_upwards [Measure.ae_ae_of_ae_compProd h1] with x hx
  exact hx.mono fun ω hω => hgi hω

theorem ae_not_of_given {Ω X Y Z : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] [MeasurableSpace Z]
    [StandardBorelSpace Z] {P : Measure Ω} [IsProbabilityMeasure P] {F : Ω → X} {G : Ω → Y}
    {K : X → Measure Y} (h : Given P F G K) {g : X → Z} (hg : Measurable g)
    (hgi : Function.Injective g) {N : Set Ω} (hN : NullMeasurableSet N P) {Γ : X → Prop}
    (hbad : ∀ x, Γ x → ∃ Bad : Set Y, K x Bad = 0 ∧ ∀ ω ∈ N, F ω = x → G ω ∈ Bad) :
    ∀ᵐ ω ∂P, ω ∈ N → ¬Γ (F ω) := by
  haveI : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  -- Measurable versions of the variables and of the event.
  let F' := h.1.mk F
  let G' := h.2.1.mk G
  have hF' : Measurable F' := h.1.measurable_mk
  have hG' : Measurable G' := h.2.1.measurable_mk
  have hFF : F =ᵐ[P] F' := h.1.ae_eq_mk
  have hGG : G =ᵐ[P] G' := h.2.1.ae_eq_mk
  have h' : Given P F' G' K := given_congr h hFF hGG
  let N' := toMeasurable P N
  have hN'm : MeasurableSet N' := measurableSet_toMeasurable P N
  have hNN : ∀ᵐ ω ∂P, ω ∈ N' ↔ ω ∈ N :=
    hN.toMeasurable_ae_eq.mono fun ω hω => iff_of_eq hω
  let D := condDistrib id F' P
  -- In almost every fiber `G'` has the law `K x`.
  have hlaw : ∀ᵐ x ∂P.map F', (D x).map G' = K x := by
    obtain ⟨κ, hκ, hκK, hprod⟩ := N1_1.map_pair_eq_compProd h'
    haveI := hκ
    have h1 := condDistrib_ae_eq_of_measure_eq_compProd hF'.aemeasurable hG'.aemeasurable hprod
    have h2 := condDistrib_comp (μ := P) hF'.aemeasurable aemeasurable_id hG'
    filter_upwards [h1, h2, hκK] with x h3 h4 h5
    rw [← h5, ← h3, ← Kernel.map_apply _ hG']
    exact h4.symm
  -- The fibers over `Γ` do not charge the event.
  have hzero : ∀ᵐ x ∂P.map F', Γ x → D x N' = 0 := by
    filter_upwards [hlaw, ae_condDistrib_id_eq (P := P) hF' hg hgi,
      ae_ae_condDistrib_id hF'.aemeasurable hFF, ae_ae_condDistrib_id hF'.aemeasurable hGG,
      ae_ae_condDistrib_id hF'.aemeasurable hNN] with x h1 h2 h3 h4 h5 hΓ
    obtain ⟨Bad, hB0, hB⟩ := hbad x hΓ
    have h6 : D x (G' ⁻¹' Bad) = 0 :=
      Measure.preimage_null_of_map_null hG'.aemeasurable (by rw [h1]; exact hB0)
    have h7 : ∀ᵐ ω ∂D x, ω ∉ G' ⁻¹' Bad := measure_eq_zero_iff_ae_notMem.1 h6
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [h2, h3, h4, h5, h7] with ω e1 e2 e3 e4 e5 hω
    refine e5 ?_
    change G' ω ∈ Bad
    rw [← e3]
    exact hB ω (e4.1 hω) (e2.trans e1)
  -- The event together with the fibers that do not charge it is null.
  have hZ : MeasurableSet {x | D x N' = 0} := (D.measurable_coe hN'm) (measurableSet_singleton 0)
  have hnull : P (F' ⁻¹' {x | D x N' = 0} ∩ N') = 0 := by
    have h1 : ((P.map F') ⊗ₘ D) ({x | D x N' = 0} ×ˢ N') = 0 := by
      rw [Measure.compProd_apply_prod hZ hN'm]
      exact (setLIntegral_congr_fun hZ fun x hx => hx).trans (by simp)
    rw [compProd_map_condDistrib hF'.aemeasurable aemeasurable_id,
      Measure.map_apply (hF'.prodMk measurable_id) (hZ.prod hN'm)] at h1
    exact h1
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull, ae_of_ae_map hF'.aemeasurable hzero, hFF,
    hNN] with ω h1 h2 h3 h4 hω hΓ
  rw [h3] at hΓ
  exact h1 ⟨h2 hΓ, h4.2 hω⟩

end IGBlueprint.Lib.N27_4
