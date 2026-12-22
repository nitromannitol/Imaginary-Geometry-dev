import IGBlueprint.Lib.N30_2EnergyDistribution
import IGBlueprint.Lib.N30_2CompletedMultiplier
import IGBlueprint.Lib.N25_3ForwardMain
import IGBlueprint.Lib.N21_1DiskJointStop

/-! 25.3: a local reader on one copy of the joint law gives containment on another. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical RealInnerProductSpace
namespace IGBlueprint.Lib.N25_3
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss
open LQGMetric.MarkovGermVer LQGMetric.Blueprint
open N22_1 N30_2CompletedMultiplier N30_2EnergyDistribution

theorem ReaderReturn {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {g : Gauge} (hg : g.plane) {F : Ω → Fld ⊤} (hm : Measurable F)
    (hl : P.map F = g.planeLaw ⊤) {A : Ω → Window} (ha : Measurable A)
    {Ω₀ : Type} [MeasurableSpace Ω₀] {Q : Measure Ω₀} [IsProbabilityMeasure Q]
    {D : Ω₀ → Window} (hd : AEMeasurable D Q) {h : Ω₀ → Fld ⊤} (hh : AEMeasurable h Q)
    (hj : P.map (fun x => (F x, A x)) = Q.map (fun x => (h x, D x))) {O : Window}
    (ho : (points O).Nonempty) {B : Set Window} (hB : MeasurableSet B)
    (hp : ∃ p : Fld O → ℝ, Measurable p ∧ Integrable (p ∘ (g.localize O ∘ F)) P ∧
      ∀ T : Set (Fld ⊤), MeasurableSet T →
        (∫ x in F ⁻¹' T, p (g.localize O (F x)) ∂P) =
          ∫ x in F ⁻¹' T, (A ⁻¹' B).indicator (1 : Ω → ℝ) x ∂P) :
    condExp (readSigma Q h) Q ((D ⁻¹' B).indicator (1 : Ω₀ → ℝ)) =ᵐ[Q]
      condExp (readSigma Q (g.localize O ∘ h)) Q ((D ⁻¹' B).indicator (1 : Ω₀ → ℝ)) := by
  obtain ⟨p, hpm, hpi, hpT⟩ := hp
  set L : Fld ⊤ → Fld O := g.localize O with hL
  have hLm : Measurable L :=
    (N25_2Pin.measurable_pin ho hg).comp
      (N2_3R.measurable_restrictField (show O ≤ ⊤ from le_top))
  set h₀ := hh.mk h with hh₀
  set D₀ := hd.mk D with hD₀
  have h0m : Measurable h₀ := hh.measurable_mk
  have D0m : Measurable D₀ := hd.measurable_mk
  have eh : h =ᵐ[Q] h₀ := hh.ae_eq_mk
  have eD : D =ᵐ[Q] D₀ := hd.ae_eq_mk
  have hj₀ : P.map (fun x => (F x, A x)) = Q.map (fun x => (h₀ x, D₀ x)) := by
    rw [hj]
    refine Measure.map_congr ?_
    filter_upwards [eh, eD] with x h1 h2
    rw [h1, h2]
  have hFA : Measurable fun x => (F x, A x) := hm.prodMk ha
  have hhD : Measurable fun x => (h₀ x, D₀ x) := h0m.prodMk D0m
  have hfst : Q.map h₀ = P.map F := by
    have h1 := congrArg (Measure.map Prod.fst) hj₀
    rw [Measure.map_map measurable_fst hFA, Measure.map_map measurable_fst hhD] at h1
    exact h1.symm
  have hpL : Measurable fun T : Fld ⊤ => p (L T) := hpm.comp hLm
  have hki : Integrable (fun x => p (L (h₀ x))) Q := by
    have h1 : Integrable (fun T => p (L T)) (P.map F) :=
      (integrable_map_measure hpL.aestronglyMeasurable hm.aemeasurable).2 hpi
    rw [← hfst] at h1
    exact (integrable_map_measure hpL.aestronglyMeasurable h0m.aemeasurable).1 h1
  set Y₀ : Ω₀ → ℝ := (D₀ ⁻¹' B).indicator (1 : Ω₀ → ℝ) with hY₀
  have hY₀i : Integrable Y₀ Q := (integrable_const (1 : ℝ)).indicator (D0m hB)
  have hT : ∀ T : Set (Fld ⊤), MeasurableSet T →
      ∫ x in h₀ ⁻¹' T, p (L (h₀ x)) ∂Q = ∫ x in h₀ ⁻¹' T, Y₀ x ∂Q := by
    intro T hTm
    have l1 : ∫ x in h₀ ⁻¹' T, p (L (h₀ x)) ∂Q = ∫ x in F ⁻¹' T, p (L (F x)) ∂P := by
      rw [← setIntegral_map (f := fun T => p (L T)) hTm hpL.aestronglyMeasurable h0m.aemeasurable,
        ← setIntegral_map (f := fun T => p (L T)) hTm hpL.aestronglyMeasurable hm.aemeasurable,
        hfst]
    have key : ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) (S E : Set X),
        MeasurableSet E → ∫ x in S, E.indicator (1 : X → ℝ) x ∂μ = μ.real (S ∩ E) := by
      intro X _ μ S E hEm
      rw [setIntegral_indicator hEm]
      simp
    have l2 : Q.real (h₀ ⁻¹' T ∩ D₀ ⁻¹' B) = P.real (F ⁻¹' T ∩ A ⁻¹' B) := by
      have h1 := congrArg (fun μ : Measure (Fld ⊤ × Window) => μ (T ×ˢ B)) hj₀
      simp only [Measure.map_apply hFA (hTm.prod hB),
        Measure.map_apply hhD (hTm.prod hB)] at h1
      exact congrArg ENNReal.toReal h1.symm
    rw [l1, hpT T hTm, key P _ _ (ha hB), hY₀, key Q _ _ (D0m hB), l2]
  have c1 : condExp (readSigma Q h₀) Q Y₀ =ᵐ[Q] fun x => p (L (h₀ x)) :=
    condExp_readSigma_of_comap h0m hY₀i hki (hpL.comp (comap_measurable h₀)) hT
  have c2 : condExp (readSigma Q (L ∘ h₀)) Q Y₀ =ᵐ[Q] fun x => p (L (h₀ x)) :=
    condExp_readSigma_of_comap (hLm.comp h0m) hY₀i hki
      (hpm.comp (comap_measurable (L ∘ h₀))) fun U hU => hT (L ⁻¹' U) (hLm hU)
  have r1 : readSigma Q h = readSigma Q h₀ := N21_1Pair.disk_readSigma_congr eh
  have r2 : readSigma Q (L ∘ h) = readSigma Q (L ∘ h₀) := by
    refine N21_1Pair.disk_readSigma_congr ?_
    filter_upwards [eh] with x hx
    change L (h x) = L (h₀ x)
    rw [hx]
  have eY : (D ⁻¹' B).indicator (1 : Ω₀ → ℝ) =ᵐ[Q] Y₀ := by
    filter_upwards [eD] with x hx
    have e : x ∈ D ⁻¹' B ↔ x ∈ D₀ ⁻¹' B := by
      change D x ∈ B ↔ D₀ x ∈ B
      rw [hx]
    by_cases h1 : x ∈ D ⁻¹' B
    · rw [hY₀, indicator_of_mem h1, indicator_of_mem (e.1 h1)]
    · rw [hY₀, indicator_of_notMem h1, indicator_of_notMem (fun h2 => h1 (e.2 h2))]
  rw [r1, r2]
  exact (condExp_congr_ae eY).trans (c1.trans (c2.symm.trans (condExp_congr_ae eY).symm))

end IGBlueprint.Lib.N25_3
