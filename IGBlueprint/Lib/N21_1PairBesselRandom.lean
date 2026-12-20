import IGBlueprint.Lib.N21_1PairBessel

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.N21_1Pair

open InteractingSLE.Bessel RadTransfer QuantumZipper.RS

/-- Random-start Bessel existence in the original filtered Brownian space.
The joint event is measurable, and the shifted regularized driver keeps the
canonical candidate adapted. -/
theorem exists_adapted_random_bessel {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {c : ℝ} (hc : 0 < c)
    {Z : Ω → ℝ} (hZm : Measurable[F 0] Z) (hZ : ∀ ω, 0 ≤ Z ω)
    (hnull : ∀ A : Set Ω, MeasurableSet A → P A = 0 → MeasurableSet[F 0] A)
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredBrownianReal F B P)
    (hBc : ∀ ω, Continuous (B · ω)) (hB₀ : ∀ ω, B 0 ω = 0) :
    ∃ X : ℝ≥0 → Ω → ℝ, (∀ t, Measurable[F t] (X t)) ∧
      (∀ ω, Continuous (X · ω)) ∧ (∀ ω t, 0 ≤ X t ω) ∧
      (∀ ω, X 0 ω = Z ω) ∧ ∀ᵐ ω ∂P, IsBesselPath c (Z ω) (fun t => B t ω) (fun t => X t ω) := by
  classical
  obtain ⟨H,hHm,hBH,heB,hI⟩ := independent_initial_brownian_sample hZm hB hBc hB₀
  have hZm' : Measurable Z := hZm.mono (F.le 0) le_rfl
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hZm'.aemeasurable hHm.aemeasurable).1 hI
  have hEvent := measurableSet_canonicalBesselEvent hc
  have hZ' : ∀ᵐ z ∂P.map Z, 0 ≤ z :=
    (ae_map_iff hZm'.aemeasurable (measurableSet_Ici : MeasurableSet (Ici (0 : ℝ)))).2 (ae_of_all _ hZ)
  let E := (fun ω => (Z ω,H ω)) ⁻¹' canonicalBesselEvent c
  have hEm : MeasurableSet E := (hZm'.prodMk hHm) hEvent
  have hEa : ∀ᵐ ω ∂P, ω ∈ E := by
    apply (ae_map_iff (hZm'.prodMk hHm).aemeasurable hEvent).1
    change ∀ᵐ p ∂P.map (fun ω => (Z ω,H ω)), p ∈ canonicalBesselEvent c
    rw [hprod, Measure.ae_prod_mem_iff_ae_ae_mem hEvent]
    exact hZ'.mono fun z hz => ae_canonicalBesselEvent hc hz hBH
  have hE0 : MeasurableSet[F 0] E := by
    simpa only [compl_compl] using (hnull Eᶜ hEm.compl (ae_iff.1 hEa)).compl
  let B' (t : ℝ≥0) (ω : Ω) := B t ω + Z ω
  have hB'm (t : ℝ≥0) : Measurable[F t] (B' t) :=
    (hB.2.1 t).add (hZm.mono (F.mono zero_le) le_rfl)
  have hB'c (ω : Ω) : Continuous (B' · ω) := (hBc ω).add continuous_const
  let X (t : ℝ≥0) (ω : Ω) := if ω ∈ E then besselSampleLimit c t (Z ω,H ω) else Z ω
  have hpath (t : ℝ≥0) (ω : Ω) : besselSampleLimit c t (Z ω,H ω) = besselProc c 0 B' t ω := by
    unfold besselSampleLimit besselProc
    have he : realPath besselSampleNoise (Z ω,H ω) = realPath B' ω := by
      funext u
      change canonBM0 u.toNNReal (H ω)+Z ω = B u.toNNReal ω+Z ω
      rw [heB]
    rw [he]
  have hXm (t : ℝ≥0) : Measurable[F t] (X t) := by
    have heq : X t = fun ω => if ω ∈ E then besselProc c 0 B' t ω else Z ω := by
      funext ω
      simp only [X,hpath]
    rw [heq]
    exact Measurable.ite (F.mono zero_le E hE0) (besselProc_measurable F hB'm hB'c hc t)
      (hZm.mono (F.mono zero_le) le_rfl)
  have hXgood (ω : Ω) (hω : ω ∈ E) : IsBesselPath c (Z ω) (fun t => B t ω) (fun t => X t ω) := by
    have hh := besselPath_of_canonicalBesselEvent hc hω
    have h1 : (fun t => canonBM0 t (H ω)) = fun t => B t ω := funext (heB ω)
    have h2 : (fun t => besselSampleLimit c t (Z ω,H ω)) = fun t => X t ω := by
      funext t; simp only [X,hω,if_true]
    rwa [h1,h2] at hh
  refine ⟨X,hXm,fun ω => ?_,fun ω t => ?_,fun ω => ?_,hEa.mono hXgood⟩
  · by_cases hω : ω ∈ E
    · exact (hXgood ω hω).1
    · simp only [X,hω,if_false]; exact continuous_const
  · by_cases hω : ω ∈ E
    · exact (hXgood ω hω).2.1 t
    · simpa only [X,hω,if_false] using hZ ω
  · by_cases hω : ω ∈ E
    · have hh := (hXgood ω hω).2.2.2.2 0
      simpa only [hB₀,add_zero,NNReal.coe_zero,intervalIntegral.integral_same] using hh
    · simp only [X,hω,if_false]

end IGBlueprint.Lib.N21_1Pair
