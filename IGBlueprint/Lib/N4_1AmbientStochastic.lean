import IGBlueprint.Lib.N4_1AmbientFubini
import InteractingSLE.Spec.Restart.StoppedContBM
import InteractingSLE.Spec.Sec2.GirsanovDensity

/-! The bounded corrected Poisson integrand has a jointly measurable
Itô integral in the initial spatial point. Its spatially averaged
predictable sums converge to the averaged integral in probability. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open InteractingSLE.Girsanov

variable {Ω Z : Type} [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z]
  {P : Measure Ω} {Q : Measure Z} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {F : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}

/-- A jointly adapted bounded integrand on a buffered observation has a
joint L² stochastic integral. The pointwise integrals agree almost surely
for almost every spatial point, and the tested Riemann sums converge to
its integral. The spatial probability may be a normalized compact
restriction or a normalized absolute test weight. -/
theorem exists_ambient_stochastic_integral (hB : IsFilteredBrownianReal F B P)
    {θ : ℝ≥0 → Ω × Z → ℝ} {K : ℝ} (hθb : ∀ t p, |θ t p| ≤ K)
    (hθm : StronglyAdapted (WholeField.prodFiltration F (⊤ : Filtration ℝ≥0 mZ)) θ)
    (hslice : ∀ z, StronglyAdapted F (fun t ω => θ t (ω,z)))
    (hreg : IsRiemannRegular (P.prod Q) θ) (T : ℝ≥0) :
    ∃ J : Ω × Z → ℝ, Measurable J ∧ MemLp J 2 (P.prod Q) ∧
      (∀ᵐ z ∂Q, (fun ω => J (ω,z)) =ᵐ[P]
        stochIntegral P F B (fun t ω => θ t (ω,z)) T) ∧
      TendstoInMeasure P (fun n ω => ∫ z, riemannSum B (fun t ω => θ t (ω,z)) n T ω ∂Q)
        atTop (fun ω => ∫ z, J (ω,z) ∂Q) := by
  let G := WholeField.prodFiltration F (⊤ : Filtration ℝ≥0 mZ)
  let B' (t : ℝ≥0) (p : Ω × Z) := B t p.1
  have hB' : IsFilteredBrownianReal G B' (P.prod Q) :=
    Restart.StoppedCont.isFilteredBrownianReal_prod_fst (P₀ := Q) ⊤ hB
  have hpre := isFilteredPreBrownian_of_isFilteredBrownianReal hB'
  let J := stochIntegral (P.prod Q) G B' θ T
  have hJ := isRiemannLimit_stochIntegral hpre hθm hθb hreg T
  have hJm : Measurable J := (hJ.1.mono (G.le T)).measurable
  have hJL : MemLp J 2 (P.prod Q) := memLp_stochIntegral hpre hθm hθb hreg T
  refine ⟨J,hJm,hJL,?_,?_⟩
  · obtain ⟨s,hs,hlim⟩ := (tendstoInMeasure_riemannSum hpre hθm hθb hreg T).exists_seq_tendsto_ae
    have hswap := (Measure.measurePreserving_swap (μ := Q) (ν := P)).quasiMeasurePreserving
    have hpoint := Measure.ae_ae_of_ae_prod (hswap.ae hlim)
    have hreg' := Measure.ae_ae_of_ae_prod (hswap.ae hreg)
    filter_upwards [hpoint,hreg'] with z hz hr
    have hpre₀ := isFilteredPreBrownian_of_isFilteredBrownianReal hB
    have hbz : ∀ t ω, |θ t (ω,z)| ≤ K := fun t ω => hθb t (ω,z)
    have h1 := (tendstoInMeasure_riemannSum hpre₀ (hslice z) hbz hr T).comp hs.tendsto_atTop
    have h2 : TendstoInMeasure P (fun n => riemannSum B (fun t ω => θ t (ω,z)) (s n) T) atTop
        (fun ω => J (ω,z)) := tendstoInMeasure_of_tendsto_ae
      (fun n => (memLp_riemannSum hpre₀ (hslice z) hbz (s n) T).aestronglyMeasurable) hz
    exact tendstoInMeasure_ae_unique h2 h1
  · let R (n : ℕ) := riemannSum B' θ n T
    have hR (n : ℕ) : MemLp (R n) 2 (P.prod Q) := memLp_riemannSum hpre hθm hθb n T
    have hintR (n : ℕ) : Integrable (R n) (P.prod Q) := (hR n).integrable one_le_two
    have hintJ : Integrable J (P.prod Q) := hJL.integrable one_le_two
    have h1 : Tendsto (fun n => eLpNorm (R n-J) 1 (P.prod Q)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hJ.2 (fun _ => bot_le) ?_
      exact fun n => eLpNorm_le_eLpNorm_of_exponent_le one_le_two ((hR n).sub hJL).aestronglyMeasurable
    have h2 : Tendsto (fun n => ∫ p, ‖R n p - J p‖ ∂P.prod Q) atTop (𝓝 0) := by
      have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
      simp only [Function.comp_def,ENNReal.toReal_zero] at h
      refine h.congr fun n => ?_
      rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm ((hintR n).sub hintJ),
        ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)]
      rfl
    have hlim := ambient_fubini_product_L1 hintR hintJ h2
    exact hlim

end IGBlueprint.Lib.N4_1
