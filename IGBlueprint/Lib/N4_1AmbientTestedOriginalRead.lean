import IGBlueprint.Lib.N4_1AmbientTestedPoisson
import IGBlueprint.Lib.N4_1AmbientIntegralCut
import IGBlueprint.Lib.N4_1AmbientBrownianStop

/-! The actual original conditional mean sum agrees with the closed-cut
tested Poisson integral, including the partially stopped last cell. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Integrand N2_2Ito N2_2Adapt
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {w : Word} {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}
    {σ : Ω → ℝ≥0}

theorem ambient_original_tested_cut_read
    (hC : SignedCoupling q w P F X B h) (hF : usualAugmentation F P=F)
    (hBc : ∀ ω, Continuous (B · ω)) (hσ : IsStoppingTime F (fun ω => (σ ω:ℝ≥0∞)))
    (hle : ∀ᵐ ω ∂P, (σ ω:ℝ≥0∞)≤(X ω).life) (φ : HTest)
    (hp : IsIntegrand F (ambientTestedPoisson (drvW X) σ φ) (greenCov (points hWin) φ φ))
    {J : Ω → ℝ}
    (hJ : TendstoInMeasure P (predictableSum (fun ω t => against (chordPoisson (X ω).toDrive t) φ) B
      (fun ω => (σ ω:ℝ≥0∞))) atTop J) :
    TendstoInMeasure P (predSum (stoppedProcess B (fun ω => (σ ω:ℝ≥0∞)))
      (ambientTestedPoisson (drvW X) σ φ)) atTop J := by
  letI : IsProbabilityMeasure P := hC.1
  let τ (ω : Ω) : ℝ≥0∞ := σ ω
  have hX := ambient_continuous_brownian_sqMart (evol hC).1 hBc hσ
  have hg := isIntegrand_coupling hC φ
  rw [show filt F P=F from hF] at hg
  have hGae : ∀ᵐ ω ∂P, ω∈goodSet P X∩contSet P B := by
    obtain ⟨_,hG0,_⟩ := goodSet_spec hC
    obtain ⟨_,hB0,_⟩ := contSet_spec hC
    rw [ae_iff]
    change P (goodSet P X∩contSet P B)ᶜ=0
    rw [compl_inter]
    exact measure_union_null hG0 hB0
  have hJ' : TendstoInMeasure P (predSum (stoppedProcess B τ) (integrand P X φ)) atTop J := by
    refine hJ.congr_left fun n => ?_
    filter_upwards [hGae] with ω hω
    rw [predictableSum_eq_predSum _ B (contSet P B) τ n hω.2]
    simp only [predSum,elemSum,coef]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    · unfold N2_2Avg.avgB
      congr 1
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu => ?_)
      have hle := N2_2Avg.grid_mono n (Nat.sub_le i 1)
      rw [uIoc_of_le hle] at hu
      have hu0 := (N2_2Avg.grid_nonneg n (i-1)).trans hu.1.le
      simp only [integrand,against_chordPoisson_eq X (goodSet P X) hω.1 hu0]
    · simp [stoppedProcess,WholeField.noiseOn,hω.2]
  obtain ⟨V,hV,hVL,hVp⟩ := hX.exists_limit_predSum hσ.measurable' hp
  have he : ∀ᵐ ω ∂P, ∀ᵐ u ∂(volume.restrict (below τ ω∩Ioi 0)),
      ambientTestedPoisson (drvW X) σ φ ω u=integrand P X φ ω u := by
    filter_upwards [hle,hGae] with ω hle hω
    apply ae_restrict_of_forall_mem ((measurableSet_below _ _).inter measurableSet_Ioi)
    intro u hu
    have hu0 : 0≤u := (show 0<u from hu.2).le
    have hu1 : u<(σ ω:ℝ) := (ENNReal.ofReal_lt_iff_lt_toReal hu0 ENNReal.coe_ne_top).1 hu.1
    rw [ambient_tested_poisson_read ω φ hle hu0 hu1,against_chordPoisson_eq X (goodSet P X) hω.1 hu0]
    rfl
  exact hVp.congr_right (ambient_integral_congr_below hX hσ.measurable' hp hg hVp hJ' he)

end IGBlueprint.Lib.N4_1
