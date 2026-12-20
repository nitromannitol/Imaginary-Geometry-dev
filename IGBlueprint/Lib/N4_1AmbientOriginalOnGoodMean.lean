import IGBlueprint.Lib.N4_1AmbientTestedOriginalRead
import IGBlueprint.Lib.N4_1AmbientReferenceLimitRead
import IGBlueprint.Lib.OnGood

/-! The terminal tested mean of the original coupling retains its
actual stochastic-integral identity on a full-measure good subtype. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Ito N2_2Adapt N2_2Integrand
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {w : Word} {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

set_option maxHeartbeats 1000000 in
theorem ambient_original_onGood_mean (hC : SignedCoupling q w P F X B h)
    (r : RecordedDrive w X) {σ : Ω → ℝ≥0∞} (hσ : IsStoppingTime (driveInfo P w X r) σ)
    {G : Set Ω} (hG : MeasurableSet G) (hGa : ∀ᵐ ω ∂P,ω∈G)
    (hfin : ∀ ω : G, σ ω.1≠⊤) (hle : ∀ ω : G, σ ω.1≤(X ω.1).life)
    (hX : ∀ ω : G, (X ω.1).generated ∧ Continuous (X ω.1).W ∧ (X ω.1).W 0=0)
    (hBc : ∀ ω : G, Continuous (B · ω.1)) (ξ : HTest)
    {J : Ω → ℝ}
    (hJ : TendstoInMeasure P (predictableSum (fun ω t => against (chordPoisson (X ω).toDrive t) ξ) B σ) atTop J) :
    let P' := OnGood.onG P G
    let F' := usualAugmentation (OnGood.filt (usualAugmentation F P) G) P'
    let X' (ω : G) := X ω.1
    let B' (t : ℝ≥0) (ω : G) := B t ω.1
    let T (ω : G) := (σ ω.1).toNNReal
    (∀ t, Measurable[F' t] (drvW X' t)) →
    TendstoInMeasure P' (predSum (stoppedProcess B' (stopE T)) (ambientTestedPoisson (drvW X') T ξ)) atTop
      (fun ω => J ω.1) := by
  intro P' F' X' B' T hW
  letI := hC.1
  haveI : IsProbabilityMeasure P' := OnGood.isProbabilityMeasure_onG hG hGa
  let F₀ := OnGood.filt (usualAugmentation F P) G
  have hσF := isStoppingTime_filt hC r hσ
  have hσG := OnGood.isStoppingTime_filt (G:=G) hσF
  have hT₀ : IsStoppingTime F₀ (stopE T) := by
    have he : stopE T=fun ω : G => σ ω.1 := funext fun ω => ENNReal.coe_toNNReal (hfin ω)
    rw [he]
    exact hσG
  have hT : IsStoppingTime F' (stopE T) := fun t => Ito.le_usualAugmentation F₀ P' t _ (hT₀ t)
  have hB := Ito.isFilteredBrownianReal_usualAugmentation
    (OnGood.isFilteredBrownianReal_onG hG hGa (Ito.isFilteredBrownianReal_usualAugmentation hC.2.1.1.1))
  have hSq := ambient_continuous_brownian_sqMart hB hBc hT
  have hp := ambient_tested_poisson_data hW (fun ω => (hX ω).2.1) (fun ω => (hX ω).2.2)
    (fun ω => (hX ω).1.1) hT (fun ω => by rw [ENNReal.coe_toNNReal (hfin ω)]; exact hle ω) ξ
  let g (ω : G) := integrand P X ξ ω.1
  have hg := isIntegrand_coupling hC ξ
  have hg' : IsIntegrand F' g (greenCov (points hWin) ξ ξ) := by
    refine ⟨fun ω => hg.memLp ω.1,fun ω => hg.bound ω.1,fun n i => ?_⟩
    exact ((OnGood.measurable_filt (G:=G) (hg.adapted n i).measurable).mono
      (Ito.le_usualAugmentation F₀ P' _) le_rfl).stronglyMeasurable
  obtain ⟨I,hI,hIL,hIprob⟩ := exists_limit_predictableSum hC r hσ ξ
  have hIJ : I=ᵐ[P]J := tendstoInMeasure_ae_unique hIprob hJ
  have hSum : TendstoInMeasure P (predSum (stoppedProcess (noiseC P B) σ) (integrand P X ξ)) atTop I :=
    tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (fun n => (memLp_predSum hC hσF ξ n).aestronglyMeasurable) hI.aestronglyMeasurable hIL
  have hmap : P'.map Subtype.val=P := OnGood.map_val hG hGa
  have hSumG : TendstoInMeasure P'
      (fun n => predSum (stoppedProcess (noiseC P B) σ) (integrand P X ξ) n ∘ Subtype.val) atTop
      (I ∘ Subtype.val) := by
    apply (N21_2.tendstoInMeasure_map_iff_ae measurable_subtype_coe ?_ ?_).1
    · rw [hmap]
      exact hSum
    · rw [hmap]
      exact fun n => (memLp_predSum hC hσF ξ n).aemeasurable
    · rw [hmap]
      exact hI.aemeasurable
  have hcont : ∀ᵐ ω ∂P,ω∈contSet P B := ae_iff.2 (contSet_spec hC).2.1
  have hcont' : ∀ᵐ ω ∂P',ω.1∈contSet P B := (OnGood.ae_onG_iff hG hGa).2 hcont
  have hSumG' : TendstoInMeasure P' (predSum (stoppedProcess B' (stopE T)) g) atTop (I∘Subtype.val) := by
    apply hSumG.congr_left
    intro n
    filter_upwards [hcont'] with ω hω
    have he (t : ℝ≥0) : stoppedProcess (noiseC P B) σ t ω.1=stoppedProcess B' (stopE T) t ω := by
      simp only [stoppedProcess,noiseC,WholeField.noiseOn,hω,if_true,stopE,B',T,ENNReal.coe_toNNReal (hfin ω)]
    simp only [Function.comp_apply,predSum,elemSum,coef]
    simp only [he,g]
  obtain ⟨U,hU,_,hUlim⟩ := hSq.exists_limit_predSum hT.measurable' hp
  have hgood : ∀ᵐ ω ∂P,ω∈goodSet P X := ae_iff.2 (goodSet_spec hC).2.1
  have hgood' : ∀ᵐ ω ∂P',ω.1∈goodSet P X := (OnGood.ae_onG_iff hG hGa).2 hgood
  have hEq : ∀ᵐ ω ∂P', ∀ᵐ u ∂(volume.restrict (below (stopE T) ω∩Ioi 0)),
      ambientTestedPoisson (drvW X') T ξ ω u=g ω u := by
    filter_upwards [hgood'] with ω hω
    apply ae_restrict_of_forall_mem ((measurableSet_below _ _).inter measurableSet_Ioi)
    intro u hu
    have hu0 : 0≤u := (show 0<u from hu.2).le
    have hu1 : u<(T ω:ℝ) := (ENNReal.ofReal_lt_iff_lt_toReal hu0 ENNReal.coe_ne_top).1 hu.1
    have hTl : (T ω:ℝ≥0∞)≤(X' ω).life := by rw [show (T ω:ℝ≥0∞)=σ ω.1 from ENNReal.coe_toNNReal (hfin ω)]; exact hle ω
    rw [ambient_tested_poisson_read ω ξ hTl hu0 hu1,show g ω u=integrand P X ξ ω.1 u from rfl,
      against_chordPoisson_eq X (goodSet P X) hω hu0]
    rfl
  have hUI := ambient_integral_congr_below hSq hT.measurable' hp hg' hUlim hSumG' hEq
  have hIJ' : I∘Subtype.val=ᵐ[P']fun ω => J ω.1 := (OnGood.ae_onG_iff hG hGa).2 hIJ
  exact hUlim.congr_right (hUI.trans hIJ')

end IGBlueprint.Lib.N4_1
