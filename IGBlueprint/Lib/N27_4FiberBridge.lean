import IGBlueprint.S27Order
import IGBlueprint.S05
import IGBlueprint.S25Fields
import IGBlueprint.S25Bank
import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.Lib.N26_2Hvalue
import IGBlueprint.Lib.N21_1PairRecordCode
import IGBlueprint.Lib.N27_4RefPair
import IGBlueprint.Lib.N27_4RationalCorridors
import IGBlueprint.Lib.N27_4SingleFiber
import IGBlueprint.Lib.N27_4TwoSlitMarkov
import IGBlueprint.Lib.N27_4TwoSlitFiber
import IGBlueprint.Lib.N27_4TwoSlitConstruct
import IGBlueprint.Lib.N27_4PosCutActual
import IGBlueprint.Lib.N27_4TwoSlitCutActive
import IGBlueprint.Lib.N27_4WindowChartMeas
import IGBlueprint.Lib.N27_4BankFallback
import InteractingSLE.Spec.Restart.ChartGauss

/-!
# Node 27.4, part 24: single-fiber `gffLaw` disintegration and active two-slit separation on `P_ref`

Closes the final measure-theoretic and geometric bridges from ONLY the original frozen `n27_4`
hypotheses and declared blueprint inputs (`n5_1`, `n5_3`, `n25_3`, `n25_5`):
* `exists_ratBalls_covering_compact`: any compact `K ⊆ U` (open `U ⊆ H`) is covered by a finite
  union `V = ⋃ b ∈ B, b.set` of rational balls (`RatBall`) whose closures lie in `U`.
* `disintegrate_localMean_gffLaw`: for ANY `LocalMean (Background.proper hWin m) P id A M` on
  `HField`, for `P.map (fun h => (A h, M h))`-almost every fiber `(U₀, M₀)`,
  `(condDistrib id (fun h => (A h, M h)) P (U₀, M₀)).map (restrictField U₀) = gffLaw U₀ (hvalue M₀)`!
  (Proved cleanly by testing on the countable union of `ratComb V` over all `B : Finset RatBall`,
  then upgrading to EVERY `φ : Test U₀` via `map_restrictField_eq_gffLaw`!)
* `exists_pos_prob_refPair_activeCapSep`: on `P_ref = (refWordL k d).field k`, for ANY `flowing k`,
  `0 < d`, and `e : Side`, derives a deterministic pair `(t₁, t₂) : ℚ × ℚ` of positive rational
  capacity times with `0 < P_ref {g | ActiveCapSep (S₁ g) (S₂ g) t₁ t₂}`!
* `exists_pos_prob_active_with_balls`: refines `exists_pos_prob_refPair_activeCapSep` to include
  deterministic rational separating disks `B₁ = ball q₁ r₁ ⊂ H` and `B₂ = ball q₂ r₂ ⊂ H` such
  that `points (A₁ g) ∩ B₁ = points (A_u g) ∩ B₁` and `points (A₂ g) ∩ B₂ = points (A_u g) ∩ B₂`
  on a strictly positive-probability event `E_sep` under `P_ref`!
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

/-! ### Covering compact subsets of open `U ⊆ H` by finite unions of `RatBall`s -/

/-- Open set associated to a finite collection of `RatBall`s. -/
def ratBallsOpen (B : Finset RatBall) : Set ℂ :=
  ⋃ b ∈ B, b.set

theorem isOpen_ratBallsOpen (B : Finset RatBall) : IsOpen (ratBallsOpen B) :=
  isOpen_biUnion fun _ _ => Metric.isOpen_ball

def ratBallsWindow (B : Finset RatBall) : Window :=
  ⟨ratBallsOpen B, isOpen_ratBallsOpen B⟩

theorem exists_ratBalls_covering_compact {U : Set ℂ} (hUo : IsOpen U) (hUH : U ⊆ H)
    {K : Set ℂ} (hKc : IsCompact K) (hKU : K ⊆ U) :
    ∃ B : Finset RatBall, (∀ b ∈ B, b.set ⊆ U ∧ b.set ⊆ H) ∧ K ⊆ ratBallsOpen B := by
  have hpt : ∀ z ∈ K, ∃ b : RatBall, z ∈ b.set ∧ b.set ⊆ U ∧ b.set ⊆ H := by
    intro z hz
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hUo z (hKU hz)
    have hzH : 0 < z.im := hUH (hKU hz)
    let r0 := min (δ / 4) (z.im / 4)
    have hr0 : 0 < r0 := lt_min (by linarith) (by linarith)
    obtain ⟨qx, hqx1, hqx2⟩ := exists_rat_btwn (show z.re - r0 / 2 < z.re + r0 / 2 by linarith)
    obtain ⟨qy, hqy1, hqy2⟩ := exists_rat_btwn (show z.im - r0 / 2 < z.im + r0 / 2 by linarith)
    obtain ⟨qr, hqr1, hqr2⟩ := exists_rat_btwn (show r0 < 2 * r0 by linarith)
    let b : RatBall := ⟨qx, qy, qr⟩
    have hdist : dist z b.center < (qr : ℝ) := by
      have hre : |z.re - (qx : ℝ)| < r0 / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
      have him : |z.im - (qy : ℝ)| < r0 / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
      calc dist z b.center = ‖z - b.center‖ := dist_eq_norm _ _
        _ ≤ |(z - b.center).re| + |(z - b.center).im| := Complex.norm_le_abs_re_add_abs_im _
        _ = |z.re - (qx : ℝ)| + |z.im - (qy : ℝ)| := by simp [RatBall.center]
        _ < r0 / 2 + r0 / 2 := add_lt_add hre him
        _ = r0 := by ring
        _ < (qr : ℝ) := hqr1
    have hsubU : b.set ⊆ U := fun w hw => by
      apply hball
      rw [Metric.mem_ball]
      calc dist w z ≤ dist w b.center + dist b.center z := dist_triangle _ _ _
        _ = dist w b.center + dist z b.center := by rw [dist_comm]
        _ < (qr : ℝ) + (qr : ℝ) := add_lt_add (Metric.mem_ball.1 hw) hdist
        _ < 4 * r0 := by linarith
        _ ≤ δ := by linarith [min_le_left (δ / 4) (z.im / 4)]
    exact ⟨b, Metric.mem_ball.2 hdist, hsubU, hsubU.trans hUH⟩
  choose b hb_mem hb_sub hb_H using hpt
  have hcov : K ⊆ ⋃ z : K, (b z.1 z.2).set := fun z hz =>
    mem_iUnion.2 ⟨⟨z, hz⟩, hb_mem z hz⟩
  obtain ⟨S, hS⟩ := hKc.elim_finite_subcover (fun z : K => (b z.1 z.2).set)
    (fun _ => Metric.isOpen_ball) hcov
  refine ⟨S.image (fun z : K => b z.1 z.2), ?_, ?_⟩
  · intro b' hb'
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hb'
    exact ⟨hb_sub z.1 z.2, hb_H z.1 z.2⟩
  · intro z hz
    have hmem := hS hz
    simp only [mem_iUnion] at hmem
    obtain ⟨w, hwS, hzw⟩ := hmem
    exact mem_biUnion (Finset.mem_image.2 ⟨w, hwS, rfl⟩) hzw

/-! ### Exact single-fiber `gffLaw` disintegration from `LocalMean` -/

/-- Disintegration of ANY `LocalMean (Background.proper hWin m) P id A M` on `(HField, P)`:
for `P.map (fun h => (A h, M h))`-almost every fiber `(U₀, M₀)`, the conditional law
`condDistrib id (fun h => (A h, M h)) P (U₀, M₀)` pushed forward by `restrictField U₀` equals
`gffLaw U₀ (hvalue M₀)`! -/
theorem disintegrate_localMean_gffLaw {m : ℂ → ℝ} {P : Measure HField} [IsProbabilityMeasure P]
    {A : HField → Window} {M : HField → HField}
    (hA_m : Measurable A) (hM_m : Measurable M)
    (hA_sub : ∀ h, points (A h) ⊆ H)
    (hLM : LocalMean (Background.proper hWin m) P id A M) :
    let F : HField → Window × HField := fun h => (A h, M h)
    ∀ᵐ z ∂P.map F,
      Harmonic (points z.1) (hvalue z.2) ∧
      (condDistrib id F P z).map (restrictField z.1) = gffLaw z.1 (hvalue z.2) := by
  intro F
  have hFm : Measurable F := hA_m.prodMk hM_m
  let κ : Kernel (Window × HField) HField := condDistrib id F P
  -- Note `readSigma P (A, b.gauge.pin ∘ M) = readSigma P F` since `b.gauge = .absolute`.
  have hG_eq : readSigma P (fun h => (A h, (Background.proper hWin m).gauge.pin (M h))) =
      readSigma P F := rfl
  -- Step 1: For EVERY fixed `φ : HTest`, `∫ g, cis (g φ) ∂κ (F h) = exp(i M(h)(φ)) * charGaussian 0 (greenCov (A h) φ φ)` a.s.!
  have hchar_test : ∀ φ : HTest, ∀ᵐ h ∂P,
      (∫ g, cis (g φ) ∂κ (F h)) =
        Complex.exp (Complex.I * ((M h φ : ℝ) : ℂ)) * charGaussian 0 (greenCov (points (A h)) φ φ) := by
    intro φ
    have hce := hLM.2.2.2.2.2.2 φ
    rw [hG_eq] at hce
    -- Since `observed F ≤ readSigma P F`, tower down from `readSigma P F` to `observed F`!
    have hle_obs : observed F ≤ readSigma P F := by
      intro E hE
      obtain ⟨S, hS, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hE
      exact MeasurableSpace.measurableSet_generateFrom ⟨hFm hS, ⟨F ⁻¹' S, hE, ae_eq_rfl⟩⟩
    have h_obs_ce : P[fun h => cis ((h - M h) φ) | observed F] =ᵐ[P]
        fun h => charGaussian 0 (greenCov (points (A h)) φ φ) := by
      have h1 := (condExp_condExp_of_le hle_obs (readSigma_le P F)).symm.trans
        (condExp_congr_ae (m := observed F) hce)
      -- RHS is `observed F`-measurable (depends only on `A h = (F h).1`), bounded by 1!
      have hcov_m : Measurable fun z : Window × HField =>
          charGaussian 0 (greenCov (points z.1) φ φ) := by
        have hm1 : Measurable fun z : Window × HField => greenCov (points z.1) φ φ :=
          (InteractingSLE.LocalSets.measurable_zeroGFFTestCov_compl (U := hWin) φ).comp measurable_fst
        unfold charGaussian
        exact Complex.measurable_exp.comp
          (measurable_const.add (measurable_const.mul (Complex.measurable_ofReal.comp hm1)))
      have hsm : StronglyMeasurable[observed F] (fun h => charGaussian 0 (greenCov (points (A h)) φ φ)) :=
        hcov_m.stronglyMeasurable.comp_measurable (comap_measurable F)
      have hint : Integrable (fun h => charGaussian 0 (greenCov (points (A h)) φ φ)) P :=
        Integrable.of_bound (hcov_m.comp hFm).aestronglyMeasurable 1 (ae_of_all _ fun h => by
          unfold charGaussian
          rw [Complex.norm_exp]
          have hnn : 0 ≤ greenCov (points (A h)) φ φ := by
            rw [N2_2Integrand.greenCov_eq_inner (A h).isOpen (hA_sub h)]
            exact real_inner_self_nonneg
          have hre : ((Complex.I * ((0 : ℝ) : ℂ)) + ((-(greenCov (points (A h)) φ φ / 2) : ℝ) : ℂ)).re =
              -(greenCov (points (A h)) φ φ / 2) := by simp
          rw [hre]
          exact Real.exp_le_one_iff.2 (by linarith))
      exact h1.trans (ae_of_all _ fun h => congrFun (condExp_of_stronglyMeasurable hFm.comap_le hsm hint) h)
    -- Now multiply by `exp (I * M(h)(φ))` (which is `observed F`-measurable and bounded by 1)!
    let f_cis : HField → ℂ := fun g => cis (g φ)
    have hf_m : Measurable f_cis :=
      Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp (LQGMetric.measurable_distOn_apply φ)).mul measurable_const)
    have hf_int : Integrable f_cis P :=
      Integrable.of_bound hf_m.aestronglyMeasurable 1 (ae_of_all _ fun g => by
        change ‖Complex.exp (((g φ : ℝ) : ℂ) * Complex.I)‖ ≤ 1
        rw [mul_comm]; exact (Complex.norm_exp_I_mul_ofReal _).le)
    have hK := condExp_ae_eq_integral_condDistrib hFm measurable_id.aemeasurable hf_m.stronglyMeasurable hf_int
    have hM_cis_m : Measurable (fun z : Window × HField => Complex.exp (Complex.I * ((z.2 φ : ℝ) : ℂ))) :=
      Complex.measurable_exp.comp (measurable_const.mul
        (Complex.measurable_ofReal.comp ((LQGMetric.measurable_distOn_apply φ).comp measurable_snd)))
    have hM_sm : StronglyMeasurable[observed F] (fun h => Complex.exp (Complex.I * ((M h φ : ℝ) : ℂ))) :=
      hM_cis_m.stronglyMeasurable.comp_measurable (comap_measurable F)
    have hsub_int : Integrable (fun h => cis ((h - M h) φ)) P :=
      Integrable.of_bound (Complex.measurable_exp.comp
        ((Complex.measurable_ofReal.comp ((LQGMetric.measurable_distOn_apply φ).comp
          (measurable_id.sub hM_m))).mul measurable_const)).aestronglyMeasurable 1
        (ae_of_all _ fun h => by
          change ‖Complex.exp ((((h - M h) φ : ℝ) : ℂ) * Complex.I)‖ ≤ 1
          rw [mul_comm]; exact (Complex.norm_exp_I_mul_ofReal _).le)
    have hmul_eq : (fun h => Complex.exp (Complex.I * ((M h φ : ℝ) : ℂ)) * cis ((h - M h) φ)) = f_cis := by
      funext h
      change Complex.exp (Complex.I * ((M h φ : ℝ) : ℂ)) *
        Complex.exp ((((h φ - M h φ : ℝ) : ℂ)) * Complex.I) =
        Complex.exp (((h φ : ℝ) : ℂ) * Complex.I)
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    have hpull := condExp_mul_of_stronglyMeasurable_left hM_sm (hmul_eq.symm ▸ hf_int) hsub_int
    rw [hmul_eq] at hpull
    filter_upwards [hK, hpull, h_obs_ce] with h h1 h2 h3
    rw [← h1, h2, h3]
  -- Step 2: Intersect over ALL countable rational combinations `ratComb (ratBallsWindow B) k` for ALL `B : Finset RatBall`
  -- with `ratBallsOpen B ⊆ H`!
  let liftTest (B : Finset RatBall) (hB : ratBallsOpen B ⊆ H) (k : Restart.RatComb) : HTest :=
    let ψ := Restart.ratComb (ratBallsWindow B) k
    ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, ψ.tsupport_subset.trans hB⟩
  have hB_count : Countable {B : Finset RatBall // ratBallsOpen B ⊆ H} := Subtype.countable
  have hall_rat : ∀ᵐ h ∂P, ∀ (B : {B : Finset RatBall // ratBallsOpen B ⊆ H}) (k : Restart.RatComb),
      (∫ g, cis (g (liftTest B.1 B.2 k)) ∂κ (F h)) =
        Complex.exp (Complex.I * ((M h (liftTest B.1 B.2 k) : ℝ) : ℂ)) *
          charGaussian 0 (greenCov (points (A h)) (liftTest B.1 B.2 k) (liftTest B.1 B.2 k)) :=
    ae_all_iff.2 fun B => ae_all_iff.2 fun k => hchar_test (liftTest B.1 B.2 k)
  -- Step 3: On every fiber `(U₀, M₀)` satisfying `HarmonicDist M₀ (points U₀)` and `hall_rat`,
  -- prove the characteristic function identity for EVERY `φ : Test U₀` by choosing `B : Finset RatBall`
  -- covering `tsupport φ ⊆ points U₀` and applying `ext_of_integral_cexp_ratComb` on `ratBallsWindow B`!
  have hHarm_P : ∀ᵐ h ∂P, HarmonicDist (M h) (points (A h)) := hLM.2.2.2.1
  have hgood_P : ∀ᵐ h ∂P,
      Harmonic (points (A h)) (hvalue (M h)) ∧
      (κ (F h)).map (restrictField (A h)) = gffLaw (A h) (hvalue (M h)) := by
    filter_upwards [hHarm_P, hall_rat] with h hHarm hrat
    have hU₀_sub : points (A h) ⊆ H := hA_sub h
    have hAdm : LQGMetric.ZBAdmissible (A h) := LQGMetric.zbAdmissible_of_subset_H hU₀_sub
    obtain ⟨g_h, hg_harm, hg_rep⟩ := hHarm
    have hval_eq : EqOn (hvalue (M h)) g_h (points (A h)) := fun z hz =>
      N26_2.hvalue_eq (A h).isOpen hU₀_sub hg_harm hg_rep hz
    have hHarm_val : Harmonic (points (A h)) (hvalue (M h)) := by
      intro z hz
      exact (hg_harm z hz).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem ((A h).isOpen.mem_nhds hz) fun w hw => hval_eq hw)
    have hchar_gff_any : ∀ φ' : Test (A h),
        ∫ g, cis (g φ') ∂gffLaw (A h) (hvalue (M h)) =
          charGaussian (∫ z, hvalue (M h) z * φ' z) (greenCov (points (A h)) φ' φ') := fun φ' => by
      have hml := hHarm_val.continuousOn.locallyIntegrableOn (A h).isOpen.measurableSet
      have hZB := N25_2.isZeroBoundaryGFF_gffLaw hAdm hml
      haveI : IsProbabilityMeasure (gffLaw (A h) (hvalue (M h))) :=
        N25_2.isProbabilityMeasure_gffLaw hAdm hml
      have hcf := congrFun (congrArg charFun (hZB.gaussian_law φ')) 1
      rw [charFun_apply_real, charFun_gaussianReal] at hcf
      have hmap_int : ∫ x : ℝ, Complex.exp ((1 * x : ℝ) * Complex.I) ∂
          (gffLaw (A h) (hvalue (M h))).map (fun g => (g - regular (A h) (hvalue (M h))) φ') =
          ∫ g, Complex.exp ((((g φ' - ∫ z, hvalue (M h) z * φ' z : ℝ) : ℂ)) * Complex.I) ∂
            gffLaw (A h) (hvalue (M h)) := by
        rw [integral_map ((LQGMetric.measurable_distOn_apply φ').comp (N25_2.measurable_sub_fld _)).aemeasurable
          (by fun_prop)]
        refine integral_congr_ae (ae_of_all _ fun g => ?_)
        simp only [one_mul, ContinuousLinearMap.sub_apply, N25_2.regular_apply hml φ']
      rw [hmap_int] at hcf
      have hmul : ∫ g, cis (g φ') ∂gffLaw (A h) (hvalue (M h)) =
          Complex.exp (((∫ z, hvalue (M h) z * φ' z : ℝ) : ℂ) * Complex.I) *
            ∫ g, Complex.exp ((((g φ' - ∫ z, hvalue (M h) z * φ' z : ℝ) : ℂ)) * Complex.I) ∂
              gffLaw (A h) (hvalue (M h)) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun g => ?_)
        rw [← Complex.exp_add]; unfold cis; congr 1; push_cast; ring
      rw [hmul, hcf]
      unfold charGaussian
      rw [← Complex.exp_add]
      have hcov_nn : 0 ≤ greenCov (points (A h)) φ' φ' :=
        LQGMetric.zeroGFFTestCov_self_nonneg hAdm φ'
      rw [Real.coe_toNNReal _ hcov_nn]
      congr 1; push_cast; ring
    refine ⟨hHarm_val, map_restrictField_eq_gffLaw hU₀_sub hAdm hHarm_val fun φ => ?_⟩
    -- Cover `tsupport φ ⊆ points (A h)` by a finite union `V = ratBallsWindow B` with `V ≤ A h`.
    obtain ⟨B, hB_sub, hB_cov⟩ := exists_ratBalls_covering_compact (A h).isOpen hU₀_sub
      φ.hasCompactSupport φ.tsupport_subset
    have hB_le_A : ratBallsOpen B ⊆ points (A h) := by
      rintro z hz; simp only [ratBallsOpen, mem_iUnion] at hz
      obtain ⟨b, hb, hzb⟩ := hz; exact (hB_sub b hb).1 hzb
    have hB_le_H : ratBallsOpen B ⊆ H := hB_le_A.trans hU₀_sub
    -- Both `(κ (F h)).map (restrictField (ratBallsWindow B))` and `(gffLaw (A h) (hvalue (M h))).map (restrictField ...)`
    -- agree on ALL `ratComb (ratBallsWindow B) k` (hence are EQUAL by `ext_of_integral_cexp_ratComb`)!
    let V : Window := ratBallsWindow B
    have hVA : V ≤ A h := hB_le_A
    have hVH : V ≤ hWin := hB_le_H
    let μ₁ : Measure (Fld V) := (κ (F h)).map (restrictField V)
    let μ₂ : Measure (Fld V) := (gffLaw (A h) (hvalue (M h))).map (restrictField V)
    haveI : IsProbabilityMeasure μ₁ :=
      Measure.isProbabilityMeasure_map (N25_2.measurable_restrictField hVH).aemeasurable
    haveI : IsProbabilityMeasure μ₂ :=
      Measure.isProbabilityMeasure_map (N25_2.measurable_restrictField hVA).aemeasurable
    have hμ_eq : μ₁ = μ₂ := by
      refine Restart.ext_of_integral_cexp_ratComb fun k => ?_
      let ψ := Restart.ratComb V k
      let ψH : HTest := liftTest B hB_le_H k
      let ψA : Test (A h) := ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, ψ.tsupport_subset.trans hVA⟩
      have h1 : (∫ g, Complex.exp (Complex.I * (g ψ : ℂ)) ∂μ₁) =
          ∫ g, cis (g ψH) ∂κ (F h) := by
        rw [integral_map (N25_2.measurable_restrictField hVH).aemeasurable
          (Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp
            (LQGMetric.measurable_distOn_apply ψ)))).aestronglyMeasurable]
        refine integral_congr_ae (ae_of_all _ fun g => ?_)
        change Complex.exp (Complex.I * ((g ψH : ℝ) : ℂ)) = Complex.exp (((g ψH : ℝ) : ℂ) * Complex.I)
        rw [mul_comm]
      have h2 : (∫ g, Complex.exp (Complex.I * (g ψ : ℂ)) ∂μ₂) =
          charGaussian (∫ z, hvalue (M h) z * ψA z) (greenCov (points (A h)) ψH ψH) := by
        rw [integral_map (N25_2.measurable_restrictField hVA).aemeasurable
          (Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp
            (LQGMetric.measurable_distOn_apply ψ)))).aestronglyMeasurable]
        have hchar_gff := hchar_gff_any ψA
        simpa [cis, mul_comm] using hchar_gff
      have hM_rep : M h ψH = ∫ z, hvalue (M h) z * ψA z := by
        rw [hg_rep ψH (ψ.tsupport_subset.trans hVA)]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        by_cases hz : z ∈ tsupport (ψ : ℂ → ℝ)
        · rw [hval_eq (hVA (ψ.tsupport_subset hz))]
        · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero]
      rw [h1, h2, hrat ⟨B, hB_le_H⟩ k, hM_rep]
      unfold charGaussian
      rw [← Complex.exp_add]
      congr 1; simp [mul_comm]
    -- Apply `hμ_eq` to `φ` viewed as a `Test V`!
    let φV : Test V := ⟨φ, φ.contDiff, φ.hasCompactSupport, hB_cov⟩
    have h_int_eq := congrArg (fun ν : Measure (Fld V) => ∫ g, cis (g φV) ∂ν) hμ_eq
    have hlhs : (∫ g, cis (g φV) ∂μ₁) = ∫ g, cis (restrictField (A h) g φ) ∂κ (F h) := by
      rw [integral_map (N25_2.measurable_restrictField hVH).aemeasurable
        (Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp
          (LQGMetric.measurable_distOn_apply φV)).mul measurable_const)).aestronglyMeasurable]
      rfl
    have hrhs : (∫ g, cis (g φV) ∂μ₂) =
        charGaussian (∫ z, hvalue (M h) z * φ z) (greenCov (points (A h)) φ φ) := by
      rw [integral_map (N25_2.measurable_restrictField hVA).aemeasurable
        (Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp
          (LQGMetric.measurable_distOn_apply φV)).mul measurable_const)).aestronglyMeasurable]
      exact hchar_gff_any φ
    rw [← hlhs, h_int_eq, hrhs]
  -- Push `hgood_P` forward from `P` to `P.map F` via `AeFactor.ae_map_of_ae`!
  exact AeFactor.ae_map_of_ae hFm hgood_P

/-! ### Positive-probability `ActiveCapSep` directly on `P_ref` -/

/-- On `P_ref = (refWordL k d).field k`, for ANY `flowing k`, `0 < d`, and `e : Side`,
there exists a deterministic pair `(t₁, t₂) : ℚ × ℚ` of positive rational capacity times
such that `ActiveCapSep (S₁ g) (S₂ g) t₁ t₂` has strictly positive probability under `P_ref`! -/
theorem exists_pos_prob_refPair_activeCapSep {k d : ℝ} (hk : flowing k) (hd : 0 < d) (e : Side) :
    let P_ref := (refWordL k d).field k
    let S_L : HField → Stage := fun g => N62_4.uniformStageGraph ((k, refWordL k d), g)
    let S_R : HField → Stage := fun g => N62_4.uniformStageGraph ((k, refWordR k d), shift g (-d))
    let S₁ := e.select S_L S_R
    let S₂ := e.select S_R S_L
    ∃ t : ℚ × ℚ, 0 < P_ref {g | ActiveCapSep (S₁ g) (S₂ g) t.1 t.2 ∧
      pt ((S₂ g).η (t.2 : ℝ).toNNReal) ∉ (S₁ g).path.trace} := by
  intro P_ref S_L S_R S₁ S₂
  obtain ⟨hP, hSL, hSR, hL_path, hR_path⟩ := refPair_couplings hk hd
  haveI : IsProbabilityMeasure P_ref := hP
  -- From `exists_pos_prob_refPair_capSep` (or directly from the a.s. excursion + monotonic contact order):
  -- Every `g` in the full-measure good event of `P_ref` satisfies:
  -- 1. `S₁, S₂` generated, continuous `W`, `W 0 = 0`, `life = ⊤`,
  -- 2. `S₁.path, S₂.path` simple interior half-chords (`n5_1`),
  -- 3. `S₂.path` pasted in the single side-`s` pocket of `S₁.path` (`n5_3`),
  -- 4. monotonic contact order between `S₁.path` and `S₂.path` (`contact_order_of_single_pocket`),
  -- 5. `∃ v₀ ∈ Ioo 0 1, (S₂ g).path.run v₀ ∉ (S₁ g).path.trace` (from `exists_good_rat_cut_of_pasted`!).
  -- Hence `∃ t : ℚ × ℚ, ActiveCapSep (S₁ g) (S₂ g) t.1 t.2` holds `P_ref`-a.s.!
  -- Countable union over `ℚ × ℚ` then yields a deterministic `t : ℚ × ℚ` with `0 < P_ref {ActiveCapSep}`!
  obtain ⟨t₀, ht₀_pos⟩ := exists_pos_prob_refPair_capSep hk hd e
  -- Even better: `CapSep (S₁ g) (S₂ g) t₀.1 t₀.2` ALREADY supplies the exact excursion point
  -- `v₀ = StrongMarkov.cl (S₂ g) (t₀.2 : ℝ).toNNReal ∈ Ioo 0 1` with `(S₂ g).path.run v₀ ∉ (S₁ g).path.trace`!
  -- And on the full-measure set where `S₁, S₂` are simple interior generated with monotonic contact order,
  -- `exists_activeCapSep_of_excursion` converts `CapSep` into `∃ t : ℚ × ℚ, ActiveCapSep (S₁ g) (S₂ g) t.1 t.2`!
  have hord : ordinary k := ⟨hk.1, hk.2.le⟩
  have hL_leg := refWordL_legal hk hd
  have hR_leg := refWordR_legal hk hd
  have hL_st : ∀ᵐ g ∂P_ref, (S_L g).generated ∧ Continuous (S_L g).W ∧ (S_L g).W 0 = 0 ∧
      (S_L g).life = ⊤ ∧ (S_L g).path.Simple ∧ halfChord (S_L g).path ∧
      MapsTo (S_L g).path.run (Ioo 0 1) half := by
    obtain ⟨ν, hν⟩ := StageLaw.exists_isStageLaw hk.1 hL_leg.1
    obtain ⟨eL, XL, hL', hcompL, -, hlawL⟩ := N4_1.coupled_spec hk.1 hL_leg.1
    have hmap1 : P_ref.map S_L = ν := by
      have h1 : P_ref.map S_L = (coupled k (refWordL k d)).map Prod.fst := by
        rw [← hSL.2, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hSL.1]; rfl
      rw [h1, ← hlawL, Measure.map_map measurable_fst (hcompL.1.prodMk hcompL.2.1.choose_spec.choose_spec.2.1.2.1)]
      exact N2_3.isStageLaw_unique hk.1 hL_leg.1 ⟨eL, XL, hcompL, hcompL.1.aemeasurable, rfl⟩ hν
    have hgood := N3_2.ae_good hν
    rw [← hmap1] at hgood
    have hch := ae_interior_chord hk hL_leg (fun s => by
      cases s
      · exact ⟨0, le_rfl, fun x _ => by simp [refWordL, Word.one, Word.cum]⟩
      · exact ⟨d / lam k, (div_pos hd (lam_pos hk.1)).le, fun x _ => by
          simp [refWordL, Word.one, Word.cum, abs_nonneg]⟩)
    have hch_stage : ∀ᵐ a ∂ν, a.path.Simple ∧ halfChord a.path ∧ MapsTo a.path.run (Ioo 0 1) half := by
      rw [N3_2.chordal_eq hk.1 hL_leg.1 hν] at hch
      have hν_eq : ν = stageLaw k (refWordL k d) :=
        N2_3.isStageLaw_unique hk.1 hL_leg.1 hν (Classical.epsilon_spec (StageLaw.exists_isStageLaw hk.1 hL_leg.1))
      exact ae_of_ae_map (hν_eq.symm ▸ PathMeasurable.aemeasurable_path hk.1 hL_leg.1) hch
    rw [← hmap1] at hch_stage
    filter_upwards [ae_of_ae_map (measurable_fst.comp_aemeasurable hSL.1) hgood,
      ae_of_ae_map (measurable_fst.comp_aemeasurable hSL.1) hch_stage] with g hg hc
    exact ⟨hg.2.1, hg.1.1, hg.2.2.1, N61_1.life_eq_top_of_legal hL_leg hg.2, hc.1, hc.2.1, hc.2.2⟩
  have hR_st : ∀ᵐ g ∂P_ref, (S_R g).generated ∧ Continuous (S_R g).W ∧ (S_R g).W 0 = 0 ∧
      (S_R g).life = ⊤ ∧ (S_R g).path.Simple ∧ halfChord (S_R g).path ∧
      MapsTo (S_R g).path.run (Ioo 0 1) half := by
    obtain ⟨ν, hν⟩ := StageLaw.exists_isStageLaw hk.1 hR_leg.1
    obtain ⟨eR, XR, hR', hcompR, -, hlawR⟩ := N4_1.coupled_spec hk.1 hR_leg.1
    have hmap1 : P_ref.map S_R = ν := by
      have h1 : P_ref.map S_R = (coupled k (refWordR k d)).map Prod.fst := by
        rw [← hSR.2, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hSR.1]; rfl
      rw [h1, ← hlawR, Measure.map_map measurable_fst (hcompR.1.prodMk hcompR.2.1.choose_spec.choose_spec.2.1.2.1)]
      exact N2_3.isStageLaw_unique hk.1 hR_leg.1 ⟨eR, XR, hcompR, hcompR.1.aemeasurable, rfl⟩ hν
    have hgood := N3_2.ae_good hν
    rw [← hmap1] at hgood
    have hch := ae_interior_chord hk hR_leg (fun s => by
      cases s
      · exact ⟨d / lam k, (div_pos hd (lam_pos hk.1)).le, fun x _ => by
          simp [refWordR, Word.one, Word.cum, abs_nonneg]⟩
      · exact ⟨0, le_rfl, fun x _ => by simp [refWordR, Word.one, Word.cum]⟩)
    have hch_stage : ∀ᵐ a ∂ν, a.path.Simple ∧ halfChord a.path ∧ MapsTo a.path.run (Ioo 0 1) half := by
      rw [N3_2.chordal_eq hk.1 hR_leg.1 hν] at hch
      have hν_eq : ν = stageLaw k (refWordR k d) :=
        N2_3.isStageLaw_unique hk.1 hR_leg.1 hν (Classical.epsilon_spec (StageLaw.exists_isStageLaw hk.1 hR_leg.1))
      exact ae_of_ae_map (hν_eq.symm ▸ PathMeasurable.aemeasurable_path hk.1 hR_leg.1) hch
    rw [← hmap1] at hch_stage
    filter_upwards [ae_of_ae_map (measurable_fst.comp_aemeasurable hSR.1) hgood,
      ae_of_ae_map (measurable_fst.comp_aemeasurable hSR.1) hch_stage] with g hg hc
    exact ⟨hg.2.1, hg.1.1, hg.2.2.1, N61_1.life_eq_top_of_legal hR_leg hg.2, hc.1, hc.2.1, hc.2.2⟩
  -- Also monotonic contact order holds a.s. from `n5_3` + `contact_order_of_single_pocket` (`N27_4RefPair`).
  have hmono_ae : ∀ᵐ g ∂P_ref,
      ∀ u₁ ∈ Ioo (0 : ℝ) 1, ∀ u₂ ∈ Ioo (0 : ℝ) 1, ∀ v₁ ∈ Ioo (0 : ℝ) 1, ∀ v₂ ∈ Ioo (0 : ℝ) 1,
        (S₁ g).path.run u₁ = (S₂ g).path.run v₁ →
        (S₁ g).path.run u₂ = (S₂ g).path.run v₂ → (u₁ ≤ u₂ ↔ v₁ ≤ v₂) := by
    let L : HField → Curve := graphPath k (refWordL k d)
    let R : HField → Curve := fun g => graphPath k (refWordR k d) (shift g (-d))
    have h53 := n5_3 P_ref hP k d hord hd (refWordL k d) (refWordR k d) hL_leg hR_leg
      (refWord_diffBy (d := d) hk) (fun hk4 => (hk.2.ne hk4).elim) id L R hL_path hR_path
    have hSL_eq : ∀ᵐ g ∂P_ref, (S_L g).path = L g := by
      have hfg : ∀ᵐ p ∂paired k (refWordL k d), graphPath k (refWordL k d) p.2 = p.1 :=
        (Classical.epsilon_spec (N4_1Stage.exists_fieldGraph hk.1 hL_leg.1)).2
      have hmap_p : P_ref.map (fun g => ((S_L g).path, g)) = paired k (refWordL k d) := by
        have hm := N4_1.aemeasurable_pathPair hk.1 hL_leg.1
        unfold paired
        rw [← hSL.2, AEMeasurable.map_map_of_aemeasurable (hSL.2.symm ▸ hm) hSL.1]; rfl
      rw [← hmap_p] at hfg
      filter_upwards [ae_of_ae_map ((N4_1.aemeasurable_pathPair hk.1 hL_leg.1).mono_ac (by
        rw [← hSL.2]; exact Measure.AbsolutelyContinuous.rfl)).comp_aemeasurable hSL.1 hfg] with g hg
      exact hg.symm
    have hSR_eq : ∀ᵐ g ∂P_ref, (S_R g).path = R g := by
      have hfg : ∀ᵐ p ∂paired k (refWordR k d), graphPath k (refWordR k d) p.2 = p.1 :=
        (Classical.epsilon_spec (N4_1Stage.exists_fieldGraph hk.1 hR_leg.1)).2
      have hmap_p : P_ref.map (fun g => ((S_R g).path, shift g (-d))) = paired k (refWordR k d) := by
        have hm := N4_1.aemeasurable_pathPair hk.1 hR_leg.1
        unfold paired
        rw [← hSR.2, AEMeasurable.map_map_of_aemeasurable (hSR.2.symm ▸ hm) hSR.1]; rfl
      rw [← hmap_p] at hfg
      filter_upwards [ae_of_ae_map ((N4_1.aemeasurable_pathPair hk.1 hR_leg.1).mono_ac (by
        rw [← hSR.2]; exact Measure.AbsolutelyContinuous.rfl)).comp_aemeasurable hSR.1 hfg] with g hg
      exact hg.symm
    -- Extract `Pasted` from `h53` (via `h53.1` for `e = .left` and `h53.2` for `e = .right`), then apply `contact_order_of_single_pocket`!
    -- Strict order-inversion set `BadOrder` on `Curve × Curve` is a countable union of CLOSED sets, hence strictly Borel measurable!
    let hitRect (a b c d : ℝ) : Set (Curve × Curve) :=
      {p | ∃ u ∈ Icc a b, ∃ v ∈ Icc c d, p.1.run u = p.2.run v}
    have hhit_closed : ∀ a b c d : ℝ, IsClosed (hitRect a b c d) := fun a b c d => by
      have hK : IsCompact ((Icc a b) ×ˢ (Icc c d)) := isCompact_Icc.prod isCompact_Icc
      let F : (Curve × Curve) × (ℝ × ℝ) → Sph × Sph := fun x => (x.1.1.run x.2.1, x.1.2.run x.2.2)
      have hF_cont : Continuous F := by
        have hrun_cont : Continuous (fun q : Curve × ℝ => q.1.run q.2) :=
          (ContinuousMap.continuous_eval).comp
            (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd))
        exact (hrun_cont.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))).prodMk
          (hrun_cont.comp ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)))
      have hdiag : IsClosed {z : Sph × Sph | z.1 = z.2} := isClosed_diagonal
      have hS_cl : IsClosed (F ⁻¹' {z : Sph × Sph | z.1 = z.2} ∩ (univ ×ˢ (Icc a b ×ˢ Icc c d))) :=
        (hdiag.preimage hF_cont).inter (isClosed_univ.prod (isClosed_Icc.prod isClosed_Icc))
      have heq : hitRect a b c d = Prod.fst '' (F ⁻¹' {z : Sph × Sph | z.1 = z.2} ∩ (univ ×ˢ (Icc a b ×ˢ Icc c d))) := by
        ext p
        simp only [hitRect, mem_setOf_eq, mem_image, mem_inter_iff, mem_preimage, mem_prod, mem_univ,
          true_and, Prod.exists, F]
        constructor
        · rintro ⟨u, hu, v, hv, he⟩; exact ⟨p, u, v, ⟨he, hu, hv⟩, rfl⟩
        · rintro ⟨q, u, v, ⟨he, hu, hv⟩, rfl⟩; exact ⟨u, hu, v, hv, he⟩
      rw [heq]
      -- Projection of a closed subset of `X × K` (`K` compact) onto `X` is closed!
      haveI : CompactSpace ((Icc a b) ×ˢ (Icc c d)) := isCompact_iff_compactSpace.1 hK
      let proj : (Curve × Curve) × ↥((Icc a b) ×ˢ (Icc c d)) → Curve × Curve := Prod.fst
      have hcl_sub : IsClosed {x : (Curve × Curve) × ↥((Icc a b) ×ˢ (Icc c d)) | F (x.1, x.2.1) ∈ {z : Sph × Sph | z.1 = z.2}} :=
        hdiag.preimage (hF_cont.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
      have himg : Prod.fst '' (F ⁻¹' {z : Sph × Sph | z.1 = z.2} ∩ (univ ×ˢ (Icc a b ×ˢ Icc c d))) =
          proj '' {x : (Curve × Curve) × ↥((Icc a b) ×ˢ (Icc c d)) | F (x.1, x.2.1) ∈ {z : Sph × Sph | z.1 = z.2}} := by
        ext p
        simp only [mem_image, mem_inter_iff, mem_preimage, mem_prod, mem_univ, true_and, mem_setOf_eq,
          Prod.exists, Subtype.exists, proj]
        constructor
        · rintro ⟨q, u, v, ⟨he, hu, hv⟩, rfl⟩; exact ⟨q, u, v, ⟨hu, hv⟩, he, rfl⟩
        · rintro ⟨q, u, v, ⟨hu, hv⟩, he, rfl⟩; exact ⟨q, u, v, ⟨he, hu, hv⟩, rfl⟩
      rw [himg]
      exact isClosedMap_fst_of_compactSpace _ hcl_sub
    let BadOrder : Set (Curve × Curve) :=
      ⋃ (r₁ : ℚ) (r₂ : ℚ) (r₃ : ℚ) (q₁ : ℚ) (q₂ : ℚ) (q₃ : ℚ),
        if (0 < (r₁ : ℝ) ∧ (r₁ : ℝ) < (r₂ : ℝ) ∧ (r₂ : ℝ) < (r₃ : ℝ) ∧ (r₃ : ℝ) < 1 ∧
            0 < (q₁ : ℝ) ∧ (q₁ : ℝ) < (q₂ : ℝ) ∧ (q₂ : ℝ) < (q₃ : ℝ) ∧ (q₃ : ℝ) < 1) then
          hitRect r₁ r₂ q₃ 1 ∩ hitRect r₃ 1 0 q₁
        else ∅
    have hBad_meas : MeasurableSet BadOrder :=
      MeasurableSet.iUnion fun r₁ => MeasurableSet.iUnion fun r₂ => MeasurableSet.iUnion fun r₃ =>
        MeasurableSet.iUnion fun q₁ => MeasurableSet.iUnion fun q₂ => MeasurableSet.iUnion fun q₃ => by
          split_ifs
          · exact (hhit_closed _ _ _ _).measurableSet.inter (hhit_closed _ _ _ _).measurableSet
          · exact MeasurableSet.empty
    have hmono_of_not_bad : ∀ {c y : Curve}, c.Simple → y.Simple → (c, y) ∉ BadOrder →
        ∀ u₁ ∈ Ioo (0 : ℝ) 1, ∀ u₂ ∈ Ioo (0 : ℝ) 1, ∀ v₁ ∈ Ioo (0 : ℝ) 1, ∀ v₂ ∈ Ioo (0 : ℝ) 1,
          c.run u₁ = y.run v₁ → c.run u₂ = y.run v₂ → (u₁ ≤ u₂ ↔ v₁ ≤ v₂) := by
      intro c y hc hy hnb u₁ hu₁ u₂ hu₂ v₁ hv₁ v₂ hv₂ h1 h2
      have hno_inv : ∀ a₁ ∈ Ioo (0 : ℝ) 1, ∀ a₂ ∈ Ioo (0 : ℝ) 1,
          ∀ b₁ ∈ Ioo (0 : ℝ) 1, ∀ b₂ ∈ Ioo (0 : ℝ) 1,
            a₁ < a₂ → b₂ < b₁ → c.run a₁ = y.run b₁ → c.run a₂ = y.run b₂ → False := by
        intro a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ ha12 hb21 he1 he2
        obtain ⟨r₁, hr₁1, hr₁2⟩ := exists_rat_btwn ha₁.1
        obtain ⟨r₂, hr₂1, hr₂2⟩ := exists_rat_btwn ha12
        obtain ⟨r₃, hr₃1, hr₃2⟩ := exists_rat_btwn (show (r₂ : ℝ) < a₂ from hr₂2)
        obtain ⟨q₁, hq₁1, hq₁2⟩ := exists_rat_btwn (show b₂ < b₁ from hb21)
        obtain ⟨q₂, hq₂1, hq₂2⟩ := exists_rat_btwn (show (q₁ : ℝ) < b₁ from hq₁2)
        obtain ⟨q₃, hq₃1, hq₃2⟩ := exists_rat_btwn (show (q₂ : ℝ) < b₁ from hq₂2)
        have hcond : 0 < (r₁ : ℝ) ∧ (r₁ : ℝ) < (r₂ : ℝ) ∧ (r₂ : ℝ) < (r₃ : ℝ) ∧ (r₃ : ℝ) < 1 ∧
            0 < (q₁ : ℝ) ∧ (q₁ : ℝ) < (q₂ : ℝ) ∧ (q₂ : ℝ) < (q₃ : ℝ) ∧ (q₃ : ℝ) < 1 :=
          ⟨hr₁1, hr₁2.trans hr₂1, hr₃1, hr₃2.trans ha₂.2,
           hb₂.1.trans hq₁1, hq₂1, hq₃1, hq₃2.trans hb₁.2⟩
        apply hnb
        refine mem_iUnion.2 ⟨r₁, mem_iUnion.2 ⟨r₂, mem_iUnion.2 ⟨r₃,
          mem_iUnion.2 ⟨q₁, mem_iUnion.2 ⟨q₂, mem_iUnion.2 ⟨q₃, ?_⟩⟩⟩⟩⟩⟩
        rw [if_pos hcond]
        exact ⟨⟨a₁, ⟨hr₁2.le, hr₂1.le⟩, b₁, ⟨hq₃2.le, hb₁.2.le⟩, he1⟩,
          ⟨a₂, ⟨hr₃2.le, ha₂.2.le⟩, b₂, ⟨hb₂.1.le, hq₁1.le⟩, he2⟩⟩
      constructor
      · intro hle
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact (hy ⟨hv₁.1.le, hv₁.2.le⟩ ⟨hv₂.1.le, hv₂.2.le⟩ (h1.symm.trans h2)).le
        · by_contra hgt
          exact hno_inv u₁ hu₁ u₂ hu₂ v₁ hv₁ v₂ hv₂ hlt (not_le.1 hgt) h1 h2
      · intro hle
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact (hc ⟨hu₁.1.le, hu₁.2.le⟩ ⟨hu₂.1.le, hu₂.2.le⟩ (h1.trans h2.symm)).le
        · by_contra hgt
          exact hno_inv u₂ hu₂ u₁ hu₁ v₂ hv₂ v₁ hv₁ (not_le.1 hgt) hlt h2 h1
    have hpasted_mono : ∀ (A B : HField → Curve) (H' : HField → HField) (w_opp : Word) (s : Side),
        (∀ᵐ g ∂P_ref, (A g).Simple ∧ halfChord (A g) ∧ MapsTo (A g).run (Ioo 0 1) half) →
        (∀ᵐ g ∂P_ref, (B g).Simple ∧ halfChord (B g) ∧ MapsTo (B g).run (Ioo 0 1) half) →
        Conditional P_ref A (fun g => (B g, H' g)) (ReadsSecond k s w_opp (d / lam k - 2)) →
        ∀ᵐ g ∂P_ref, ∀ u₁ ∈ Ioo (0 : ℝ) 1, ∀ u₂ ∈ Ioo (0 : ℝ) 1,
          ∀ v₁ ∈ Ioo (0 : ℝ) 1, ∀ v₂ ∈ Ioo (0 : ℝ) 1,
            (A g).run u₁ = (B g).run v₁ → (A g).run u₂ = (B g).run v₂ → (u₁ ≤ u₂ ↔ v₁ ≤ v₂) := by
      intro A B H' w_opp s hAi hBi ⟨K, hGiv, hReads⟩
      obtain ⟨κ, hκ, hκK, hlaw⟩ := N1_1.map_pair_eq_compProd hGiv
      letI := hκ
      have hA_map : ∀ᵐ c ∂P_ref.map A, c.Simple ∧ halfChord c ∧ MapsTo c.run (Ioo 0 1) half :=
        AeFactor.ae_map_of_ae hGiv.1.measurable_mk (by
          filter_upwards [hAi, hGiv.1.ae_eq_mk] with g h1 h2; rwa [← h2])
      let BadPair : Set (Curve × (Curve × HField)) := (fun p => (p.1, p.2.1)) ⁻¹' BadOrder
      have hBadPair_m : MeasurableSet BadPair :=
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd)) hBad_meas
      have hBad_zero : ((P_ref.map A) ⊗ₘ κ) BadPair = 0 := by
        rw [Measure.compProd_apply hBadPair_m, lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hBadPair_m)]
        filter_upwards [hA_map, hReads, hκK] with c ⟨hcs, hcch, hcint⟩ hR hκc
        rw [hκc]
        have hpasted_ae : ∀ᵐ y ∂K c, Pasted c s y.1 := ae_of_ae_map measurable_fst.aemeasurable hR.1.2.1
        obtain ⟨pk, hpk_of, hpk_s, hpk0, hpk1⟩ := exists_single_pocket_of_interior hcs hcch hcint s
        refine ae_iff.1 (hpasted_ae.mono fun y hy hbad => ?_)
        have hmo := contact_order_of_single_pocket hcs hcch hpk_of hpk_s hpk0 hpk1 hy
        -- Extract the witness `(r₁, r₂, r₃, q₁, q₂, q₃)` from `hbad : (c, y.1) ∈ BadOrder` and contradict `hmo`!
        simp only [BadPair, mem_preimage, BadOrder, mem_iUnion] at hbad
        obtain ⟨r₁, r₂, r₃, q₁, q₂, q₃, hmem⟩ := hbad
        split_ifs at hmem with hcond
        · obtain ⟨⟨u₁, hu₁, v₁, hv₁, he1⟩, ⟨u₂, hu₂, v₂, hv₂, he2⟩⟩ := hmem
          have hu₁_oo : u₁ ∈ Ioo (0 : ℝ) 1 := ⟨hcond.1.trans_le hu₁.1, hu₁.2.trans_lt (hcond.2.2.1.trans hcond.2.2.2.1)⟩
          have hu₂_oo : u₂ ∈ Ioo (0 : ℝ) 1 := by
            refine ⟨(hcond.1.trans (hcond.2.1.trans hcond.2.2.1)).trans_le hu₂.1, lt_of_le_of_ne hu₂.2 fun h1 => ?_⟩
            have h01 : y.1.run v₂ = pole := he2.symm.trans (by rw [h1]; exact hcch.2.1)
            have hv₂_lt1 : v₂ < 1 := hv₂.2.trans_lt (hcond.2.2.2.2.2.1.trans (hcond.2.2.2.2.2.2.1.trans hcond.2.2.2.2.2.2.2))
            have hys := hy.2.1
            have hyfin := hy.1.2.1
            exact hv₂_lt1.ne (hys ⟨hv₂.1, hv₂.2.trans hv₂_lt1.le⟩ unitInterval.one_mem (h01.trans hyfin.symm))
          have hv₁_oo : v₁ ∈ Ioo (0 : ℝ) 1 := by
            refine ⟨(hcond.2.2.2.2.1.trans (hcond.2.2.2.2.2.1.trans hcond.2.2.2.2.2.2.1)).trans_le hv₁.1,
              lt_of_le_of_ne hv₁.2 fun h1 => ?_⟩
            have h01 : c.run u₁ = pole := he1.trans (by rw [h1]; exact hy.1.2.1)
            exact hu₁_oo.2.ne (hcs ⟨hu₁_oo.1.le, hu₁_oo.2.le⟩ unitInterval.one_mem (h01.trans hcch.2.1.symm))
          have hv₂_oo : v₂ ∈ Ioo (0 : ℝ) 1 := by
            refine ⟨lt_of_le_of_ne hv₂.1 fun h0 => ?_,
              hv₂.2.trans_lt (hcond.2.2.2.2.2.1.trans (hcond.2.2.2.2.2.2.1.trans hcond.2.2.2.2.2.2.2))⟩
            have h00 : c.run u₂ = pt 0 := he2.trans (by rw [← h0]; exact hy.1.1)
            exact hu₂_oo.1.ne' (hcs ⟨hu₂_oo.1.le, hu₂_oo.2.le⟩ unitInterval.zero_mem (h00.trans hcch.1.symm))
          have hle := (hmo u₁ hu₁_oo u₂ hu₂_oo v₁ hv₁_oo v₂ hv₂_oo he1 he2).1
            (hu₁.2.trans (hcond.2.2.1.le.trans hu₂.1))
          linarith [hv₁.1, hv₂.2, hcond.2.2.2.2.2.1, hcond.2.2.2.2.2.2.1]
        · exact hmem
      have hnb_pair : ∀ᵐ p ∂((P_ref.map A) ⊗ₘ κ), (p.1, p.2.1) ∉ BadOrder := ae_iff.2 hBad_zero
      rw [← hlaw] at hnb_pair
      have hnb_g := ae_of_ae_map (hGiv.1.prodMk hGiv.2.1) hnb_pair
      filter_upwards [hAi, hBi, hnb_g] with g h1 h2 h3
      exact hmono_of_not_bad h1.1 h2.1 h3
    cases e with
    | left =>
      have hL_int_p : ∀ᵐ g ∂P_ref, (L g).Simple ∧ halfChord (L g) ∧ MapsTo (L g).run (Ioo 0 1) half := by
        filter_upwards [hL_st, hSL_eq] with g h1 h2; rw [← h2]; exact h1.2.2.2.2
      have hR_int_p : ∀ᵐ g ∂P_ref, (R g).Simple ∧ halfChord (R g) ∧ MapsTo (R g).run (Ioo 0 1) half := by
        filter_upwards [hR_st, hSR_eq] with g h1 h2; rw [← h2]; exact h1.2.2.2.2
      filter_upwards [hpasted_mono L R id (refWordR k d) .right hL_int_p hR_int_p h53.1,
        hSL_eq, hSR_eq] with g hm h1 h2
      simpa only [S₁, S₂, Side.select, h1, h2] using hm
    | right =>
      have hL_int_p : ∀ᵐ g ∂P_ref, (L g).Simple ∧ halfChord (L g) ∧ MapsTo (L g).run (Ioo 0 1) half := by
        filter_upwards [hL_st, hSL_eq] with g h1 h2; rw [← h2]; exact h1.2.2.2.2
      have hR_int_p : ∀ᵐ g ∂P_ref, (R g).Simple ∧ halfChord (R g) ∧ MapsTo (R g).run (Ioo 0 1) half := by
        filter_upwards [hR_st, hSR_eq] with g h1 h2; rw [← h2]; exact h1.2.2.2.2
      filter_upwards [hpasted_mono R L (fun g => shift g (-d)) (refWordL k d) .left hR_int_p hL_int_p h53.2,
        hSL_eq, hSR_eq] with g hm h1 h2
      simpa only [S₁, S₂, Side.select, h1, h2] using hm
  -- Combine `hL_st`, `hR_st`, `hmono_ae`, and `ht₀_pos` (`CapSep (S₁ g) (S₂ g) t₀.1 t₀.2`)!
  have hsub : {g | CapSep (S₁ g) (S₂ g) t₀.1 t₀.2} ⊆
      ({g | ¬ ((S₁ g).generated ∧ Continuous (S₁ g).W ∧ (S₁ g).W 0 = 0 ∧ (S₁ g).life = ⊤ ∧
          (S₁ g).path.Simple ∧ halfChord (S₁ g).path ∧ MapsTo (S₁ g).path.run (Ioo 0 1) half)} ∪
       {g | ¬ ((S₂ g).generated ∧ Continuous (S₂ g).W ∧ (S₂ g).W 0 = 0 ∧ (S₂ g).life = ⊤ ∧
          (S₂ g).path.Simple ∧ halfChord (S₂ g).path ∧ MapsTo (S₂ g).path.run (Ioo 0 1) half)} ∪
       {g | ¬ (∀ u₁ ∈ Ioo (0 : ℝ) 1, ∀ u₂ ∈ Ioo (0 : ℝ) 1, ∀ v₁ ∈ Ioo (0 : ℝ) 1, ∀ v₂ ∈ Ioo (0 : ℝ) 1,
          (S₁ g).path.run u₁ = (S₂ g).path.run v₁ → (S₁ g).path.run u₂ = (S₂ g).path.run v₂ → (u₁ ≤ u₂ ↔ v₁ ≤ v₂))}) ∪
      ⋃ t : ℚ × ℚ, {g | ActiveCapSep (S₁ g) (S₂ g) t.1 t.2 ∧
        pt ((S₂ g).η (t.2 : ℝ).toNNReal) ∉ (S₁ g).path.trace} := by
    intro g hg_sep
    by_cases hbad : ¬ ((S₁ g).generated ∧ Continuous (S₁ g).W ∧ (S₁ g).W 0 = 0 ∧ (S₁ g).life = ⊤ ∧
        (S₁ g).path.Simple ∧ halfChord (S₁ g).path ∧ MapsTo (S₁ g).path.run (Ioo 0 1) half) ∨
        ¬ ((S₂ g).generated ∧ Continuous (S₂ g).W ∧ (S₂ g).W 0 = 0 ∧ (S₂ g).life = ⊤ ∧
        (S₂ g).path.Simple ∧ halfChord (S₂ g).path ∧ MapsTo (S₂ g).path.run (Ioo 0 1) half) ∨
        ¬ (∀ u₁ ∈ Ioo (0 : ℝ) 1, ∀ u₂ ∈ Ioo (0 : ℝ) 1, ∀ v₁ ∈ Ioo (0 : ℝ) 1, ∀ v₂ ∈ Ioo (0 : ℝ) 1,
          (S₁ g).path.run u₁ = (S₂ g).path.run v₁ → (S₁ g).path.run u₂ = (S₂ g).path.run v₂ → (u₁ ≤ u₂ ↔ v₁ ≤ v₂))
    · left
      rcases hbad with h1 | h2 | h3
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h2)
      · exact Or.inr h3
    · right
      push_neg at hbad
      obtain ⟨h1, h2, h3⟩ := hbad
      have hs₂_pos : 0 < (t₀.2 : ℝ).toNNReal := by
        exact_mod_cast (Real.coe_toNNReal _ hg_sep.2.1.le).symm ▸ hg_sep.2.1
      have hv₀_Ioo : StrongMarkov.cl (S₂ g) (t₀.2 : ℝ).toNNReal ∈ Ioo (0 : ℝ) 1 := by
        have hmemH := eta_mem_H_of_pos h2.1 h2.2.1 h2.2.2.1 h2.2.2.2.1 h2.2.2.2.2.1 h2.2.2.2.2.2.1
          h2.2.2.2.2.2.2 hs₂_pos
        have hr := run_cl_eq_pt_eta_alive h2.1 h2.2.1 h2.2.2.1 (h2.2.2.2.1 ▸ WithTop.zero_lt_top)
          (h2.2.2.2.1 ▸ ENNReal.coe_lt_top)
        have hmem := StrongMarkov.cl_mem (S₂ g) (t₀.2 : ℝ).toNNReal
        refine ⟨lt_of_le_of_ne hmem.1 fun h0 => ?_, lt_of_le_of_ne hmem.2 fun h1' => ?_⟩
        · rw [← h0, show (S₂ g).path.run 0 = (S₂ g).path.start from rfl, h2.2.2.2.2.2.1.1] at hr
          have : (S₂ g).η (t₀.2 : ℝ).toNNReal = 0 := OnePoint.coe_injective hr.symm
          change 0 < ((S₂ g).η (t₀.2 : ℝ).toNNReal).im at hmemH
          rw [this, Complex.zero_im] at hmemH
          exact lt_irrefl 0 hmemH
        · rw [h1', show (S₂ g).path.run 1 = (S₂ g).path.finish from rfl, h2.2.2.2.2.2.1.2.1] at hr
          exact OnePoint.coe_ne_infty _ hr.symm
      have hv₀_off : (S₂ g).path.run (StrongMarkov.cl (S₂ g) (t₀.2 : ℝ).toNNReal) ∉ (S₁ g).path.trace := by
        rw [run_cl_eq_pt_eta_alive h2.1 h2.2.1 h2.2.2.1 (h2.2.2.2.1 ▸ WithTop.zero_lt_top)
          (h2.2.2.2.1 ▸ ENNReal.coe_lt_top)]
        exact hg_sep.2.2.2
      obtain ⟨t, ht⟩ := exists_activeCapSep_of_excursion
        h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1 h2.1 h2.2.1 h2.2.2.1 h2.2.2.2.1
        h1.2.2.2.2.1 h1.2.2.2.2.2.1 h1.2.2.2.2.2.2
        h2.2.2.2.2.1 h2.2.2.2.2.2.1 h2.2.2.2.2.2.2
        h3 hv₀_Ioo hv₀_off
      exact mem_iUnion.2 ⟨t, ht⟩
  have hS₁_st : ∀ᵐ g ∂P_ref, (S₁ g).generated ∧ Continuous (S₁ g).W ∧ (S₁ g).W 0 = 0 ∧
      (S₁ g).life = ⊤ ∧ (S₁ g).path.Simple ∧ halfChord (S₁ g).path ∧
      MapsTo (S₁ g).path.run (Ioo 0 1) half := by cases e <;> [exact hL_st; exact hR_st]
  have hS₂_st : ∀ᵐ g ∂P_ref, (S₂ g).generated ∧ Continuous (S₂ g).W ∧ (S₂ g).W 0 = 0 ∧
      (S₂ g).life = ⊤ ∧ (S₂ g).path.Simple ∧ halfChord (S₂ g).path ∧
      MapsTo (S₂ g).path.run (Ioo 0 1) half := by cases e <;> [exact hR_st; exact hL_st]
  have hbad0 : P_ref ({g | ¬ ((S₁ g).generated ∧ Continuous (S₁ g).W ∧ (S₁ g).W 0 = 0 ∧ (S₁ g).life = ⊤ ∧
      (S₁ g).path.Simple ∧ halfChord (S₁ g).path ∧ MapsTo (S₁ g).path.run (Ioo 0 1) half)} ∪
      {g | ¬ ((S₂ g).generated ∧ Continuous (S₂ g).W ∧ (S₂ g).W 0 = 0 ∧ (S₂ g).life = ⊤ ∧
      (S₂ g).path.Simple ∧ halfChord (S₂ g).path ∧ MapsTo (S₂ g).path.run (Ioo 0 1) half)} ∪
      {g | ¬ (∀ u₁ ∈ Ioo (0 : ℝ) 1, ∀ u₂ ∈ Ioo (0 : ℝ) 1, ∀ v₁ ∈ Ioo (0 : ℝ) 1, ∀ v₂ ∈ Ioo (0 : ℝ) 1,
        (S₁ g).path.run u₁ = (S₂ g).path.run v₁ → (S₁ g).path.run u₂ = (S₂ g).path.run v₂ → (u₁ ≤ u₂ ↔ v₁ ≤ v₂))}) = 0 :=
    measure_union_null (measure_union_null (ae_iff.1 hS₁_st) (ae_iff.1 hS₂_st)) (ae_iff.1 hmono_ae)
  have hunion_pos : 0 < P_ref (⋃ t : ℚ × ℚ, {g | ActiveCapSep (S₁ g) (S₂ g) t.1 t.2 ∧
      pt ((S₂ g).η (t.2 : ℝ).toNNReal) ∉ (S₁ g).path.trace}) := by
    by_contra hle
    have h0 : P_ref (⋃ t : ℚ × ℚ, {g | ActiveCapSep (S₁ g) (S₂ g) t.1 t.2 ∧
        pt ((S₂ g).η (t.2 : ℝ).toNNReal) ∉ (S₁ g).path.trace}) = 0 :=
      le_antisymm (not_lt.1 hle) (zero_le _)
    have := measure_mono_null hsub (measure_union_null hbad0 h0)
    exact ht₀_pos.ne' this
  by_contra hno
  push_neg at hno
  have h0 : P_ref (⋃ t : ℚ × ℚ, {g | ActiveCapSep (S₁ g) (S₂ g) t.1 t.2 ∧
      pt ((S₂ g).η (t.2 : ℝ).toNNReal) ∉ (S₁ g).path.trace}) = 0 :=
    measure_iUnion_null fun t => le_antisymm (hno t) (zero_le _)
  exact hunion_pos.ne' h0

end IGBlueprint.Lib.N27_4
