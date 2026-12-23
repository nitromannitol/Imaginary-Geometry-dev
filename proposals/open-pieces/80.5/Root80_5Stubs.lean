import IGBlueprint.S77OrderedData
import IGBlueprint.S77SupportData
import IGBlueprint.S78AnnulusData
import IGBlueprint.S79GaussianData
import IGBlueprint.S80ClockData
import IGBlueprint.S80EntranceData
import IGBlueprint.S81EndsData
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N42_1FinPart
import IGBlueprint.Lib.N21_3Clopen
import IGBlueprint.Lib.SphereTopology
import IGBlueprint.Lib.N81_2FinTrunc
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N15_1
import IGBlueprint.Lib.N5_2W
import InteractingSLE.Foundations.Measure.AnalyticUniversal
import IGBlueprint.Lib.N22_1MarkovCore
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N31_6
import IGBlueprint.S22
import IGBlueprint.Lib.N22_1AdmissibleBall
import IGBlueprint.Lib.N27_1_FromFrame
import IGBlueprint.Lib.PlaneTurn
import IGBlueprint.Lib.N4_1Pull
import IGBlueprint.Lib.N79_2CutMaps
import IGBlueprint.Lib.N79_2Cover
import IGBlueprint.Lib.N79_2EdgeArg
import IGBlueprint.Lib.N79_2DiskTurn
import IGBlueprint.Lib.N79_2Glue
import IGBlueprint.Lib.N79_2EdgeLimit
import IGBlueprint.Lib.N79_2Collar
import IGBlueprint.Lib.N1_1Prefix
import IGBlueprint.Lib.N4_1Transfer
import IGBlueprint.Lib.N21_1Final
import IGBlueprint.Lib.N27_1CapChart
import IGBlueprint.Lib.AeFactor
import IGBlueprint.Lib.RadTransfer
import IGBlueprint.Lib.N14_1Field
import IGBlueprint.Lib.N27_5PlainRead
import IGBlueprint.Lib.CurvePartClock
import IGBlueprint.Lib.N46_1LoopCurves
import IGBlueprint.Lib.N21_2FinTurn
import IGBlueprint.Lib.N79_2Edge
import IGBlueprint.Lib.N22_1FinMeas
import IGBlueprint.Lib.N22_1FinRay
import IGBlueprint.Lib.N21_3CoherentLocal
import IGBlueprint.Lib.N27_1RayMarginal
import IGBlueprint.Lib.N25_2FieldMeas
import IGBlueprint.Lib.N26_1FinField
import IGBlueprint.Lib.N22_1FinGreenB
import IGBlueprint.Lib.N2_3Restrict
import IGBlueprint.Lib.N22_1ProperExitWitness
import IGBlueprint.Lib.N22_1FullLocalUnique
import IGBlueprint.Lib.SphereTopology
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.CurveMeas
import IGBlueprint.Lib.N5_4PrefixLanding
import IGBlueprint.Lib.N21_2Projective
import IGBlueprint.Lib.N27_1PrefixState
import QuantumZipper.Proofs.Probability.BMExistence
import QuantumZipper.Proofs.Probability.BrownianPathMeas
import IGBlueprint.S76LimitData
import IGBlueprint.S29ConesData
import IGBlueprint.S29BanksData
import IGBlueprint.S30AccessData
import IGBlueprint.S60ShoreData
import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.Lib.N25_2Dual
import IGBlueprint.Lib.N4_1FieldCov
import IGBlueprint.Lib.N27_1FinCond
import IGBlueprint.Lib.N26_1Capacity
import IGBlueprint.Lib.N4_7Inv
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Complex.Poisson
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Function.Floor
import SupercriticalConformalCovariance.GM24.Bridge
import SupercriticalConformalCovariance.ZBConformal.GFFLaw
import QuantumZipper.Proofs.GFF.K3.GreenLower3

section
/-! A zero-boundary field with a continuous mean on the disk is a measurable function of its
restriction to the disk without the centre. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Fill
open IGBlueprint IGBlueprint.Lib LQGMetric QuantumZipper

/-- The disk without the centre. -/
abbrev pWin : Window := win (D \ {0})

theorem isOpen_D : IsOpen D := by
  have : D = Metric.ball (0 : ℂ) 1 := by
    ext z; simp [D, mem_ball_zero_iff]
  rw [this]; exact isOpen_ball

theorem D_ball : D = Metric.ball (0 : ℂ) 1 := by
  ext z; simp [D, mem_ball_zero_iff]

theorem points_dWin : points dWin = D := isOpen_D.interior_eq

theorem points_pWin : points pWin = D \ {0} :=
  (isOpen_D.sdiff isClosed_singleton).interior_eq

theorem pWin_le : pWin ≤ dWin := interior_mono sdiff_subset

/-- Poincaré inequality on the unit disk. -/
theorem disk_poincare : ∃ C : ℝ, 0 < C ∧ ∀ f ∈ zeroSpace D,
    ∫ z, f z ^ 2 ≤ C * InteractingSLE.LocalSets.energyC f := by
  obtain ⟨C, hC0, hC⟩ := IGBlueprint.Lib.N4_1Field.poincare 4
  refine ⟨C + 1, by linarith, fun f hf => ?_⟩
  set c : ℂ := 2 * Complex.I with hc
  set g : ℂ → ℝ := fun z => f (z - c) with hg
  have hcn : ‖c‖ = 2 := by simp [hc]
  have hsupp : tsupport g ⊆ (fun z : ℂ => z + c) '' tsupport f := by
    have hcl : IsClosed ((fun z : ℂ => z + c) '' tsupport f) :=
      (hf.2.1.isCompact.image (continuous_id.add continuous_const)).isClosed
    refine closure_minimal (fun z hz => ?_) hcl
    exact ⟨z - c, subset_closure hz, sub_add_cancel z c⟩
  have hgmem : g ∈ zeroSpace QuantumZipper.H := by
    refine ⟨hf.1.comp (contDiff_id.sub contDiff_const), ?_, ?_⟩
    · exact HasCompactSupport.of_support_subset_isCompact
        (hf.2.1.isCompact.image (continuous_id.add continuous_const))
        ((subset_tsupport _).trans hsupp)
    · intro z hz
      obtain ⟨w, hw, rfl⟩ := hsupp hz
      have hwD : ‖w‖ < 1 := by
        have := hf.2.2 hw
        rw [D_ball] at this
        exact mem_ball_zero_iff.1 this
      have him : |w.im| < 1 := (Complex.abs_im_le_norm w).trans_lt hwD
      show 0 < (w + c).im
      have : (w + c).im = w.im + 2 := by simp [hc]
      rw [this]
      have := (abs_lt.1 him).1
      linarith
  have h1 := hC g hgmem
  have h2 : ∫ z in Metric.ball (0 : ℂ) 4, g z ^ 2 = ∫ z, f z ^ 2 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact integral_sub_right_eq_self (fun z => f z ^ 2) c
    · intro z hz
      have : f (z - c) = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun h => hz ?_
        have hwD : ‖z - c‖ < 1 := by
          have := hf.2.2 h
          rw [D_ball] at this
          exact mem_ball_zero_iff.1 this
        have := norm_le_norm_sub_add z c
        rw [hcn] at this
        exact mem_ball_zero_iff.2 (by linarith)
      simp [hg, this]
  have h3 : InteractingSLE.LocalSets.energyC g = InteractingSLE.LocalSets.energyC f := by
    unfold InteractingSLE.LocalSets.energyC
    congr 1
    have e : (fun z => ‖fderiv ℝ g z‖ ^ 2) = fun z => ‖fderiv ℝ f (z - c)‖ ^ 2 := by
      funext z
      rw [hg]
      rw [show (fderiv ℝ (fun z => f (z - c)) z) = fderiv ℝ f (z - c) from fderiv_comp_sub _]
    rw [e]
    exact integral_sub_right_eq_self (fun z => ‖fderiv ℝ f z‖ ^ 2) c
  rw [h2, h3] at h1
  have hE : 0 ≤ InteractingSLE.LocalSets.energyC f := by
    unfold InteractingSLE.LocalSets.energyC
    exact mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
  nlinarith

/-- The variance of the disk field is at most a constant times the square of the `L²` norm. -/
theorem disk_var_le : ∃ C : ℝ, 0 < C ∧ ∀ d : Test dWin,
    greenCov (points dWin) d d ≤ C * ∫ z, d z ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := disk_poincare
  refine ⟨C, hC0, fun d => ?_⟩
  have hadm : ZBAdmissible dWin :=
    zbAdmissible_of_isBounded (by rw [show (dWin : Set ℂ) = D from points_dWin, D_ball]
                                  exact isBounded_ball)
  refine IGBlueprint.Lib.N25_2.zeroGFFTestCov_le_of_dual hadm d fun f hf => ?_
  have hfD : f ∈ zeroSpace D := by
    have e : (dWin : Set ℂ) = D := points_dWin
    rwa [e] at hf
  have hfc : Continuous f := hfD.1.continuous
  have hf2 : Integrable fun z => f z ^ 2 := by
    refine (hfc.pow 2).integrable_of_hasCompactSupport ?_
    exact hfD.2.1.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  have hd2 : Integrable fun z => d z ^ 2 := by
    refine (d.continuous.pow 2).integrable_of_hasCompactSupport ?_
    have h : HasCompactSupport ((d : ℂ → ℝ)) := d.hasCompactSupport
    exact h.mono fun z hz h0 => hz (by
      show (d : ℂ → ℝ) z ^ 2 = 0
      rw [h0]
      ring)
  have hE : dirichletEnergyOn (dWin : Set ℂ) f = InteractingSLE.LocalSets.energyC f := by
    rw [show (dWin : Set ℂ) = D from points_dWin]
    show energy D f = _
    rw [IGBlueprint.Lib.N26_1.energy_eq_of_tsupport_subset hfD.2.2]
    rfl
  rw [hE]
  have hb : |∫ x, f x * d x| ≤ ∫ x, ((2 * C)⁻¹ * f x ^ 2 + (C / 2) * d x ^ 2) := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((hf2.const_mul _).add (hd2.const_mul _))
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_le]
    have h1 : 0 ≤ (f x - C * d x) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (f x + C * d x) ^ 2 := sq_nonneg _
    have e : (2 * C)⁻¹ * f x ^ 2 + (C / 2) * d x ^ 2 = (f x ^ 2 + (C * d x) ^ 2) / (2 * C) := by
      field_simp
    rw [e]
    constructor
    · rw [neg_le, le_div_iff₀ (by positivity)]
      nlinarith
    · rw [le_div_iff₀ (by positivity)]
      nlinarith
  rw [integral_add (hf2.const_mul _) (hd2.const_mul _), integral_const_mul,
    integral_const_mul] at hb
  have h3 : (2 * C)⁻¹ * ∫ x, f x ^ 2 ≤ InteractingSLE.LocalSets.energyC f / 2 := by
    have h := hC f hfD
    calc (2 * C)⁻¹ * ∫ x, f x ^ 2
        ≤ (2 * C)⁻¹ * (C * InteractingSLE.LocalSets.energyC f) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = InteractingSLE.LocalSets.energyC f / 2 := by field_simp
  have h4 : C / 2 * ∫ x, d x ^ 2 = C * (∫ x, d x ^ 2) / 2 := by ring
  linarith

/-- The bump around the centre of radius `2 ^ (-(k+2))`. -/
def bmp (k : ℕ) : ContDiffBump (0 : ℂ) :=
  ⟨(1 / 2) ^ (k + 3), (1 / 2) ^ (k + 2), by positivity,
    pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)⟩

/-- A test of the disk with a neighbourhood of the centre removed. -/
def cutT (k : ℕ) (χ : Test dWin) : Test pWin :=
  ⟨fun z => (1 - bmp k z) * χ z, (contDiff_const.sub (bmp k).contDiff).mul χ.contDiff,
    χ.hasCompactSupport.mul_left, by
      intro z hz
      change z ∈ points pWin
      rw [points_pWin]
      refine ⟨?_, ?_⟩
      · have h : z ∈ tsupport (χ : ℂ → ℝ) := tsupport_mul_subset_right hz
        have := χ.tsupport_subset h
        change z ∈ points dWin at this
        rwa [points_dWin] at this
      · rintro rfl
        refine (notMem_tsupport_iff_eventuallyEq.2 ?_) hz
        filter_upwards [(bmp k).eventuallyEq_one] with y hy
        simp [hy]⟩

theorem cutT_apply (k : ℕ) (χ : Test dWin) (z : ℂ) : cutT k χ z = (1 - bmp k z) * χ z := rfl

/-- What is removed. -/
def remT (k : ℕ) (χ : Test dWin) : Test dWin := asTest dWin (cutT k χ) - χ

theorem asTest_cutT (k : ℕ) (χ : Test dWin) (z : ℂ) :
    asTest dWin (cutT k χ) z = (1 - bmp k z) * χ z := by
  rw [IGBlueprint.Lib.N4_7.asTest_apply pWin_le, cutT_apply]

theorem remT_apply (k : ℕ) (χ : Test dWin) (z : ℂ) : remT k χ z = -(bmp k z * χ z) := by
  show asTest dWin (cutT k χ) z - χ z = _
  rw [asTest_cutT]; ring

theorem remT_tendsto (χ : Test dWin) {z : ℂ} (hz : z ≠ 0) :
    ∀ᶠ k in atTop, remT k χ z = 0 := by
  have h0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  have ht : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 2)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 2)
  filter_upwards [ht.eventually (gt_mem_nhds h0)] with k hk
  have : bmp k z = 0 := (bmp k).zero_of_le_dist (by rw [dist_zero_right]; exact hk.le)
  rw [remT_apply, this, zero_mul, neg_zero]

theorem abs_remT_le (k : ℕ) (χ : Test dWin) (z : ℂ) : |remT k χ z| ≤ |χ z| := by
  rw [remT_apply, abs_neg, abs_mul, abs_of_nonneg (bmp k).nonneg]
  exact mul_le_of_le_one_left (abs_nonneg _) (bmp k).le_one

theorem integral_remT_sq_le (χ : Test dWin) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ k, ∫ z, remT k χ z ^ 2 ≤ A * (1 / 4) ^ k := by
  obtain ⟨B, hB⟩ := χ.hasCompactSupport.exists_bound_of_continuous χ.continuous
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  set V : ℝ := volume.real (Metric.closedBall (0 : ℂ) 1) with hV
  refine ⟨B ^ 2 * V, mul_nonneg (sq_nonneg _) measureReal_nonneg, fun k => ?_⟩
  set r : ℝ := (1 / 2) ^ (k + 2) with hr
  have hr0 : 0 < r := by positivity
  have hsupp : ∀ z, z ∉ Metric.closedBall (0 : ℂ) r → remT k χ z ^ 2 = 0 := fun z hz => by
    have hz' : r ≤ dist z 0 := by
      rw [Metric.mem_closedBall, not_le] at hz; exact hz.le
    rw [remT_apply, (bmp k).zero_of_le_dist hz']
    ring
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
  have h1 : ‖∫ z in Metric.closedBall (0 : ℂ) r, remT k χ z ^ 2‖ ≤
      B ^ 2 * volume.real (Metric.closedBall (0 : ℂ) r) := by
    refine norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top fun z _ => ?_
    rw [norm_pow, Real.norm_eq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    exact (abs_remT_le k χ z).trans (by simpa [Real.norm_eq_abs] using hB z)
  have h2 : volume.real (Metric.closedBall (0 : ℂ) r) = r ^ 2 * V := by
    rw [hV, Measure.addHaar_real_closedBall' volume (0 : ℂ) hr0.le, Complex.finrank_real_complex]
  have h3 : r ^ 2 ≤ (1 / 4) ^ k := by
    have e : r ^ 2 = (1 / 4) ^ (k + 2) := by
      rw [hr, ← pow_mul, mul_comm, pow_mul]; norm_num
    rw [e]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  calc ∫ z in Metric.closedBall (0 : ℂ) r, remT k χ z ^ 2
      ≤ ‖∫ z in Metric.closedBall (0 : ℂ) r, remT k χ z ^ 2‖ := Real.le_norm_self _
    _ ≤ B ^ 2 * volume.real (Metric.closedBall (0 : ℂ) r) := h1
    _ = B ^ 2 * V * r ^ 2 := by rw [h2]; ring
    _ ≤ B ^ 2 * V * (1 / 4) ^ k :=
        mul_le_mul_of_nonneg_left h3 (mul_nonneg (sq_nonneg _) measureReal_nonneg)

/-- Along the cut tests the field converges to its value at the test itself. -/
theorem ae_tendsto_cut {m : ℂ → ℝ} (hm : ContinuousOn m D) (χ : Test dWin) :
    ∀ᵐ h ∂gffLaw dWin m, Tendsto (fun k => h (asTest dWin (cutT k χ))) atTop (𝓝 (h χ)) := by
  have hadm : ZBAdmissible dWin :=
    zbAdmissible_of_isBounded (by rw [show (dWin : Set ℂ) = D from points_dWin, D_ball]
                                  exact isBounded_ball)
  have hml : LocallyIntegrableOn m (points dWin) := by
    rw [points_dWin]; exact hm.locallyIntegrableOn isOpen_D.measurableSet
  have hG := IGBlueprint.Lib.N25_2.gff_gffLaw hadm hml
  have hP := hG.1
  have hZ := hG.2.2
  have hint : ∀ φ : Test dWin, Integrable fun z => m z * φ z := fun φ => by
    have h : IntegrableOn (fun z => m z * φ z) (tsupport (φ : ℂ → ℝ)) := by
      have hsub : tsupport (φ : ℂ → ℝ) ⊆ D := by
        have := φ.tsupport_subset
        change tsupport (φ : ℂ → ℝ) ⊆ points dWin at this
        rwa [points_dWin] at this
      exact ((hm.mono hsub).mul φ.continuous.continuousOn).integrableOn_compact
        φ.hasCompactSupport.isCompact
    refine (integrableOn_iff_integrable_of_support_subset ?_).1 h
    exact (Function.support_mul_subset_right _ _).trans (subset_tsupport _)
  set Y : Test dWin → Fld dWin → ℝ := fun φ h => id h φ - ∫ z, m z * φ z with hY
  obtain ⟨C, hC0, hC⟩ := disk_var_le
  obtain ⟨A, hA0, hA⟩ := integral_remT_sq_le χ
  have hmemLp : ∀ φ, MemLp (Y φ) 2 (gffLaw dWin m) := fun φ =>
    (hZ.gaussian.hasGaussianLaw_eval φ).memLp_two
  have hvar : ∀ k, ∫ h, Y (remT k χ) h ^ 2 ∂gffLaw dWin m ≤ C * A * (1 / 4) ^ k := by
    intro k
    have h1 : ∫ h, Y (remT k χ) h ^ 2 ∂gffLaw dWin m =
        greenCov (points dWin) (remT k χ) (remT k χ) := by
      have h := hZ.covariance_eq (remT k χ) (remT k χ)
      rw [covariance_eq_sub (hmemLp _) (hmemLp _), hZ.centered] at h
      simp only [mul_zero, sub_zero, Pi.mul_apply] at h
      simp only [sq]
      exact h
    rw [h1]
    refine (hC _).trans ?_
    calc C * ∫ z, remT k χ z ^ 2 ≤ C * (A * (1 / 4) ^ k) :=
          mul_le_mul_of_nonneg_left (hA k) hC0.le
      _ = C * A * (1 / 4) ^ k := by ring
  have hYm : ∀ φ, Measurable (Y φ) := fun φ => (measurable_distOn_apply φ).sub_const _
  have hY0 : ∀ᵐ h ∂gffLaw dWin m, Tendsto (fun k => Y (remT k χ) h) atTop (𝓝 0) := by
    have hsum : ∫⁻ h, ∑' k, ENNReal.ofReal (Y (remT k χ) h ^ 2) ∂gffLaw dWin m ≠ ∞ := by
      rw [lintegral_tsum fun k => ((hYm _).pow_const 2).ennreal_ofReal.aemeasurable]
      have hle : ∀ k, ∫⁻ h, ENNReal.ofReal (Y (remT k χ) h ^ 2) ∂gffLaw dWin m ≤
          ENNReal.ofReal (C * A * (1 / 4) ^ k) := fun k => by
        rw [← ofReal_integral_eq_lintegral_ofReal (hmemLp _).integrable_sq
          (Eventually.of_forall fun _ => sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hvar k)
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
      exact ((summable_geometric_of_lt_one (by norm_num) (by norm_num :
        (1 / 4 : ℝ) < 1)).mul_left (C * A)).tsum_ofReal_ne_top
    have hae := ae_lt_top (Measurable.ennreal_tsum fun k =>
      ((hYm (remT k χ)).pow_const 2).ennreal_ofReal) hsum
    filter_upwards [hae] with h hh
    have h1 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hh.ne
    have h2 : Tendsto (fun k => Y (remT k χ) h ^ 2) atTop (𝓝 0) := by
      have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
      simpa only [Function.comp_def, ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_zero]
        using h3
    have h4 := h2.sqrt
    simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h4
    exact tendsto_zero_iff_abs_tendsto_zero _ |>.2 h4
  have hM : Tendsto (fun k => ∫ z, m z * remT k χ z) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := volume)
      (F := fun k z => m z * remT k χ z) (f := fun _ => (0 : ℝ)) (fun z => |m z * χ z|)
      (fun k => (hint _).aestronglyMeasurable) (hint χ).abs
      (fun k => Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_remT_le k χ z) (abs_nonneg _))
      (by
        have h0 : ∀ᵐ z : ℂ ∂volume, z ≠ 0 := by
          rw [ae_iff]
          simp
        filter_upwards [h0] with z hz
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [remT_tendsto χ hz] with k hk
        rw [hk, mul_zero])
    simpa using h
  filter_upwards [hY0] with h hh
  have e : ∀ k, h (asTest dWin (cutT k χ)) = h χ + (Y (remT k χ) h + ∫ z, m z * remT k χ z) := by
    intro k
    have h1 : h (remT k χ) = h (asTest dWin (cutT k χ)) - h χ := map_sub h _ _
    simp only [hY, id_eq]
    rw [h1]; ring
  simp only [e]
  have := (tendsto_const_nhds (x := h χ)).add (hh.add hM)
  simpa using this

/-- Countably many tests which separate the fields of the disk. -/
def lg (q : Finset ℕ × (ℕ × ℕ)) : Test dWin :=
  GM.testIncl (IGBlueprint.Lib.N4_7Inv.bW q.1 ⊓ dWin) dWin
    (distGen (IGBlueprint.Lib.N4_7Inv.bW q.1 ⊓ dWin) q.2)

theorem lg_separates {T T' : Fld dWin} (h : ∀ q, T (lg q) = T' (lg q)) : T = T' := by
  refine ContinuousLinearMap.ext fun ψ => ?_
  obtain ⟨t, h1, h2⟩ := IGBlueprint.Lib.N4_7Inv.exists_cover ψ.hasCompactSupport.isCompact
    dWin.isOpen ψ.tsupport_subset
  set W : Window := IGBlueprint.Lib.N4_7Inv.bW t ⊓ dWin with hW
  have hWU : W ≤ dWin := inf_le_right
  let ψ' : Test W := ⟨ψ, ψ.contDiff, ψ.hasCompactSupport,
    fun z hz => ⟨h1 hz, ψ.tsupport_subset hz⟩⟩
  have e : GM.testIncl W dWin ψ' = ψ := TestFunction.ext fun z => congrFun (GM.coe_testIncl hWU ψ') z
  obtain ⟨j, hj⟩ := IGBlueprint.Lib.N27_1Fin.exists_seq_test ψ'
  have h3 : ∀ S : Fld dWin, Tendsto (fun i => S (lg (t, j i))) atTop (𝓝 (S ψ)) := fun S => by
    rw [← e]
    exact ((S.continuous.comp (GM.testIncl W dWin).continuous).tendsto ψ').comp hj
  exact tendsto_nhds_unique (h3 T) ((h3 T').congr fun i => (h _).symm)

/-- **The field off the centre determines the field.** -/
theorem fill_point {m : ℂ → ℝ} (hm : ContinuousOn m D) :
    ∃ Ψ : Fld pWin → Fld dWin, Measurable Ψ ∧
      ∀ᵐ h ∂gffLaw dWin m, Ψ (restrictField pWin h) = h := by
  set S : Set (Fld dWin) := {h | ∀ q, Tendsto
    (fun k => restrictField pWin h (cutT k (lg q))) atTop (𝓝 (h (lg q)))} with hS
  have hr : Measurable (restrictField pWin : Fld dWin → Fld pWin) :=
    IGBlueprint.Lib.N2_3R.measurable_restrictField pWin_le
  have hSm : MeasurableSet S := by
    have e : S = ⋂ q, {h : Fld dWin | Tendsto
        (fun k => restrictField pWin h (cutT k (lg q))) atTop (𝓝 (h (lg q)))} := by
      ext h; simp [hS]
    rw [e]
    refine MeasurableSet.iInter fun q => ?_
    exact measurableSet_tendsto_fun (fun k => (measurable_distOn_apply (cutT k (lg q))).comp hr)
      (measurable_distOn_apply (lg q))
  have hae : ∀ᵐ h ∂gffLaw dWin m, h ∈ S := by
    have h1 : ∀ᵐ h ∂gffLaw dWin m, ∀ q, Tendsto (fun k => h (asTest dWin (cutT k (lg q))))
        atTop (𝓝 (h (lg q))) := ae_all_iff.2 fun q => ae_tendsto_cut hm (lg q)
    filter_upwards [h1] with h hh q
    refine (hh q).congr fun k => ?_
    rw [IGBlueprint.Lib.N2_3R.restrictField_apply pWin_le]
  have : StandardBorelSpace (Fld dWin) := standardBorelSpace_distOn dWin
  have : StandardBorelSpace (Fld pWin) := standardBorelSpace_distOn pWin
  have : StandardBorelSpace S := hSm.standardBorel
  have hinj : Function.Injective (fun h : S => restrictField pWin h.1) := by
    intro a b hab
    refine Subtype.ext (lg_separates fun q => ?_)
    have ha := a.2 q
    have hb := b.2 q
    simp only [show restrictField pWin a.1 = restrictField pWin b.1 from hab] at ha
    exact tendsto_nhds_unique ha hb
  have hemb : MeasurableEmbedding (fun h : S => restrictField pWin h.1) :=
    (hr.comp measurable_subtype_coe).measurableEmbedding hinj
  obtain ⟨Ψ, hΨ, e⟩ := hemb.exists_measurable_extend (g := Subtype.val) measurable_subtype_coe
    fun _ => ⟨(0 : Fld dWin)⟩
  refine ⟨Ψ, hΨ, ?_⟩
  filter_upwards [hae] with h hh
  exact congrFun e ⟨h, hh⟩


end IGBlueprint.Fill
end

section
/-! The Poisson extension of bounded boundary data on the unit disk. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex Real InnerProductSpace

namespace IGBlueprint.Fill

theorem circleIntegrable_of_bounded {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {u : ℂ → E} (hu : Measurable u) {C : ℝ}
    (hC : ∀ ζ ∈ sphere (0 : ℂ) 1, ‖u ζ‖ ≤ C) : CircleIntegrable u 0 1 := by
  rw [CircleIntegrable, intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := C) (by simp [uIoc]) ?_ ?_
  · exact (hu.comp (continuous_circleMap 0 1).measurable).aestronglyMeasurable
  · exact Eventually.of_forall fun θ => hC _ (circleMap_mem_sphere 0 zero_le_one θ)

theorem exists_bounded_harmonic (f : ℝ → ℝ) (hf : Measurable f) (L : ℝ) (hL : ∀ y, |f y| ≤ L) :
    ∃ h : ℂ → ℝ, HarmonicOnNhd h (ball 0 1) ∧ (∀ z ∈ ball (0 : ℂ) 1, |h z| ≤ L) ∧
      ∀ y ∈ Ioo 0 (2 * π), ContinuousAt f y →
        Tendsto h (𝓝[ball 0 1] (Complex.exp ((y : ℂ) * I))) (𝓝 (f y)) := by
  have h2 : (0 : ℝ) < 2 * π := Real.two_pi_pos
  set g : ℂ → ℝ := fun ζ => f (toIocMod h2 0 (arg ζ)) with hg
  have hgm : Measurable g := by
    have : Measurable (toIocMod h2 0) := by
      have e : toIocMod h2 0 = fun b => b - (toIocDiv h2 0 b : ℝ) * (2 * π) := by
        funext b
        rw [← zsmul_eq_mul]
        exact (self_sub_toIocDiv_zsmul h2 0 b).symm
      have ed : (fun b => toIocDiv h2 0 b) = fun b => ⌈(b - 0) / (2 * π)⌉ - 1 := by
        funext b
        refine toIocDiv_eq_of_sub_zsmul_mem_Ioc h2 ?_
        have h1 := Int.le_ceil ((b - 0) / (2 * π))
        have h3 := Int.ceil_lt_add_one ((b - 0) / (2 * π))
        rw [sub_zero] at h1 h3 ⊢
        rw [div_le_iff₀ h2] at h1
        rw [← sub_lt_iff_lt_add, lt_div_iff₀ h2] at h3
        rw [zsmul_eq_mul]
        push_cast
        constructor <;> nlinarith
      rw [e]
      have : Measurable fun b => toIocDiv h2 0 b := by
        rw [ed]
        exact ((measurable_id.sub_const 0).div_const _).ceil.sub_const 1
      exact measurable_id.sub ((measurable_from_top.comp this).mul_const _)
    exact hf.comp (this.comp measurable_arg)
  have hgL : ∀ ζ, |g ζ| ≤ L := fun ζ => hL _
  have hgi : CircleIntegrable g 0 1 :=
    circleIntegrable_of_bounded hgm (C := L) fun ζ _ => hgL ζ
  have hgc : CircleIntegrable (fun ζ => (g ζ : ℂ)) 0 1 :=
    circleIntegrable_of_bounded (Complex.measurable_ofReal.comp hgm) (C := L) fun ζ _ => by
      rw [Complex.norm_real]
      exact hgL ζ
  set F : ℂ → ℂ := fun w => circleAverage (fun ζ => herglotzRieszKernel 0 w ζ • (g ζ : ℂ)) 0 1
    with hF
  have hsub : ball (0 : ℂ) 1 ⊆ (sphere (0 : ℂ) |(1 : ℝ)|)ᶜ := fun w hw h => by
    rw [abs_one, mem_sphere_zero_iff_norm] at h
    rw [mem_ball_zero_iff] at hw
    linarith
  have hw' : ∀ w ∈ ball (0 : ℂ) 1, w ∉ sphere (0 : ℂ) |(1 : ℝ)| := fun w hw => hsub hw
  -- the kernel
  set P : ℂ → ℂ → ℝ := fun w ζ => (herglotzRieszKernel 0 w ζ).re with hP
  have hPm : ∀ w, Measurable (P w) := fun w => by
    refine Complex.measurable_re.comp ?_
    show Measurable fun ζ : ℂ => ((ζ - 0) + (w - 0)) / ((ζ - 0) - (w - 0))
    exact (by fun_prop : Measurable fun ζ : ℂ => (ζ - 0) + (w - 0)).div
      (by fun_prop : Measurable fun ζ : ℂ => (ζ - 0) - (w - 0))
  have hP0 : ∀ w ∈ ball (0 : ℂ) 1, ∀ ζ ∈ sphere (0 : ℂ) 1, 0 ≤ P w ζ := by
    intro w hw ζ hζ
    have h := le_re_herglotzRieszKernel hζ hw
    show 0 ≤ ((ζ - 0 + (w - 0)) / (ζ - 0 - (w - 0))).re
    simp only [sub_zero] at h ⊢
    refine le_trans (div_nonneg ?_ (add_nonneg zero_le_one (norm_nonneg _))) h
    rw [mem_ball_zero_iff] at hw
    linarith
  have hPb : ∀ w ∈ ball (0 : ℂ) 1, ∀ ζ ∈ sphere (0 : ℂ) 1,
      P w ζ ≤ (1 + ‖w‖) / (1 - ‖w‖) := by
    intro w hw ζ hζ
    have h := re_herglotzRieszKernel_le hζ hw
    show ((ζ - 0 + (w - 0)) / (ζ - 0 - (w - 0))).re ≤ _
    simp only [sub_zero] at h ⊢
    exact h
  have hPi : ∀ w ∈ ball (0 : ℂ) 1, ∀ u : ℂ → ℝ, Measurable u → ∀ C, (∀ ζ, |u ζ| ≤ C) →
      CircleIntegrable (fun ζ => P w ζ * u ζ) 0 1 := by
    intro w hw u hu C hC
    refine circleIntegrable_of_bounded ((hPm w).mul hu)
      (C := (1 + ‖w‖) / (1 - ‖w‖) * C) fun ζ hζ => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hP0 w hw ζ hζ)]
    exact mul_le_mul (hPb w hw ζ hζ) (hC ζ) (abs_nonneg _)
      ((hP0 w hw ζ hζ).trans (hPb w hw ζ hζ))
  have hP1 : ∀ w ∈ ball (0 : ℂ) 1, circleAverage (P w) 0 1 = 1 := by
    intro w hw
    have hd : DiffContOnCl ℂ (fun _ : ℂ => (1 : ℂ)) (ball (0 : ℂ) 1) := diffContOnCl_const
    have h := hd.circleAverage_re_herglotzRieszKernel_smul hw
    have e : ((re ∘ herglotzRieszKernel 0 w) • fun _ : ℂ => (1 : ℂ)) = Complex.ofRealCLM ∘ P w := by
      funext ζ
      simp [hP, Complex.real_smul]
    have hPint : CircleIntegrable (P w) 0 1 := by
      have := hPi w hw (fun _ => 1) measurable_const 1 (by simp)
      simpa using this
    rw [e, Complex.ofRealCLM.circleAverage_comp_comm hPint] at h
    exact Complex.ofReal_eq_one.1 h
  have hrep : ∀ w ∈ ball (0 : ℂ) 1, (F w).re = circleAverage (fun ζ => P w ζ * g ζ) 0 1 := by
    intro w hw
    rw [hF]
    exact re_circleAverage_herglotzRieszKernel_smul (R := 1) hgi (hw' w hw)
  have hbound : ∀ w ∈ ball (0 : ℂ) 1, ∀ a : ℝ, ∀ b : ℂ → ℝ, Measurable b → ∀ C, (∀ ζ, |b ζ| ≤ C) →
      (∀ ζ ∈ sphere (0 : ℂ) 1, P w ζ * |g ζ - a| ≤ P w ζ * b ζ) →
      |(F w).re - a| ≤ circleAverage (fun ζ => P w ζ * b ζ) 0 1 := by
    intro w hw a b hb C hC hle
    have hPg := hPi w hw g hgm L hgL
    have hPa : CircleIntegrable (fun ζ => P w ζ * a) 0 1 :=
      hPi w hw (fun _ => a) measurable_const |a| fun _ => le_rfl
    have hPb' := hPi w hw b hb C hC
    have e : (F w).re - a = circleAverage (fun ζ => P w ζ * g ζ - P w ζ * a) 0 1 := by
      have hsm : circleAverage (fun ζ => P w ζ * a) 0 1 = a := by
        have : (fun ζ => P w ζ * a) = fun ζ => a • P w ζ := by
          funext ζ
          rw [smul_eq_mul, mul_comm]
        rw [this, circleAverage_fun_smul, hP1 w hw, smul_eq_mul, mul_one]
      rw [show (fun ζ => P w ζ * g ζ - P w ζ * a)
          = (fun ζ => P w ζ * g ζ) - fun ζ => P w ζ * a from rfl,
        circleAverage_sub hPg hPa, hsm, hrep w hw]
    have hsub' : CircleIntegrable (fun ζ => P w ζ * g ζ - P w ζ * a) 0 1 := hPg.sub hPa
    have hkey : ∀ ζ ∈ sphere (0 : ℂ) |(1 : ℝ)|,
        |P w ζ * g ζ - P w ζ * a| ≤ P w ζ * b ζ := by
      intro ζ hζ
      rw [abs_one] at hζ
      rw [← mul_sub, abs_mul, abs_of_nonneg (hP0 w hw ζ hζ)]
      exact hle ζ hζ
    have hneg : CircleIntegrable (fun ζ => -(P w ζ * b ζ)) 0 1 := hPb'.neg
    rw [e, abs_le]
    refine ⟨?_, circleAverage_mono hsub' hPb' fun ζ hζ => (abs_le.1 (hkey ζ hζ)).2⟩
    have := circleAverage_mono hneg hsub' fun ζ hζ => (abs_le.1 (hkey ζ hζ)).1
    rw [show (fun ζ => -(P w ζ * b ζ)) = fun ζ => (-1 : ℝ) • (P w ζ * b ζ) by
      funext ζ
      simp, circleAverage_fun_smul, neg_one_smul] at this
    exact this
  have hconst : ∀ w ∈ ball (0 : ℂ) 1, ∀ C : ℝ, circleAverage (fun ζ => P w ζ * C) 0 1 = C := by
    intro w hw C
    have : (fun ζ => P w ζ * C) = fun ζ => C • P w ζ := by
      funext ζ
      rw [smul_eq_mul, mul_comm]
    rw [this, circleAverage_fun_smul, hP1 w hw, smul_eq_mul, mul_one]
  refine ⟨fun w => (F w).re, ?_, ?_, ?_⟩
  · intro w hw
    exact AnalyticAt.harmonicAt_re
      (analyticOnNhd_circleAverage_herglotzRieszKernel_smul (R := 1) hgc w (hsub hw))
  · intro w hw
    have h := hbound w hw 0 (fun _ => L) measurable_const |L| (fun _ => le_rfl) fun ζ hζ => by
      rw [sub_zero]
      exact mul_le_mul_of_nonneg_left (hgL ζ) (hP0 w hw ζ hζ)
    rwa [sub_zero, hconst w hw L] at h
  · intro y hy hfy
    set ζ₀ : ℂ := Complex.exp ((y : ℂ) * I) with hζ₀
    have hζ₀n : ‖ζ₀‖ = 1 := norm_exp_ofReal_mul_I y
    set ψ : ℂ → ℝ := fun ζ => y + arg (ζ * Complex.exp (-(y : ℂ) * I)) with hψ
    have h1 : ζ₀ * Complex.exp (-(y : ℂ) * I) = 1 := by
      rw [hζ₀, ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero]
    have hψ0 : ψ ζ₀ = y := by
      simp only [hψ, h1, arg_one, add_zero]
    have hψc : ContinuousAt ψ ζ₀ := by
      refine continuousAt_const.add (ContinuousAt.comp (g := arg) ?_
        (continuous_id.mul continuous_const).continuousAt)
      refine continuousAt_arg ?_
      show ζ₀ * Complex.exp (-(y : ℂ) * I) ∈ slitPlane
      rw [h1]
      exact one_mem_slitPlane
    have hgψ : ∀ᶠ ζ in 𝓝[sphere (0 : ℂ) 1] ζ₀, g ζ = f (ψ ζ) := by
      have hI : ∀ᶠ ζ in 𝓝 ζ₀, ψ ζ ∈ Ioo 0 (2 * π) :=
        hψc.eventually_mem (isOpen_Ioo.mem_nhds (hψ0 ▸ hy))
      filter_upwards [nhdsWithin_le_nhds hI, self_mem_nhdsWithin] with ζ hζ hζs
      have hn : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.1 hζs
      have he : Complex.exp ((ψ ζ : ℂ) * I) = ζ := by
        have h := norm_mul_exp_arg_mul_I (ζ * Complex.exp (-(y : ℂ) * I))
        have hn' : ‖ζ * Complex.exp (-(y : ℂ) * I)‖ = 1 := by
          rw [norm_mul, hn, one_mul, show (-(y : ℂ) * I) = (((-y : ℝ)) : ℂ) * I by push_cast; ring,
            norm_exp_ofReal_mul_I]
        rw [hn', Complex.ofReal_one, one_mul] at h
        simp only [hψ, Complex.ofReal_add, add_mul, Complex.exp_add]
        rw [h, mul_left_comm, ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero, mul_one]
      have harg : toIocMod h2 0 (arg ζ) = ψ ζ := by
        rw [toIocMod_eq_iff h2]
        refine ⟨⟨hζ.1, by rw [zero_add]; exact hζ.2.le⟩, ?_⟩
        have hz : Complex.exp ((arg ζ : ℂ) * I) = Complex.exp ((ψ ζ : ℂ) * I) := by
          have h := norm_mul_exp_arg_mul_I ζ
          rw [hn, Complex.ofReal_one, one_mul] at h
          rw [h, he]
        obtain ⟨n, hn2⟩ := Complex.exp_eq_exp_iff_exists_int.1 hz
        refine ⟨n, ?_⟩
        have h3 : arg ζ = ψ ζ + n * (2 * π) := by
          have h4 := congrArg Complex.im hn2
          simpa [Complex.mul_im, Complex.add_im, Complex.mul_re] using h4
        rw [zsmul_eq_mul]
        exact h3
      show f (toIocMod h2 0 (arg ζ)) = f (ψ ζ)
      rw [harg]
    have hgt : Tendsto g (𝓝[sphere (0 : ℂ) 1] ζ₀) (𝓝 (f y)) := by
      have hft : Tendsto f (𝓝 (ψ ζ₀)) (𝓝 (f y)) := by
        rw [hψ0]
        exact hfy
      exact (hft.comp (hψc.tendsto.mono_left nhdsWithin_le_nhds)).congr'
        (hgψ.mono fun ζ h => h.symm)
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hgδ⟩ := Metric.mem_nhdsWithin_iff.1 (hgt (ball_mem_nhds (f y) (half_pos hε)))
    set K : ℝ := 4 / δ ^ 2 * (2 * L) with hK
    have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL 0)
    have hK0 : 0 ≤ K := by positivity
    have hsmall : ∀ᶠ w in 𝓝 ζ₀, (1 - ‖w‖ ^ 2) * K < ε / 2 := by
      have hc : Continuous fun w : ℂ => (1 - ‖w‖ ^ 2) * K := by fun_prop
      have h0 : (1 - ‖ζ₀‖ ^ 2) * K = 0 := by rw [hζ₀n]; ring
      exact hc.continuousAt.eventually_lt continuousAt_const (by rw [h0]; exact half_pos hε)
    have hnear : ∀ᶠ w in 𝓝 ζ₀, dist w ζ₀ < δ / 2 := Metric.eventually_nhds_iff_ball.2
      ⟨δ / 2, half_pos hδ, fun w hw => hw⟩
    filter_upwards [nhdsWithin_le_nhds hsmall, nhdsWithin_le_nhds hnear, self_mem_nhdsWithin]
      with w hsm hnw hw
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
    have hw0 : 0 ≤ 1 - ‖w‖ ^ 2 := by
      have := norm_nonneg w
      nlinarith
    have hb : ∀ ζ ∈ sphere (0 : ℂ) 1,
        P w ζ * |g ζ - f y| ≤ P w ζ * (ε / 2) + (1 - ‖w‖ ^ 2) * K := by
      intro ζ hζ
      by_cases hd : dist ζ ζ₀ < δ
      · have h := hgδ ⟨hd, hζ⟩
        rw [mem_preimage, mem_ball, Real.dist_eq] at h
        exact (mul_le_mul_of_nonneg_left h.le (hP0 w hw ζ hζ)).trans
          (le_add_of_nonneg_right (mul_nonneg hw0 hK0))
      · rw [not_lt] at hd
        have hfar : δ / 2 ≤ ‖ζ - w‖ := by
          rw [← dist_eq_norm]
          have := dist_triangle ζ w ζ₀
          linarith
        have hPe : P w ζ = (1 - ‖w‖ ^ 2) / ‖ζ - w‖ ^ 2 := by
          have h : P w ζ = poissonKernel 0 w ζ := by
            rw [poissonKernel_eq_re_herglotzRieszKernel]
            rfl
          rw [h, poissonKernel_def, sub_zero, sub_zero, mem_sphere_zero_iff_norm.1 hζ, one_pow]
        have hPle : P w ζ ≤ (1 - ‖w‖ ^ 2) * (4 / δ ^ 2) := by
          rw [hPe, div_eq_mul_inv]
          refine mul_le_mul_of_nonneg_left ?_ hw0
          have h4 : (4 : ℝ) / δ ^ 2 = ((δ / 2) ^ 2)⁻¹ := by
            rw [div_pow, inv_div]
            norm_num
          rw [h4]
          exact inv_anti₀ (pow_pos (half_pos hδ) 2) (pow_le_pow_left₀ (half_pos hδ).le hfar 2)
        have h2L : |g ζ - f y| ≤ 2 * L := by
          have := abs_sub (g ζ) (f y)
          linarith [hgL ζ, hL y]
        refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (hP0 w hw ζ hζ) (half_pos hε).le))
        rw [hK, ← mul_assoc]
        exact mul_le_mul hPle h2L (abs_nonneg _) (mul_nonneg hw0 (by positivity))
    have hmain : |(F w).re - f y| ≤ ε / 2 + (1 - ‖w‖ ^ 2) * K := by
      have hav : circleAverage (fun ζ => P w ζ * |g ζ - f y|) 0 1
          ≤ ε / 2 + (1 - ‖w‖ ^ 2) * K := by
        have i1 : CircleIntegrable (fun ζ => P w ζ * |g ζ - f y|) 0 1 :=
          hPi w hw (fun ζ => |g ζ - f y|) (continuous_abs.measurable.comp (hgm.sub_const _))
            (L + |f y|) fun ζ => by
              rw [abs_abs]
              exact (abs_sub _ _).trans (by linarith [hgL ζ])
        have i2 : CircleIntegrable (fun ζ => P w ζ * (ε / 2)) 0 1 :=
          hPi w hw (fun _ => ε / 2) measurable_const |ε / 2| fun _ => le_rfl
        have i3 : CircleIntegrable (fun _ : ℂ => (1 - ‖w‖ ^ 2) * K) 0 1 :=
          circleIntegrable_const _ 0 1
        have i23 : CircleIntegrable (fun ζ => P w ζ * (ε / 2) + (1 - ‖w‖ ^ 2) * K) 0 1 := i2.add i3
        refine (circleAverage_mono i1 i23 fun ζ hζ => hb ζ (by rwa [abs_one] at hζ)).trans ?_
        rw [show (fun ζ => P w ζ * (ε / 2) + (1 - ‖w‖ ^ 2) * K)
            = (fun ζ => P w ζ * (ε / 2)) + fun _ => (1 - ‖w‖ ^ 2) * K from rfl,
          circleAverage_add i2 i3, hconst w hw, circleAverage_const]
      refine le_trans ?_ hav
      exact hbound w hw (f y) (fun ζ => |g ζ - f y|)
        (continuous_abs.measurable.comp (hgm.sub_const _)) (L + |f y|)
        (fun ζ => by
          rw [abs_abs]
          exact (abs_sub _ _).trans (by linarith [hgL ζ])) fun ζ _ => le_rfl
    rw [Real.dist_eq]
    linarith

end IGBlueprint.Fill
end

section
/-! The field of a region, from the field of the disk without its centre pulled back by a chart. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric Function TopologicalSpace
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Fill
open IGBlueprint IGBlueprint.Lib LQGMetric QuantumZipper
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal

theorem integrable_mul_test {U : Window} {f : ℂ → ℝ} (hf : LocallyIntegrableOn f (points U))
    (φ : Test U) : Integrable fun z => f z * φ z := by
  have hK : IsCompact (tsupport (φ : ℂ → ℝ)) := φ.hasCompactSupport
  have h := (hf.integrableOn_compact_subset φ.tsupport_subset hK).mul_continuousOn
    (g' := (φ : ℂ → ℝ)) φ.continuous.continuousOn hK
  refine (integrableOn_iff_integrable_of_support_subset ?_).1 h
  intro z hz
  exact subset_tsupport _ (right_ne_zero_of_mul hz)

theorem regular_add {U : Window} {f g : ℂ → ℝ} (hf : LocallyIntegrableOn f (points U))
    (hg : LocallyIntegrableOn g (points U)) :
    regular U (fun z => f z + g z) = regular U f + regular U g := by
  have hfg : LocallyIntegrableOn (fun z => f z + g z) (points U) := hf.add hg
  ext φ
  change regular U (fun z => f z + g z) φ = regular U f φ + regular U g φ
  rw [N25_2.regular_apply hfg, N25_2.regular_apply hf, N25_2.regular_apply hg,
    ← integral_add (integrable_mul_test hf φ) (integrable_mul_test hg φ)]
  exact integral_congr_ae (Eventually.of_forall fun z => by ring)

theorem map_eq_gffLaw_win {U : Window} (hU : ZBAdmissible U) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {h : Ω → Fld U} {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points U))
    (hG : GFF P h m) : P.map h = gffLaw U m := by
  obtain ⟨-, hh, hZ⟩ := (N25_2.gff_iff hm).1 hG
  obtain ⟨-, -, hZ'⟩ := (N25_2.gff_iff hm).1 (N25_2.gff_gffLaw hU hm)
  have e1 := N25_2.map_eq_gffLaw_zero hU hZ
  have e2 := N25_2.map_eq_gffLaw_zero hU hZ'
  have hs := N25_2.measurable_sub_fld (W := U) (regular U m)
  have ha := N25_2.measurable_add_fld (W := U) (regular U m)
  have e3 : P.map (fun ω => h ω - regular U m) =
      (gffLaw U m).map (fun T => T - regular U m) := by
    rw [e1, ← e2]
    rfl
  calc P.map h = (P.map (fun ω => h ω - regular U m)).map (fun T => T + regular U m) := by
        rw [Measure.map_map (f := fun ω => h ω - regular U m) ha (hs.comp hh)]
        congr 1
        funext ω
        simp
    _ = ((gffLaw U m).map (fun T => T - regular U m)).map (fun T => T + regular U m) := by
        rw [e3]
    _ = gffLaw U m := by
        rw [Measure.map_map ha hs]
        have : ((fun T => T + regular U m) ∘ fun T => T - regular U m) = id := by
          funext T
          simp
        rw [this, Measure.map_id]

theorem gffLaw_shift {U : Window} (hU : ZBAdmissible U) {m g : ℂ → ℝ}
    (hm : LocallyIntegrableOn m (points U)) (hg : LocallyIntegrableOn g (points U)) :
    (gffLaw U m).map (fun T => T + regular U g) = gffLaw U (fun z => m z + g z) := by
  obtain ⟨hP, -, hZ⟩ := (N25_2.gff_iff hm).1 (N25_2.gff_gffLaw hU hm)
  have ha := N25_2.measurable_add_fld (W := U) (regular U g)
  have hmg : LocallyIntegrableOn (fun z => m z + g z) (points U) := hm.add hg
  have hG : GFF ((gffLaw U m).map fun T => T + regular U g) id (fun z => m z + g z) := by
    refine (N25_2.gff_iff hmg).2 ⟨?_, measurable_id, ?_⟩
    · exact (Measure.isProbabilityMeasure_map_iff ha.aemeasurable).2 hP
    · refine InteractingSLE.WangWu.isZeroBoundaryGFF_of_map_eq hZ (N25_2.measurable_sub_fld _) ?_
      rw [Measure.map_map (show Measurable (fun ω : Fld U => id ω - regular U (fun z => m z + g z))
        from N25_2.measurable_sub_fld _) ha]
      congr 1
      funext T
      simp only [Function.comp_apply, id, regular_add hm hg]
      abel
  have h := map_eq_gffLaw_win hU hmg hG
  rwa [Measure.map_id] at h

theorem push_apply {φ : ℂ → ℂ} {U V : Opens ℂ} (hφ : IsConformalBijection φ U V) (g : TestOn U)
    {y : ℂ} (hy : y ∈ (V : Set ℂ)) :
    confPushTest hφ g y
      = ‖deriv (invFunOn φ U) y‖ ^ 2 * g (invFunOn φ U y) := by
  change (V : Set ℂ).indicator
    (fun y => ‖deriv (invFunOn φ U) y‖ ^ 2 * g (invFunOn φ U y)) y = _
  rw [Set.indicator_of_mem hy]

/-- Two test functions with the same integrals against continuous functions are equal. -/
theorem test_eq_of_integral {W : Window} (a b : Test W)
    (h : ∀ u : ℂ → ℝ, Continuous u → ∫ y, u y * a y = ∫ y, u y * b y) : a = b := by
  set d : ℂ → ℝ := fun y => a y - b y with hd
  have hdc : Continuous d := a.continuous.sub b.continuous
  have hds : HasCompactSupport d := HasCompactSupport.sub a.hasCompactSupport b.hasCompactSupport
  have hi : ∀ c : Test W, Integrable fun y => d y * c y := fun c =>
    (hdc.mul c.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left (f := d) c.hasCompactSupport)
  have h0 : ∫ y, d y * d y = 0 := by
    have e : (fun y => d y * d y) = fun y => d y * a y - d y * b y := by
      funext y
      simp only [hd]
      ring
    rw [e, integral_sub (hi a) (hi b), h d hdc, sub_self]
  have hz : ∀ y, d y = 0 := by
    intro y
    by_contra hy
    have := Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume)
      (f := fun y => d y * d y) (x := y) (hdc.mul hdc)
      (HasCompactSupport.mul_left (f := d) hds) (fun z => mul_self_nonneg _)
      (mul_ne_zero hy hy)
    exact this.ne' h0
  ext y
  exact sub_eq_zero.1 (hz y)

theorem asTest_le {V U : Window} (h : V ≤ U) (χ : Test V) (z : ℂ) : asTest U χ z = χ z :=
  IGBlueprint.Lib.N4_7.asTest_apply h χ z

/-- The disk field with a continuous mean, from the pulled-back field off the centre. -/
theorem disk_field {m1 mD g : ℂ → ℝ} (hmD : ContinuousOn mD D)
    (hm1 : LocallyIntegrableOn m1 D) (hg : LocallyIntegrableOn g D)
    (hsum : (fun z => m1 z + g z) = mD)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (y : Ω → Fld pWin)
    (hlaw : HasLawOn P y ((gffLaw dWin m1).map (restrictField pWin))) :
    ∃ HD : Ω → Fld dWin, Measurable HD ∧ GFF P HD mD ∧
      ∀ᵐ ω ∂P, restrictField pWin (HD ω) = y ω + regular pWin g := by
  have hadm : ZBAdmissible dWin :=
    zbAdmissible_of_isBounded (by rw [show (dWin : Set ℂ) = D from points_dWin, D_ball]
                                  exact isBounded_ball)
  have hm1' : LocallyIntegrableOn m1 (points dWin) := by rwa [points_dWin]
  have hg' : LocallyIntegrableOn g (points dWin) := by rwa [points_dWin]
  have hmD' : LocallyIntegrableOn mD (points dWin) := by
    rw [points_dWin]
    exact hmD.locallyIntegrableOn isOpen_D.measurableSet
  have hr : Measurable (restrictField pWin : Fld dWin → Fld pWin) :=
    IGBlueprint.Lib.N2_3R.measurable_restrictField pWin_le
  obtain ⟨Ψ, hΨ, hfill⟩ := fill_point hmD
  set y' : Ω → Fld pWin := hlaw.1.mk y with hy'
  have hy'm : Measurable y' := hlaw.1.measurable_mk
  have hy'e : y =ᵐ[P] y' := hlaw.1.ae_eq_mk
  have ha := N25_2.measurable_add_fld (W := pWin) (regular pWin g)
  have had := N25_2.measurable_add_fld (W := dWin) (regular dWin g)
  set z : Ω → Fld pWin := fun ω => y' ω + regular pWin g with hz
  have hzm : Measurable z := ha.comp hy'm
  have hcomm : ∀ h : Fld dWin, restrictField pWin (h + regular dWin g)
      = restrictField pWin h + regular pWin g := by
    intro h
    ext φ
    change restrictField pWin (h + regular dWin g) φ
      = restrictField pWin h φ + regular pWin g φ
    rw [IGBlueprint.Lib.N2_3R.restrictField_apply pWin_le,
      IGBlueprint.Lib.N2_3R.restrictField_apply pWin_le]
    change h (asTest dWin φ) + regular dWin g (asTest dWin φ) = _
    have hgp : LocallyIntegrableOn g (points pWin) := by
      rw [points_pWin]
      exact hg.mono_set sdiff_subset
    rw [N25_2.regular_apply hg', N25_2.regular_apply hgp]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [asTest_le pWin_le]
  have hzlaw : P.map z = (gffLaw dWin mD).map (restrictField pWin) := by
    have e1 : P.map z = (P.map y').map (fun T => T + regular pWin g) := by
      rw [Measure.map_map ha hy'm]
      rfl
    have e2 : P.map y' = (gffLaw dWin m1).map (restrictField pWin) := by
      rw [← hlaw.2]
      exact Measure.map_congr hy'e.symm
    have e3 : (fun T => T + regular pWin g) ∘ (restrictField pWin : Fld dWin → Fld pWin)
        = restrictField pWin ∘ fun T => T + regular dWin g := by
      funext h
      exact (hcomm h).symm
    rw [e1, e2, Measure.map_map ha hr, e3, ← Measure.map_map hr had,
      gffLaw_shift hadm hm1' hg', hsum]
  set HD : Ω → Fld dWin := fun ω => Ψ (z ω) with hHD
  have hHDm : Measurable HD := hΨ.comp hzm
  have hHDlaw : P.map HD = gffLaw dWin mD := by
    have e : P.map HD = (P.map z).map Ψ := by
      rw [Measure.map_map hΨ hzm]
      rfl
    have e2 : Ψ ∘ (restrictField pWin : Fld dWin → Fld pWin) =ᵐ[gffLaw dWin mD] id := hfill
    rw [e, hzlaw, Measure.map_map hΨ hr, Measure.map_congr e2, Measure.map_id]
  obtain ⟨-, -, hZ⟩ := (N25_2.gff_iff hmD').1 (N25_2.gff_gffLaw hadm hmD')
  have hG : GFF P HD mD := by
    refine (N25_2.gff_iff hmD').2 ⟨inferInstance, hHDm, ?_⟩
    refine InteractingSLE.WangWu.isZeroBoundaryGFF_of_map_eq hZ
      ((N25_2.measurable_sub_fld _).comp hHDm) ?_
    have e : P.map (fun ω => HD ω - regular dWin mD)
        = (P.map HD).map (fun T => T - regular dWin mD) := by
      rw [Measure.map_map (N25_2.measurable_sub_fld _) hHDm]
      rfl
    rw [e, hHDlaw]
    rfl
  refine ⟨HD, hHDm, hG, ?_⟩
  have : StandardBorelSpace (Fld pWin) := standardBorelSpace_distOn pWin
  obtain ⟨f, hf⟩ := exists_measurableEmbedding_real (Fld pWin)
  have hQ : ∀ᵐ w ∂(P.map z), f (restrictField pWin (Ψ w)) = f w := by
    rw [hzlaw]
    refine (ae_map_iff hr.aemeasurable ?_).2 ?_
    · exact measurableSet_eq_fun (hf.measurable.comp (hr.comp hΨ)) hf.measurable
    · filter_upwards [hfill] with h hh
      rw [hh]
  filter_upwards [ae_of_ae_map hzm.aemeasurable hQ, hy'e] with ω h1 h2
  rw [h2]
  exact hf.injective h1

/-- The field of the region `U`, when the field off the point `0`, pulled back by the chart `F`
of the disk, has the law of the field of the disk off the centre. -/
theorem field_core {F : ℂ → ℂ} {U U0 : Set ℂ} (hU0 : U0 = U \ {0}) (hUo : IsOpen U) (hFd : DifferentiableOn ℂ F D)
    (hFb : BijOn F D U) (hF0 : F 0 = 0) {mD : ℂ → ℝ} (hmD : InnerProductSpace.HarmonicOnNhd mD D)
    (c : ℝ) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (x : Ω → Fld (win U0))
    (hlaw : HasLawOn P (fun ω => pullAdd pWin F (fun _ => 0) (x ω))
      ((gffLaw dWin (fun z => mD z + c * Real.log (‖z‖⁻¹))).map (restrictField pWin))) :
    ∃ (m : ℂ → ℝ) (H : Ω → Fld (win U)),
      ((win U : Set ℂ).Nonempty ∧ ZBAdmissible (win U)) ∧ IsConnected (points (win U)) ∧
      (0 : ℂ) ∈ points (win U) ∧ win U ≠ ⊤ ∧ InnerProductSpace.HarmonicOnNhd m (points (win U)) ∧
      Measurable H ∧ GFF P H m ∧
      ∀ᵐ ω ∂P, restrictField (win U0) (H ω)
        = x ω + regular (win U0) (fun z => c * Real.log ‖z‖) := by
  subst hU0
  have h0D : (0 : ℂ) ∈ D := by rw [D_ball]; exact mem_ball_self one_pos
  have h0U : (0 : ℂ) ∈ U := hF0 ▸ hFb.mapsTo h0D
  have hU0o : IsOpen (U \ {0}) := hUo.sdiff isClosed_singleton
  have hpU : points (win U) = U := hUo.interior_eq
  have hpU0 : points (win (U \ {0})) = U \ {0} := hU0o.interior_eq
  have hpU' : ((win U : Opens ℂ) : Set ℂ) = U := hpU
  have hpU0' : ((win (U \ {0}) : Opens ℂ) : Set ℂ) = U \ {0} := hpU0
  have hpd : ((dWin : Opens ℂ) : Set ℂ) = D := points_dWin
  have hpp : ((pWin : Opens ℂ) : Set ℂ) = D \ {0} := points_pWin
  have hle : win (U \ {0}) ≤ win U := interior_mono sdiff_subset
  have hF : IsConformalBijection F dWin (win U) := by
    refine ⟨?_, ?_⟩
    · rw [hpd]; exact hFd
    · rw [hpd, hpU']; exact hFb
  set G : ℂ → ℂ := invFunOn F (dWin : Set ℂ) with hGd
  have hG : IsConformalBijection G (win U) dWin :=
    SupercriticalConformalCovariance.GM24.isConformalBijection_invFunOn hF
  have hGd' : DifferentiableOn ℂ G U := by rw [← hpU']; exact hG.1
  have hGb : BijOn G U D := by rw [← hpU', ← hpd]; exact hG.2
  have hGF : ∀ w ∈ D, G (F w) = w := fun w hw =>
    (show InjOn F (dWin : Set ℂ) by rw [hpd]; exact hFb.injOn).leftInvOn_invFunOn
      (by rw [hpd]; exact hw)
  have hFG : ∀ z ∈ U, F (G z) = z := fun z hz => by
    obtain ⟨w, hw, rfl⟩ := hFb.surjOn hz
    rw [hGF w hw]
  have hG0 : G 0 = 0 := by
    have := hGF 0 h0D
    rwa [hF0] at this
  have hG0' : ∀ z ∈ U, z ≠ 0 → G z ≠ 0 := fun z hz hz0 h =>
    hz0 (hGb.injOn hz h0U (h.trans hG0.symm))
  -- the window `U` is proper
  have hadmD : ZBAdmissible dWin :=
    zbAdmissible_of_isBounded (by rw [show (dWin : Set ℂ) = D from points_dWin, D_ball]
                                  exact isBounded_ball)
  have hadmU : ZBAdmissible (win U) := zbAdmissible_of_conf hG hadmD
  have hconn : IsConnected U := by
    rw [← hFb.image_eq]
    refine IsConnected.image ?_ F hFd.continuousOn
    rw [D_ball]
    exact (convex_ball (0 : ℂ) 1).isConnected (nonempty_ball.2 one_pos)
  have hne : win U ≠ ⊤ := by
    intro htop
    have hU : U = univ := by
      rw [← hpU', htop]
      rfl
    have hGa : Differentiable ℂ G := by
      rw [← differentiableOn_univ, ← hU]; exact hGd'
    have hGbd : Bornology.IsBounded (range G) := by
      refine (isBounded_ball (x := (0 : ℂ)) (r := 1)).subset ?_
      rintro w ⟨z, rfl⟩
      rw [← D_ball]
      exact hGb.mapsTo (hU ▸ mem_univ z)
    obtain ⟨a, ha⟩ := Differentiable.exists_const_forall_eq_of_bounded hGa hGbd
    have h1 : (1 : ℂ) ∈ U := hU ▸ mem_univ 1
    exact one_ne_zero (hGb.injOn h1 h0U ((ha 1).trans (ha 0).symm))
  -- the mean
  have hGan : ∀ z ∈ U, AnalyticAt ℂ G z := fun z hz => hGd'.analyticAt (hUo.mem_nhds hz)
  have hdG : DifferentiableOn ℂ (dslope G 0) U :=
    (Complex.differentiableOn_dslope (hUo.mem_nhds h0U)).2 hGd'
  have hdan : ∀ z ∈ U, AnalyticAt ℂ (dslope G 0) z := fun z hz => hdG.analyticAt (hUo.mem_nhds hz)
  have hdne : ∀ z ∈ U, dslope G 0 z ≠ 0 := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      rw [dslope_same]
      intro h
      have h1 : HasDerivAt G (deriv G 0) 0 := (hGan 0 h0U).differentiableAt.hasDerivAt
      have h2 : HasDerivAt F (deriv F (G 0)) (G 0) := by
        rw [hG0]
        exact (hFd.differentiableAt (isOpen_D.mem_nhds h0D)).hasDerivAt
      have h3 := h2.comp 0 h1
      have h4 : HasDerivAt (F ∘ G) 1 0 := by
        refine (hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq ?_
        filter_upwards [hUo.mem_nhds h0U] with w hw using hFG w hw
      have h5 := h4.unique h3
      rw [h, mul_zero] at h5
      exact one_ne_zero h5
    · rw [dslope_of_ne _ hz0, slope_def_field, hG0, sub_zero, sub_zero]
      exact div_ne_zero (hG0' z hz hz0) hz0
  set k : ℂ → ℝ := fun z => -(c * Real.log ‖dslope G 0 z‖) with hk
  have hkh : ∀ z ∈ U, InnerProductSpace.HarmonicAt k z := fun z hz => by
    have h := ((hdan z hz).harmonicAt_log_norm (hdne z hz)).const_smul (c := -c)
    have e : k = (-c) • fun w => Real.log ‖dslope G 0 w‖ := by
      funext w
      simp only [hk, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e]
    exact h
  have hmh : ∀ z ∈ U, InnerProductSpace.HarmonicAt (mD ∘ G) z := fun z hz => by
    have hGz : G z ∈ D := hGb.mapsTo hz
    obtain ⟨r, hr, hrD⟩ := Metric.isOpen_iff.1 isOpen_D (G z) hGz
    obtain ⟨Φ, hΦ, hΦe⟩ := (hmD.mono hrD).exists_analyticOnNhd_ball_re_eq
    have h1 : AnalyticAt ℂ (Φ ∘ G) z := (hΦ (G z) (mem_ball_self hr)).comp (hGan z hz)
    refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 h1.harmonicAt_re
    have h2 : ∀ᶠ w in 𝓝 z, G w ∈ ball (G z) r :=
      (hGan z hz).continuousAt.preimage_mem_nhds (ball_mem_nhds _ hr)
    filter_upwards [h2] with w hw
    exact hΦe hw
  set m : ℂ → ℝ := fun z => (mD ∘ G) z + k z with hm
  have hmH : InnerProductSpace.HarmonicOnNhd m (points (win U)) := by
    rw [hpU]
    exact fun z hz => (hmh z hz).add (hkh z hz)
  -- the disk field
  set g : ℂ → ℝ := fun z => c * Real.log ‖z‖ with hg
  set m1 : ℂ → ℝ := fun z => mD z + c * Real.log (‖z‖⁻¹) with hm1d
  have hgl : LocallyIntegrable g volume := by
    have := QuantumZipper.K3.locallyIntegrable_log_norm.smul c
    exact this
  have hsum : (fun z => m1 z + g z) = mD := by
    funext z
    simp only [hm1d, hg, Real.log_inv]
    ring
  have hm1l : LocallyIntegrableOn m1 D := by
    have e : m1 = fun z => mD z - g z := by
      funext z
      have := congrFun hsum z
      linarith
    rw [e]
    exact ((hmD.contDiffOn.continuousOn).locallyIntegrableOn isOpen_D.measurableSet).sub
      (hgl.locallyIntegrableOn _)
  have hmDc : ContinuousOn mD D := fun z hz => (hmD z hz).1.continuousAt.continuousWithinAt
  obtain ⟨HD, hHDm, hHDG, hHDr⟩ := disk_field hmDc hm1l (hgl.locallyIntegrableOn _) hsum
    (fun ω => pullAdd pWin F (fun _ => 0) (x ω)) hlaw
  -- pull the disk field to `U`
  have hmD' : LocallyIntegrableOn mD (points dWin) := by
    rw [points_dWin]
    exact hmDc.locallyIntegrableOn isOpen_D.measurableSet
  have hmGl : LocallyIntegrableOn (mD ∘ G) (points (win U)) := by
    rw [hpU]
    exact ContinuousOn.locallyIntegrableOn
      (fun z hz => (hmh z hz).1.continuousAt.continuousWithinAt) hUo.measurableSet
  have hkl : LocallyIntegrableOn k (points (win U)) := by
    rw [hpU]
    exact ContinuousOn.locallyIntegrableOn
      (fun z hz => (hkh z hz).1.continuousAt.continuousWithinAt) hUo.measurableSet
  have hml : LocallyIntegrableOn m (points (win U)) := hmGl.add hkl
  set H : Ω → Fld (win U) := fun ω => distPullback hG (HD ω) + regular (win U) k with hH
  have hHm : Measurable H := by
    refine measurable_distOn_iff.2 fun ψ => ?_
    exact ((measurable_distOn_apply (confPushTest hG ψ)).comp hHDm).add_const
      (regular (win U) k ψ)
  obtain ⟨-, -, hZ⟩ := (N25_2.gff_iff hmD').1 hHDG
  have hHG : GFF P H m := by
    refine (N25_2.gff_iff hml).2 ⟨inferInstance, hHm, ?_⟩
    have e : (fun ω => H ω - regular (win U) m)
        = fun ω => distPullback hG (HD ω - regular dWin mD) := by
      funext ω
      ext ψ
      have e1 : regular (win U) m = regular (win U) (mD ∘ G) + regular (win U) k :=
        regular_add hmGl hkl
      have e2 : regular dWin mD (confPushTest hG ψ) = regular (win U) (mD ∘ G) ψ := by
        rw [N25_2.regular_apply hmD', N25_2.regular_apply hmGl,
          integral_mul_confPushTest hG ψ mD]
        rfl
      change HD ω (confPushTest hG ψ) + regular (win U) k ψ - regular (win U) m ψ
        = HD ω (confPushTest hG ψ) - regular dWin mD (confPushTest hG ψ)
      rw [e1, e2]
      change HD ω (confPushTest hG ψ) + regular (win U) k ψ
        - (regular (win U) (mD ∘ G) ψ + regular (win U) k ψ) = _
      ring
    rw [e]
    exact isZeroBoundaryGFF_distPullback hG hZ
  refine ⟨m, H, ⟨?_, hadmU⟩, ?_, ?_, hne, hmH, hHm, hHG, ?_⟩
  · rw [hpU']; exact ⟨0, h0U⟩
  · rw [hpU]; exact hconn
  · rw [hpU]; exact h0U
  -- the restriction off the centre
  have hF' : IsConformalBijection F pWin (win (U \ {0})) := by
    refine ⟨?_, ?_⟩
    · rw [hpp]; exact hFd.mono sdiff_subset
    · rw [hpp, hpU0']
      refine ⟨fun w hw => ⟨hFb.mapsTo hw.1, fun h => hw.2 ?_⟩, hFb.injOn.mono sdiff_subset,
        fun z hz => ?_⟩
      · exact hFb.injOn hw.1 h0D (h.trans hF0.symm)
      · refine ⟨G z, ⟨hGb.mapsTo hz.1, hG0' z hz.1 hz.2⟩, hFG z hz.1⟩
  have hG' : IsConformalBijection G (win (U \ {0})) pWin := by
    refine ⟨?_, ?_⟩
    · rw [hpU0']; exact hGd'.mono sdiff_subset
    · rw [hpp, hpU0']
      refine ⟨fun z hz => ⟨hGb.mapsTo hz.1, hG0' z hz.1 hz.2⟩, hGb.injOn.mono sdiff_subset,
        fun w hw => ?_⟩
      refine ⟨F w, ⟨hFb.mapsTo hw.1, fun h => hw.2 ?_⟩, hGF w hw.1⟩
      exact hFb.injOn hw.1 h0D (h.trans hF0.symm)
  have hFF : ∀ w ∈ D \ {0}, invFunOn G ((win (U \ {0}) : Opens ℂ) : Set ℂ) w = F w := by
    intro w hw
    have hmem : F w ∈ ((win (U \ {0}) : Opens ℂ) : Set ℂ) :=
      hF'.2.mapsTo (by rw [hpp]; exact hw)
    have h := hG'.2.injOn.leftInvOn_invFunOn hmem
    rwa [hGF w hw.1] at h
  have hsame : ∀ χ : Test (win (U \ {0})),
      confPushTest hG (asTest (win U) χ) = asTest dWin (confPushTest hG' χ) := by
    intro χ
    refine test_eq_of_integral _ _ fun u _ => ?_
    have e : (fun y => u y * asTest dWin (confPushTest hG' χ) y)
        = fun y => u y * confPushTest hG' χ y := by
      funext y
      rw [asTest_le pWin_le]
    rw [e, integral_mul_confPushTest hG (asTest (win U) χ) u, integral_mul_confPushTest hG' χ u]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [asTest_le hle]
  have hpull : ∀ ω, ∀ χ : Test (win (U \ {0})),
      pullAdd pWin F (fun _ => 0) (x ω) (confPushTest hG' χ) = x ω χ := by
    intro ω
    have hex : ∃ kk : Fld pWin, PullAdd F (fun _ => 0) (x ω) kk := by
      refine ⟨distPullback hF' (x ω), fun φ => ⟨confPushTest hF' φ, ?_, fun w hw => ?_, ?_⟩⟩
      · refine (confPushTest hF' φ).tsupport_subset.trans ?_
        intro z hz
        rw [hpU0'] at hz
        refine ⟨G z, ?_, hFG z hz.1⟩
        rw [points_pWin]
        exact ⟨hGb.mapsTo hz.1, hG0' z hz.1 hz.2⟩
      · have hw' : w ∈ D \ {0} := by rwa [points_pWin] at hw
        have hFw : F w ∈ ((win (U \ {0}) : Opens ℂ) : Set ℂ) :=
          hF'.2.mapsTo (by rw [hpp]; exact hw')
        have hinv : invFunOn F (pWin : Set ℂ) (F w) = w :=
          hF'.2.injOn.leftInvOn_invFunOn (by rw [hpp]; exact hw')
        rw [push_apply hF' φ hFw, hinv]
        have hI := SupercriticalConformalCovariance.GM24.isConformalBijection_invFunOn hF'
        have h1 : HasDerivAt (invFunOn F (pWin : Set ℂ))
            (deriv (invFunOn F (pWin : Set ℂ)) (F w)) (F w) :=
          (hI.1.differentiableAt ((win (U \ {0})).isOpen.mem_nhds hFw)).hasDerivAt
        have h2 : HasDerivAt F (deriv F w) w :=
          (hF'.1.differentiableAt (pWin.isOpen.mem_nhds (by rw [hpp]; exact hw'))).hasDerivAt
        have h3 := h1.comp w h2
        have h4 : HasDerivAt (invFunOn F (pWin : Set ℂ) ∘ F) 1 w := by
          refine (hasDerivAt_id w).congr_of_eventuallyEq ?_
          filter_upwards [pWin.isOpen.mem_nhds (show w ∈ (pWin : Set ℂ) by rw [hpp]; exact hw')]
            with v hv using hF'.2.injOn.leftInvOn_invFunOn hv
        have h5 := h4.unique h3
        have h6 : ‖deriv (invFunOn F (pWin : Set ℂ)) (F w)‖ * ‖deriv F w‖ = 1 := by
          rw [← norm_mul, ← h5, norm_one]
        linear_combination (φ w * (‖deriv (invFunOn F (pWin : Set ℂ)) (F w)‖
          * ‖deriv F w‖ + 1)) * h6
      · simp only [zero_mul, integral_zero, add_zero]
        rfl
    intro χ
    have hspec : PullAdd F (fun _ => 0) (x ω) (pullAdd pWin F (fun _ => 0) (x ω)) :=
      Classical.epsilon_spec hex
    obtain ⟨ψ, -, hψ, hval⟩ := hspec (confPushTest hG' χ)
    have hψχ : ψ = χ := by
      ext z
      by_cases hz : z ∈ U \ {0}
      · have hw : G z ∈ D \ {0} := ⟨hGb.mapsTo hz.1, hG0' z hz.1 hz.2⟩
        have h := hψ (G z) (by rw [points_pWin]; exact hw)
        rw [hFG z hz.1] at h
        have hwp : G z ∈ (pWin : Set ℂ) := by rw [hpp]; exact hw
        have hd : deriv (invFunOn G ((win (U \ {0}) : Opens ℂ) : Set ℂ)) (G z) = deriv F (G z) := by
          refine Filter.EventuallyEq.deriv_eq ?_
          filter_upwards [pWin.isOpen.mem_nhds hwp] with v hv
          exact hFF v (by rwa [hpp] at hv)
        rw [push_apply hG' χ hwp, hd, hFF (G z) hw, hFG z hz.1] at h
        have hdne' : deriv F (G z) ≠ 0 := by
          have h1 : HasDerivAt G (deriv G z) z := (hGan z hz.1).differentiableAt.hasDerivAt
          have h2 : HasDerivAt F (deriv F (G z)) (G z) :=
            (hFd.differentiableAt (isOpen_D.mem_nhds hw.1)).hasDerivAt
          have h3 := h2.comp z h1
          have h4 : HasDerivAt (F ∘ G) 1 z := by
            refine (hasDerivAt_id z).congr_of_eventuallyEq ?_
            filter_upwards [hUo.mem_nhds hz.1] with v hv using hFG v hv
          have h5 := h4.unique h3
          intro h0
          rw [h0, zero_mul] at h5
          exact one_ne_zero h5
        have hpos : ‖deriv F (G z)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hdne')
        exact mul_right_cancel₀ hpos (h.trans (mul_comm _ _))
      · have h1 : ψ z = 0 := ψ.zero_on_compl (by
          change z ∉ ((win (U \ {0}) : Opens ℂ) : Set ℂ)
          rwa [hpU0'])
        have h2 : χ z = 0 := χ.zero_on_compl (by
          change z ∉ ((win (U \ {0}) : Opens ℂ) : Set ℂ)
          rwa [hpU0'])
        rw [h1, h2]
    rw [hval, hψχ]
    simp only [zero_mul, integral_zero, add_zero]
  filter_upwards [hHDr] with ω hω
  ext χ
  change restrictField (win (U \ {0})) (H ω) χ
    = x ω χ + regular (win (U \ {0})) g χ
  rw [IGBlueprint.Lib.N2_3R.restrictField_apply hle]
  change HD ω (confPushTest hG (asTest (win U) χ)) + regular (win U) k (asTest (win U) χ) = _
  have hHD1 : HD ω (confPushTest hG (asTest (win U) χ))
      = x ω χ + regular pWin g (confPushTest hG' χ) := by
    rw [hsame χ, ← IGBlueprint.Lib.N2_3R.restrictField_apply pWin_le, hω]
    change pullAdd pWin F (fun _ => 0) (x ω) (confPushTest hG' χ) + _ = _
    rw [hpull ω χ]
    rfl
  have hgp : LocallyIntegrableOn g (points pWin) := hgl.locallyIntegrableOn _
  have hgU0 : LocallyIntegrableOn g (points (win (U \ {0}))) := hgl.locallyIntegrableOn _
  have hgG : LocallyIntegrableOn (g ∘ G) (points (win (U \ {0}))) := by
    rw [hpU0]
    refine ContinuousOn.locallyIntegrableOn (fun z hz => ?_) hU0o.measurableSet
    refine ContinuousAt.continuousWithinAt ?_
    exact continuousAt_const.mul
      (((hGan z hz.1).continuousAt.norm).log (norm_ne_zero_iff.2 (hG0' z hz.1 hz.2)))
  have hkU0 : LocallyIntegrableOn k (points (win (U \ {0}))) := by
    refine hkl.mono_set ?_
    rw [hpU0, hpU]
    exact sdiff_subset
  have e1 : regular pWin g (confPushTest hG' χ) = ∫ z, (g ∘ G) z * χ z := by
    rw [N25_2.regular_apply hgp, integral_mul_confPushTest hG' χ g]
    rfl
  have e2 : regular (win U) k (asTest (win U) χ) = ∫ z, k z * χ z := by
    rw [N25_2.regular_apply hkl]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [asTest_le hle]
  rw [hHD1, e1, e2, N25_2.regular_apply hgU0, add_assoc,
    ← integral_add (integrable_mul_test hgG χ) (integrable_mul_test hkU0 χ)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ U \ {0}
  · have hds : dslope G 0 z = G z / z := by
      rw [dslope_of_ne _ (show z ≠ 0 from hz.2), slope_def_field, hG0, sub_zero, sub_zero]
    have hn1 : ‖G z‖ ≠ 0 := norm_ne_zero_iff.2 (hG0' z hz.1 hz.2)
    have hn2 : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz.2
    simp only [Function.comp_apply, hg, hk, hds, norm_div, Real.log_div hn1 hn2]
    ring
  · have h2 : χ z = 0 := χ.zero_on_compl (by
      change z ∉ ((win (U \ {0}) : Opens ℂ) : Set ℂ)
      rwa [hpU0'])
    simp only [h2, mul_zero, add_zero]


end IGBlueprint.Fill
end














/-! # Root of the piece `ExitField` of node 80.5 (us)

Everything above this line is a copy of `BlockQ2.lean` behind some extra imports.
`ExitField` is word for word the statement of `RootDomination.lean`.

What it rests on. Node 22.1 gives the exit law and its uniqueness. Its Gaussian clause speaks of every
test of `U` off the trace, so also of the pockets which the ray has swallowed when `ρ < q/2 - 2`.
The cuts and node 79.1 give the law of the field only outside the filled stub, and the paper (IG.tex,
"identification of an initial path") uses the exterior kernel only. But `ExitField` does not ask the
field of the exit pair to be the field of the history: only the path is prescribed. So the pockets are
not needed. It is enough to know the law of the path, from the exterior clause, and then to realize the
exit law of 22.1 on the histories. -/

namespace IGBlueprint.Root80_5

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

/-- PIECE `ExitField` (the core). On almost every fibre with the disk limit, the path read as above is,
with a field made from the history, the exit pair of the whole-plane path with drift `c`. -/
def ExitField (p : PairParameters) : Prop :=
  ∀ M : OuterObservation, M.good → M.matched p → ∀ (s : ℕ → ℝ) (μ : ℕ → Measure AnnularCut),
    selectedTransitions p M s μ → ∀ R : Measure (markedHistory M), unselectedEntrance p M s μ R →
    ∀ ζ : Measure ℝ, gaussianSteps p s ζ (R.map Prod.fst) →
    ∀ L : Kernel ℝ (markedHistory M), IsMarkovKernel L → R = Measure.bind ζ L →
    (∀ᵐ c ∂ζ, IsProbabilityMeasure (L c) ∧
      (∀ᵐ x ∂L c, Tendsto (fun n => (x.1 n).slope p) atTop (𝓝 c)) ∧
      (∀ n, Conditional (L c) (fun x => x.1 n) id
        (fun I J => HasLawOn J (fun x => restrictField I.window x.2) (I.gaussian p))) ∧
      (∀ i n, i < n → Given (L c) (fun x => x.1 n) (fun x => x.1 i) (fun J => J.growthLaw p (s i)))) →
    ∀ᵐ c ∂ζ,
      HasLawOn (L c) (fun x => M.diskFieldAtZero p x.2)
        ((M.regularDisk p c).map (restrictField (win (D \ {0})))) →
      ∀ (V : Window) (a : markedHistory M → PlaneRay), exitWindow V (win (pt ⁻¹' M.region)) →
      AEMeasurable a (L c) →
      (∀ᵐ x ∂L c, (a x).stoppedAt V ∧ (a x).canonicalTo ((a x).exitTime V) ∧
        (∀ s ≤ (a x).exitTime V, (a x).η s = ((x.1 0).geometricRay).η s) ∧
        ∃ s ≤ (x.1 0).time, ((x.1 0).geometricRay).η s ∉ points V) →
      ∃ (m : ℂ → ℝ) (G : markedHistory M → ExitPair (win (pt ⁻¹' M.region))),
        properData (win (pt ⁻¹' M.region)) m ∧ AEMeasurable G (L c) ∧
        (∀ᵐ x ∂L c, (G x).1.η = (a x).η) ∧
        ExitPrescription (p.seed c) m V ((L c).map G)

/-! ## The exterior form of the exit prescription -/

/-- `GreenGiven` with the tests restricted to a part `E` of the plane, which may be random. -/
def GreenGivenOn {Ω : Type} [mΩ : MeasurableSpace Ω] {U : Window} (P : Measure Ω)
    (G : MeasurableSpace Ω) (h M : Ω → Fld U) (A E : Ω → Set ℂ) : Prop :=
  letI := mΩ
  AEMeasurable M P ∧ (∀ B : Set (Fld U), MeasurableSet B → Known P G (M ⁻¹' B)) ∧
  ∀ φ : Test U, ∀ᵐ ω ∂P, tsupport φ ⊆ E ω →
    condExp G P (fun ω => cis (h ω φ)) ω = charGaussian (M ω φ) (greenCov (A ω) φ φ)

/-- `ExitPrescription`, word for word, except that the Gaussian clause at a record stop is asked only
for tests supported in the exterior of the trace (the unbounded component of its complement). -/
def ExteriorPrescription (p : Seed) {U : Window} (m : ℂ → ℝ) (V : Window)
    (J : Measure (ExitPair U)) : Prop :=
  GFF J Prod.snd m ∧
  (∀ᵐ x ∂J, let t := x.1.exitTime V;
             x.1.stoppedAt V ∧ x.1.admissibleTo t ∧ (p.ρ = 0 → x.1.passiveTo t)) ∧
  ∀ τ, exitStop V J τ →
    let H := fun x : ExitPair U => (τ x.1,x.1.absolute (τ x.1))
    ∃ M : ExitPair U → Fld U,
      (∀ᵐ x ∂J, x.1.grounded p m (τ x.1) (M x)) ∧
      GreenGivenOn J (readSigma J H) Prod.snd M (fun x => points U \ x.1.trace (τ x.1))
        (fun x => x.1.exterior (τ x.1))

/-- The exterior form is weaker, so what follows is not vacuous: every exit law of 22.1 has it. -/
theorem exterior_of_exit (p : Seed) {U V : Window} {m : ℂ → ℝ} {J : Measure (ExitPair U)}
    (h : ExitPrescription p m V J) : ExteriorPrescription p m V J := by
  refine ⟨h.1, h.2.1, fun τ hτ => ?_⟩
  obtain ⟨M, hM, hG⟩ := h.2.2 τ hτ
  exact ⟨M, hM, hG.1, hG.2.1, fun φ => (hG.2.2 φ).mono fun ω hω _ => hω⟩

/-- The path of a ray at the rational times. -/
def rayQ (e : PlaneRay) : ℚ → ℂ := fun r => e.η r

/-! ## The pieces -/

/-- PIECE `ExteriorExit`. The history gives an exit law in the exterior form whose path has the law of
the path `a`. The hypotheses are those of `ExitField`, word for word. -/
def ExteriorExit (p : PairParameters) : Prop :=
  ∀ M : OuterObservation, M.good → M.matched p → ∀ (s : ℕ → ℝ) (μ : ℕ → Measure AnnularCut),
    selectedTransitions p M s μ → ∀ R : Measure (markedHistory M), unselectedEntrance p M s μ R →
    ∀ ζ : Measure ℝ, gaussianSteps p s ζ (R.map Prod.fst) →
    ∀ L : Kernel ℝ (markedHistory M), IsMarkovKernel L → R = Measure.bind ζ L →
    (∀ᵐ c ∂ζ, IsProbabilityMeasure (L c) ∧
      (∀ᵐ x ∂L c, Tendsto (fun n => (x.1 n).slope p) atTop (𝓝 c)) ∧
      (∀ n, Conditional (L c) (fun x => x.1 n) id
        (fun I J => HasLawOn J (fun x => restrictField I.window x.2) (I.gaussian p))) ∧
      (∀ i n, i < n → Given (L c) (fun x => x.1 n) (fun x => x.1 i) (fun J => J.growthLaw p (s i)))) →
    ∀ᵐ c ∂ζ,
      HasLawOn (L c) (fun x => M.diskFieldAtZero p x.2)
        ((M.regularDisk p c).map (restrictField (win (D \ {0})))) →
      ∀ (V : Window) (a : markedHistory M → PlaneRay), exitWindow V (win (pt ⁻¹' M.region)) →
      AEMeasurable a (L c) →
      (∀ᵐ x ∂L c, (a x).stoppedAt V ∧ (a x).canonicalTo ((a x).exitTime V) ∧
        (∀ s ≤ (a x).exitTime V, (a x).η s = ((x.1 0).geometricRay).η s) ∧
        ∃ s ≤ (x.1 0).time, ((x.1 0).geometricRay).η s ∉ points V) →
      ∃ (m : ℂ → ℝ) (J : Measure (ExitPair (win (pt ⁻¹' M.region)))),
        properData (win (pt ⁻¹' M.region)) m ∧ ExteriorPrescription (p.seed c) m V J ∧
        J.map (fun y => rayQ y.1) = (L c).map (fun x => rayQ (a x))

/-- PIECE `ExteriorRayUnique`. The uniqueness of node 22.1 for the path, when one of the two laws is
only known in the exterior form. The compact `K` with connected complement keeps the holes of the closure
of `V` inside `U`; without it the exterior tests need not reach them. -/
def ExteriorRayUnique : Prop :=
  ∀ p : Seed, p.good → ∀ (U V : Window) (m : ℂ → ℝ), properData U m → exitWindow V U →
    (∃ K : Set ℂ, IsCompact K ∧ closure (points V) ⊆ K ∧ K ⊆ points U ∧ IsConnected Kᶜ) →
    ∀ J J₀ : Measure (ExitPair U), ExteriorPrescription p m V J → ExitPrescription p m V J₀ →
      J.map (fun y => rayQ y.1) = J₀.map (fun y => rayQ y.1)

/-- PIECE `RayLift`. An exit law of 22.1 whose path has the law of `a` is realized on the histories,
with the path `a`. The hypotheses are those of `ExitField`, word for word. -/
def RayLift (p : PairParameters) : Prop :=
  ∀ M : OuterObservation, M.good → M.matched p → ∀ (s : ℕ → ℝ) (μ : ℕ → Measure AnnularCut),
    selectedTransitions p M s μ → ∀ R : Measure (markedHistory M), unselectedEntrance p M s μ R →
    ∀ ζ : Measure ℝ, gaussianSteps p s ζ (R.map Prod.fst) →
    ∀ L : Kernel ℝ (markedHistory M), IsMarkovKernel L → R = Measure.bind ζ L →
    (∀ᵐ c ∂ζ, IsProbabilityMeasure (L c) ∧
      (∀ᵐ x ∂L c, Tendsto (fun n => (x.1 n).slope p) atTop (𝓝 c)) ∧
      (∀ n, Conditional (L c) (fun x => x.1 n) id
        (fun I J => HasLawOn J (fun x => restrictField I.window x.2) (I.gaussian p))) ∧
      (∀ i n, i < n → Given (L c) (fun x => x.1 n) (fun x => x.1 i) (fun J => J.growthLaw p (s i)))) →
    ∀ᵐ c ∂ζ,
      HasLawOn (L c) (fun x => M.diskFieldAtZero p x.2)
        ((M.regularDisk p c).map (restrictField (win (D \ {0})))) →
      ∀ (V : Window) (a : markedHistory M → PlaneRay), exitWindow V (win (pt ⁻¹' M.region)) →
      AEMeasurable a (L c) →
      (∀ᵐ x ∂L c, (a x).stoppedAt V ∧ (a x).canonicalTo ((a x).exitTime V) ∧
        (∀ s ≤ (a x).exitTime V, (a x).η s = ((x.1 0).geometricRay).η s) ∧
        ∃ s ≤ (x.1 0).time, ((x.1 0).geometricRay).η s ∉ points V) →
      ∀ (m : ℂ → ℝ) (J₀ : Measure (ExitPair (win (pt ⁻¹' M.region)))),
        properData (win (pt ⁻¹' M.region)) m → ExitPrescription (p.seed c) m V J₀ →
        J₀.map (fun y => rayQ y.1) = (L c).map (fun x => rayQ (a x)) →
        ∃ G : markedHistory M → ExitPair (win (pt ⁻¹' M.region)), AEMeasurable G (L c) ∧
          (∀ᵐ x ∂L c, (G x).1.η = (a x).η) ∧ (L c).map G = J₀

/-! ## The root -/

theorem rho_gt (p : PairParameters) (hp : p.good) : -2 < p.ρ := by
  have hl : 0 < lam p.q := by
    show 0 < Real.pi / Real.sqrt p.q
    exact div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1.1)
  have h1 : 0 < (p.r - p.d) / lam p.q := div_pos (by linarith [hp.2.2]) hl
  have h2 : 0 < p.d / lam p.q := div_pos hp.2.1 hl
  unfold PairParameters.ρ PairParameters.left PairParameters.right
  linarith

theorem isConnected_trace (c : Curve) : IsConnected c.trace := by
  have e : c.trace = range c.rep := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht⟩, by simp [Curve.run, ht]⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t, t.2, by simp [Curve.run, t.2]⟩
  rw [e]
  exact isConnected_range c.rep.continuous

/-- Off a closed connected set through `∞`, a compact part of the component of `0` lies in a compact
part of that component with connected complement. -/
theorem exists_hull {T : Set Sph} (hTc : IsClosed T) (hT : IsPreconnected T) (hpole : pole ∈ T)
    {K₀ : Set ℂ} (hK₀ : IsCompact K₀) (hK₀R : pt '' K₀ ⊆ connectedComponentIn Tᶜ (pt 0)) :
    ∃ K : Set ℂ, IsCompact K ∧ K₀ ⊆ K ∧ pt '' K ⊆ connectedComponentIn Tᶜ (pt 0) ∧
      IsConnected Kᶜ := by
  set R := connectedComponentIn Tᶜ (pt 0) with hR
  have hRo : IsOpen R := hTc.isOpen_compl.connectedComponentIn
  have hRT : R ⊆ Tᶜ := connectedComponentIn_subset _ _
  have hmeet : ∀ x ∉ T, (T ∩ closure (connectedComponentIn Tᶜ x)).Nonempty := by
    intro x hx
    by_contra h
    have hsub : closure (connectedComponentIn Tᶜ x) ⊆ Tᶜ := fun y hy hyT => h ⟨y, hyT, hy⟩
    have hxC : x ∈ connectedComponentIn Tᶜ x := mem_connectedComponentIn hx
    have hcl : IsClosed (connectedComponentIn Tᶜ x) := by
      refine isClosed_of_closure_subset ?_
      exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
        (subset_closure hxC) hsub
    have huniv := IsClopen.eq_univ ⟨hcl, hTc.isOpen_compl.connectedComponentIn⟩ ⟨x, hxC⟩
    exact connectedComponentIn_subset Tᶜ x (huniv.symm ▸ mem_univ pole) hpole
  have hRc : IsPreconnected Rᶜ := by
    have e : Rᶜ = ⋃ x : (Rᶜ : Set Sph), (T ∪ closure (connectedComponentIn Tᶜ x.1)) := by
      apply Subset.antisymm
      · intro x hx
        refine mem_iUnion.2 ⟨⟨x, hx⟩, ?_⟩
        by_cases hxT : x ∈ T
        · exact Or.inl hxT
        · exact Or.inr (subset_closure (mem_connectedComponentIn hxT))
      · refine iUnion_subset fun x => union_subset (fun y hy h => hRT h hy) ?_
        refine closure_minimal (fun y hy h => x.2 ?_) hRo.isClosed_compl
        have hxT : x.1 ∈ Tᶜ := by
          by_contra hxT
          rw [connectedComponentIn_eq_empty hxT] at hy
          exact hy
        have h1 : connectedComponentIn Tᶜ x.1 = connectedComponentIn Tᶜ y := connectedComponentIn_eq hy
        have h2 : R = connectedComponentIn Tᶜ y := connectedComponentIn_eq h
        exact Set.mem_of_mem_of_subset (mem_connectedComponentIn hxT) (le_of_eq (h1.trans h2.symm))
    refine Eq.subst (motive := fun A : Set Sph => IsPreconnected A) e.symm ?_
    refine isPreconnected_iUnion ⟨pole, mem_iInter.2 fun _ => Or.inl hpole⟩ fun x => ?_
    by_cases hxT : x.1 ∈ T
    · rw [connectedComponentIn_eq_empty (show x.1 ∉ Tᶜ from fun h => h hxT), closure_empty,
        union_empty]
      exact hT
    · obtain ⟨y, hyT, hy⟩ := hmeet x.1 hxT
      exact IsPreconnected.union y hyT hy hT isPreconnected_connectedComponentIn.closure
  have hptc : Continuous pt := OnePoint.continuous_coe
  have hpto : IsOpenMap pt := OnePoint.isOpenEmbedding_coe.isOpenMap
  have hne : ∀ z : ℂ, pt z ≠ pole := fun z => OnePoint.coe_ne_infty z
  set S : Set Sph := pt '' K₀ with hS
  have hSc : IsClosed S := (hK₀.image hptc).isClosed
  set O := connectedComponentIn Sᶜ pole with hO
  have hOo : IsOpen O := hSc.isOpen_compl.connectedComponentIn
  have hpS : pole ∈ Sᶜ := fun ⟨z, _, h⟩ => hne z h
  have hpO : pole ∈ O := mem_connectedComponentIn hpS
  have hRO : Rᶜ ⊆ O :=
    hRc.subset_connectedComponentIn (fun h => hRT h hpole) fun x hx h => hx (hK₀R h)
  set K : Set ℂ := pt ⁻¹' Oᶜ with hK
  have himg : pt '' K = Oᶜ := by
    apply Subset.antisymm (image_preimage_subset _ _)
    intro x hx
    induction x using OnePoint.rec with
    | infty => exact absurd hpO hx
    | coe z => exact ⟨z, hx, rfl⟩
  have hKc : IsCompact K := by
    rw [OnePoint.isOpenEmbedding_coe.isEmbedding.isCompact_iff]
    change IsCompact (pt '' K)
    rw [himg]
    exact hOo.isClosed_compl.isCompact
  refine ⟨K, hKc, fun z hz h => connectedComponentIn_subset _ _ h ⟨z, hz, rfl⟩, ?_, ?_⟩
  · rw [himg]
    exact compl_subset_comm.1 hRO
  obtain ⟨M, hM0, hM⟩ := hKc.isBounded.exists_pos_norm_le
  set W : Set ℂ := (Metric.closedBall 0 M)ᶜ with hW
  have hWK : W ⊆ Kᶜ := fun z hz h => hz (mem_closedBall_zero_iff.2 (hM z h))
  have hWc : IsConnected W := by
    have e : W = (fun q : ℝ × ℂ => (q.1 : ℂ) * q.2) '' (Ioi M ×ˢ Metric.sphere (0 : ℂ) 1) := by
      ext z
      constructor
      · intro hz
        have hz' : M < ‖z‖ := by
          rw [hW, mem_compl_iff, mem_closedBall_zero_iff, not_le] at hz
          exact hz
        have h0 : (‖z‖ : ℂ) ≠ 0 := by
          exact_mod_cast (hM0.trans hz').ne'
        refine ⟨(‖z‖, z / (‖z‖ : ℂ)), ⟨hz', ?_⟩, ?_⟩
        · rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm,
            div_self (hM0.trans hz').ne']
        · exact mul_div_cancel₀ z h0
      · rintro ⟨⟨r, u⟩, ⟨hr, hu⟩, rfl⟩
        rw [hW, mem_compl_iff, mem_closedBall_zero_iff, not_le, norm_mul, Complex.norm_real,
          mem_sphere_zero_iff_norm.1 hu, mul_one, Real.norm_eq_abs,
          abs_of_pos (hM0.trans hr)]
        exact hr
    rw [e]
    have hs : IsConnected (Metric.sphere (0 : ℂ) 1) :=
      isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 zero_le_one
    exact (isConnected_Ioi.prod hs).image _
      ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd).continuousOn
  refine ⟨hWc.nonempty.mono hWK, ?_⟩
  have key : ∀ u v : Set ℂ, IsOpen u → IsOpen v → Kᶜ ⊆ u ∪ v → (Kᶜ ∩ v).Nonempty →
      ¬ (Kᶜ ∩ (u ∩ v)).Nonempty → W ⊆ u → False := by
    intro u v hu hv hsub hvne hdis hWu
    have hKo : IsOpen (Kᶜ : Set ℂ) := hKc.isClosed.isOpen_compl
    set N : Set Sph := (pt '' Metric.closedBall 0 M)ᶜ with hN
    have hNo : IsOpen N := ((isCompact_closedBall 0 M).image hptc).isClosed.isOpen_compl
    have hpN : pole ∈ N := fun ⟨z, _, h⟩ => hne z h
    have hNW : ∀ z, pt z ∈ N → z ∈ W := fun z hz h => hz ⟨z, h, rfl⟩
    have h := (isPreconnected_connectedComponentIn (F := Sᶜ) (x := pole))
      (N ∪ pt '' (u ∩ Kᶜ)) (pt '' (v ∩ Kᶜ)) (hNo.union (hpto _ (hu.inter hKo)))
      (hpto _ (hv.inter hKo))
    have hcover : O ⊆ (N ∪ pt '' (u ∩ Kᶜ)) ∪ pt '' (v ∩ Kᶜ) := by
      intro x hx
      induction x using OnePoint.rec with
      | infty => exact Or.inl (Or.inl hpN)
      | coe z =>
        have hz : z ∈ Kᶜ := fun h => h hx
        rcases hsub hz with h | h
        · exact Or.inl (Or.inr ⟨z, ⟨h, hz⟩, rfl⟩)
        · exact Or.inr ⟨z, ⟨h, hz⟩, rfl⟩
    have hv' : (O ∩ pt '' (v ∩ Kᶜ)).Nonempty := by
      obtain ⟨z, hz, hzv⟩ := hvne
      exact ⟨pt z, not_not.1 hz, z, ⟨hzv, hz⟩, rfl⟩
    obtain ⟨x, -, hx1, z, ⟨hzv, hzK⟩, rfl⟩ := h hcover ⟨pole, hpO, Or.inl hpN⟩ hv'
    rcases hx1 with hx1 | ⟨y, ⟨hyu, -⟩, hy⟩
    · exact hdis ⟨z, hzK, hWu (hNW z hx1), hzv⟩
    · have : y = z := OnePoint.coe_injective hy
      exact hdis ⟨z, hzK, this ▸ hyu, hzv⟩
  intro u v hu hv hsub hune hvne
  by_contra hdis
  have hWdis : ¬ (W ∩ (u ∩ v)).Nonempty := fun ⟨z, hz, h⟩ => hdis ⟨z, hWK hz, h⟩
  have hWsub : W ⊆ u ∨ W ⊆ v := by
    by_contra h
    rw [not_or, not_subset, not_subset] at h
    obtain ⟨⟨a, ha, hau⟩, b, hb, hbv⟩ := h
    exact hWdis (hWc.isPreconnected u v hu hv (hWK.trans hsub)
      ⟨b, hb, (hsub (hWK hb)).resolve_right hbv⟩ ⟨a, ha, (hsub (hWK ha)).resolve_left hau⟩)
  rcases hWsub with h | h
  · exact key u v hu hv hsub hvne hdis h
  · exact key v u hv hu (union_comm u v ▸ hsub) hune (inter_comm u v ▸ hdis) h

/-- The window of the outer lines gives the compact set asked for by `ExteriorRayUnique`. -/
theorem exists_hull_region (M : OuterObservation) (hM : M.good) (V : Window)
    (hV : exitWindow V (win (pt ⁻¹' M.region))) :
    ∃ K : Set ℂ, IsCompact K ∧ closure (points V) ⊆ K ∧
      K ⊆ points (win (pt ⁻¹' M.region)) ∧ IsConnected Kᶜ := by
  set T : Set Sph := M.paths.1.trace ∪ M.paths.2.trace with hT
  have h1 : pole ∈ M.paths.1.trace := ⟨1, unitInterval.one_mem, hM.1⟩
  have h2 : pole ∈ M.paths.2.trace := ⟨1, unitInterval.one_mem, hM.2.1⟩
  have hcl : ∀ c : Curve, IsClosed c.trace := fun c => by
    have e : c.trace = range c.rep := by
      ext x
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨⟨t, ht⟩, by simp [Curve.run, ht]⟩
      · rintro ⟨t, rfl⟩
        exact ⟨t, t.2, by simp [Curve.run, t.2]⟩
    rw [e]
    exact (isCompact_range c.rep.continuous).isClosed
  have hTc : IsClosed T := (hcl _).union (hcl _)
  have hTp : IsPreconnected T := IsPreconnected.union pole h1 h2
    (isConnected_trace _).isPreconnected (isConnected_trace _).isPreconnected
  have hreg : M.region = connectedComponentIn Tᶜ (pt 0) := rfl
  have hUo : IsOpen (pt ⁻¹' M.region) := by
    rw [hreg]
    exact hTc.isOpen_compl.connectedComponentIn.preimage OnePoint.continuous_coe
  have hpts : points (win (pt ⁻¹' M.region)) = pt ⁻¹' M.region := hUo.interior_eq
  have hVU := hV.2.2
  obtain ⟨K, hK, hK0, hKR, hKc⟩ := exists_hull hTc hTp (Or.inl h1) hVU.1
    (image_subset_iff.2 (hpts ▸ hVU.2))
  exact ⟨K, hK, hK0, hpts.symm ▸ image_subset_iff.1 hKR, hKc⟩

theorem exitField_of (p : PairParameters) (hp : p.good) (hExt : ExteriorExit p)
    (hUniq : ExteriorRayUnique) (hLift : RayLift p) : ExitField p := by
  intro M hM hm s μ hs R hR ζ hζ L hL hRL hfib
  have h1 := hExt M hM hm s μ hs R hR ζ hζ L hL hRL hfib
  have h2 := hLift M hM hm s μ hs R hR ζ hζ L hL hRL hfib
  filter_upwards [h1, h2] with c hc1 hc2
  intro hlaw V a hV ha haP
  obtain ⟨m, J, hU, hJ, hJa⟩ := hc1 hlaw V a hV ha haP
  have hseed : (p.seed c).good := ⟨hp.1.1, rho_gt p hp⟩
  obtain ⟨J₀, hJ₀, -⟩ := N22_1.exists_proper_exit_full_witness (p.seed c) hseed hU hV
  have hsame := hUniq (p.seed c) hseed _ V m hU hV (exists_hull_region M hM V hV) J J₀ hJ hJ₀
  obtain ⟨G, hG, hGη, hmap⟩ := hc2 hlaw V a hV ha haP m J₀ hU hJ₀ (hsame.symm.trans hJa)
  exact ⟨m, G, hU, hG, hGη, hmap.symm ▸ hJ₀⟩

end IGBlueprint.Root80_5


/-! # The piece `RayLift` (us)

`RayLift` is proved from one fact about the cuts, `CutField`: the field of a marked cut is a free field
on its window. The exit law of 22.1 lives on a standard Borel space, so it is enough to have on the
histories a uniform variable independent of the path. The field of the longest cut gives it: given the
cut, a pairing with a test in the window has no atom. -/

namespace IGBlueprint.Root80_5

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

theorem standard_of_equiv {α β : Type*} [mα : MeasurableSpace α] [MeasurableSpace β] [StandardBorelSpace β]
    (e : α ≃ᵐ β) : StandardBorelSpace α := by
  obtain ⟨tβ, hbβ, hpβ⟩ := StandardBorelSpace.polish (α := β)
  letI t : TopologicalSpace α := TopologicalSpace.induced e inferInstance
  have h : α ≃ₜ β :=
    { e.toEquiv with
      continuous_toFun := continuous_induced_dom
      continuous_invFun := by
        refine continuous_induced_rng.2 ?_
        have : (e ∘ e.toEquiv.invFun) = id := funext e.toEquiv.right_inv
        rw [this]
        exact continuous_id }
  have : PolishSpace α := h.isClosedEmbedding.polishSpace
  have : BorelSpace α := by
    refine ⟨?_⟩
    exact e.measurableEmbedding.comap_eq.symm.trans
      ((congrArg (MeasurableSpace.comap e) hbβ.measurable_eq).trans borel_comap.symm)
  infer_instance

theorem standard_of_observed {Ω X : Type} [MeasurableSpace X] [StandardBorelSpace X] (F : Ω → X) (G : X → Ω)
    (hG : ∀ ω, G (F ω) = ω) (hF : ∀ x, F (G x) = x) : @StandardBorelSpace Ω (observed F) := by
  letI : MeasurableSpace Ω := observed F
  refine standard_of_equiv
    { toFun := F, invFun := G, left_inv := hG, right_inv := hF,
      measurable_toFun := comap_measurable F, measurable_invFun := ?_ }
  refine measurable_comap_iff.2 ?_
  have : F ∘ G = id := funext hF
  show Measurable (F ∘ G)
  rw [this]
  exact measurable_id

theorem option_standard {α : Type} [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α] :
    StandardBorelSpace (Option α) := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty α›
  let s : Set (Bool × α) := {x | x.1 = true ∨ x.2 = a₀}
  have hs : MeasurableSet s :=
    (measurable_fst (measurableSet_singleton true)).union (measurable_snd (measurableSet_singleton a₀))
  have := hs.standardBorel
  let f : Option α → s := fun o => o.elim ⟨(false, a₀), Or.inr rfl⟩ fun a => ⟨(true, a), Or.inl rfl⟩
  let g : s → Option α := fun x => if x.1.1 then some x.1.2 else none
  have hsome : Measurable (some : α → Option α) := by
    refine measurable_generateFrom fun B hB => ?_
    rcases hB with rfl | ⟨A, hA, rfl⟩
    · have : (some : α → Option α) ⁻¹' {none} = ∅ := by ext; simp
      rw [this]; exact MeasurableSet.empty
    · rwa [(Option.some_injective α).preimage_image]
  have hk : Measurable (fun o : Option α => (f o).1) := by
    intro B hB
    have e : (fun o => (f o).1) ⁻¹' B =
        some '' ((fun a => ((true, a) : Bool × α)) ⁻¹' B) ∪ ({none} ∩ {_o | (false, a₀) ∈ B}) := by
      ext (_ | a) <;> simp [f]
    rw [e]
    refine (MeasurableSpace.measurableSet_generateFrom
      (Or.inr ⟨_, measurable_prodMk_left hB, rfl⟩)).union ?_
    by_cases h : (false, a₀) ∈ B
    · simp only [h, setOf_true, inter_univ]
      exact MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
    · simp only [h, setOf_false, inter_empty]; exact MeasurableSet.empty
  have hf : Measurable f := hk.subtype_mk
  refine standard_of_equiv
    { toFun := f, invFun := g, left_inv := ?_, right_inv := ?_, measurable_toFun := hf, measurable_invFun := ?_ }
  · rintro (_ | a) <;> simp [f, g]
  · rintro ⟨⟨b, a⟩, h⟩
    cases b
    · have : a = a₀ := h.resolve_left (by simp)
      subst this
      simp [f, g]
    · simp [f, g]
  · exact Measurable.ite ((measurable_fst.comp measurable_subtype_coe) (measurableSet_singleton true))
      (hsome.comp (measurable_snd.comp measurable_subtype_coe)) measurable_const

theorem list_standard {α : Type} [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α] :
    StandardBorelSpace (List α) := by
  classical
  have : StandardBorelSpace (Option α) := option_standard
  let E : List α → (ℕ → Option α) := fun l i => l[i]?
  let s : Set (ℕ → Option α) := {f | ∃ n, ∀ i, f i = none ↔ n ≤ i}
  have hs : MeasurableSet s := by
    have : s = ⋃ n, ⋂ i, {f : ℕ → Option α | f i = none ↔ n ≤ i} := by
      ext f; simp [s]
    rw [this]
    refine MeasurableSet.iUnion fun n => MeasurableSet.iInter fun i => ?_
    have hnone : MeasurableSet ({none} : Set (Option α)) :=
      MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
    have h0 : MeasurableSet {f : ℕ → Option α | f i = none} := by
      show MeasurableSet ((fun f : ℕ → Option α => f i) ⁻¹' {none})
      exact measurable_pi_apply i hnone
    by_cases h : n ≤ i
    · simpa only [h, iff_true] using h0
    · simp only [h, iff_false]; exact h0.compl
  have := hs.standardBorel
  have hmem : ∀ l, E l ∈ s := fun l => ⟨l.length, fun i => List.getElem?_eq_none_iff⟩
  choose len hlen using fun f : s => f.2
  have hsome : ∀ (f : s) (i : Fin (len f)), (f.1 i).isSome := fun f i => by
    rw [Option.isSome_iff_ne_none, Ne, hlen f]
    exact not_le.2 i.2
  let D : s → List α := fun f => List.ofFn fun i : Fin (len f) => (f.1 i).get (hsome f i)
  have hED : ∀ f : s, E (D f) = f.1 := by
    intro f
    funext i
    simp only [E, D, List.getElem?_ofFn]
    split_ifs with h
    · simp
    · exact ((hlen f i).2 (not_lt.1 h)).symm
  have hinj : Function.Injective E := fun a b h => List.ext_getElem? fun i => congrFun h i
  refine standard_of_equiv
    { toFun := fun l => ⟨E l, hmem l⟩, invFun := D, left_inv := fun l => hinj (hED _),
      right_inv := fun f => Subtype.ext (hED f),
      measurable_toFun := (comap_measurable E).subtype_mk, measurable_invFun := ?_ }
  refine measurable_comap_iff.2 ?_
  have : E ∘ D = Subtype.val := funext hED
  show Measurable (E ∘ D)
  rw [this]
  exact measurable_subtype_coe

set_option synthInstance.maxSize 1000 in
theorem outer_standard : StandardBorelSpace OuterObservation := by
  have : StandardBorelSpace Marks := list_standard (α := ℝ × ℝ)
  exact standard_of_observed
    (fun M : OuterObservation => (M.paths, M.receiverEnds, M.jumps, M.offsets, M.seeds, M.spots))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩) (fun _ => rfl) (fun _ => rfl)

set_option synthInstance.maxSize 1000 in
theorem cut_standard : StandardBorelSpace AnnularCut := by
  have : StandardBorelSpace OuterObservation := outer_standard
  exact standard_of_observed
    (fun I : AnnularCut => (I.outer, I.stub, I.time, I.modulus, I.driver, I.force))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩) (fun _ => rfl) (fun _ => rfl)

theorem ae_bind_fibre {Y : Type} [MeasurableSpace Y] (ζ : Measure ℝ) (L : Kernel ℝ Y) {P : Y → Prop}
    (h : ∀ᵐ x ∂ζ.bind L, P x) : ∀ᵐ c ∂ζ, ∀ᵐ x ∂L c, P x := by
  obtain ⟨N, hsub, hN, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  rw [Measure.bind_apply hN L.aemeasurable, lintegral_eq_zero_iff (L.measurable_coe hN)] at h0
  filter_upwards [h0] with c hc
  exact ae_iff.2 (measure_mono_null hsub hc)

/-- PIECE `CutField`. A marked cut fills the origin, its window is admissible and not empty, and the
law of its field is that of a free field with mean `physicalMean`. -/
def CutField (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked →
    pt 0 ∉ I.region ∧ (points I.window).Nonempty ∧ LQGMetric.ZBAdmissible I.window ∧
      GFF (I.gaussian p) id (I.physicalMean p)

/-! ## Two facts of measure theory -/

/-- A law on a standard Borel space is realized on a space that carries a variable with the right image
and an independent uniform variable. -/
theorem realize {Y E Ω : Type*} [MeasurableSpace Y] [MeasurableSpace E] [MeasurableSpace Ω]
    [StandardBorelSpace E] [StandardBorelSpace Ω] [Nonempty Ω]
    (P : Measure Y) [IsProbabilityMeasure P] (ξ : Y → E) (u : Y → unitInterval) (hξ : Measurable ξ) (hu : Measurable u)
    (hind : P.map (fun x => (ξ x, u x)) = (P.map ξ).prod volume)
    (ν : Measure Ω) [IsProbabilityMeasure ν] (ζ : Ω → E) (hζ : Measurable ζ) (hlaw : ν.map ζ = P.map ξ) :
    ∃ f : E → unitInterval → Ω, Measurable (Function.uncurry f) ∧ P.map (fun x => f (ξ x) (u x)) = ν ∧
      ∀ᵐ x ∂P, ζ (f (ξ x) (u x)) = ξ x := by
  have : IsProbabilityMeasure (P.map ξ) := (Measure.isProbabilityMeasure_map_iff hξ.aemeasurable).2 inferInstance
  set κ : Kernel E Ω := condDistrib id ζ ν with hκ
  obtain ⟨f, hf, hfm⟩ := κ.exists_measurable_map_eq_unitInterval
  have hf2 : Measurable (fun z : E × unitInterval => (z.1, f z.1 z.2)) := measurable_fst.prodMk hf
  have key : ((P.map ξ).prod volume).map (fun z => (z.1, f z.1 z.2)) = (P.map ξ) ⊗ₘ κ := by
    refine Measure.ext fun S hS => ?_
    rw [Measure.map_apply hf2 hS, Measure.prod_apply (hf2 hS), Measure.compProd_apply hS]
    refine lintegral_congr fun t => ?_
    rw [← hfm t, Measure.map_apply (show Measurable (f t) from hf.comp measurable_prodMk_left) (measurable_prodMk_left hS)]
    rfl
  have hjoint : P.map (fun x => (ξ x, f (ξ x) (u x))) = ν.map (fun ω => (ζ ω, ω)) := by
    have h1 : P.map (fun x => (ξ x, f (ξ x) (u x))) =
        (P.map (fun x => (ξ x, u x))).map (fun z => (z.1, f z.1 z.2)) := by
      rw [Measure.map_map hf2 (hξ.prodMk hu)]
      rfl
    rw [h1, hind, key, ← hlaw, hκ, compProd_map_condDistrib hζ.aemeasurable aemeasurable_id]
    rfl
  have hg : Measurable (fun x => f (ξ x) (u x)) := hf.comp (hξ.prodMk hu)
  refine ⟨f, hf, ?_, ?_⟩
  · have h2 := congrArg (fun m : Measure (E × Ω) => m.map Prod.snd) hjoint
    rw [Measure.map_map measurable_snd (hξ.prodMk hg), Measure.map_map measurable_snd (show Measurable (fun ω => (ζ ω, ω)) from hζ.prodMk measurable_id)] at h2
    exact h2.trans Measure.map_id
  · have hS : MeasurableSet {z : E × Ω | ζ z.2 = z.1} :=
      measurableSet_eq_fun (hζ.comp measurable_snd) measurable_fst
    have h3 : ∀ᵐ z ∂ν.map (fun ω => (ζ ω, ω)), ζ z.2 = z.1 :=
      (ae_map_iff (hζ.prodMk measurable_id).aemeasurable hS).2 (ae_of_all _ fun _ => rfl)
    rw [← hjoint] at h3
    exact (ae_map_iff (hξ.prodMk hg).aemeasurable hS).1 h3

/-- The distribution function of a law without atoms carries it to the uniform law. -/
theorem map_distribution (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] (F : ℝ → unitInterval)
    (hF : ∀ z, (F z : ℝ) = μ.real (Iic z)) : μ.map F = volume := by
  have hcont : Continuous (cdf μ) := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    refine (monotone_cdf μ).continuousAt_iff_leftLim_eq_rightLim.2 ?_
    have h1 : (cdf μ).measure {z} = 0 := by rw [measure_cdf]; exact measure_singleton z
    rw [StieltjesFunction.measure_singleton, ENNReal.ofReal_eq_zero, sub_nonpos] at h1
    rw [(cdf μ).rightLim_eq]
    exact le_antisymm ((monotone_cdf μ).leftLim_le le_rfl) h1
  have hcdf : ∀ z, (F z : ℝ) = cdf μ z := fun z => by rw [hF, cdf_eq_real]
  have hFc : Continuous F := by
    refine continuous_induced_rng.2 ?_
    have : (Subtype.val ∘ F) = fun z => cdf μ z := funext hcdf
    rw [this]
    exact hcont
  have hFm : Measurable F := hFc.measurable
  refine Measure.ext_of_Iic _ _ fun a => ?_
  rw [Measure.map_apply hFm measurableSet_Iic, unitInterval.volume_Iic]
  have hset : F ⁻¹' Iic a = {z | cdf μ z ≤ (a : ℝ)} := by
    ext z
    rw [mem_preimage, mem_Iic, mem_setOf_eq, ← hcdf]
    rfl
  rw [hset]
  rcases eq_or_lt_of_le a.2.2 with h1 | h1
  · have : {z | cdf μ z ≤ (a : ℝ)} = univ := eq_univ_of_forall fun z => h1 ▸ cdf_le_one μ z
    rw [this, measure_univ, h1, ENNReal.ofReal_one]
  rcases {z | cdf μ z ≤ (a : ℝ)}.eq_empty_or_nonempty with h0 | h0
  · have h2 : (a : ℝ) ≤ 0 := by
      refine ge_of_tendsto' (tendsto_cdf_atBot μ) fun z => ?_
      refine le_of_lt (not_le.1 fun h => ?_)
      exact eq_empty_iff_forall_notMem.1 h0 z h
    rw [h0, measure_empty, ENNReal.ofReal_of_nonpos h2]
  have hbdd : BddAbove {z | cdf μ z ≤ (a : ℝ)} := by
    obtain ⟨b, hb⟩ := eventually_atTop.1 ((tendsto_cdf_atTop μ).eventually_const_lt h1)
    refine ⟨b, fun z hz => ?_⟩
    by_contra h
    exact absurd (hb z (not_le.1 h).le) (not_lt.2 hz)
  set t := sSup {z | cdf μ z ≤ (a : ℝ)} with ht
  have htm : cdf μ t ≤ (a : ℝ) := (isClosed_le hcont continuous_const).csSup_mem h0 hbdd
  have hIic : {z | cdf μ z ≤ (a : ℝ)} = Iic t :=
    Subset.antisymm (fun z hz => le_csSup hbdd hz) fun z hz => (monotone_cdf μ hz).trans htm
  have hta : (a : ℝ) ≤ cdf μ t := by
    have h2 : Tendsto (cdf μ) (𝓝[>] t) (𝓝 (cdf μ t)) := hcont.continuousAt.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto h2 (eventually_nhdsWithin_of_forall fun z hz => ?_)
    refine le_of_lt (not_le.1 fun h => ?_)
    exact absurd (le_csSup hbdd h) (not_le.2 hz)
  rw [hIic, ← ofReal_cdf, le_antisymm htm hta]

/-- A uniform variable independent of `ξ`, made from `Z`, when `Z` has no atom given `ξ`. -/
theorem uniform_of_atomless {Y E : Type*} [MeasurableSpace Y] [MeasurableSpace E] [StandardBorelSpace E]
    (P : Measure Y) [IsProbabilityMeasure P] (ξ : Y → E) (Z : Y → ℝ) (hξ : Measurable ξ) (hZ : Measurable Z)
    (h : ∀ B : Set (E × ℝ), MeasurableSet B → (∀ t, (Prod.mk t ⁻¹' B).Countable) → P {x | (ξ x, Z x) ∈ B} = 0) :
    ∃ u : Y → unitInterval, Measurable u ∧ P.map (fun x => (ξ x, u x)) = (P.map ξ).prod volume := by
  have : IsProbabilityMeasure (P.map ξ) := (Measure.isProbabilityMeasure_map_iff hξ.aemeasurable).2 inferInstance
  set κ : Kernel E ℝ := condDistrib Z ξ P with hκ
  have hjoint : (P.map ξ) ⊗ₘ κ = P.map (fun x => (ξ x, Z x)) :=
    compProd_map_condDistrib hξ.aemeasurable hZ.aemeasurable
  set B : Set (E × ℝ) := {w | κ w.1 {w.2} ≠ 0} with hBdef
  have hB : MeasurableSet B := by
    have hS : MeasurableSet {v : (E × ℝ) × ℝ | v.2 = v.1.2} :=
      measurableSet_eq_fun measurable_snd (measurable_snd.comp measurable_fst)
    have h1 : Measurable fun w : E × ℝ => (κ.comap Prod.fst measurable_fst) w
        (Prod.mk w ⁻¹' {v : (E × ℝ) × ℝ | v.2 = v.1.2}) :=
      Kernel.measurable_kernel_prodMk_left hS
    have h2 : B = (fun w : E × ℝ => κ w.1 {w.2}) ⁻¹' {0}ᶜ := rfl
    rw [h2]
    exact (show Measurable fun w : E × ℝ => κ w.1 {w.2} from h1) (measurableSet_singleton 0).compl
  have hcount : ∀ t, (Prod.mk t ⁻¹' B).Countable := by
    intro t
    refine (Measure.countable_meas_pos_of_disjoint_iUnion (μ := κ t) (As := fun z : ℝ => ({z} : Set ℝ))
      (fun _ => measurableSet_singleton _) fun a b hab => disjoint_singleton.2 hab).mono fun z hz => ?_
    exact pos_iff_ne_zero.2 hz
  have h0 : ((P.map ξ) ⊗ₘ κ) B = 0 := by
    rw [hjoint, Measure.map_apply (hξ.prodMk hZ) hB]
    exact h B hB hcount
  have hatom : ∀ᵐ t ∂P.map ξ, NullSingletonClass (κ t) := by
    rw [Measure.compProd_apply hB, lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hB)] at h0
    filter_upwards [h0] with t ht
    refine ⟨fun z => ?_⟩
    by_contra hz
    exact hz (measure_mono_null (show ({z} : Set ℝ) ⊆ Prod.mk t ⁻¹' B by
      rintro w rfl; exact hz) ht)
  have hprob : ∀ t, IsProbabilityMeasure (κ t) := fun t => inferInstance
  let F : E → ℝ → unitInterval := fun t z => ⟨(κ t).real (Iic z), measureReal_nonneg, measureReal_le_one⟩
  have hFm : Measurable (Function.uncurry F) := by
    have hS : MeasurableSet {v : (E × ℝ) × ℝ | v.2 ≤ v.1.2} :=
      measurableSet_le measurable_snd (measurable_snd.comp measurable_fst)
    have h1 : Measurable fun w : E × ℝ => (κ.comap Prod.fst measurable_fst) w
        (Prod.mk w ⁻¹' {v : (E × ℝ) × ℝ | v.2 ≤ v.1.2}) :=
      Kernel.measurable_kernel_prodMk_left hS
    have h2 : Measurable fun w : E × ℝ => κ w.1 (Iic w.2) := h1
    exact Measurable.subtype_mk h2.ennreal_toReal
  have hF2 : Measurable (fun w : E × ℝ => (w.1, F w.1 w.2)) := measurable_fst.prodMk hFm
  refine ⟨fun x => F (ξ x) (Z x), hFm.comp (hξ.prodMk hZ), ?_⟩
  have h1 : P.map (fun x => (ξ x, F (ξ x) (Z x))) =
      (P.map (fun x => (ξ x, Z x))).map (fun w => (w.1, F w.1 w.2)) := by
    rw [Measure.map_map hF2 (hξ.prodMk hZ)]
    rfl
  rw [h1, ← hjoint]
  refine Measure.ext fun S hS => ?_
  rw [Measure.map_apply hF2 hS, Measure.compProd_apply (hF2 hS), Measure.prod_apply hS]
  refine lintegral_congr_ae (hatom.mono fun t ht => ?_)
  have := ht
  have h3 := map_distribution (κ t) (F t) fun z => rfl
  show κ t (F t ⁻¹' (Prod.mk t ⁻¹' S)) = volume (Prod.mk t ⁻¹' S)
  rw [← h3, Measure.map_apply (show Measurable (F t) from hFm.comp measurable_prodMk_left) (measurable_prodMk_left hS)]

/-! ## Facts on the fields -/

/-- A nonzero test of an admissible window has positive variance. -/
theorem variance_pos {W : Window} (hW : LQGMetric.ZBAdmissible W) (hne : (points W).Nonempty) {ψ : Test W}
    (hψ : ∃ z, ψ z ≠ 0) : 0 < greenCov (points W) ψ ψ := by
  refine not_le.1 fun hle => ?_
  have h1 := N22_1Fin.sq_int_le (N22_1Fin.anch_of_adm hW hne) hne (InteractingSLE.GFF.testIncl W ⊤ ψ)
    ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, ψ.tsupport_subset⟩
  have h2 : ((InteractingSLE.GFF.testIncl W ⊤ ψ : LQGMetric.TestOn (⊤ : TopologicalSpace.Opens ℂ)) : ℂ → ℝ) = ψ :=
    InteractingSLE.GFF.coe_testIncl le_top ψ
  rw [h2] at h1
  have h3 : (∫ z, ψ z * ψ z) ^ 2 ≤ 0 := by
    refine h1.trans ?_
    exact mul_nonpos_of_nonpos_of_nonneg hle (N22_1Fin.en_nonneg _ _)
  have h4 : 0 < ∫ z, ψ z * ψ z := by
    obtain ⟨z, hz⟩ := hψ
    exact Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := z) (ψ.continuous.mul ψ.continuous)
      ψ.hasCompactSupport.mul_left (fun z => mul_self_nonneg _) (mul_ne_zero hz hz)
  exact (pow_pos h4 2).not_ge h3

/-- The centre of a rational ball. -/
noncomputable def qc (k : (ℚ × ℚ) × ℚ) : ℂ := ⟨k.1.1, k.1.2⟩

/-- The normalized bump on a rational ball, 0 if the radius is not positive. -/
noncomputable def qbump (k : (ℚ × ℚ) × ℚ) : ℂ → ℝ :=
  if h : (0 : ℝ) < k.2 then
    (⟨(k.2 : ℝ) / 2, k.2, by positivity, by linarith⟩ : ContDiffBump (qc k)).normed volume
  else 0

theorem exists_ball (O : Set ℂ) (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ k : (ℚ × ℚ) × ℚ, (0 : ℝ) < k.2 ∧ Metric.closedBall (qc k) k.2 ⊆ O := by
  obtain ⟨z, hz⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO z hz
  obtain ⟨q1, h1, h1'⟩ := exists_rat_btwn (show z.re - ε / 8 < z.re + ε / 8 by linarith)
  obtain ⟨q2, h2, h2'⟩ := exists_rat_btwn (show z.im - ε / 8 < z.im + ε / 8 by linarith)
  obtain ⟨r, hr, hr'⟩ := exists_rat_btwn (show (0 : ℝ) < ε / 2 by linarith)
  refine ⟨((q1, q2), r), hr, fun w hw => hball ?_⟩
  have h3 : dist (qc ((q1, q2), r)) z < ε / 2 := by
    rw [dist_eq_norm]
    have h4 : |(qc ((q1, q2), r) - z).re| ≤ ε / 8 := by
      show |(q1 : ℝ) - z.re| ≤ ε / 8
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have h5 : |(qc ((q1, q2), r) - z).im| ≤ ε / 8 := by
      show |(q2 : ℝ) - z.im| ≤ ε / 8
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have h6 := Complex.norm_le_abs_re_add_abs_im (qc ((q1, q2), r) - z)
    linarith
  rw [Metric.mem_ball]
  have h7 := dist_triangle w (qc ((q1, q2), r)) z
  have h8 : dist w (qc ((q1, q2), r)) ≤ (r : ℝ) := Metric.mem_closedBall.1 hw
  linarith

/-- The bump of a ball inside an open set is a test of that window. -/
theorem qbump_test (k : (ℚ × ℚ) × ℚ) (hk : (0 : ℝ) < k.2) (W : Window)
    (hW : Metric.closedBall (qc k) k.2 ⊆ points W) :
    ∃ ψ : Test W, (∀ z, ψ z = qbump k z) ∧ ∃ z, ψ z ≠ 0 := by
  set β : ContDiffBump (qc k) := ⟨(k.2 : ℝ) / 2, k.2, by positivity, by linarith⟩ with hβ
  have hq : qbump k = β.normed volume := dif_pos hk
  have hs : tsupport (β.normed volume) ⊆ (W : Set ℂ) := by
    rw [β.tsupport_normed_eq]; exact hW
  refine ⟨⟨β.normed volume, β.contDiff_normed, β.hasCompactSupport_normed, hs⟩,
    fun z => by rw [hq]; rfl, ?_⟩
  by_contra h
  push Not at h
  have h1 : ∫ z, β.normed volume z = 0 := by
    have : (fun z => β.normed volume z) = fun _ => (0 : ℝ) := funext h
    rw [this, integral_zero]
  rw [β.integral_normed] at h1
  exact one_ne_zero h1

/-! ## The piece `RayLift` -/

theorem rayLift_of (p : PairParameters) (hp : p.good) (hCut : CutField p) : RayLift p := by
  intro M hM hm s μ hs R hR ζ hζ L hL hRL hfib
  obtain ⟨-, -, hμ, -⟩ := hs
  obtain ⟨hu1, -, -, -⟩ := hR
  have hev : Measurable (fun x : markedHistory M => x.1 0) := (measurable_pi_apply 0).comp measurable_fst
  have hGood : ∀ᵐ x ∂R, (x.1 0).marked ∧ (x.1 0).outer = M := by
    have h1 : ∀ᵐ I ∂removeSelection p (μ 0), I.marked ∧ I.outer = M :=
      (withDensity_absolutelyContinuous _ _).ae_le ((hμ 0).2.mono fun I h => ⟨h.1, h.2.2.1⟩)
    have h2 : R.map (fun x : markedHistory M => x.1 0) = removeSelection p (μ 0) := (hu1 0).1
    rw [← h2] at h1
    exact ae_of_ae_map hev.aemeasurable h1
  have hsupp := ae_bind_fibre ζ L (hRL ▸ hGood)
  filter_upwards [hfib, hsupp] with c hc hgood
  obtain ⟨hprob, -, hcond, -⟩ := hc
  intro _ V a hV ha haP m J₀ hU hJ₀ hlaw
  have hPprob : IsProbabilityMeasure (L c) := hprob
  set P : Measure (markedHistory M) := L c with hPdef
  set W : Window := win (pt ⁻¹' (M.region \ {pt 0})) with hWdef
  -- the path, measurable version
  have hrayQ : Measurable rayQ := by
    have h1 : Measurable fun e : PlaneRay => (e.U, e.X, e.η,
        decide (Continuous e.U ∧ Continuous e.η), decide (Continuous e.X)) := comap_measurable _
    have h2 : Measurable fun e : PlaneRay => e.η := h1.snd.snd.fst
    exact Measurable.of_eval fun q => (measurable_pi_apply (q : ℝ)).comp h2
  have hrayA : AEMeasurable (fun x => rayQ (a x)) P := hrayQ.comp_aemeasurable ha
  set ξ : markedHistory M → (ℚ → ℂ) := hrayA.mk _ with hξdef
  have hξ : Measurable ξ := hrayA.measurable_mk
  have hξae : (fun x => rayQ (a x)) =ᵐ[P] ξ := hrayA.ae_eq_mk
  -- the path is a function of the longest cut
  set Fr : AnnularCut → (ℚ → ℂ) := fun I q =>
    (I.geometricRay).η (min (q : ℝ) (sInf {t | (I.geometricRay).η t ∉ points V})) with hFr
  have hpath : ∀ᵐ x ∂P, rayQ (a x) = Fr (x.1 0) ∧ Continuous (a x).η := by
    filter_upwards [haP, hgood] with x h1 h2
    obtain ⟨⟨hout, hin, hfix⟩, -, hagree, t, ht, htV⟩ := h1
    set T := (a x).exitTime V with hT
    set g := (x.1 0).geometricRay with hg
    have hleast : IsLeast {t | g.η t ∉ points V} T := by
      refine ⟨?_, fun u hu => ?_⟩
      · show g.η T ∉ points V
        rw [← hagree T le_rfl]; exact hout
      · by_contra h
        have h' : u < T := not_le.1 h
        exact hu (hagree u h'.le ▸ hin u h')
    have hsinf : sInf {t | g.η t ∉ points V} = T := hleast.csInf_eq
    have hfr : ∀ u, (a x).η u = g.η (min u T) := by
      intro u
      have h3 : (a x).η u = (a x).η (min T u) :=
        (congrArg (fun e : PlaneRay => e.η u) hfix).symm
      rw [h3, hagree _ (min_le_left _ _), min_comm]
    have hex : ∃ e : PlaneRay, e.geometricTo (x.1 0).time ∧ (x.1 0).stub = e.prefixTo (x.1 0).time := by
      obtain ⟨e, he1, he2, -⟩ := h2.1.2.2.2.2.2.2.2.1
      exact ⟨e, he1 _, he2⟩
    have hgeo : g.geometricTo (x.1 0).time := (Classical.epsilon_spec hex).1
    have hTt : T ≤ (x.1 0).time := le_trans (hleast.2 htV) ht
    refine ⟨funext fun q => ?_, ?_⟩
    · show (a x).η q = g.η (min (q : ℝ) (sInf {t | g.η t ∉ points V}))
      rw [hsinf]; exact hfr q
    · have h4 : Continuous fun u => g.η (min u T) :=
        hgeo.2.2.1.comp_continuous (continuous_id.min continuous_const)
          fun u => le_trans (min_le_right _ _) hTt
      exact (funext hfr : (a x).η = fun u => g.η (min u T)) ▸ h4
  -- conditional law given the longest cut
  have : StandardBorelSpace AnnularCut := cut_standard
  obtain ⟨K, hGiven, hK⟩ := hcond 0
  obtain ⟨hFm, -, hKm, hKp, hdis⟩ := hGiven
  set ν : Measure AnnularCut := P.map (fun x => x.1 0) with hνdef
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hev.aemeasurable).2 inferInstance
  have : Nonempty (markedHistory M) := nonempty_of_isProbabilityMeasure P
  have hκex : ∃ κ : Kernel AnnularCut (markedHistory M), IsMarkovKernel κ ∧ ∀ᵐ I ∂ν, κ I = K I := by
    have hm' := hKm.measurable_mk
    have hS : MeasurableSet {I | hKm.mk K I univ = 1} :=
      ((Measure.measurable_coe MeasurableSet.univ).comp hm') (measurableSet_singleton 1)
    let κ : Kernel AnnularCut (markedHistory M) :=
      ⟨fun I => if hKm.mk K I univ = 1 then hKm.mk K I
        else Measure.dirac (Classical.arbitrary (markedHistory M)), Measurable.ite hS hm' measurable_const⟩
    have hκ : ∀ I, κ I = if hKm.mk K I univ = 1 then hKm.mk K I
        else Measure.dirac (Classical.arbitrary (markedHistory M)) := fun _ => rfl
    refine ⟨κ, ⟨fun I => ⟨?_⟩⟩, ?_⟩
    · rw [hκ]
      split_ifs with h
      · exact h
      · exact measure_univ
    · filter_upwards [hKm.ae_eq_mk, hKp] with I h1 h2
      have := h2
      rw [hκ, ← h1, if_pos measure_univ]
  obtain ⟨κ, hκM, hκK⟩ := hκex
  have hjoint : ν ⊗ₘ κ = P.map (fun x => (x.1 0, x)) := by
    have hpair : Measurable (fun x : markedHistory M => (x.1 0, x)) := hev.prodMk measurable_id
    have : IsProbabilityMeasure (P.map (fun x => (x.1 0, x))) :=
      (Measure.isProbabilityMeasure_map_iff hpair.aemeasurable).2 inferInstance
    refine (Measure.ext_prod fun {A B} hA hB => ?_).symm
    rw [Measure.map_apply hpair (hA.prod hB), Measure.compProd_apply_prod hA hB]
    have h1 : (fun x : markedHistory M => (x.1 0, x)) ⁻¹' (A ×ˢ B) = {x | x.1 0 ∈ A ∧ id x ∈ B} := rfl
    rw [h1, hdis A B hA hB]
    have h2 : ∫⁻ I in A, κ I B ∂ν = ∫⁻ I in A, K I B ∂ν :=
      lintegral_congr_ae (ae_restrict_of_ae (hκK.mono fun I h => by simp only [h]))
    rw [h2]
    have h3 : AEMeasurable (fun I => K I B) ν := (Measure.measurable_coe hB).comp_aemeasurable hKm
    have h4 := h3.restrict (s := A)
    rw [hνdef, Measure.restrict_map hev hA] at h4
    rw [hνdef, Measure.restrict_map hev hA, lintegral_map' h4 hev.aemeasurable]
  have hpair : Measurable (fun x : markedHistory M => (x.1 0, x)) := hev.prodMk measurable_id
  have hbind : ∀ S : Set (markedHistory M), MeasurableSet S → P S = ∫⁻ I, κ I S ∂ν := by
    intro S hS
    have h1 := congrArg (fun m : Measure (AnnularCut × markedHistory M) => m (univ ×ˢ S)) hjoint
    rw [Measure.compProd_apply_prod MeasurableSet.univ hS, setLIntegral_univ,
      Measure.map_apply hpair (MeasurableSet.univ.prod hS)] at h1
    rw [h1]
    congr 1
    ext x
    simp
  have hfibre : ∀ Q : markedHistory M → Prop, (∀ᵐ x ∂P, Q x) → ∀ᵐ I ∂ν, ∀ᵐ x ∂κ I, Q x := by
    intro Q hQ
    obtain ⟨N, hsub, hN, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 hQ)
    rw [hbind N hN, lintegral_eq_zero_iff (κ.measurable_coe hN)] at h0
    filter_upwards [h0] with I hI
    exact ae_iff.2 (measure_mono_null hsub hI)
  have hsame : ∀ᵐ I ∂ν, ∀ᵐ x ∂κ I, x.1 0 = I := by
    have hS : MeasurableSet {z : AnnularCut × markedHistory M | z.2.1 0 = z.1} :=
      measurableSet_eq_fun (hev.comp measurable_snd) measurable_fst
    have h1 : ∀ᵐ z ∂ν ⊗ₘ κ, z.2.1 0 = z.1 := by
      rw [hjoint]
      exact (ae_map_iff hpair.aemeasurable hS).2 (ae_of_all _ fun _ => rfl)
    exact Measure.ae_ae_of_ae_compProd h1
  have hcut : ∀ᵐ I ∂ν, I.marked ∧ I.outer = M := by
    filter_upwards [hfibre _ hgood, hsame] with I h1 h2
    obtain ⟨x, h3, h4⟩ := (h1.and h2).exists
    exact h4 ▸ h3
  -- countably many tests
  set φ : (ℚ × ℚ) × ℚ → Test W := fun k => asTest W (qbump k) with hφ
  set Y : markedHistory M → ((ℚ × ℚ) × ℚ → ℝ) := fun x k => x.2 (φ k) with hY
  have hYm : Measurable Y :=
    Measurable.of_eval fun k => (N25_2.measurable_eval (φ k)).comp measurable_snd
  obtain ⟨em, hem⟩ := exists_measurableEmbedding_real ((ℚ × ℚ) × ℚ → ℝ)
  set Z : markedHistory M → ℝ := fun x => em (Y x) with hZ
  have hZm : Measurable Z := hem.measurable.comp hYm
  have hatom : ∀ B : Set ((ℚ → ℂ) × ℝ), MeasurableSet B → (∀ t, (Prod.mk t ⁻¹' B).Countable) →
      P {x | (ξ x, Z x) ∈ B} = 0 := by
    intro B hB hcount
    have hS : MeasurableSet {x | (ξ x, Z x) ∈ B} := (hξ.prodMk hZm) hB
    rw [hbind _ hS, lintegral_eq_zero_iff (κ.measurable_coe hS)]
    have hξF : ∀ᵐ x ∂P, ξ x = Fr (x.1 0) := by
      filter_upwards [hpath, hξae] with x h1 h2
      rw [← h2]; exact h1.1
    filter_upwards [hfibre _ hξF, hsame, hcut, hκK, hK] with I h1 h2 h3 h4 h5
    obtain ⟨hout, hne, hadm, hgff⟩ := hCut I h3.1
    have hsub : points I.window ⊆ points W := by
      refine interior_mono (preimage_mono fun w hw => ⟨?_, fun h0 => hout ?_⟩)
      · exact h3.2 ▸ hw.1
      · rw [mem_singleton_iff] at h0; exact h0 ▸ hw
    have hle : I.window ≤ W := hsub
    obtain ⟨k, hk, hkball⟩ := exists_ball _ I.window.isOpen hne
    obtain ⟨ψ, hψ, hψ0⟩ := qbump_test k hk I.window hkball
    set S : Set ℝ := (fun y : (ℚ × ℚ) × ℚ → ℝ => y k) '' (em ⁻¹' (Prod.mk (Fr I) ⁻¹' B)) with hSdef
    have hScount : S.Countable := ((hcount (Fr I)).preimage hem.injective).image _
    have hφψ : ∀ x : markedHistory M, x.2 (φ k) = restrictField I.window x.2 ψ := by
      intro x
      rw [N2_3R.restrictField_apply hle]
      show x.2 (asTest W (qbump k)) = x.2 (asTest W ψ)
      rw [show (qbump k) = (ψ : ℂ → ℝ) from funext fun z => (hψ z).symm]
    have hinc : ∀ᵐ x ∂κ I, (ξ x, Z x) ∈ B → restrictField I.window x.2 ψ ∈ S := by
      filter_upwards [h1, h2] with x h6 h7 h8
      rw [h6, h7] at h8
      exact ⟨Y x, h8, hφψ x⟩
    have h6 : HasLawOn (κ I) (fun x => restrictField I.window x.2) (I.gaussian p) := h4 ▸ h5
    have hmeasS : MeasurableSet ((fun h : Fld I.window => h ψ) ⁻¹' S) :=
      (N25_2.measurable_eval ψ) hScount.measurableSet
    have h7 : κ I ((fun x => restrictField I.window x.2) ⁻¹' ((fun h : Fld I.window => h ψ) ⁻¹' S)) = 0 := by
      refine le_antisymm ((Measure.le_map_apply h6.1 _).trans ?_) zero_le
      rw [h6.2]
      have h8 := Measure.map_apply (μ := I.gaussian p) (N25_2.measurable_eval ψ) hScount.measurableSet
      have h9 : (I.gaussian p).map (fun h : Fld I.window => h ψ) =
          gaussianReal (∫ z, I.physicalMean p z * ψ z) (greenCov (points I.window) ψ ψ).toNNReal :=
        N26_1Fin.gff_law hgff ψ
      rw [← h8, h9]
      have hv : (greenCov (points I.window) ψ ψ).toNNReal ≠ 0 :=
        (Real.toNNReal_pos.2 (variance_pos hadm hne hψ0)).ne'
      have := nullSingletonClass_gaussianReal (μ := ∫ z, I.physicalMean p z * ψ z) hv
      exact le_of_eq (hScount.measure_zero _)
    show κ I {x | (ξ x, Z x) ∈ B} = 0
    refine le_antisymm (le_trans ?_ h7.le) zero_le
    exact measure_mono_ae (hinc.mono fun x h hx => h hx)
  -- the uniform variable and the realization
  obtain ⟨u, hu, hind⟩ := uniform_of_atomless P ξ Z hξ hZm hatom
  have hseed : (p.seed c).good := ⟨hp.1.1, rho_gt p hp⟩
  obtain ⟨J', hJ', Ω, mΩ, _, _, ν', _, _, Φ, g, hΦ, -, hprobν, hνJ, -, hwit⟩ :=
    N22_1.exists_proper_exit_full_witness (p.seed c) hseed hU hV
  have hJJ : J₀ = J' := (N22_1.local_exit_unique (p.seed c) hseed hU hV).unique hJ₀ hJ'
  have : IsProbabilityMeasure ν' := hprobν
  have hζm : Measurable fun ω => rayQ (Φ ω).1 := hrayQ.comp (measurable_fst.comp hΦ)
  have hlawζ : ν'.map (fun ω => rayQ (Φ ω).1) = P.map ξ := by
    have h1 : ν'.map (fun ω => rayQ (Φ ω).1) = (ν'.map Φ).map (fun y => rayQ y.1) := by
      rw [Measure.map_map (show Measurable (fun y : ExitPair (win (pt ⁻¹' M.region)) => rayQ y.1) from hrayQ.comp measurable_fst) hΦ]; rfl
    rw [h1, hνJ, ← hJJ, hlaw]
    exact Measure.map_congr hξae
  obtain ⟨f, hf, hfν, hfξ⟩ := realize P ξ u hξ hu hind ν' (fun ω => rayQ (Φ ω).1) hζm hlawζ
  have hfm : Measurable fun x => f (ξ x) (u x) := hf.comp (hξ.prodMk hu)
  set Gm : markedHistory M → ExitPair (win (pt ⁻¹' M.region)) := fun x => Φ (f (ξ x) (u x)) with hGm
  have hGmm : Measurable Gm := hΦ.comp hfm
  have hmap : P.map Gm = J₀ := by
    have h1 : P.map Gm = (P.map (fun x => f (ξ x) (u x))).map Φ := by
      rw [Measure.map_map hΦ hfm]; rfl
    rw [h1, hfν, hνJ, hJJ]
  refine ⟨Gm, hGmm.aemeasurable, ?_, hmap⟩
  have hcontG : ∀ᵐ x ∂P, Continuous (Gm x).1.η := by
    have h1 : ∀ᵐ ω ∂P.map (fun x => f (ξ x) (u x)), (Φ ω).1 ∈ N20_0.planeCont :=
      hfν.symm ▸ hwit.mono fun ω h => h.1
    exact (ae_of_ae_map hfm.aemeasurable h1).mono fun x h => h.1.2
  filter_upwards [hcontG, hpath, hξae, hfξ] with x h1 h2 h3 h4
  refine Continuous.ext_on Rat.denseRange_cast h1 h2.2 ?_
  rintro _ ⟨q, rfl⟩
  exact congrFun (h4.trans h3.symm) q

/-- `ExitField` from `ExteriorExit`, `ExteriorRayUnique` and `CutField`. -/
theorem exitField_of_parts (p : PairParameters) (hp : p.good) (hExt : ExteriorExit p)
    (hUniq : ExteriorRayUnique) (hCut : CutField p) : ExitField p :=
  exitField_of p hp hExt hUniq (rayLift_of p hp hCut)

end IGBlueprint.Root80_5




/-! # `ExteriorExit` from the extension of the field and the exterior Markov property

The path `a` of `ExitField` already stops at its exit, is admissible and is passive, so it is the path
of the exit pair as it stands. What is left is the field on the whole domain and the Markov property. -/

namespace IGBlueprint.Root80_5

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

open IGBlueprint.Lib.N21_3 in
theorem continuousOn_cut_upto {e : PlaneRay} (hU : Continuous e.U) (T : ℝ)
    (hX : ∀ t,e.X t∈Icc 0 fullTurn) (hco : e.coherentTo T) : ContinuousOn e.cut (Iic T) := by
  have hcut (s : ℝ) : e.cut s∈Icc 0 fullTurn := by
    unfold PlaneRay.cut
    exact ⟨by linarith [(hX s).2],by linarith [(hX s).1]⟩
  intro t htT
  have hup (η : ℝ) (hη : 0 < η) : ∀ᶠ s in 𝓝[Iic T] t,e.cut s<e.cut t+η := by
    by_cases ht : e.cut t=fullTurn
    · exact Eventually.of_forall fun s=>by linarith [(hcut s).2]
    have hlt : e.cut t < min (e.cut t+η) fullTurn := lt_min (by linarith) (lt_of_le_of_ne (hcut t).2 ht)
    obtain ⟨x,hx1,hx2⟩ := exists_between hlt
    have hx : x∈Ioo 0 fullTurn := ⟨(hcut t).1.trans_lt hx1,hx2.trans_le (min_le_right _ _)⟩
    let ε := min (x-e.cut t) (e.cut t+η-x)
    have hε : 0<ε := lt_min (sub_pos.2 hx1) (sub_pos.2 (hx2.trans_le (min_le_left _ _)))
    obtain ⟨δ,hδ,g,hnear,hpath⟩ := exists_local_old_path hU t x hx hε
    have hwin : Ioo (t-δ) (t+δ)∈𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hwin, self_mem_nhdsWithin] with s hs hsT
    have ht' : t∈Icc (t-δ) (t+δ) := ⟨by linarith,by linarith⟩
    have hs' : s∈Icc (t-δ) (t+δ) := ⟨hs.1.le,hs.2.le⟩
    have hnear' (u : ℝ) (hu : u∈Icc (t-δ) (t+δ)) : e.cut t<g u+e.U u ∧ g u+e.U u<e.cut t+η := by
      have hh := abs_lt.1 (hnear u hu)
      have h1 : ε≤x-e.cut t := min_le_left _ _
      have h2 : ε≤e.cut t+η-x := min_le_right _ _
      constructor <;> linarith [hh.1,hh.2]
    have hold (a b : ℝ) (ha : a∈Icc (t-δ) (t+δ)) (hb : b∈Icc (t-δ) (t+δ)) :
        e.oldPoint a b (g a+e.U a) (g b+e.U b) := by
      refine ⟨g,rfl,rfl,fun u hu=>?_⟩
      have hsub : Icc a b ⊆ Icc (t-δ) (t+δ) := Icc_subset_Icc ha.1 hb.2
      exact ⟨(hpath u (hsub hu)).1,(hpath u (hsub hu)).2.mono hsub⟩
    rcases lt_trichotomy s t with hst|rfl|hts
    · have hh := (hco s t hst htT _ _ (hold s t hs' ht')).1
      have hh' : e.cut s≤g s+e.U s := by
        by_contra! hh'
        exact (not_lt_of_ge (hnear' t ht').1.le) (hh hh')
      exact hh'.trans_lt (hnear' s hs').2
    · linarith
    · exact ((hco t s hts hsT _ _ (hold t s ht' hs')).2 (hnear' t ht').1).trans (hnear' s hs').2
  have hdown (η : ℝ) (hη : 0 < η) : ∀ᶠ s in 𝓝[Iic T] t,e.cut t-η<e.cut s := by
    by_cases ht : e.cut t=0
    · exact Eventually.of_forall fun s=>by linarith [(hcut s).1]
    have hlt : max (e.cut t-η) 0<e.cut t := max_lt (by linarith) (lt_of_le_of_ne (hcut t).1 (Ne.symm ht))
    obtain ⟨x,hx1,hx2⟩ := exists_between hlt
    have hx : x∈Ioo 0 fullTurn := ⟨(le_max_right _ _).trans_lt hx1,hx2.trans_le (hcut t).2⟩
    let ε := min (e.cut t-x) (x-(e.cut t-η))
    have hε : 0<ε := lt_min (sub_pos.2 hx2) (sub_pos.2 ((le_max_left _ _).trans_lt hx1))
    obtain ⟨δ,hδ,g,hnear,hpath⟩ := exists_local_old_path hU t x hx hε
    have hwin : Ioo (t-δ) (t+δ)∈𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hwin, self_mem_nhdsWithin] with s hs hsT
    have ht' : t∈Icc (t-δ) (t+δ) := ⟨by linarith,by linarith⟩
    have hs' : s∈Icc (t-δ) (t+δ) := ⟨hs.1.le,hs.2.le⟩
    have hnear' (u : ℝ) (hu : u∈Icc (t-δ) (t+δ)) : e.cut t-η<g u+e.U u ∧ g u+e.U u<e.cut t := by
      have hh := abs_lt.1 (hnear u hu)
      have h1 : ε≤e.cut t-x := min_le_left _ _
      have h2 : ε≤x-(e.cut t-η) := min_le_right _ _
      constructor <;> linarith [hh.1,hh.2]
    have hold (a b : ℝ) (ha : a∈Icc (t-δ) (t+δ)) (hb : b∈Icc (t-δ) (t+δ)) :
        e.oldPoint a b (g a+e.U a) (g b+e.U b) := by
      refine ⟨g,rfl,rfl,fun u hu=>?_⟩
      have hsub : Icc a b ⊆ Icc (t-δ) (t+δ) := Icc_subset_Icc ha.1 hb.2
      exact ⟨(hpath u (hsub hu)).1,(hpath u (hsub hu)).2.mono hsub⟩
    rcases lt_trichotomy s t with hst|rfl|hts
    · have hh := (hco s t hst htT _ _ (hold s t hs' ht')).2
      have hh' : g s+e.U s≤e.cut s := by
        by_contra! hh'
        exact (not_lt_of_ge (hnear' t ht').2.le) (hh hh')
      exact (hnear' s hs').1.trans_le hh'
    · linarith
    · exact (hnear' s hs').1.trans ((hco t s hts hsT _ _ (hold t s ht' hs')).1 (hnear' t ht').2)
  apply Metric.tendsto_nhds.2
  intro η hη
  filter_upwards [hup η hη,hdown η hη] with s hs1 hs2
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

/-- A path stopped at its exit, admissible up to then, is continuous in all three coordinates. -/
theorem stopped_mem_planeCont {r : PlaneRay} {V : Window} (hs : r.stoppedAt V)
    (ha : r.admissibleTo (r.exitTime V)) : r ∈ N20_0.planeCont := by
  set T := r.exitTime V with hT
  have hr : r.absolute T = r := hs.2.2
  have hmin : Continuous fun x : ℝ => min T x := continuous_const.min continuous_id
  have hfU : (fun x => r.U (min T x)) = r.U := congrArg PlaneRay.U hr
  have hfX : (fun x => r.X (min T x)) = r.X := congrArg PlaneRay.X hr
  have hfη : (fun x => r.η (min T x)) = r.η := congrArg PlaneRay.η hr
  have hU : Continuous r.U := hfU ▸ ha.1.2.1.comp_continuous hmin fun x => min_le_left T x
  have hη : Continuous r.η := hfη ▸ ha.1.2.2.1.comp_continuous hmin fun x => min_le_left T x
  have hX (u : ℝ) : r.X u ∈ Icc 0 fullTurn := by
    rw [← congrFun hfX u]
    exact (ha.1.2.2.2 _ (min_le_left T u)).1
  have hc : Continuous fun x => r.cut (min T x) :=
    (continuousOn_cut_upto hU T hX ha.2).comp_continuous hmin fun x => min_le_left T x
  have h : r.X = fun x => fullTurn - r.cut (min T x) := by
    funext x
    unfold PlaneRay.cut
    rw [← congrFun hfX x]
    ring
  exact ⟨⟨hU, hη⟩, h ▸ continuous_const.sub hc⟩

/-- PIECE `FieldExtend`. The field of the history lives on the domain without the origin and carries the
singularity `c * log (1 / ‖z‖)`. With `c * log ‖z‖` added it is the restriction of a free field on the
whole domain with a harmonic mean. (Without that term the statement is false for `c ≠ 0`.) -/
def FieldExtend (p : PairParameters) : Prop :=
  ∀ M : OuterObservation, M.good → M.matched p → ∀ (s : ℕ → ℝ) (μ : ℕ → Measure AnnularCut),
    selectedTransitions p M s μ → ∀ R : Measure (markedHistory M), unselectedEntrance p M s μ R →
    ∀ ζ : Measure ℝ, gaussianSteps p s ζ (R.map Prod.fst) →
    ∀ L : Kernel ℝ (markedHistory M), IsMarkovKernel L → R = Measure.bind ζ L →
    (∀ᵐ c ∂ζ, IsProbabilityMeasure (L c) ∧
      (∀ᵐ x ∂L c, Tendsto (fun n => (x.1 n).slope p) atTop (𝓝 c)) ∧
      (∀ n, Conditional (L c) (fun x => x.1 n) id
        (fun I J => HasLawOn J (fun x => restrictField I.window x.2) (I.gaussian p))) ∧
      (∀ i n, i < n → Given (L c) (fun x => x.1 n) (fun x => x.1 i) (fun J => J.growthLaw p (s i)))) →
    ∀ᵐ c ∂ζ,
      HasLawOn (L c) (fun x => M.diskFieldAtZero p x.2)
        ((M.regularDisk p c).map (restrictField (win (D \ {0})))) →
      ∃ (m : ℂ → ℝ) (H : markedHistory M → Fld (win (pt ⁻¹' M.region))),
        properData (win (pt ⁻¹' M.region)) m ∧ Measurable H ∧ GFF (L c) H m ∧
        ∀ᵐ x ∂L c, restrictField (win (pt ⁻¹' (M.region \ {pt 0}))) (H x) =
          x.2 + regular (win (pt ⁻¹' (M.region \ {pt 0}))) (fun z => c * Real.log ‖z‖)

/-- PIECE `PathDescent`. What holds for the path at almost every history holds for almost every path
under the law of the path. -/
def PathDescent (p : PairParameters) : Prop :=
  ∀ M : OuterObservation, M.good → M.matched p → ∀ (s : ℕ → ℝ) (μ : ℕ → Measure AnnularCut),
    selectedTransitions p M s μ → ∀ R : Measure (markedHistory M), unselectedEntrance p M s μ R →
    ∀ ζ : Measure ℝ, gaussianSteps p s ζ (R.map Prod.fst) →
    ∀ L : Kernel ℝ (markedHistory M), IsMarkovKernel L → R = Measure.bind ζ L →
    (∀ᵐ c ∂ζ, IsProbabilityMeasure (L c) ∧
      (∀ᵐ x ∂L c, Tendsto (fun n => (x.1 n).slope p) atTop (𝓝 c)) ∧
      (∀ n, Conditional (L c) (fun x => x.1 n) id
        (fun I J => HasLawOn J (fun x => restrictField I.window x.2) (I.gaussian p))) ∧
      (∀ i n, i < n → Given (L c) (fun x => x.1 n) (fun x => x.1 i) (fun J => J.growthLaw p (s i)))) →
    ∀ᵐ c ∂ζ,
      HasLawOn (L c) (fun x => M.diskFieldAtZero p x.2)
        ((M.regularDisk p c).map (restrictField (win (D \ {0})))) →
      ∀ (V : Window) (a : markedHistory M → PlaneRay), exitWindow V (win (pt ⁻¹' M.region)) →
      AEMeasurable a (L c) →
      (∀ᵐ x ∂L c, (a x).stoppedAt V ∧ (a x).canonicalTo ((a x).exitTime V) ∧
        (∀ s ≤ (a x).exitTime V, (a x).η s = ((x.1 0).geometricRay).η s) ∧
        ∃ s ≤ (x.1 0).time, ((x.1 0).geometricRay).η s ∉ points V) →
      ∀ᵐ r ∂(L c).map a, r.stoppedAt V ∧ r.admissibleTo (r.exitTime V) ∧
        ((p.seed c).ρ = 0 → r.passiveTo (r.exitTime V))

/-- PIECE `ExteriorMarkov`. The pair of the path `a` and the extended field has the Markov property at
record stops, for tests supported in the exterior. -/
def ExteriorMarkov (p : PairParameters) : Prop :=
  ∀ M : OuterObservation, M.good → M.matched p → ∀ (s : ℕ → ℝ) (μ : ℕ → Measure AnnularCut),
    selectedTransitions p M s μ → ∀ R : Measure (markedHistory M), unselectedEntrance p M s μ R →
    ∀ ζ : Measure ℝ, gaussianSteps p s ζ (R.map Prod.fst) →
    ∀ L : Kernel ℝ (markedHistory M), IsMarkovKernel L → R = Measure.bind ζ L →
    (∀ᵐ c ∂ζ, IsProbabilityMeasure (L c) ∧
      (∀ᵐ x ∂L c, Tendsto (fun n => (x.1 n).slope p) atTop (𝓝 c)) ∧
      (∀ n, Conditional (L c) (fun x => x.1 n) id
        (fun I J => HasLawOn J (fun x => restrictField I.window x.2) (I.gaussian p))) ∧
      (∀ i n, i < n → Given (L c) (fun x => x.1 n) (fun x => x.1 i) (fun J => J.growthLaw p (s i)))) →
    ∀ᵐ c ∂ζ,
      HasLawOn (L c) (fun x => M.diskFieldAtZero p x.2)
        ((M.regularDisk p c).map (restrictField (win (D \ {0})))) →
      ∀ (V : Window) (a : markedHistory M → PlaneRay), exitWindow V (win (pt ⁻¹' M.region)) →
      AEMeasurable a (L c) →
      (∀ᵐ x ∂L c, (a x).stoppedAt V ∧ (a x).canonicalTo ((a x).exitTime V) ∧
        (∀ s ≤ (a x).exitTime V, (a x).η s = ((x.1 0).geometricRay).η s) ∧
        ∃ s ≤ (x.1 0).time, ((x.1 0).geometricRay).η s ∉ points V) →
      ∀ (m : ℂ → ℝ) (H : markedHistory M → Fld (win (pt ⁻¹' M.region))),
        properData (win (pt ⁻¹' M.region)) m → Measurable H → GFF (L c) H m →
        (∀ᵐ x ∂L c, restrictField (win (pt ⁻¹' (M.region \ {pt 0}))) (H x) =
          x.2 + regular (win (pt ⁻¹' (M.region \ {pt 0}))) (fun z => c * Real.log ‖z‖)) →
        ∀ τ, exitStop V ((L c).map (fun x => (a x, H x))) τ →
          let J := (L c).map (fun x => (a x, H x))
          let K := fun y : ExitPair (win (pt ⁻¹' M.region)) => (τ y.1, y.1.absolute (τ y.1))
          ∃ N : ExitPair (win (pt ⁻¹' M.region)) → Fld (win (pt ⁻¹' M.region)),
            (∀ᵐ y ∂J, y.1.grounded (p.seed c) m (τ y.1) (N y)) ∧
            GreenGivenOn J (readSigma J K) Prod.snd N
              (fun y => points (win (pt ⁻¹' M.region)) \ y.1.trace (τ y.1))
              (fun y => y.1.exterior (τ y.1))

theorem pathDescent_of (p : PairParameters) : PathDescent p := by
  intro M hM hm s μ hs R hR ζ hζ L hL hRL hfib
  filter_upwards [hfib] with c hc
  intro _ V a hV ha haP
  have hprob : IsProbabilityMeasure (L c) := hc.1
  have : StandardBorelSpace AnnularCut := cut_standard
  have : StandardBorelSpace (Fld (win (pt ⁻¹' (M.region \ {pt 0})))) :=
    LQGMetric.standardBorelSpace_distOn _
  have : Nonempty (markedHistory M) := nonempty_of_isProbabilityMeasure (L c)
  have : StandardBorelSpace (markedHistory M) :=
    inferInstanceAs (StandardBorelSpace ((ℕ → AnnularCut) × Fld (win (pt ⁻¹' (M.region \ {pt 0})))))
  exact N27_1.RayMarginal.ae_map_ray_pred ha
    (haP.mono fun x h => stopped_mem_planeCont h.1 ⟨h.2.1.1, h.2.1.2.1⟩)
    (B := fun r => r.stoppedAt V ∧ r.admissibleTo (r.exitTime V) ∧
      ((p.seed c).ρ = 0 → r.passiveTo (r.exitTime V)))
    (haP.mono fun x h => ⟨h.1, ⟨h.2.1.1, h.2.1.2.1⟩, fun _ => h.2.1.2⟩)

theorem exteriorExit_of (p : PairParameters) (hF : FieldExtend p) (hD : PathDescent p)
    (hE : ExteriorMarkov p) : ExteriorExit p := by
  intro M hM hm s μ hs R hR ζ hζ L hL hRL hfib
  have h1 := hF M hM hm s μ hs R hR ζ hζ L hL hRL hfib
  have h2 := hE M hM hm s μ hs R hR ζ hζ L hL hRL hfib
  have h3 := hD M hM hm s μ hs R hR ζ hζ L hL hRL hfib
  filter_upwards [h1, h2, h3] with c hc1 hc2 hc3
  intro hlaw V a hV ha haP
  obtain ⟨m, H, hU, hH, hG, hres⟩ := hc1 hlaw
  have hpair : AEMeasurable (fun x => (a x, H x)) (L c) := ha.prodMk hH.aemeasurable
  set J := (L c).map (fun x => (a x, H x)) with hJdef
  have hsnd : J.map Prod.snd = (L c).map H := by
    rw [hJdef, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hpair]
    rfl
  have hfst : J.map Prod.fst = (L c).map a := by
    rw [hJdef, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hpair]
    rfl
  have hm' : LocallyIntegrableOn m (points (win (pt ⁻¹' M.region))) :=
    ContinuousOn.locallyIntegrableOn (fun z hz => (hU.2.2.2.2 z hz).1.continuousAt.continuousWithinAt)
      (win (pt ⁻¹' M.region)).isOpen.measurableSet
  have hP : IsProbabilityMeasure (L c) := hG.1
  have hGJ : GFF J Prod.snd m :=
    N22_1Fin.gff_map hm' hG ((Measure.isProbabilityMeasure_map_iff hpair).2 hP) measurable_snd hsnd
  have hrayQ : Measurable rayQ :=
    Measurable.of_eval fun r => N22_1Fin.measurable_rayη (r : ℝ)
  refine ⟨m, J, hU, ⟨hGJ, ?_, fun τ hτ => hc2 hlaw V a hV ha haP m H hU hH hG hres τ hτ⟩, ?_⟩
  · have h4 := hc3 hlaw V a hV ha haP
    rw [← hfst] at h4
    exact ae_of_ae_map measurable_fst.aemeasurable h4
  · show J.map (rayQ ∘ Prod.fst) = _
    rw [hJdef, AEMeasurable.map_map_of_aemeasurable (hrayQ.comp measurable_fst).aemeasurable hpair]
    rfl

theorem exitField_of_three (p : PairParameters) (hp : p.good) (hF : FieldExtend p)
    (hE : ExteriorMarkov p) (hUniq : ExteriorRayUnique) (hCut : CutField p) : ExitField p :=
  exitField_of_parts p hp (exteriorExit_of p hF (pathDescent_of p) hE) hUniq hCut

end IGBlueprint.Root80_5


/-! # `FieldExtend`: the field of the region

The chart carries the disk onto the region. The disk mean is harmonic, so the field of the disk off
the centre determines the field of the disk (`Fill.fill_point`), and that field pulled back by the
inverse chart, with the harmonic function `-c log |G(z)/z|` added, is the field of the region. -/

namespace IGBlueprint.Root80_5

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

theorem steps_props (l : List (ℝ × ℝ)) :
    Measurable (fun x : ℝ => (l.map fun m => if m.1 ≤ x then m.2 else 0).sum) ∧
    (∀ x : ℝ, |(l.map fun m => if m.1 ≤ x then m.2 else 0).sum| ≤ (l.map fun m => |m.2|).sum) ∧
    ∀ y : ℝ, (∀ m ∈ l, m.1 ≠ y) →
      ContinuousAt (fun x : ℝ => (l.map fun m => if m.1 ≤ x then m.2 else 0).sum) y := by
  induction l with
  | nil => exact ⟨by simp, by simp, fun y _ => by simpa using continuousAt_const⟩
  | cons a l ih =>
    refine ⟨?_, fun x => ?_, fun y hy => ?_⟩
    · simp only [List.map_cons, List.sum_cons]
      exact (Measurable.ite (measurableSet_Ici : MeasurableSet (Ici a.1)) measurable_const
        measurable_const).add ih.1
    · simp only [List.map_cons, List.sum_cons]
      refine (abs_add_le _ _).trans (add_le_add ?_ (ih.2.1 x))
      split_ifs <;> simp
    · simp only [List.map_cons, List.sum_cons]
      refine ContinuousAt.add ?_ (ih.2.2 y fun m hm => hy m (List.mem_cons_of_mem _ hm))
      rcases lt_or_gt_of_ne (hy a List.mem_cons_self) with h | h
      · refine (continuousAt_const (y := a.2)).congr ?_
        filter_upwards [Ioi_mem_nhds h] with x hx
        rw [if_pos (le_of_lt hx)]
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [Iio_mem_nhds h] with x hx
        rw [if_neg (not_le.2 hx)]

theorem harmonic_diskMean (p : PairParameters) (M : OuterObservation) :
    InnerProductSpace.HarmonicOnNhd (M.diskMean p) D := by
  obtain ⟨hm, hb, hc⟩ := steps_props M.jumps
  set T : ℝ := fullTurn with hT
  set f : ℝ → ℝ := fun y => M.boundary.value y + AnnularCut.γ p * max 0 (min y T) with hf
  have hfm : Measurable f :=
    Measurable.add hm (measurable_const.mul (measurable_const.max (measurable_id.min measurable_const)))
  have hfb : ∀ y, |f y| ≤ (M.jumps.map fun m => |m.2|).sum + |AnnularCut.γ p| * max 0 T := by
    intro y
    refine (abs_add_le _ _).trans (add_le_add (hb y) ?_)
    rw [abs_mul, abs_of_nonneg (le_max_left 0 (min y T))]
    exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (min_le_right _ _)) (abs_nonneg _)
  obtain ⟨h, hh, hhb, hht⟩ := IGBlueprint.Fill.exists_bounded_harmonic f hfm _ hfb
  have hex : ∃ h : ℂ → ℝ, Harmonic D h ∧ (∃ L, ∀ z ∈ D, |h z| ≤ L) ∧
      ∀ y ∈ Ioo 0 fullTurn, y ∉ M.boundary.changes → Tendsto h (𝓝[D] (cis y))
        (𝓝 (M.boundary.value y + AnnularCut.γ p*y)) := by
    refine ⟨h, ?_, ⟨_, fun z hz => hhb z (IGBlueprint.Fill.D_ball ▸ hz)⟩, fun y hy hyc => ?_⟩
    · show InnerProductSpace.HarmonicOnNhd h D
      rw [IGBlueprint.Fill.D_ball]
      exact hh
    have hfy : ContinuousAt f y := by
      refine ContinuousAt.add (hc y fun m hmj e => hyc ?_)
        (continuousAt_const.mul (continuousAt_const.max (continuousAt_id.min continuousAt_const)))
      exact List.mem_toFinset.2 (List.mem_map.2 ⟨m, hmj, e⟩)
    have hfv : f y = M.boundary.value y + AnnularCut.γ p * y := by
      simp only [hf]
      rw [min_eq_left (le_of_lt hy.2), max_eq_right (le_of_lt hy.1)]
    have h1 := hht y hy hfy
    rw [hfv, ← IGBlueprint.Fill.D_ball] at h1
    exact h1
  exact (Classical.epsilon_spec hex).1

theorem fieldExtend_of (p : PairParameters) : FieldExtend p := by
  intro M hM hm s μ hs R hR ζ hζ L hL hRL hfib
  filter_upwards [hfib] with c hc hlaw
  have hprob : IsProbabilityMeasure (L c) := hc.1
  set T : Set Sph := M.paths.1.trace ∪ M.paths.2.trace with hT
  have h1 : pole ∈ M.paths.1.trace := ⟨1, unitInterval.one_mem, hM.1⟩
  have hcl : ∀ a : Curve, IsClosed a.trace := fun a => by
    have e : a.trace = range a.rep := by
      ext x
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨⟨t, ht⟩, by simp [Curve.run, ht]⟩
      · rintro ⟨t, rfl⟩
        exact ⟨t, t.2, by simp [Curve.run, t.2]⟩
    rw [e]
    exact (isCompact_range a.rep.continuous).isClosed
  have hTc : IsClosed T := (hcl _).union (hcl _)
  have hreg : M.region = connectedComponentIn Tᶜ (pt 0) := rfl
  have hUo : IsOpen (pt ⁻¹' M.region) := by
    rw [hreg]
    exact hTc.isOpen_compl.connectedComponentIn.preimage OnePoint.continuous_coe
  have hpt : ∀ y ∈ M.region, pt (value y) = y := by
    intro y hy
    have hne : y ≠ pole := fun e => by
      rw [hreg] at hy
      exact connectedComponentIn_subset _ _ hy (e ▸ Or.inl h1)
    revert hne
    induction y using OnePoint.rec with
    | infty => exact fun hne => (hne rfl).elim
    | coe z => exact fun _ => rfl
  obtain ⟨⟨-, -, hbij, -, hdiff⟩, -⟩ := hM.2.2.2.1
  set F : ℂ → ℂ := localCoord M.diskChart with hF
  have hdisc : ∀ z ∈ D, pt z ∈ disc := fun z hz => mem_image_of_mem pt hz
  have hchart : ∀ z ∈ D, pt (F z) = M.diskChart (pt z) := fun z hz =>
    hpt _ (hbij.mapsTo (hdisc z hz))
  have hFb : BijOn F D (pt ⁻¹' M.region) := by
    refine ⟨fun z hz => ?_, fun z hz w hw e => ?_, fun u hu => ?_⟩
    · show pt (F z) ∈ M.region
      rw [hchart z hz]
      exact hbij.mapsTo (hdisc z hz)
    · have e' : M.diskChart (pt z) = M.diskChart (pt w) := by
        rw [← hchart z hz, ← hchart w hw, e]
      exact OnePoint.coe_eq_coe.1 (hbij.injOn (hdisc z hz) (hdisc w hw) e')
    · obtain ⟨q, ⟨z, hz, rfl⟩, hq⟩ := hbij.surjOn (show pt u ∈ M.region from hu)
      refine ⟨z, hz, ?_⟩
      show value (M.diskChart (pt z)) = u
      rw [hq]
      rfl
  have hFd : DifferentiableOn ℂ F D := by
    intro z hz
    refine (hdiff z (hdisc z hz) fun e => ?_).differentiableWithinAt
    have h := hbij.mapsTo (hdisc z hz)
    rw [e, hreg] at h
    exact connectedComponentIn_subset _ _ h (Or.inl h1)
  have hF0 : F 0 = 0 := by
    show value (M.diskChart (pt 0)) = 0
    rw [hM.2.2.1]
    rfl
  have hU0 : pt ⁻¹' (M.region \ {pt 0}) = (pt ⁻¹' M.region) \ {0} := by
    ext z
    exact and_congr_right fun _ => not_congr OnePoint.coe_eq_coe
  obtain ⟨m, H, g1, g2, g3, g4, g5, g6, g7, g8⟩ :=
    IGBlueprint.Fill.field_core (P := L c) hU0 hUo hFd hFb hF0 (harmonic_diskMean p M) c
      (fun x : markedHistory M => x.2) hlaw
  exact ⟨m, H, ⟨g1, g2, g3, g4, g5⟩, g6, g7, g8⟩

end IGBlueprint.Root80_5


open IGBlueprint.Lib.N79_2
section File_w2_Cylinder
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric Complex IGBlueprint.Lib.N79_2
open scoped Real

namespace IGBlueprint
namespace AnnularCut

/-! ### w2: `harmonicCylinder` exists, is unique, and has its left data as a two dimensional limit -/

theorem edgeAngle_props {I : AnnularCut} (hI : I.marked) :
    Continuous I.edgeAngle ∧ StrictMono I.edgeAngle := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have ho := hI.1
  have hc : Extended I.outer.diskChart disc I.outer.region := ho.2.2.2.1
  obtain ⟨e, hg, hs, -⟩ := hI.2.2.2.2.2.2.2.1
  have h0 : pt 0 ∈ I.fill := by
    have h := pt_zero_mem_fill hg I.time
    rw [← hs] at h
    exact h
  have h0' : I.outer.diskChart (pt 0) ∉ I.region := by
    rw [ho.2.2.1]
    exact fun h => h.2 h0
  have h := ((stripDisk_edge hm hI.2.2.2.2.1 hc (show I.region ⊆ I.outer.region from sdiff_subset)
    h0' (pole_not_mem_region ho.1 _) hI.2.2.2.2.2.2.2.2.1 hI.2.2.2.2.2.2.2.2.2.2 _ rfl).2
    I.edgeAngle rfl)
  exact ⟨h.1, h.2.1⟩

/-- `harmonicCylinder` is `IsCylinder`. -/
theorem harmonicCylinder_iff (p : PairParameters) (I : AnnularCut) (u : ℂ → ℝ) :
    harmonicCylinder p I u ↔ IsCylinder I.modulus p.r I.driver I.force (-π * chi p.q / 2)
      (-lam p.q) (lam p.q - p.r) I.rightBank u := by
  have hd (z : ℂ) : deck 1 z = z + (2 * π : ℝ) * Complex.I := by
    simp [deck, fullTurn]
  unfold harmonicCylinder IsCylinder Harmonic
  simp only [hd]
  rfl

theorem exists_harmonicCylinder (p : PairParameters) {I : AnnularCut} (hI : I.marked) :
    ∃ u, harmonicCylinder p I u := by
  obtain ⟨hc, hm⟩ := edgeAngle_props hI
  obtain ⟨u, hu⟩ := exists_isCylinder hI.2.2.2.1 p.r I.driver I.force (-π * chi p.q / 2)
    (-lam p.q) (lam p.q - p.r) I.outer.jumps hc hm.injective
  exact ⟨u, (harmonicCylinder_iff p I u).2 hu⟩

theorem regularMean_spec (p : PairParameters) {I : AnnularCut} (hI : I.marked) :
    harmonicCylinder p I (I.regularMean p) :=
  Classical.epsilon_spec (exists_harmonicCylinder p hI)

theorem harmonicCylinder_unique (p : PairParameters) {I : AnnularCut} (hI : I.marked)
    {u : ℂ → ℝ} (hu : harmonicCylinder p I u) : EqOn u (I.regularMean p) I.openStrip :=
  isCylinder_unique hI.2.2.2.1 ((harmonicCylinder_iff p I u).1 hu)
    ((harmonicCylinder_iff p I _).1 (regularMean_spec p hI))

theorem regularMean_bounded (p : PairParameters) {I : AnnularCut} (hI : I.marked) :
    ∃ C, ∀ w ∈ I.openStrip, |I.regularMean p w| ≤ C :=
  (regularMean_spec p hI).2.2.1

theorem regularMean_bank (p : PairParameters) {I : AnnularCut} (hI : I.marked) :
    ∀ y : ℝ, (∀ j : ℤ, y ≠ I.driver + fullTurn * j ∧ y ≠ I.force + fullTurn * j) →
      Tendsto (I.regularMean p) (𝓝[I.openStrip] ((y : ℂ) * Complex.I))
        (𝓝 (leftHeight p I y + γ p * y)) := fun _ hy =>
  tendsto_cylinder_left hI.2.2.2.1 ((harmonicCylinder_iff p I _).1 (regularMean_spec p hI)) hy

end AnnularCut
end IGBlueprint
end
end File_w2_Cylinder

/-! ## Block Q: the lines in the strip (us). Paper: `q-lines.md -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.QLines


/-! ### w2: the exterior chart of the stub and the disk lift of a cut -/

open IGBlueprint.Lib.N79_2 IGBlueprint.Lib.N21_3

theorem cut_fill {I : AnnularCut} {e : PlaneRay} (hg : e.generated)
    (hs : I.stub = e.prefixTo I.time) : I.fill = (e.domain I.time)ᶜ := by
  unfold AnnularCut.fill
  rw [hs, IGBlueprint.Lib.N27_1.PrefixState.trace_prefixTo hg]
  rfl

/-- What the lemmas of the strip ask of a marked cut. -/
theorem cut_data {I : AnnularCut} (hI : I.marked) {e : PlaneRay} (hg : e.generated)
    (hs : I.stub = e.prefixTo I.time) :
    reciprocalDisk (e.trace I.time) I.time (e.inv I.time) ∧
      Extended I.map (pt '' ringSet I.modulus) (I.outer.region ∩ e.domain I.time) ∧
      (e.domain I.time)ᶜ ⊆ I.outer.region ∧ ((e.domain I.time)ᶜ).Nonempty ∧
      I.region = I.outer.region ∩ e.domain I.time ∧ IsOpen I.outer.region ∧
      IsPreconnected I.outer.region ∧ pole ∉ I.outer.region ∧
      Extended I.outer.diskChart disc I.outer.region ∧
      I.outer.diskChart (pt 0) ∉ I.outer.region ∩ e.domain I.time ∧
      Tendsto (stripDisk I.modulus I.map I.outer.diskChart)
        (𝓝[strip I.modulus] (I.modulus : ℂ)) (𝓝 1) := by
  have hfill := cut_fill hg hs
  have hreg : I.region = I.outer.region ∩ e.domain I.time := by
    unfold AnnularCut.region
    rw [hfill, sdiff_eq, compl_compl]
  have ho := hI.1
  have hc : Extended I.outer.diskChart disc I.outer.region := ho.2.2.2.1
  have h0 : pt 0 ∈ (e.domain I.time)ᶜ := by
    have h := pt_zero_mem_fill hg I.time
    rw [← hs] at h
    exact hfill ▸ h
  refine ⟨((hg I.time).2.2.2 I.time le_rfl).2.1.1, hreg ▸ hI.2.2.2.2.1, hfill ▸ hI.2.1,
    ⟨_, h0⟩, hreg, hc.1.2.1.1, hc.1.2.1.2.isPreconnected,
    pole_not_mem_region ho.1 _, hc, ?_, hI.2.2.2.2.2.2.2.2.1⟩
  rw [ho.2.2.1]
  exact fun h => h0 h.2

/-- The exterior chart of the stub read on the strip. -/

theorem cut_lift {I : AnnularCut} (hI : I.marked) :
    (DifferentiableOn ℂ I.diskLift (strip I.modulus) ∧
      (∀ w ∈ strip I.modulus, Complex.exp (I.diskLift w) = I.diskLog w) ∧
      Tendsto I.diskLift (𝓝[strip I.modulus] (I.modulus : ℂ)) (𝓝 0)) ∧
      (∀ w ∈ strip I.modulus,
        I.diskLift (w + (2 * π : ℝ) * Complex.I) = I.diskLift w + (2 * π : ℝ) * Complex.I) ∧
      InnerProductSpace.HarmonicOnNhd (fun w => (I.diskLift w).im) (strip I.modulus) ∧
      Lift (strip I.modulus) I.diskLift I.diskTurn ∧
      Tendsto I.diskTurn (𝓝[strip I.modulus] (I.modulus : ℂ)) (𝓝 0) ∧
      InnerProductSpace.HarmonicOnNhd I.diskTurn (strip I.modulus) ∧
      (∀ w ∈ strip I.modulus, I.diskTurn (w + (2 * π : ℝ) * Complex.I) = I.diskTurn w) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨e, hg, hs, -⟩ := hI.2.2.2.2.2.2.2.1
  obtain ⟨hf, hF, hK, hKne, hreg, hO, hOc, hpole, hc, h0, h1⟩ := cut_data hI hg hs
  have hdom : IsOpen (e.domain I.time) := hf.1.1.2.1.1
  have hsp := (stripDisk_edge hm hF hc inter_subset_left h0 hpole h1
    hI.2.2.2.2.2.2.2.2.2.2 _ rfl).1
  have hζ : DifferentiableOn ℂ I.diskLift (strip I.modulus) ∧
      (∀ w ∈ strip I.modulus, Complex.exp (I.diskLift w) =
        stripDisk I.modulus I.map I.outer.diskChart w) ∧
      Tendsto I.diskLift (𝓝[strip I.modulus] (I.modulus : ℂ)) (𝓝 0) := hsp
  obtain ⟨hζp, hζh, τ, hτl, hτ0, hτh, hτp, hτu⟩ := disk_turn hm hF hO hOc hpole hdom hK hKne hc
    h0 hζ.1 hζ.2.1 hζ.2.2
  have hasp : Lift (strip I.modulus) I.diskLift I.diskTurn ∧
      Tendsto I.diskTurn (𝓝[strip I.modulus] (I.modulus : ℂ)) (𝓝 0) :=
    Classical.epsilon_spec (p := fun a => Lift (strip I.modulus) I.diskLift a ∧
      Tendsto a (𝓝[strip I.modulus] (I.modulus : ℂ)) (𝓝 0)) ⟨τ, hτl, hτ0⟩
  have heq : EqOn I.diskTurn τ (strip I.modulus) := hτu _ hasp.1 hasp.2
  have hsh {w : ℂ} (hw : w ∈ strip I.modulus) : w + (2 * π : ℝ) * Complex.I ∈ strip I.modulus := by
    simpa [strip] using hw
  refine ⟨⟨hζ.1, hζ.2.1, hζ.2.2⟩, hζp, hζh, hasp.1, hasp.2, fun w hw => ?_, fun w hw => ?_⟩
  · refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 (hτh w hw)
    exact heq.eventuallyEq_of_mem ((isOpen_strip _).mem_nhds hw)
  · rw [heq (hsh hw), heq hw]
    exact hτp w hw

/-- A harmonic function read through a holomorphic map is harmonic. -/
theorem harmonicAt_comp_of_analyticAt {u : ℂ → ℝ} {g : ℂ → ℂ} {z : ℂ} {S : Set ℂ} (hS : IsOpen S)
    (hu : InnerProductSpace.HarmonicOnNhd u S) (hg : AnalyticAt ℂ g z) (hz : g z ∈ S) :
    InnerProductSpace.HarmonicAt (fun w => u (g w)) z := by
  obtain ⟨t, ht, hsub⟩ := Metric.isOpen_iff.1 hS _ hz
  have hvt : InnerProductSpace.HarmonicOnNhd u (Metric.ball (g z) t) := fun w hw => hu w (hsub hw)
  obtain ⟨F, hFa, hFe⟩ := hvt.exists_analyticOnNhd_ball_re_eq
  have ha : AnalyticAt ℂ (fun w => F (g w)) z :=
    AnalyticAt.comp (hFa _ (Metric.mem_ball_self ht)) hg
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 ha.harmonicAt_re
  filter_upwards [hg.continuousAt.eventually_mem (Metric.ball_mem_nhds _ ht)] with w hw using hFe hw

/-- The mean of the physical field of a marked cut is harmonic on its window. -/
theorem physicalMean_harmonic (p : PairParameters) {I : AnnularCut} (hI : I.marked) :
    Harmonic (points I.window) (I.physicalMean p) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨e, hg, hs, -⟩ := hI.2.2.2.2.2.2.2.1
  obtain ⟨-, hF, -, -, hreg, hO, -, hpole, -⟩ := cut_data hI hg hs
  have hV : pole ∉ I.outer.region ∩ e.domain I.time := fun h => hpole h.1
  obtain ⟨hLd, hLpt, -, hLinj, hLimg⟩ := logMap_props hF hV
  have hsopen : IsOpen (strip I.modulus) :=
    (isOpen_Ioo (a := (0 : ℝ)) (b := I.modulus)).preimage Complex.continuous_re
  have hmemj (j : ℤ) (w : ℂ) (hw : w ∈ strip I.modulus) :
      w + (j * (2 * π) : ℝ) * Complex.I ∈ strip I.modulus := by
    simpa [strip] using hw
  have hlog (w : ℂ) (hw : w ∈ strip I.modulus) : I.logPoint w = pt (logMap I.modulus I.map w) := by
    rw [hLpt w hw]; rfl
  have hlper (j : ℤ) (w : ℂ) : I.logPoint (w + (j * (2 * π) : ℝ) * Complex.I) = I.logPoint w := by
    unfold AnnularCut.logPoint
    have e1 : w + (j * (2 * π) : ℝ) * Complex.I - (I.modulus : ℂ) =
        (w - I.modulus) + j * (2 * π * Complex.I) := by push_cast; ring
    rw [e1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  obtain ⟨-, hζper, hζh, -, -, hτh, hτper⟩ := cut_lift hI
  have hu := (AnnularCut.harmonicCylinder_iff p I _).1 (AnnularCut.regularMean_spec p hI)
  set v : ℂ → ℝ := fun w =>
    I.regularMean p w + AnnularCut.γ p * ((I.diskLift w).im - w.im) + chi p.q * I.diskTurn w with hv
  have hvh : InnerProductSpace.HarmonicOnNhd v (strip I.modulus) := by
    intro w hw
    have h1 : InnerProductSpace.HarmonicAt (I.regularMean p) w := hu.1 w hw
    have h2 : InnerProductSpace.HarmonicAt (fun w => (I.diskLift w).im) w := hζh w hw
    have h3 : InnerProductSpace.HarmonicAt (fun w : ℂ => w.im) w :=
      (analyticAt_id (𝕜 := ℂ) (z := w)).harmonicAt_im
    have h4 : InnerProductSpace.HarmonicAt I.diskTurn w := hτh w hw
    have h := (h1.add ((h2.sub h3).const_smul (c := AnnularCut.γ p))).add
      (h4.const_smul (c := chi p.q))
    refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 h
    refine Filter.Eventually.of_forall fun z => ?_
    simp only [hv, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hvper (w : ℂ) (hw : w ∈ strip I.modulus) :
      v (w + (2 * π : ℝ) * Complex.I) = v w := by
    have h1 := hu.2.1 w hw
    have h2 := hζper w hw
    have h3 := hτper w hw
    simp only [hv]
    rw [h1, h2, h3]
    simp
  have hvj (j : ℤ) (w : ℂ) (hw : w ∈ strip I.modulus) :
      v (w + (j * (2 * π) : ℝ) * Complex.I) = v w := by
    have hstep (k : ℤ) : v (w + ((k + 1 : ℤ) * (2 * π) : ℝ) * Complex.I) =
        v (w + (k * (2 * π) : ℝ) * Complex.I) := by
      have e1 : w + ((k + 1 : ℤ) * (2 * π) : ℝ) * Complex.I =
          (w + (k * (2 * π) : ℝ) * Complex.I) + (2 * π : ℝ) * Complex.I := by push_cast; ring
      rw [e1, hvper _ (hmemj k w hw)]
    induction j using Int.induction_on with
    | zero => simp
    | succ k ih => rw [hstep k, ih]
    | pred k ih =>
      have h := hstep (-(k : ℤ) - 1)
      rw [sub_add_cancel] at h
      rw [← h, ih]
  intro z hz
  have hzV : pt z ∈ I.outer.region ∩ e.domain I.time := by
    have h : pt z ∈ I.region := interior_subset (s := pt ⁻¹' I.region) hz
    rwa [hreg] at h
  obtain ⟨w0, hw0, hw0z⟩ : z ∈ logMap I.modulus I.map '' strip I.modulus := by
    rw [hLimg]; exact hzV
  set B : Set ℂ := strip I.modulus ∩ Metric.ball w0 π with hB
  have hBo : IsOpen B := hsopen.inter Metric.isOpen_ball
  have hw0B : w0 ∈ B := ⟨hw0, Metric.mem_ball_self Real.pi_pos⟩
  set f := logMap I.modulus I.map with hf
  have hfd : DifferentiableOn ℂ f B := hLd.mono Set.inter_subset_left
  have hfi : Set.InjOn f B := by
    intro a ha b hb hab
    obtain ⟨j, hj⟩ := hLinj a ha.1 b hb.1 hab
    have hd : dist b a < 2 * π := by
      have h1 := Metric.mem_ball.1 ha.2
      have h2 := Metric.mem_ball'.1 hb.2
      have h3 := dist_triangle b w0 a
      rw [dist_comm w0 b] at h2
      rw [dist_comm a w0] at h1
      linarith
    have hd' : |(j : ℝ)| * (2 * π) < 2 * π := by
      have e1 : dist b a = |(j : ℝ)| * (2 * π) := by
        rw [hj, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos]
      rwa [e1] at hd
    have hj1 : |(j : ℝ)| < 1 := by
      have := Real.two_pi_pos
      nlinarith
    have hj0 : j = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hj1)
    rw [hj, hj0]; simp
  set g := Function.invFunOn f B with hgdef
  have hgf : ∀ w ∈ B, g (f w) = w := fun w hw => hfi.leftInvOn_invFunOn hw
  have hfg : ∀ y ∈ f '' B, g y ∈ B ∧ f (g y) = y := fun y hy =>
    ⟨Function.invFunOn_mem hy, Function.invFunOn_eq hy⟩
  have himo : IsOpen (f '' B) :=
    (IGBlueprint.Lib.N4_1.imgWin ⟨B, hBo⟩ f hfd hfi).isOpen
  have hgd : DifferentiableOn ℂ g (f '' B) := fun y hy =>
    (SmallGammaGeodesics.CC.hasDerivAt_leftInv hBo hfd hfi hgf hy).differentiableAt
      |>.differentiableWithinAt
  have hzim : z ∈ f '' B := ⟨w0, hw0B, hw0z⟩
  have hga : AnalyticAt ℂ g z := hgd.analyticAt (himo.mem_nhds hzim)
  have hgz : g z ∈ strip I.modulus := (hfg z hzim).1.1
  have h := harmonicAt_comp_of_analyticAt hsopen hvh hga hgz
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 h
  filter_upwards [himo.mem_nhds hzim] with y hy
  obtain ⟨hyB, hfy⟩ := hfg y hy
  have hex : ∃ w : ℂ, w.re ∈ Set.Ioo 0 I.modulus ∧ w.im ∈ Set.Ico 0 fullTurn ∧
      I.logPoint w = pt y := by
    set j : ℤ := -⌊(g y).im / (2 * π)⌋ with hj
    refine ⟨g y + (j * (2 * π) : ℝ) * Complex.I, hmemj j _ hyB.1, ?_, ?_⟩
    · have h1 := Int.floor_le ((g y).im / (2 * π))
      have h2 := Int.lt_floor_add_one ((g y).im / (2 * π))
      rw [le_div_iff₀ Real.two_pi_pos] at h1
      rw [div_lt_iff₀ Real.two_pi_pos] at h2
      have e1 : (g y + (j * (2 * π) : ℝ) * Complex.I).im =
          (g y).im - ⌊(g y).im / (2 * π)⌋ * (2 * π) := by
        simp [hj]; ring
      rw [e1]
      refine ⟨by linarith, ?_⟩
      show _ < 2 * π
      linarith
    · rw [hlper, hlog _ hyB.1]
      exact congrArg pt hfy
  obtain ⟨h1, -, h3⟩ := Classical.epsilon_spec hex
  set w1 := Classical.epsilon fun w : ℂ => w.re ∈ Set.Ioo 0 I.modulus ∧
    w.im ∈ Set.Ico 0 fullTurn ∧ I.logPoint w = pt y with hw1
  have hf1 : f (g y) = f w1 := by
    have h4 : pt (f w1) = pt y := by rw [← hlog w1 h1]; exact h3
    rw [hfy]
    exact (OnePoint.coe_injective h4).symm
  obtain ⟨j, hj⟩ := hLinj (g y) hyB.1 w1 h1 hf1
  show v (g y) = v w1
  rw [hj, hvj j _ hyB.1]


/-! ### w2: the Gaussian law of a marked cut is a probability -/

theorem cut_window_admissible {I : AnnularCut} (hI : I.marked) : LQGMetric.ZBAdmissible I.window := by
  obtain ⟨e, hg, hs, -⟩ := hI.2.2.2.2.2.2.2.1
  obtain ⟨-, -, -, -, hreg, -, -, hpole, hc, -, -⟩ := cut_data hI hg hs
  have hc' : Extended I.outer.diskChart (pt '' Metric.ball (0 : ℂ) 1) I.outer.region := hc
  obtain ⟨-, hpt, hφd, hφi⟩ := IGBlueprint.Lib.N79_2.plane_chart Metric.isOpen_ball hc' hpole
  set φ : ℂ → ℂ := localCoord I.outer.diskChart with hφ
  have ho := QuantumZipper.CA.isOpen_image_of_injOn' Metric.isOpen_ball hφd hφi
  have hsub : points I.window ⊆ φ '' Metric.ball (0 : ℂ) 1 := by
    intro z hz
    have h : pt z ∈ I.region := interior_subset (s := pt ⁻¹' I.region) hz
    rw [hreg] at h
    obtain ⟨x, ⟨b, hb, rfl⟩, hbz⟩ := hc'.1.2.2.1.surjOn h.1
    exact ⟨b, hb, OnePoint.coe_injective ((hpt b hb).trans hbz)⟩
  set g : ℂ → ℂ := Function.invFunOn φ (Metric.ball 0 1) with hgdef
  have hgd : DifferentiableOn ℂ g (points I.window) := by
    intro z hz
    obtain ⟨b, hb, rfl⟩ := hsub hz
    exact (QuantumZipper.CA.Koebe.hasDerivAt_invFunOn_of_injOn Metric.isOpen_ball hφd hφi
      hb).differentiableAt.differentiableWithinAt
  have hgi : InjOn g (points I.window) := by
    intro a ha b hb h
    obtain ⟨a', ha', rfl⟩ := hsub ha
    obtain ⟨b', hb', rfl⟩ := hsub hb
    have e1 : g (φ a') = a' := hφi.leftInvOn_invFunOn ha'
    have e2 : g (φ b') = b' := hφi.leftInvOn_invFunOn hb'
    rw [e1, e2] at h
    rw [h]
  have hgD : MapsTo g (points I.window) (Metric.ball 0 1) := fun z hz =>
    Function.invFunOn_mem (hsub hz)
  exact SupercriticalConformalCovariance.ZBConformal.zbAdmissible_of_conf
    (IGBlueprint.Lib.N4_1.bij_imgWin hgd hgi)
    (IGBlueprint.Lib.N79_2.zbAdmissible_of_subset_disk hgD.image_subset)

/-- `GaussianProb`: the Gaussian law of a marked cut is a probability. -/
theorem gaussian_prob (p : PairParameters) :
    ∀ I : AnnularCut, I.marked → IsProbabilityMeasure (I.gaussian p) := by
  intro I hI
  have h : ContinuousOn (I.physicalMean p) (points I.window) := fun z hz =>
    (physicalMean_harmonic p hI z hz).1.continuousAt.continuousWithinAt
  exact IGBlueprint.Lib.N25_2.isProbabilityMeasure_gffLaw (cut_window_admissible hI)
    (h.locallyIntegrableOn I.window.isOpen.measurableSet)

end IGBlueprint.QLines

#print axioms IGBlueprint.QLines.gaussian_prob

/-! ## `CutField` is proved -/

namespace IGBlueprint.Root80_5

open MeasureTheory Set Topology

theorem cutField_of (p : PairParameters) : CutField p := by
  intro I hI
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨e, hg, hs, -⟩ := hI.2.2.2.2.2.2.2.1
  obtain ⟨hf, hF, -, -, hreg, hO, -, hpole, -⟩ := IGBlueprint.QLines.cut_data hI hg hs
  have h0 : pt 0 ∉ I.region := by
    have h := pt_zero_mem_fill hg I.time
    rw [← hs] at h
    exact fun h' => h'.2 h
  have hopen : IsOpen (pt ⁻¹' I.region) := by
    have hdom : IsOpen (e.domain I.time) := hf.1.1.2.1.1
    rw [hreg]
    exact (hO.inter hdom).preimage OnePoint.continuous_coe
  have hne : (points I.window).Nonempty := by
    have hw : ((Real.exp (-(I.modulus / 2)) : ℝ) : ℂ) ∈ ringSet I.modulus := by
      have hn : ‖((Real.exp (-(I.modulus / 2)) : ℝ) : ℂ)‖ = Real.exp (-(I.modulus / 2)) := by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine ⟨?_, ?_⟩
      · rw [hn]; exact Real.exp_lt_exp.2 (by linarith)
      · rw [hn, Real.exp_lt_one_iff]; linarith
    have h := hF.1.2.2.1.mapsTo (mem_image_of_mem pt hw)
    have hz : I.map (pt ((Real.exp (-(I.modulus / 2)) : ℝ) : ℂ)) ∈ I.region := hreg ▸ h
    obtain ⟨z, hz'⟩ := OnePoint.ne_infty_iff_exists.1
      (show I.map (pt ((Real.exp (-(I.modulus / 2)) : ℝ) : ℂ)) ≠ pole from
        fun hp => hpole (hp ▸ h.1))
    refine ⟨z, ?_⟩
    have h' : z ∈ pt ⁻¹' I.region := by
      show pt z ∈ I.region
      exact Set.mem_of_eq_of_mem hz' hz
    exact interior_maximal subset_rfl hopen h'
  have hadm := IGBlueprint.QLines.cut_window_admissible hI
  have hc : ContinuousOn (I.physicalMean p) (points I.window) := fun z hz =>
    (IGBlueprint.QLines.physicalMean_harmonic p hI z hz).1.continuousAt.continuousWithinAt
  exact ⟨h0, hne, hadm, IGBlueprint.Lib.N25_2.gff_gffLaw hadm
    (hc.locallyIntegrableOn I.window.isOpen.measurableSet)⟩

/-- `ExitField` from the exterior Markov property and the exterior uniqueness. -/
theorem exitField_of_two (p : PairParameters) (hp : p.good) (hE : ExteriorMarkov p)
    (hUniq : ExteriorRayUnique) : ExitField p :=
  exitField_of_three p hp (fieldExtend_of p) hE hUniq (cutField_of p)

end IGBlueprint.Root80_5

#print axioms IGBlueprint.Root80_5.exitField_of_two

/-! # The exterior Markov property through level cuts

`ExteriorMarkovWith p T` is `ExteriorMarkov` with one more premise `T M s (L c)` on almost every
fibre: how the listed cuts and the field are coupled there. It follows from three pieces: what is read from a cut is measurable (`CutMeasurable`), the growth of a listed cut to
a lower level has a measurable version (`LevelGrowth`), and along levels approaching a record stop the
means and covariances of the level cuts tend to those of the stop (`LevelReading`). Proved here: the
Markov property at a level cut, from node 79.1 and the law of the field outside a listed cut, and the
passage from the levels to the record stops. -/

noncomputable section

section Levels

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib LQGMetric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Root80_5

/-! ## General facts -/

/-- Limit of conditional expectations: the values on an event of the small σ-algebra pass from the
larger σ-algebras to the small one. -/
theorem condExp_eq_of_limit {Ω : Type} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsFiniteMeasure P]
    (G : MeasurableSpace Ω) (Gn : ℕ → MeasurableSpace Ω) (hG : G ≤ mΩ) (hGn : ∀ n, Gn n ≤ mΩ)
    (hle : ∀ n, G ≤ Gn n) (f g : Ω → ℂ) (gn : ℕ → Ω → ℂ) (hf : Integrable f P) (C : ℝ)
    (hfC : ∀ᵐ ω ∂P, ‖f ω‖ ≤ C) (E B : Set Ω) (hB : MeasurableSet[G] B)
    (hEB : ∀ᵐ ω ∂P, ω ∈ E ↔ ω ∈ B) (hg : AEStronglyMeasurable[G] g P) (En : ℕ → Set Ω)
    (hn : ∀ n, ∀ᵐ ω ∂P, ω ∈ En n → P[f | Gn n] ω = gn n ω)
    (hE : ∀ᵐ ω ∂P, ω ∈ E → ∀ᶠ n in atTop, ω ∈ En n)
    (hlim : ∀ᵐ ω ∂P, ω ∈ E → Tendsto (fun n => gn n ω) atTop (𝓝 (g ω))) :
    ∀ᵐ ω ∂P, ω ∈ E → P[f | G] ω = g ω := by
  have hBm : MeasurableSet[mΩ] B := hG B hB
  have key : ∀ᵐ ω ∂P, ω ∈ B → Tendsto (fun n => P[f | Gn n] ω) atTop (𝓝 (g ω)) := by
    filter_upwards [ae_all_iff.2 hn, hE, hlim, hEB] with ω h1 h2 h3 h4 hω
    have hωE := h4.2 hω
    refine (h3 hωE).congr' ?_
    filter_upwards [h2 hωE] with n hω' using (h1 n hω').symm
  have hbd : ∀ n, ∀ᵐ ω ∂P, ‖P[f | Gn n] ω‖ ≤ C := fun n => ae_bdd_norm_condExp_of_ae_bdd_norm hfC
  have hgC : ∀ᵐ ω ∂P, ω ∈ B → ‖g ω‖ ≤ C := by
    filter_upwards [key, ae_all_iff.2 hbd] with ω h1 h2 hω
    exact le_of_tendsto (h1 hω).norm (Eventually.of_forall h2)
  have hgB : Integrable (B.indicator g) P := by
    refine Integrable.of_bound ((hg.mono hG).indicator hBm) (max C 0) ?_
    filter_upwards [hgC] with ω h
    by_cases hω : ω ∈ B
    · rw [indicator_of_mem hω]; exact (h hω).trans (le_max_left _ _)
    · rw [indicator_of_notMem hω, norm_zero]; exact le_max_right _ _
  have hint : ∀ A, MeasurableSet[G] A → ∫ ω in A, B.indicator g ω ∂P = ∫ ω in A, B.indicator f ω ∂P := by
    intro A hA
    have hAB : MeasurableSet[G] (A ∩ B) := hA.inter hB
    have hABm : MeasurableSet[mΩ] (A ∩ B) := hG _ hAB
    rw [setIntegral_indicator hBm, setIntegral_indicator hBm]
    have h1 : ∀ n, ∫ ω in A ∩ B, P[f | Gn n] ω ∂P = ∫ ω in A ∩ B, f ω ∂P := fun n =>
      setIntegral_condExp (hGn n) hf (hle n _ hAB)
    have h2 : Tendsto (fun n => ∫ ω in A ∩ B, P[f | Gn n] ω ∂P) atTop (𝓝 (∫ ω in A ∩ B, g ω ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => C)
        (fun n => integrable_condExp.aestronglyMeasurable.restrict) (integrable_const C)
        (fun n => ae_restrict_of_ae (hbd n)) ?_
      filter_upwards [ae_restrict_of_ae key, ae_restrict_mem hABm] with ω h hω using h hω.2
    simp only [h1] at h2
    exact tendsto_nhds_unique h2 tendsto_const_nhds
  have hmain : B.indicator g =ᵐ[P] P[B.indicator f | G] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hG (hf.indicator hBm)
      (fun s _ _ => hgB.integrableOn) (fun s hs _ => hint s hs) ?_
    obtain ⟨g', hg', hgg'⟩ := hg
    refine ⟨B.indicator g', hg'.indicator hB, ?_⟩
    filter_upwards [hgg'] with ω h
    simp only [indicator_apply, h]
  filter_upwards [hmain, condExp_indicator hf hB, hEB] with ω h1 h2 h3 hω
  have hωB := h3.1 hω
  rw [h2, indicator_of_mem hωB, indicator_of_mem hωB] at h1
  exact h1.symm

/-- Integral against a measure which is a mixture of probability measures. -/
theorem integral_of_mixture {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ] (K : Y → Measure X) (hK : AEMeasurable K μ)
    (ν : Measure X) [IsFiniteMeasure ν] (h : ∀ S, MeasurableSet S → ν S = ∫⁻ y, K y S ∂μ)
    (f : X → ℂ) (hf : Measurable f) (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) :
    ∫ x, f x ∂ν = ∫ y, ∫ x, f x ∂K y ∂μ := by
  set η : Kernel Y X := ⟨hK.mk K, hK.measurable_mk⟩ with hη
  have hb : ν = (η ∘ₖ Kernel.const Unit μ) () := by
    ext S hS
    rw [h S hS, Kernel.comp_apply' _ _ _ hS, Kernel.const_apply]
    exact lintegral_congr_ae (hK.ae_eq_mk.mono fun y hy => by
      show K y S = hK.mk K y S
      rw [← hy])
  have hi : Integrable f ((η ∘ₖ Kernel.const Unit μ) ()) :=
    hb ▸ Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)
  rw [hb, Kernel.integral_comp hi, Kernel.const_apply]
  exact integral_congr_ae (hK.ae_eq_mk.mono fun y hy => by
    show ∫ x, f x ∂hK.mk K y = ∫ x, f x ∂K y
    rw [← hy])

/-- A disintegration over an observable: the law is the mixture, and each property which holds almost
surely holds on almost every fibre, where moreover the observable has its value. -/
theorem fibre_facts {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    (P : Measure X) (F : X → Y) (hF : Measurable F) (κ : Y → Measure X) (h : Given P F id κ) :
    (∀ S, MeasurableSet S → P S = ∫⁻ y, κ y S ∂P.map F) ∧
    (∀ Q : X → Prop, (∀ᵐ x ∂P, Q x) → ∀ᵐ y ∂P.map F, ∀ᵐ x ∂κ y, Q x ∧ F x = y) := by
  obtain ⟨-, -, hκ, -, hdis⟩ := h
  have hco : ∀ B : Set X, MeasurableSet B → AEMeasurable (fun y => κ y B) (P.map F) :=
    fun B hB => (Measure.measurable_coe hB).comp_aemeasurable hκ
  have hset : ∀ (A : Set Y) (B : Set X), MeasurableSet A → MeasurableSet B →
      P {x | F x ∈ A ∧ x ∈ B} = ∫⁻ y in A, κ y B ∂P.map F := by
    intro A B hA hB
    have h1 := hdis A B hA hB
    simp only [id_eq] at h1
    rw [h1, Measure.restrict_map hF hA, lintegral_map' _ hF.aemeasurable]
    rw [← Measure.restrict_map hF hA]
    exact (hco B hB).restrict
  have hmix : ∀ S, MeasurableSet S → P S = ∫⁻ y, κ y S ∂P.map F := by
    intro S hS
    have h1 := hset univ S .univ hS
    simpa using h1
  refine ⟨hmix, fun Q hQ => ?_⟩
  have hQ' : ∀ᵐ y ∂P.map F, ∀ᵐ x ∂κ y, Q x := by
    obtain ⟨N, hsub, hN, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 hQ)
    rw [hmix N hN, lintegral_eq_zero_iff' (hco N hN)] at h0
    filter_upwards [h0] with y hy
    exact ae_iff.2 (measure_mono_null hsub hy)
  obtain ⟨S, hSm, hS⟩ := exists_seq_separating Y MeasurableSet.empty univ
  have hzero : ∀ A : Set Y, MeasurableSet A → ∀ᵐ y ∂P.map F, y ∈ A → κ y (F ⁻¹' Aᶜ) = 0 := by
    intro A hA
    have h1 := hset A (F ⁻¹' Aᶜ) hA (hF hA.compl)
    have h2 : {x | F x ∈ A ∧ x ∈ F ⁻¹' Aᶜ} = ∅ :=
      eq_empty_of_forall_notMem fun x hx => hx.2 hx.1
    rw [h2, measure_empty] at h1
    exact (setLIntegral_eq_zero_iff' hA (hco _ (hF hA.compl)).restrict).1 h1.symm
  have h1 : ∀ᵐ y ∂P.map F, ∀ n, (y ∈ S n → κ y (F ⁻¹' (S n)ᶜ) = 0) ∧
      (y ∈ (S n)ᶜ → κ y (F ⁻¹' (S n)ᶜᶜ) = 0) :=
    ae_all_iff.2 fun n => (hzero _ (hSm n)).and (hzero _ (hSm n).compl)
  filter_upwards [hQ', h1] with y hy h2
  have h3 : ∀ᵐ x ∂κ y, ∀ n, F x ∈ S n ↔ y ∈ S n := by
    refine ae_all_iff.2 fun n => ?_
    by_cases hyn : y ∈ S n
    · have h4 : ∀ᵐ x ∂κ y, F x ∈ S n := by
        rw [ae_iff]
        exact (h2 n).1 hyn
      exact h4.mono fun x hx => iff_of_true hx hyn
    · have h4 : ∀ᵐ x ∂κ y, F x ∉ S n := by
        rw [ae_iff]
        have h5 := (h2 n).2 hyn
        rw [compl_compl] at h5
        simp only [not_not]
        exact h5
      exact h4.mono fun x hx => iff_of_false hx hyn
  filter_upwards [hy, h3] with x hx h4
  exact ⟨hx, hS _ (mem_univ _) _ (mem_univ _) h4⟩

/-- The characteristic function of a free field on an admissible window. -/
theorem integral_cis_gffLaw_window {U : Window} (hU : LQGMetric.ZBAdmissible U) {m : ℂ → ℝ}
    (hm : LocallyIntegrableOn m (points U)) (χ : Test U) :
    0 ≤ greenCov (points U) χ χ ∧
      ∫ h, cis (h χ) ∂gffLaw U m = charGaussian (∫ z, m z * χ z) (greenCov (points U) χ χ) := by
  obtain ⟨hP, -, hX⟩ := IGBlueprint.Lib.N25_2.gff_gffLaw hU hm
  set P := gffLaw U m with hPdef
  set c := ∫ z, m z * χ z with hc0
  have hG : HasGaussianLaw (fun h : Fld U => h χ - c) P := hX.gaussian.hasGaussianLaw_eval χ
  have hmeas : AEMeasurable (fun h : Fld U => h χ - c) P := (hX.measurable χ).aemeasurable
  have hmap := hG.map_eq_gaussianReal
  have hc : ∫ h, (h χ - c) ∂P = 0 := hX.centered χ
  have hvar : Var[fun h => h χ - c; P] = greenCov (points U) χ χ := by
    rw [← covariance_self hmeas]
    exact hX.covariance_eq χ χ
  refine ⟨hvar ▸ variance_nonneg _ _, ?_⟩
  have e1 : ∫ h, cis (h χ - c) ∂P = charFun (P.map fun h => h χ - c) 1 := by
    rw [charFun_apply_real, integral_map hmeas (by fun_prop)]
    simp [cis]
  have e2 : ∀ h : Fld U, cis (h χ) = cis (h χ - c) * cis c := by
    intro h
    unfold cis
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [e2]
  rw [integral_mul_const, e1, hmap, charFun_gaussianReal, hc,
    Real.coe_toNNReal _ (variance_nonneg _ _)]
  simp only [hvar]
  unfold charGaussian cis
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The events which, on the fibre of `i`, are known to `F i`. -/
def indexSigma {Ω ι : Type} [mΩ : MeasurableSpace Ω] [Countable ι] (P : Measure Ω)
    (F : ι → MeasurableSpace Ω) (lam : Ω → ι)
    (hl : ∀ i, Known P (F i) {x | lam x = i}) : MeasurableSpace Ω where
  MeasurableSet' S := MeasurableSet[mΩ] S ∧ ∀ i, Known P (F i) (S ∩ {x | lam x = i})
  measurableSet_empty := ⟨MeasurableSet.empty, fun i => ⟨∅, @MeasurableSet.empty Ω (F i),
    ae_of_all _ fun x => by simp⟩⟩
  measurableSet_compl S hS := by
    refine ⟨hS.1.compl, fun i => ?_⟩
    obtain ⟨B, hB, hBae⟩ := hS.2 i
    obtain ⟨L, hL, hLae⟩ := hl i
    refine ⟨L \ B, hL.diff hB, ?_⟩
    filter_upwards [hBae, hLae] with x h1 h2
    simp only [mem_inter_iff, mem_setOf_eq] at h1 h2
    simp only [mem_inter_iff, mem_compl_iff, mem_diff, mem_setOf_eq, ← h1, ← h2]
    tauto
  measurableSet_iUnion S hS := by
    refine ⟨MeasurableSet.iUnion fun n => (hS n).1, fun i => ?_⟩
    have h0 : ∀ n, ∃ B : Set Ω, MeasurableSet[F i] B ∧
        ∀ᵐ x ∂P, x ∈ S n ∩ {x | lam x = i} ↔ x ∈ B := fun n => (hS n).2 i
    choose B hB hBae using h0
    refine ⟨⋃ n, B n, MeasurableSet.iUnion hB, ?_⟩
    filter_upwards [ae_all_iff.2 hBae] with x hx
    simp only [mem_inter_iff, mem_iUnion, mem_setOf_eq] at hx ⊢
    constructor
    · rintro ⟨⟨n, hn⟩, h⟩
      exact ⟨n, (hx n).1 ⟨hn, h⟩⟩
    · rintro ⟨n, hn⟩
      have h := (hx n).2 hn
      exact ⟨⟨n, h.1⟩, h.2⟩

/-- Conditional expectation given a σ-algebra stopped at a random index. The index takes countably
many values; before it is known to be `i`, the σ-algebra `F i` is known. -/
theorem condExp_random_index {Ω ι : Type} (G : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω}
    [Countable ι] [Nonempty ι]
    (P : Measure Ω) [IsFiniteMeasure P] (f : Ω → ℂ) (hf : Integrable f P)
    (F : ι → MeasurableSpace Ω) (hF : ∀ i, F i ≤ mΩ) (W : ι → Set Ω)
    (hW : ∀ i, MeasurableSet[F i] (W i)) (Φ : ι → Ω → ℂ)
    (hΦm : ∀ i, AEStronglyMeasurable[F i] (Φ i) P) (hΦb : ∀ i, ∀ᵐ x ∂P, x ∈ W i → ‖Φ i x‖ ≤ 1)
    (hmk : ∀ i (B : Set Ω), MeasurableSet[F i] B →
      ∫ x in B ∩ W i, f x ∂P = ∫ x in B ∩ W i, Φ i x ∂P)
    (lam : Ω → ι) (hG : G ≤ mΩ)
    (had : ∀ i (S : Set Ω), MeasurableSet[G] S → Known P (F i) (S ∩ {x | lam x = i})) :
    ∃ Gm : MeasurableSpace Ω, G ≤ Gm ∧ Gm ≤ mΩ ∧
      ∀ᵐ x ∂P, x ∈ W (lam x) → P[f | Gm] x = Φ (lam x) x := by
  have hl : ∀ i, Known P (F i) {x | lam x = i} := fun i => by
    simpa using had i univ (@MeasurableSet.univ Ω G)
  have hGmdef : ∀ S, MeasurableSet[indexSigma P F lam hl] S ↔
      MeasurableSet[mΩ] S ∧ ∀ i, Known P (F i) (S ∩ {x | lam x = i}) := fun S => Iff.rfl
  have hGmle : indexSigma P F lam hl ≤ mΩ := fun S hS => ((hGmdef S).1 hS).1
  have hGGm : G ≤ indexSigma P F lam hl := fun S hS => (hGmdef S).2 ⟨hG S hS, fun i => had i S hS⟩
  refine ⟨indexSigma P F lam hl, hGGm, hGmle, ?_⟩
  -- measurable versions of the events `lam = i` and of the values
  have h0 : ∀ i, ∃ L : Set Ω, MeasurableSet[F i] L ∧ ∀ᵐ x ∂P, x ∈ {x | lam x = i} ↔ x ∈ L := hl
  choose L hLm hLae using h0
  set D : ι → Set Ω := fun i => L i ∩ W i with hD
  have hDF : ∀ i, MeasurableSet[F i] (D i) := fun i => (hLm i).inter (hW i)
  have hDm : ∀ i, MeasurableSet[mΩ] (D i) := fun i => hF i _ (hDF i)
  set Φ' : ι → Ω → ℂ := fun i => (hΦm i).mk (Φ i) with hΦ'
  have hΦ'F : ∀ i, Measurable[F i] (Φ' i) := fun i => (hΦm i).stronglyMeasurable_mk.measurable
  have hΦ'm : ∀ i, Measurable[mΩ] (Φ' i) := fun i => (hΦ'F i).mono (hF i) le_rfl
  have hΦ'ae : ∀ i, ∀ᵐ x ∂P, Φ i x = Φ' i x := fun i => (hΦm i).ae_eq_mk
  have hDlam : ∀ᵐ x ∂P, ∀ i, x ∈ D i ↔ lam x = i ∧ x ∈ W i := by
    filter_upwards [ae_all_iff.2 hLae] with x hx i
    have h1 : lam x = i ↔ x ∈ L i := hx i
    rw [h1]
    exact Iff.rfl
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  set E : Set Ω := ⋃ i, D i with hE
  have hEm : MeasurableSet[mΩ] E := MeasurableSet.iUnion hDm
  have hex : ∀ x, ∃ n, x ∈ D (e n) ∨ x ∉ E := by
    intro x
    by_cases hx : x ∈ E
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      obtain ⟨n, rfl⟩ := he i
      exact ⟨n, Or.inl hi⟩
    · exact ⟨0, Or.inr hx⟩
  set g : Ω → ℂ := fun x => (D (e (Nat.find (hex x)))).indicator (Φ' (e (Nat.find (hex x)))) x
    with hg
  have hgm : Measurable[mΩ] g :=
    Measurable.find (f := fun n => (D (e n)).indicator (Φ' (e n)))
      (p := fun n x => x ∈ D (e n) ∨ x ∉ E)
      (fun n => (hΦ'm _).indicator (hDm _)) (fun n => (hDm _).union hEm.compl) hex
  have hgval : ∀ᵐ x ∂P, x ∈ E → x ∈ W (lam x) ∧ x ∈ D (lam x) ∧ g x = Φ' (lam x) x := by
    filter_upwards [hDlam] with x hx hxE
    obtain ⟨i, hi⟩ := mem_iUnion.1 hxE
    have h1 := (hx i).1 hi
    have h2 : x ∈ W (lam x) := h1.1 ▸ h1.2
    have h3 : x ∈ D (lam x) := h1.1.symm ▸ hi
    refine ⟨h2, h3, ?_⟩
    have h4 : x ∈ D (e (Nat.find (hex x))) :=
      (Nat.find_spec (hex x)).resolve_right (not_not.2 hxE)
    have h5 := ((hx _).1 h4).1
    show (D (e (Nat.find (hex x)))).indicator (Φ' (e (Nat.find (hex x)))) x = Φ' (lam x) x
    rw [indicator_of_mem h4, ← h5]
  have hg0 : ∀ x, x ∉ E → g x = 0 := by
    intro x hx
    exact indicator_of_notMem (fun h => hx (mem_iUnion.2 ⟨_, h⟩)) _
  have hWE : ∀ᵐ x ∂P, x ∈ W (lam x) ↔ x ∈ E := by
    filter_upwards [hDlam, hgval] with x h1 h2
    exact ⟨fun h => mem_iUnion.2 ⟨lam x, (h1 _).2 ⟨rfl, h⟩⟩, fun h => (h2 h).1⟩
  have hgC : ∀ᵐ x ∂P, ‖g x‖ ≤ 1 := by
    filter_upwards [hgval, ae_all_iff.2 hΦb, ae_all_iff.2 hΦ'ae] with x h1 h2 h3
    by_cases hx : x ∈ E
    · obtain ⟨h4, -, h5⟩ := h1 hx
      rw [h5, ← h3]
      exact h2 _ h4
    · rw [hg0 x hx, norm_zero]
      exact zero_le_one
  have hgi : Integrable g P := Integrable.of_bound hgm.aestronglyMeasurable 1 hgC
  -- on the fibre of `i`, `g` is read from `F i`
  have hgfib : ∀ i, ∀ᵐ x ∂P, lam x = i → g x = (W i).indicator (Φ' i) x := by
    intro i
    filter_upwards [hDlam, hgval] with x h1 h2 hl
    by_cases hx : x ∈ W i
    · have h3 : x ∈ D i := (h1 i).2 ⟨hl, hx⟩
      rw [indicator_of_mem hx, (h2 (mem_iUnion.2 ⟨i, h3⟩)).2.2, hl]
    · rw [indicator_of_notMem hx]
      refine hg0 x fun hxE => hx ?_
      have h3 := (h2 hxE).1
      rwa [hl] at h3
  have hgGm : Measurable[indexSigma P F lam hl] g := by
    intro T hT
    refine (hGmdef _).2 ⟨hgm hT, fun i => ?_⟩
    refine ⟨((W i).indicator (Φ' i)) ⁻¹' T ∩ L i,
      (((hΦ'F i).indicator (hW i)) hT).inter (hLm i), ?_⟩
    filter_upwards [hgfib i, hLae i] with x h1 h2
    have h3 : lam x = i ↔ x ∈ L i := h2
    show (g x ∈ T ∧ lam x = i) ↔ ((W i).indicator (Φ' i) x ∈ T ∧ x ∈ L i)
    constructor
    · rintro ⟨h4, h5⟩
      exact ⟨h1 h5 ▸ h4, h3.1 h5⟩
    · rintro ⟨h4, h5⟩
      exact ⟨(h1 (h3.2 h5)).symm ▸ h4, h3.2 h5⟩
  have hEGm : MeasurableSet[indexSigma P F lam hl] E := by
    refine (hGmdef _).2 ⟨hEm, fun i => ?_⟩
    refine ⟨D i, hDF i, ?_⟩
    filter_upwards [hDlam, hgval] with x h1 h2
    show (x ∈ E ∧ lam x = i) ↔ x ∈ D i
    constructor
    · rintro ⟨h3, h4⟩
      exact (h1 i).2 ⟨h4, h4 ▸ (h2 h3).1⟩
    · intro h3
      exact ⟨mem_iUnion.2 ⟨i, h3⟩, ((h1 i).1 h3).1⟩
  have hdisj : Pairwise (Function.onFun (AEDisjoint P) D) := by
    intro i j hij
    refine measure_mono_null (t := {x | ¬ ∀ i, x ∈ D i ↔ lam x = i ∧ x ∈ W i}) (fun x hx => ?_)
      (ae_iff.1 hDlam)
    intro h
    exact hij (((h i).1 hx.1).1.symm.trans ((h j).1 hx.2).1)
  have hint : ∀ S, MeasurableSet[indexSigma P F lam hl] S →
      ∫ x in S, g x ∂P = ∫ x in S, E.indicator f x ∂P := by
    intro S hS
    obtain ⟨hSm, hSk⟩ := (hGmdef S).1 hS
    have hgE : g = E.indicator g := by
      funext x
      by_cases hx : x ∈ E
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx, hg0 x hx]
    conv_lhs => rw [hgE]
    rw [setIntegral_indicator hEm, setIntegral_indicator hEm]
    have hSE : S ∩ E = ⋃ i, S ∩ D i := by rw [hE, inter_iUnion]
    have hd : Pairwise (Function.onFun (AEDisjoint P) fun i => S ∩ D i) := fun i j hij =>
      (hdisj hij).mono inter_subset_right inter_subset_right
    have hn : ∀ i, NullMeasurableSet (S ∩ D i) P := fun i => (hSm.inter (hDm i)).nullMeasurableSet
    rw [hSE, integral_iUnion_ae hn hd hgi.integrableOn, integral_iUnion_ae hn hd hf.integrableOn]
    refine tsum_congr fun i => ?_
    obtain ⟨B, hB, hBae⟩ := hSk i
    have hset : (S ∩ D i : Set Ω) =ᵐ[P] (B ∩ W i : Set Ω) := by
      refine eventuallyEq_set.2 ?_
      filter_upwards [hBae, hDlam] with x h1 h2
      have h3 : (x ∈ S ∧ lam x = i) ↔ x ∈ B := h1
      show (x ∈ S ∧ x ∈ D i) ↔ (x ∈ B ∧ x ∈ W i)
      rw [h2 i, ← h3, and_assoc]
    have hgΦ : ∫ x in S ∩ D i, g x ∂P = ∫ x in S ∩ D i, Φ i x ∂P := by
      refine setIntegral_congr_ae (hSm.inter (hDm i)) ?_
      filter_upwards [hDlam, hgval, hΦ'ae i] with x h1 h2 h3 hx
      have h4 := (h1 i).1 hx.2
      rw [(h2 (mem_iUnion.2 ⟨i, hx.2⟩)).2.2, h4.1, h3]
    rw [hgΦ, setIntegral_congr_set hset, setIntegral_congr_set hset]
    exact (hmk i B hB).symm
  have hmain : g =ᵐ[P] P[E.indicator f | indexSigma P F lam hl] :=
    ae_eq_condExp_of_forall_setIntegral_eq hGmle (hf.indicator hEm)
      (fun s _ _ => hgi.integrableOn) (fun s hs _ => hint s hs)
      (hgGm.stronglyMeasurable.aestronglyMeasurable)
  filter_upwards [hmain, condExp_indicator hf hEGm, hWE, hgval, ae_all_iff.2 hΦ'ae]
    with x h1 h2 h3 h4 h5 hx
  have hxE := h3.1 hx
  rw [h2, indicator_of_mem hxE] at h1
  rw [← h1, (h4 hxE).2.2, h5]

/-! ## Level cuts -/

/-- A listed cut and a level below its modulus. -/
abbrev LevelIndex (s : ℕ → ℝ) := {i : ℕ × ℚ // 0 < (i.2 : ℝ) ∧ (i.2 : ℝ) < s i.1}

/-- Mean of the extended field, tested by `φ`, outside the cut `J`. -/
def levelMean (p : PairParameters) (c : ℝ) (φ : ℂ → ℝ) (J : AnnularCut) : ℝ :=
  ∫ z, (J.physicalMean p z + c * Real.log ‖z‖) * φ z

/-- Covariance of the field outside the cut `J`, tested by `φ`. -/
def levelCov (φ : ℂ → ℝ) (J : AnnularCut) : ℝ := greenCov (points J.window) φ φ

def levelChar (p : PairParameters) (c : ℝ) (φ : ℂ → ℝ) (J : AnnularCut) : ℂ :=
  charGaussian (levelMean p c φ J) (levelCov φ J)

/-- `K` is a measurable version, under `P`, of the growth of the listed cut to the level. The equality
with the growth is stated on the fibres over the listed cut: the growth of each cut is chosen only up to
a null set of its own field, so it is not a function of the history which can be compared with `K`
almost everywhere. -/
def IsLevelCut (p : PairParameters) {M : OuterObservation} (s : ℕ → ℝ) (P : Measure (markedHistory M))
    (i : LevelIndex s) (K : markedHistory M → AnnularCut) : Prop :=
  Measurable K ∧
  (∀ᵐ x ∂P, (x.1 i.1.1).marked ∧
    (x.1 i.1.1).grows p i.1.2 ((x.1 i.1.1).unselectedGrowth p i.1.2) ∧
    (K x).marked ∧ (K x).window ≤ (x.1 i.1.1).window) ∧
  ∀ κ : AnnularCut → Measure (markedHistory M), Given P (fun x => x.1 i.1.1) id κ →
    (∀ᵐ J ∂P.map (fun x => x.1 i.1.1),
      HasLawOn (κ J) (fun x => restrictField J.window x.2) (J.gaussian p)) →
    ∀ᵐ J ∂P.map (fun x => x.1 i.1.1), ∀ᵐ x ∂κ J,
      K x = J.unselectedGrowth p i.1.2 (restrictField J.window x.2)

/-- PIECE `CutMeasurable`. For a random cut which is almost surely marked, whether its window contains
the support of a test, and the Gaussian value of the test on such windows, agree with measurable
functions of the cut outside a measurable set which the random cut almost surely avoids. Nothing is
claimed for all marked cuts at once. (Stated on a probability space: the marked cuts are not known to
be a measurable set, so the law of the cut need not be carried by them.) -/
def CutMeasurable (p : PairParameters) : Prop :=
  ∀ (c : ℝ) (U : Window) (φ : Test U) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (K : Ω → AnnularCut), Measurable K → (∀ᵐ x ∂P, (K x).marked) →
    ∃ (C Z : Set AnnularCut) (Ψ : AnnularCut → ℂ), MeasurableSet C ∧ MeasurableSet Z ∧
      Measurable Ψ ∧ (∀ᵐ x ∂P, K x ∉ Z) ∧
      ∀ J : AnnularCut, J.marked → J ∉ Z →
        (J ∈ C ↔ tsupport φ ⊆ points J.window) ∧
        (tsupport φ ⊆ points J.window → Ψ J = levelChar p c φ J)

theorem norm_levelChar_le (p : PairParameters) (c : ℝ) {J : AnnularCut} (hJ : J.marked) {U : Window}
    (φ : Test U) (h : tsupport φ ⊆ points J.window) : ‖levelChar p c φ J‖ ≤ 1 := by
  set ψ : Test J.window := ⟨φ, φ.contDiff, φ.hasCompactSupport, h⟩ with hψ
  have hadm := IGBlueprint.QLines.cut_window_admissible hJ
  have hmc : ContinuousOn (J.physicalMean p) (points J.window) := fun z hz =>
    (IGBlueprint.QLines.physicalMean_harmonic p hJ z hz).1.continuousAt.continuousWithinAt
  have h0 : 0 ≤ levelCov φ J :=
    (integral_cis_gffLaw_window hadm (hmc.locallyIntegrableOn (μ := volume)
      J.window.isOpen.measurableSet) ψ).1
  have h1 : ‖levelChar p c φ J‖ = Real.exp (-(levelCov φ J) / 2) := by
    unfold levelChar charGaussian
    rw [Complex.norm_exp]
    congr 1
    simp
    ring
  rw [h1, Real.exp_le_one_iff]
  linarith

/-- The slopes of the cuts converge and the limit has the law `ζ`: the first two clauses of
`gaussianSteps`. Nothing below the entrance law reads more of the Gaussian steps than this. -/
def SlopeLimit (p : PairParameters) (ζ : Measure ℝ) (R : Measure (ℕ → AnnularCut)) : Prop :=
  (∀ᵐ I ∂R, Tendsto (fun n => (I n).slope p) atTop
      (𝓝 (limUnder atTop (fun n => (I n).slope p)))) ∧
    R.map (fun I => limUnder atTop (fun n => (I n).slope p)) = ζ

/-- PIECE `LevelGrowth`. The growth of a listed cut to a lower level has a measurable version. The
hypotheses are those of `ExteriorMarkov`, word for word. -/
def LevelGrowth (p : PairParameters) : Prop :=
  ∀ M : OuterObservation, M.good → M.matched p → ∀ (s : ℕ → ℝ) (μ : ℕ → Measure AnnularCut),
    selectedTransitions p M s μ → ∀ R : Measure (markedHistory M), unselectedEntrance p M s μ R →
    ∀ ζ : Measure ℝ, SlopeLimit p ζ (R.map Prod.fst) →
    ∀ L : Kernel ℝ (markedHistory M), IsMarkovKernel L → R = Measure.bind ζ L →
    (∀ᵐ c ∂ζ, IsProbabilityMeasure (L c) ∧
      (∀ᵐ x ∂L c, Tendsto (fun n => (x.1 n).slope p) atTop (𝓝 c)) ∧
      (∀ n, Conditional (L c) (fun x => x.1 n) id
        (fun I J => HasLawOn J (fun x => restrictField I.window x.2) (I.gaussian p))) ∧
      (∀ i n, i < n → Given (L c) (fun x => x.1 n) (fun x => x.1 i) (fun J => J.growthLaw p (s i)))) →
    ∀ᵐ c ∂ζ, ∀ i : LevelIndex s, ∃ K : markedHistory M → AnnularCut, IsLevelCut p s (L c) i K

/-- PIECE `LevelReading`. At each record stop there is a measurable grounded mean, and for each test
there are level cuts, chosen from the path up to the stop, whose windows come to contain the test and
whose means and covariances tend to those of the stop. The hypotheses are those of `ExteriorMarkov`
and the premise `T` on the fibres. -/
def LevelReading (p : PairParameters)
    (T : (M : OuterObservation) → (ℕ → ℝ) → Measure (markedHistory M) → Prop) : Prop :=
  ∀ M : OuterObservation, M.good → M.matched p → ∀ (s : ℕ → ℝ) (μ : ℕ → Measure AnnularCut),
    selectedTransitions p M s μ → ∀ R : Measure (markedHistory M), unselectedEntrance p M s μ R →
    ∀ ζ : Measure ℝ, SlopeLimit p ζ (R.map Prod.fst) →
    ∀ L : Kernel ℝ (markedHistory M), IsMarkovKernel L → R = Measure.bind ζ L →
    (∀ᵐ c ∂ζ, IsProbabilityMeasure (L c) ∧
      (∀ᵐ x ∂L c, Tendsto (fun n => (x.1 n).slope p) atTop (𝓝 c)) ∧
      (∀ n, Conditional (L c) (fun x => x.1 n) id
        (fun I J => HasLawOn J (fun x => restrictField I.window x.2) (I.gaussian p))) ∧
      (∀ i n, i < n → Given (L c) (fun x => x.1 n) (fun x => x.1 i) (fun J => J.growthLaw p (s i)))) →
    (∀ᵐ c ∂ζ, T M s (L c)) →
    ∀ᵐ c ∂ζ,
      HasLawOn (L c) (fun x => M.diskFieldAtZero p x.2)
        ((M.regularDisk p c).map (restrictField (win (D \ {0})))) →
      ∀ (V : Window) (a : markedHistory M → PlaneRay), exitWindow V (win (pt ⁻¹' M.region)) →
      AEMeasurable a (L c) →
      (∀ᵐ x ∂L c, (a x).stoppedAt V ∧ (a x).canonicalTo ((a x).exitTime V) ∧
        (∀ s ≤ (a x).exitTime V, (a x).η s = ((x.1 0).geometricRay).η s) ∧
        ∃ s ≤ (x.1 0).time, ((x.1 0).geometricRay).η s ∉ points V) →
      ∀ (m : ℂ → ℝ) (H : markedHistory M → Fld (win (pt ⁻¹' M.region))),
        properData (win (pt ⁻¹' M.region)) m → Measurable H → GFF (L c) H m →
        (∀ᵐ x ∂L c, restrictField (win (pt ⁻¹' (M.region \ {pt 0}))) (H x) =
          x.2 + regular (win (pt ⁻¹' (M.region \ {pt 0}))) (fun z => c * Real.log ‖z‖)) →
        ∀ τ, exitStop V ((L c).map (fun x => (a x, H x))) τ →
          let J := (L c).map (fun x => (a x, H x))
          let Kτ := fun y : ExitPair (win (pt ⁻¹' M.region)) => (τ y.1, y.1.absolute (τ y.1))
          ∀ K : LevelIndex s → markedHistory M → AnnularCut, (∀ i, IsLevelCut p s (L c) i (K i)) →
          ∃ N : ExitPair (win (pt ⁻¹' M.region)) → Fld (win (pt ⁻¹' M.region)),
            (∀ᵐ y ∂J, y.1.grounded (p.seed c) m (τ y.1) (N y)) ∧ AEMeasurable N J ∧
            (∀ B : Set (Fld (win (pt ⁻¹' M.region))), MeasurableSet B →
              Known J (readSigma J Kτ) (N ⁻¹' B)) ∧
            (∀ φ : Test (win (pt ⁻¹' M.region)),
              Known J (readSigma J Kτ) {y | tsupport φ ⊆ y.1.exterior (τ y.1)} ∧
              AEStronglyMeasurable[readSigma J Kτ]
                (fun y => greenCov (points (win (pt ⁻¹' M.region)) \ y.1.trace (τ y.1)) φ φ) J) ∧
            ∀ φ : Test (win (pt ⁻¹' M.region)), ∃ idx : ℕ → markedHistory M → LevelIndex s,
              (∀ n i (T : Set (ExitPair (win (pt ⁻¹' M.region)))), MeasurableSet[readSigma J Kτ] T →
                Known (L c) (MeasurableSpace.comap (K i) inferInstance)
                  {x | (a x, H x) ∈ T ∧ idx n x = i}) ∧
              ∀ᵐ x ∂L c, tsupport φ ⊆ (a x).exterior (τ (a x)) →
                (∀ᶠ n in atTop, tsupport φ ⊆ points (K (idx n x) x).window) ∧
                Tendsto (fun n => levelMean p c φ (K (idx n x) x)) atTop (𝓝 (N (a x, H x) φ)) ∧
                Tendsto (fun n => levelCov φ (K (idx n x) x)) atTop
                  (𝓝 (greenCov (points (win (pt ⁻¹' M.region)) \ (a x).trace (τ (a x))) φ φ))

/-- The Markov property at a level cut: outside it the extended field is a free field with the mean of
the cut and the correction at the origin. -/
theorem level_markov (p : PairParameters) {M : OuterObservation} (P : Measure (markedHistory M))
    [IsProbabilityMeasure P] (c : ℝ) (s : ℕ → ℝ) (i : LevelIndex s)
    (K : markedHistory M → AnnularCut) (hK : IsLevelCut p s P i K)
    (hcond : Conditional P (fun x => x.1 i.1.1) id
      (fun I J => HasLawOn J (fun x => restrictField I.window x.2) (I.gaussian p)))
    (hU0 : ∀ᵐ x ∂P, (x.1 i.1.1).window ≤ win (pt ⁻¹' (M.region \ {pt 0})))
    (H : markedHistory M → Fld (win (pt ⁻¹' M.region))) (hH : Measurable H)
    (hres : ∀ᵐ x ∂P, restrictField (win (pt ⁻¹' (M.region \ {pt 0}))) (H x) =
      x.2 + regular (win (pt ⁻¹' (M.region \ {pt 0}))) (fun z => c * Real.log ‖z‖))
    (φ : Test (win (pt ⁻¹' M.region)))
    (Ψ0 : AnnularCut → ℂ) (hΨ0m : Measurable Ψ0) (Z : Set AnnularCut) (hZm : MeasurableSet Z)
    (hZ : ∀ᵐ x ∂P, K x ∉ Z)
    (hΨ0 : ∀ J : AnnularCut, J.marked → J ∉ Z → tsupport φ ⊆ points J.window →
      Ψ0 J = levelChar p c φ J)
    (A : Set AnnularCut) (hA : MeasurableSet A)
    (hAφ : ∀ J ∈ A, J.marked → J ∉ Z → tsupport φ ⊆ points J.window) :
    ∫ x in K ⁻¹' A, cis (H x φ) ∂P = ∫ x in K ⁻¹' A, levelChar p c φ (K x) ∂P := by
  obtain ⟨hKm, hKae, hKeq⟩ := hK
  set n := i.1.1 with hn
  set t : ℝ := (i.1.2 : ℝ) with ht
  let U0 : Window := win (pt ⁻¹' (M.region \ {pt 0}))
  let U : Window := win (pt ⁻¹' M.region)
  have hU0U : U0 ≤ U := interior_mono (preimage_mono diff_subset)
  set cφ : ℝ := ∫ z, c * Real.log ‖z‖ * φ z with hcφ
  -- bounded measurable version of the Gaussian value
  set Ψ : AnnularCut → ℂ := fun J => if ‖Ψ0 J‖ ≤ 1 then Ψ0 J else 0 with hΨ
  have hΨm : Measurable Ψ := Measurable.ite (measurableSet_le hΨ0m.norm measurable_const) hΨ0m
    measurable_const
  have hΨb : ∀ J, ‖Ψ J‖ ≤ 1 := by
    intro J
    simp only [hΨ]
    split_ifs with h
    · exact h
    · rw [norm_zero]; exact zero_le_one
  have hΨJ : ∀ J : AnnularCut, J.marked → J ∉ Z → J ∈ A → levelChar p c φ J = Ψ J := by
    intro J hJ hJZ hJA
    have h0 : tsupport φ ⊆ points J.window := hAφ J hJA hJ hJZ
    have h1 := hΨ0 J hJ hJZ h0
    have h2 := norm_levelChar_le p c hJ φ h0
    simp only [hΨ, h1, if_pos h2]
  -- the two sides as integrals over all histories
  set fL : markedHistory M → ℂ := (K ⁻¹' A).indicator (fun x => cis (H x φ)) with hfL
  set fR : markedHistory M → ℂ := (K ⁻¹' A).indicator (fun x => Ψ (K x)) with hfR
  have hcis : Measurable fun x => cis (H x φ) := by
    have h1 : Measurable fun x => H x φ := (LQGMetric.measurable_distOn_apply φ).comp hH
    unfold cis
    exact Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp h1).mul_const _)
  have hcis1 : ∀ r : ℝ, ‖cis r‖ = 1 := fun r => Complex.norm_exp_ofReal_mul_I r
  have hfLm : Measurable fL := hcis.indicator (hKm hA)
  have hfRm : Measurable fR := (hΨm.comp hKm).indicator (hKm hA)
  have hfLb : ∀ x, ‖fL x‖ ≤ 1 := fun x =>
    (norm_indicator_le_norm_self _ _).trans (hcis1 _).le
  have hfRb : ∀ x, ‖fR x‖ ≤ 1 := fun x => (norm_indicator_le_norm_self _ _).trans (hΨb _)
  -- disintegration over the listed cut
  have : StandardBorelSpace AnnularCut := cut_standard
  have hev : Measurable (fun x : markedHistory M => x.1 n) :=
    (measurable_pi_apply n).comp measurable_fst
  obtain ⟨κ, hGiven, hlaw⟩ := hcond
  obtain ⟨hmix, hfib⟩ := fibre_facts P _ hev κ hGiven
  have hKfib := hKeq κ hGiven hlaw
  obtain ⟨-, -, hκm, hκp, -⟩ := hGiven
  set ν : Measure AnnularCut := P.map (fun x => x.1 n) with hν
  have hνfin : IsFiniteMeasure ν := by rw [hν]; infer_instance
  have hsum : ∀ f : markedHistory M → ℂ, Measurable f → (∀ x, ‖f x‖ ≤ 1) →
      ∫ x, f x ∂P = ∫ I, ∫ x, f x ∂κ I ∂ν := fun f hf hb =>
    integral_of_mixture ν κ hκm P hmix f hf 1 hb
  -- the statement on one fibre
  have key : ∀ᵐ I ∂ν, ∫ x, fL x ∂κ I = ∫ x, fR x ∂κ I := by
    filter_upwards [hfib _ (((hKae.and hU0).and hres).and hZ), hlaw, hκp, hKfib]
      with I hI hlawI hprob heqI
    have : IsProbabilityMeasure (κ I) := hprob
    obtain ⟨x0, ⟨⟨⟨⟨hmk0, hgr0, -⟩, hw0⟩, -⟩, -⟩, hx0⟩ := hI.exists
    have hIm : I.marked := hx0 ▸ hmk0
    have hIg : I.grows p t (I.unselectedGrowth p t) := hx0 ▸ hgr0
    have hIU0 : I.window ≤ U0 := hx0 ▸ hw0
    by_cases hφI : tsupport φ ⊆ points I.window
    swap
    · have h0 : ∀ᵐ x ∂κ I, K x ∉ A := by
        filter_upwards [hI] with x hx hxA
        obtain ⟨⟨⟨⟨⟨-, -, hm4, hle⟩, -⟩, -⟩, hxZ⟩, hxI⟩ := hx
        rw [hxI] at hle
        exact hφI ((hAφ _ hxA hm4 hxZ).trans hle)
      refine integral_congr_ae (h0.mono fun x hx => ?_)
      have h1 : x ∉ K ⁻¹' A := hx
      simp only [hfL, hfR, indicator_of_notMem h1]
    set ψI : Test I.window := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφI⟩ with hψI
    set F : Fld I.window → AnnularCut := I.unselectedGrowth p t with hF
    obtain ⟨hFm, hFgr, hFc⟩ := hIg
    set F' := hFm.mk F with hF'
    have hF'm : Measurable F' := hFm.measurable_mk
    set hh : markedHistory M → Fld I.window := fun x => restrictField I.window x.2 with hhh
    obtain ⟨hhm, hhlaw⟩ := hlawI
    set γ : Measure (Fld I.window) := I.gaussian p with hγ
    have hγprob : IsProbabilityMeasure γ := by
      rw [← hhlaw]
      exact (Measure.isProbabilityMeasure_map_iff hhm).2 inferInstance
    have hFF' : ∀ᵐ x ∂κ I, F (hh x) = F' (hh x) := by
      have h1 : ∀ᵐ h ∂(κ I).map hh, F h = F' h := by
        rw [hhlaw]
        exact hFm.ae_eq_mk
      exact ae_of_ae_map hhm h1
    have hcisψ : Measurable fun h : Fld I.window => cis (h ψI) := by
      have h1 : Measurable fun h : Fld I.window => h ψI := LQGMetric.measurable_distOn_apply ψI
      unfold cis
      exact Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp h1).mul_const _)
    set gL : Fld I.window → ℂ := (F' ⁻¹' A).indicator (fun h => cis (h ψI) * cis cφ) with hgL
    set gR : Fld I.window → ℂ := (F' ⁻¹' A).indicator (fun h => Ψ (F' h)) with hgR
    have hgLm : Measurable gL := (hcisψ.mul_const _).indicator (hF'm hA)
    have hgRm : Measurable gR := (hΨm.comp hF'm).indicator (hF'm hA)
    have hL : ∀ᵐ x ∂κ I, fL x = gL (hh x) ∧ fR x = gR (hh x) := by
      filter_upwards [hI, hFF', heqI] with x hx hxF hKx
      obtain ⟨⟨⟨⟨-, -⟩, hHx⟩, -⟩, hxI⟩ := hx
      have hKF : K x = F' (hh x) := hKx.trans hxF
      have hmem : x ∈ K ⁻¹' A ↔ hh x ∈ F' ⁻¹' A := by
        show K x ∈ A ↔ F' (hh x) ∈ A
        rw [hKF]
      have hHφ : H x φ = hh x ψI + cφ := by
        set ψ0 : Test U0 := asTest U0 ψI with hψ0
        have e0 : ∀ z, ψ0 z = φ z := fun z => IGBlueprint.Lib.N4_7.asTest_apply hIU0 ψI z
        have e1 : restrictField U0 (H x) ψ0 = H x φ := by
          rw [IGBlueprint.Lib.N4_7.restrictField_apply hU0U]
          exact congrArg (H x) (DFunLike.ext _ _ fun z =>
            (IGBlueprint.Lib.N4_7.asTest_apply hU0U ψ0 z).trans (e0 z))
        have e2 : hh x ψI = x.2 ψ0 := IGBlueprint.Lib.N4_7.restrictField_apply hIU0 x.2 ψI
        have hlog : LocallyIntegrableOn (fun z : ℂ => c * Real.log ‖z‖) (points U0) := by
          refine ContinuousOn.locallyIntegrableOn (fun z hz => ?_) U0.isOpen.measurableSet
          have hz0 : z ≠ 0 := by
            intro h0
            have h1 : z ∈ pt ⁻¹' (M.region \ {pt 0}) := interior_subset hz
            exact h1.2 (by rw [h0]; rfl)
          exact (continuousAt_const.mul
            (continuous_norm.continuousAt.log (norm_ne_zero_iff.2 hz0))).continuousWithinAt
        have e3 : regular U0 (fun z => c * Real.log ‖z‖) ψ0 = cφ := by
          rw [IGBlueprint.Lib.N25_2.regular_apply hlog]
          exact integral_congr_ae (ae_of_all _ fun z => by simp only [e0])
        have e4 : restrictField U0 (H x) = x.2 + regular U0 (fun z => c * Real.log ‖z‖) := hHx
        rw [← e1, e4, e2, ← e3]
        rfl
      refine ⟨?_, ?_⟩
      · by_cases h : x ∈ K ⁻¹' A
        · simp only [hfL, hgL, indicator_of_mem h, indicator_of_mem (hmem.1 h), hHφ]
          unfold cis
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
        · simp only [hfL, hgL, indicator_of_notMem h, indicator_of_notMem (mt hmem.2 h)]
      · by_cases h : x ∈ K ⁻¹' A
        · simp only [hfR, hgR, indicator_of_mem h, indicator_of_mem (hmem.1 h), hKF]
        · simp only [hfR, hgR, indicator_of_notMem h, indicator_of_notMem (mt hmem.2 h)]
    have hpush : ∀ g : Fld I.window → ℂ, Measurable g → ∫ x, g (hh x) ∂κ I = ∫ h, g h ∂γ := by
      intro g hg
      rw [← hhlaw]
      exact (integral_map hhm hg.aestronglyMeasurable).symm
    rw [integral_congr_ae (hL.mono fun x h => h.1), integral_congr_ae (hL.mono fun x h => h.2),
      hpush gL hgLm, hpush gR hgRm, hgL, hgR, integral_indicator (hF'm hA),
      integral_indicator (hF'm hA), integral_mul_const]
    -- the law of the field outside the grown cut
    obtain ⟨Kγ, hGiv, hR⟩ := hFc
    obtain ⟨hFm2, -, hKm2, hKp2, hdis2⟩ := hGiv
    set E : Set (Fld I.window) := F' ⁻¹' A with hE
    have hEF : (F ⁻¹' A : Set (Fld I.window)) =ᵐ[γ] E := by
      refine eventuallyEq_set.2 (hFm.ae_eq_mk.mono fun h hh' => ?_)
      show F h ∈ A ↔ F' h ∈ A
      rw [← show F h = F' h from hh']
    have hKF : AEMeasurable (fun h => Kγ (F h)) γ := hKm2.comp_aemeasurable hFm2
    have hmix2 : ∫ h in E, cis (h ψI) ∂γ = ∫ h in E, ∫ g, cis (g ψI) ∂Kγ (F h) ∂γ := by
      refine integral_of_mixture (γ.restrict E) (fun h => Kγ (F h)) hKF.restrict (γ.restrict E)
        (fun S hS => ?_) _ hcisψ 1 (fun h => (hcis1 _).le)
      have h1 := hdis2 A S hA hS
      simp only [id_eq] at h1
      rw [Measure.restrict_apply hS, ← Measure.restrict_congr_set hEF, ← h1]
      refine measure_congr (eventuallyEq_set.2 ?_)
      filter_upwards [eventuallyEq_set.1 hEF] with h hh'
      show (h ∈ S ∧ h ∈ E) ↔ (F h ∈ A ∧ h ∈ S)
      rw [and_comm, show F h ∈ A ↔ h ∈ E from hh']
    have hFZ : ∀ᵐ h ∂γ, F' h ∉ Z := by
      have h1 : ∀ᵐ x ∂κ I, F' (hh x) ∉ Z := by
        filter_upwards [hI, hFF', heqI] with x hx hxF hKx
        obtain ⟨⟨⟨⟨-, -⟩, -⟩, hxZ⟩, hxI⟩ := hx
        have hKF : K x = F' (hh x) := hKx.trans hxF
        rwa [hKF] at hxZ
      rw [← hhlaw]
      exact (ae_map_iff hhm (p := fun h => F' h ∉ Z) (hF'm hZm).compl).2 h1
    have hval : ∀ᵐ h ∂γ, h ∈ E → cis cφ * ∫ g, cis (g ψI) ∂Kγ (F h) = levelChar p c φ (F h) := by
      filter_upwards [hFgr, ae_of_ae_map hFm2 hR, eventuallyEq_set.1 hEF, hFm.ae_eq_mk, hFZ]
        with h hgr hRh hhE hFeq hFZh hmemE
      have hJA : F h ∈ A := hhE.2 hmemE
      set J := F h with hJ
      obtain ⟨Acur, -, hJo, hJm, -, -, hpre, -⟩ := hgr
      have hJI : J.window ≤ I.window := by
        have h1 : J.region ⊆ I.region := by
          have h2 : I.stub.trace ⊆ J.stub.trace := by
            obtain ⟨u, hu, he⟩ := hpre.1
            rw [← he, IGBlueprint.Lib.N15_1.trace_part J.stub le_rfl hu.1 hu.2]
            rintro _ ⟨v, hv, rfl⟩
            exact ⟨v, ⟨hv.1, hv.2.trans hu.2⟩, rfl⟩
          have h3 : I.fill ⊆ J.fill :=
            compl_subset_compl.2 (connectedComponentIn_mono _ (compl_subset_compl.2 h2))
          show J.outer.region \ J.fill ⊆ I.outer.region \ I.fill
          rw [hJo]
          exact diff_subset_diff_right h3
        exact interior_mono (preimage_mono h1)
      have hJZ : J ∉ Z := by
        rw [hJ, show F h = F' h from hFeq]
        exact hFZh
      have hφJ : tsupport φ ⊆ points J.window := hAφ J hJA hJm hJZ
      set ψJ : Test J.window := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφJ⟩ with hψJ
      obtain ⟨⟨hrm, hrlaw⟩, -⟩ := hRh
      have hψ : ∀ g : Fld I.window, g ψI = restrictField J.window g ψJ := by
        intro g
        rw [IGBlueprint.Lib.N4_7.restrictField_apply hJI]
        exact congrArg g (DFunLike.ext _ _ fun z =>
          (IGBlueprint.Lib.N4_7.asTest_apply hJI ψJ z).symm)
      have hadm := IGBlueprint.QLines.cut_window_admissible hJm
      have hmc : ContinuousOn (J.physicalMean p) (points J.window) := fun z hz =>
        (IGBlueprint.QLines.physicalMean_harmonic p hJm z hz).1.continuousAt.continuousWithinAt
      have hml := hmc.locallyIntegrableOn (μ := volume) J.window.isOpen.measurableSet
      have hchar := (integral_cis_gffLaw_window hadm hml ψJ).2
      have h5 : ∫ g, cis (g ψI) ∂Kγ J = ∫ k, cis (k ψJ) ∂J.gaussian p := by
        have hm2 : Measurable fun k : Fld J.window => cis (k ψJ) := by
          have h6 : Measurable fun k : Fld J.window => k ψJ :=
            LQGMetric.measurable_distOn_apply ψJ
          unfold cis
          exact Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp h6).mul_const _)
        rw [← hrlaw, integral_map hrm hm2.aestronglyMeasurable]
        exact integral_congr_ae (ae_of_all _ fun g => by simp only [hψ])
      have hsplit : levelMean p c φ J = (∫ z, J.physicalMean p z * φ z) + cφ := by
        have hsupp : ∀ z, z ∉ tsupport φ → φ z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport hz
        have hint : ∀ f : ℂ → ℝ, ContinuousOn f (points J.window) →
            Integrable (fun z => f z * φ z) := by
          intro f hf
          have h7 : IntegrableOn (fun z => f z * φ z) (tsupport φ) volume :=
            ((hf.mono hφJ).mul φ.continuous.continuousOn).integrableOn_compact φ.hasCompactSupport
          refine (integrableOn_iff_integrable_of_support_subset fun z hz => ?_).1 h7
          by_contra h8
          exact hz (by simp [hsupp z h8])
        have hlogJ : ContinuousOn (fun z : ℂ => c * Real.log ‖z‖) (points J.window) := by
          intro z hz
          have hz0 : z ≠ 0 := by
            intro h0
            have h9 : z ∈ pt ⁻¹' (M.region \ {pt 0}) := interior_subset (hIU0 (hJI hz))
            exact h9.2 (by rw [h0]; rfl)
          exact (continuousAt_const.mul
            (continuous_norm.continuousAt.log (norm_ne_zero_iff.2 hz0))).continuousWithinAt
        rw [hcφ]
        unfold levelMean
        rw [← integral_add (hint _ hmc) (hint _ hlogJ)]
        exact integral_congr_ae (ae_of_all _ fun z => by ring)
      rw [h5]
      show cis cφ * ∫ k, cis (k ψJ) ∂gffLaw J.window (J.physicalMean p) = _
      rw [hchar]
      unfold levelChar levelCov
      rw [hsplit]
      show cis cφ * charGaussian (∫ z, J.physicalMean p z * φ z) (greenCov (points J.window) φ φ)
        = charGaussian ((∫ z, J.physicalMean p z * φ z) + cφ) (greenCov (points J.window) φ φ)
      unfold charGaussian cis
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hΨF : ∀ᵐ h ∂γ, h ∈ E → levelChar p c φ (F h) = Ψ (F' h) := by
      filter_upwards [hFgr, hFm.ae_eq_mk, eventuallyEq_set.1 hEF, hFZ] with h hgr h1 h2 h3 hmemE
      have hJA : F h ∈ A := h2.2 hmemE
      obtain ⟨Acur, -, hcut⟩ := hgr
      have hJZ : F h ∉ Z := by
        rw [show F h = F' h from h1]
        exact h3
      rw [hΨJ _ hcut.2.1 hJZ hJA, show F h = F' h from h1]
    rw [hmix2, ← integral_mul_const]
    refine setIntegral_congr_ae (hF'm hA) ?_
    filter_upwards [hval, hΨF] with h h1 h2 hmemE
    rw [mul_comm, h1 hmemE, h2 hmemE]
  have h1 : ∫ x in K ⁻¹' A, cis (H x φ) ∂P = ∫ x, fL x ∂P :=
    (integral_indicator (hKm hA)).symm
  have h2 : ∫ x in K ⁻¹' A, levelChar p c φ (K x) ∂P = ∫ x, fR x ∂P := by
    rw [← integral_indicator (hKm hA)]
    refine integral_congr_ae ?_
    filter_upwards [hKae, hZ] with x hxK hxZ
    by_cases h : x ∈ K ⁻¹' A
    · simp only [hfR, indicator_of_mem h]
      exact hΨJ _ hxK.2.2.1 hxZ h
    · simp only [hfR, indicator_of_notMem h]
  rw [h1, h2, hsum fL hfLm hfLb, hsum fR hfRm hfRb]
  exact integral_congr_ae key

end IGBlueprint.Root80_5


namespace IGBlueprint.Root80_5

/-- `ExteriorMarkov` with the premise `T` on the fibres. -/
def ExteriorMarkovWith (p : PairParameters)
    (T : (M : OuterObservation) → (ℕ → ℝ) → Measure (markedHistory M) → Prop) : Prop :=
  ∀ M : OuterObservation, M.good → M.matched p → ∀ (s : ℕ → ℝ) (μ : ℕ → Measure AnnularCut),
    selectedTransitions p M s μ → ∀ R : Measure (markedHistory M), unselectedEntrance p M s μ R →
    ∀ ζ : Measure ℝ, SlopeLimit p ζ (R.map Prod.fst) →
    ∀ L : Kernel ℝ (markedHistory M), IsMarkovKernel L → R = Measure.bind ζ L →
    (∀ᵐ c ∂ζ, IsProbabilityMeasure (L c) ∧
      (∀ᵐ x ∂L c, Tendsto (fun n => (x.1 n).slope p) atTop (𝓝 c)) ∧
      (∀ n, Conditional (L c) (fun x => x.1 n) id
        (fun I J => HasLawOn J (fun x => restrictField I.window x.2) (I.gaussian p))) ∧
      (∀ i n, i < n → Given (L c) (fun x => x.1 n) (fun x => x.1 i) (fun J => J.growthLaw p (s i)))) →
    (∀ᵐ c ∂ζ, T M s (L c)) →
    ∀ᵐ c ∂ζ,
      HasLawOn (L c) (fun x => M.diskFieldAtZero p x.2)
        ((M.regularDisk p c).map (restrictField (win (D \ {0})))) →
      ∀ (V : Window) (a : markedHistory M → PlaneRay), exitWindow V (win (pt ⁻¹' M.region)) →
      AEMeasurable a (L c) →
      (∀ᵐ x ∂L c, (a x).stoppedAt V ∧ (a x).canonicalTo ((a x).exitTime V) ∧
        (∀ s ≤ (a x).exitTime V, (a x).η s = ((x.1 0).geometricRay).η s) ∧
        ∃ s ≤ (x.1 0).time, ((x.1 0).geometricRay).η s ∉ points V) →
      ∀ (m : ℂ → ℝ) (H : markedHistory M → Fld (win (pt ⁻¹' M.region))),
        properData (win (pt ⁻¹' M.region)) m → Measurable H → GFF (L c) H m →
        (∀ᵐ x ∂L c, restrictField (win (pt ⁻¹' (M.region \ {pt 0}))) (H x) =
          x.2 + regular (win (pt ⁻¹' (M.region \ {pt 0}))) (fun z => c * Real.log ‖z‖)) →
        ∀ τ, exitStop V ((L c).map (fun x => (a x, H x))) τ →
          let J := (L c).map (fun x => (a x, H x))
          let K := fun y : ExitPair (win (pt ⁻¹' M.region)) => (τ y.1, y.1.absolute (τ y.1))
          ∃ N : ExitPair (win (pt ⁻¹' M.region)) → Fld (win (pt ⁻¹' M.region)),
            (∀ᵐ y ∂J, y.1.grounded (p.seed c) m (τ y.1) (N y)) ∧
            GreenGivenOn J (readSigma J K) Prod.snd N
              (fun y => points (win (pt ⁻¹' M.region)) \ y.1.trace (τ y.1))
              (fun y => y.1.exterior (τ y.1))

theorem exteriorMarkovWith_of (p : PairParameters)
    (T : (M : OuterObservation) → (ℕ → ℝ) → Measure (markedHistory M) → Prop)
    (hM0 : CutMeasurable p) (hG : LevelGrowth p) (hR : LevelReading p T) :
    ExteriorMarkovWith p T := by
  intro M hM hm s μ hs R hRe ζ hζ L hL hRL hfib hT
  have h1 := hG M hM hm s μ hs R hRe ζ hζ L hL hRL hfib
  have h2 := hR M hM hm s μ hs R hRe ζ hζ L hL hRL hfib hT
  -- the windows of the listed cuts avoid the origin
  have h3 : ∀ᵐ x ∂R, ∀ n, (x.1 n).window ≤ win (pt ⁻¹' (M.region \ {pt 0})) := by
    obtain ⟨-, -, hae, -⟩ := hRe
    filter_upwards [hae] with x hx n
    refine interior_mono (preimage_mono ?_)
    exact (subset_iUnion (fun k => (x.1 k).region) n).trans (subset_of_eq hx.2.1)
  have h4 := ae_bind_fibre ζ L (hRL ▸ h3)
  have hsinf : Tendsto s atTop atTop := hs.2.1
  have : Nonempty (LevelIndex s) := by
    obtain ⟨n, hn⟩ := (hsinf.eventually_gt_atTop 1).exists
    exact ⟨⟨(n, 1), by simp, by simpa using hn⟩⟩
  filter_upwards [h1, h2, hfib, h4] with c hc1 hc2 hc hU0
  intro hlaw V a hV ha haP m H hU hH hG' hres τ hτ
  have hprob : IsProbabilityMeasure (L c) := hc.1
  choose K hK using hc1
  obtain ⟨N, hN1, hN2, hN3, hN4, hN5⟩ := hc2 hlaw V a hV ha haP m H hU hH hG' hres τ hτ K hK
  intro J Kτ
  have hpair : AEMeasurable (fun x => (a x, H x)) (L c) := ha.prodMk hH.aemeasurable
  refine ⟨N, hN1, hN2, hN3, fun φ => ?_⟩
  set Ψm : markedHistory M → ExitPair (win (pt ⁻¹' M.region)) := hpair.mk _ with hΨm
  have hΨmm : Measurable Ψm := hpair.measurable_mk
  have hΨae : ∀ᵐ x ∂L c, (a x, H x) = Ψm x := hpair.ae_eq_mk
  have hJ : J = (L c).map Ψm := Measure.map_congr hΨae
  have : IsFiniteMeasure J := by rw [hJ]; infer_instance
  have h𝒦le : readSigma J Kτ
      ≤ (inferInstance : MeasurableSpace (ExitPair (win (pt ⁻¹' M.region)))) :=
    IGBlueprint.Lib.N42_1Fin.readSigma_le Kτ
  have hGsle : MeasurableSpace.comap Ψm (readSigma J Kτ)
      ≤ (Prod.instMeasurableSpace : MeasurableSpace (markedHistory M)) :=
    (MeasurableSpace.comap_mono h𝒦le).trans hΨmm.comap_le
  set f : markedHistory M → ℂ := fun x => cis (H x φ) with hf
  have hfm : Measurable f := by
    have h5 : Measurable fun x => H x φ := (LQGMetric.measurable_distOn_apply φ).comp hH
    unfold f cis
    exact Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp h5).mul_const _)
  have hfC : ∀ x, ‖f x‖ ≤ 1 := fun x => (Complex.norm_exp_ofReal_mul_I (H x φ)).le
  have hfi : Integrable f (L c) :=
    Integrable.of_bound hfm.aestronglyMeasurable 1 (ae_of_all _ hfC)
  have hKmarked : ∀ᵐ x ∂L c, ∀ i, (K i x).marked :=
    ae_all_iff.2 fun i => (hK i).2.1.mono fun x h => h.2.2.1
  have hmeas : ∀ i, ∃ (C Z : Set AnnularCut) (Ψ : AnnularCut → ℂ), MeasurableSet C ∧
      MeasurableSet Z ∧ Measurable Ψ ∧ (∀ᵐ x ∂L c, K i x ∉ Z) ∧
      ∀ J : AnnularCut, J.marked → J ∉ Z →
        (J ∈ C ↔ tsupport φ ⊆ points J.window) ∧
        (tsupport φ ⊆ points J.window → Ψ J = levelChar p c φ J) := fun i =>
    hM0 c _ φ (markedHistory M) (L c) (K i) (hK i).1 ((hK i).2.1.mono fun x h => h.2.2.1)
  choose C Z Ψ0 hCm hZm hΨ0m hZ hCZ using hmeas
  set W : LevelIndex s → Set (markedHistory M) := fun i => K i ⁻¹' C i with hW
  set Ψ : LevelIndex s → AnnularCut → ℂ := fun i J => if ‖Ψ0 i J‖ ≤ 1 then Ψ0 i J else 0 with hΨ
  have hΨmeas : ∀ i, Measurable (Ψ i) := fun i =>
    Measurable.ite (measurableSet_le (hΨ0m i).norm measurable_const) (hΨ0m i) measurable_const
  have hΨb : ∀ i J, ‖Ψ i J‖ ≤ 1 := by
    intro i J
    simp only [hΨ]
    split_ifs with h
    · exact h
    · rw [norm_zero]; exact zero_le_one
  have hgood : ∀ᵐ x ∂L c, ∀ i, (x ∈ W i ↔ tsupport φ ⊆ points (K i x).window) ∧
      (tsupport φ ⊆ points (K i x).window → Ψ i (K i x) = levelChar p c φ (K i x)) := by
    filter_upwards [hKmarked, ae_all_iff.2 hZ] with x hx hxZ i
    have h5 := hCZ i _ (hx i) (hxZ i)
    refine ⟨h5.1, fun h6 => ?_⟩
    have h7 := h5.2 h6
    have h8 := norm_levelChar_le p c (hx i) φ h6
    simp only [hΨ, h7, if_pos h8]
  have hcomap : ∀ i, MeasurableSpace.comap (K i) inferInstance
      ≤ (Prod.instMeasurableSpace : MeasurableSpace (markedHistory M)) := fun i => (hK i).1.comap_le
  have hmarkov : ∀ i (B : Set (markedHistory M)),
      MeasurableSet[MeasurableSpace.comap (K i) inferInstance] B →
      ∫ x in B ∩ W i, f x ∂L c = ∫ x in B ∩ W i, Ψ i (K i x) ∂L c := by
    rintro i B ⟨A, hA, rfl⟩
    have h5 := level_markov p (L c) c s i (K i) (hK i) (hc.2.2.1 i.1.1)
      (hU0.mono fun x h => h i.1.1) H hH hres φ (Ψ0 i) (hΨ0m i) (Z i) (hZm i) (hZ i)
      (fun J h1 h2 h3 => (hCZ i J h1 h2).2 h3) (A ∩ C i) (hA.inter (hCm i))
      (fun J h1 h2 h3 => (hCZ i J h2 h3).1.1 h1.2)
    rw [show K i ⁻¹' A ∩ W i = K i ⁻¹' (A ∩ C i) from rfl]
    rw [h5]
    refine setIntegral_congr_ae ((hK i).1 (hA.inter (hCm i))) ?_
    filter_upwards [hgood] with x hx hxm
    have h6 := (hx i).1.1 hxm.2
    exact ((hx i).2 h6).symm
  obtain ⟨idx, had, hlim⟩ := hN5 φ
  have had' : ∀ n i (S : Set (markedHistory M)), MeasurableSet[(MeasurableSpace.comap Ψm (readSigma J Kτ))] S →
      Known (L c) (MeasurableSpace.comap (K i) inferInstance) (S ∩ {x | idx n x = i}) := by
    rintro n i S ⟨T, hT, rfl⟩
    obtain ⟨B, hB, hBae⟩ := had n i T hT
    refine ⟨B, hB, ?_⟩
    filter_upwards [hBae, hΨae] with x h5 h6
    rw [← h5]
    show (Ψm x ∈ T ∧ idx n x = i) ↔ ((a x, H x) ∈ T ∧ idx n x = i)
    rw [h6]
  have hpass : ∀ n, ∃ Gm : MeasurableSpace (markedHistory M), (MeasurableSpace.comap Ψm (readSigma J Kτ)) ≤ Gm ∧
      Gm ≤ (Prod.instMeasurableSpace : MeasurableSpace (markedHistory M)) ∧
      ∀ᵐ x ∂L c, x ∈ W (idx n x) → (L c)[f | Gm] x = Ψ (idx n x) (K (idx n x) x) := fun n =>
    condExp_random_index (MeasurableSpace.comap Ψm (readSigma J Kτ)) (L c) f hfi (fun i => MeasurableSpace.comap (K i) inferInstance) hcomap
      W (fun i => ⟨C i, hCm i, rfl⟩) (fun i x => Ψ i (K i x))
      (fun i => ((hΨmeas i).comp (Measurable.of_comap_le le_rfl)).aestronglyMeasurable)
      (fun i => ae_of_all _ fun x _ => hΨb _ _) hmarkov (idx n) hGsle (had' n)
  choose Gm hGm1 hGm2 hGm3 using hpass
  -- the limit
  set gJ : ExitPair (win (pt ⁻¹' M.region)) → ℂ := fun y =>
    charGaussian (N y φ) (greenCov (points (win (pt ⁻¹' M.region)) \ y.1.trace (τ y.1)) φ φ)
    with hgJ
  have hcg : Continuous fun q : ℝ × ℝ => charGaussian q.1 q.2 := by
    unfold charGaussian
    fun_prop
  have hgJm : AEStronglyMeasurable[(readSigma J Kτ)] gJ J := by
    have h5 : AEStronglyMeasurable[(readSigma J Kτ)] (fun y => N y φ) J := by
      have h6 : Measurable[(readSigma J Kτ)] (hN2.mk N) := by
        intro B hB
        refine IGBlueprint.Lib.N42_1Fin.mem_readSigma.2 ⟨hN2.measurable_mk hB, ?_⟩
        obtain ⟨B', hB', hae⟩ := hN3 B hB
        obtain ⟨_, E, hE, hEae⟩ : MeasurableSet B' ∧ _ :=
          IGBlueprint.Lib.N42_1Fin.mem_readSigma.1 hB'
        refine ⟨E, hE, ?_⟩
        filter_upwards [hae, hEae, hN2.ae_eq_mk] with y h7 h8 h9
        rw [mem_preimage, ← h9]
        exact (show y ∈ N ⁻¹' B ↔ y ∈ B' from h7).trans h8
      refine ⟨fun y => hN2.mk N y φ,
        ((LQGMetric.measurable_distOn_apply φ).comp h6).stronglyMeasurable, ?_⟩
      filter_upwards [hN2.ae_eq_mk] with y h
      rw [h]
    exact hcg.comp_aestronglyMeasurable₂ h5 (hN4 φ).2
  set gm : ExitPair (win (pt ⁻¹' M.region)) → ℂ := hgJm.mk gJ with hgm
  have hgmm : StronglyMeasurable[(readSigma J Kτ)] gm := hgJm.stronglyMeasurable_mk
  have hgmae : ∀ᵐ x ∂L c, gJ (Ψm x) = gm (Ψm x) := by
    have h5 : gJ =ᵐ[(L c).map Ψm] gm := by
      rw [← hJ]
      exact hgJm.ae_eq_mk
    exact ae_of_ae_map hΨmm.aemeasurable h5
  have hg : AEStronglyMeasurable[(MeasurableSpace.comap Ψm (readSigma J Kτ))] (fun x => gm (Ψm x)) (L c) :=
    (hgmm.comp_measurable (comap_measurable Ψm)).aestronglyMeasurable
  obtain ⟨E', hE', hEE'⟩ := (hN4 φ).1
  set Eh : Set (markedHistory M) := {x | tsupport φ ⊆ (a x).exterior (τ (a x))} with hEh
  have hEB : ∀ᵐ x ∂L c, x ∈ Eh ↔ x ∈ Ψm ⁻¹' E' := by
    have hEE2 : ∀ᵐ y ∂(L c).map Ψm, y ∈ {y | tsupport φ ⊆ y.1.exterior (τ y.1)} ↔ y ∈ E' := by
      rw [← hJ]
      exact hEE'
    filter_upwards [ae_of_ae_map hΨmm.aemeasurable hEE2, hΨae] with x h5 h6
    rw [mem_preimage, ← h5, ← h6]
    exact Iff.rfl
  have key : ∀ᵐ x ∂L c, x ∈ Eh → (L c)[f | (MeasurableSpace.comap Ψm (readSigma J Kτ))] x = gm (Ψm x) := by
    refine condExp_eq_of_limit (L c) (MeasurableSpace.comap Ψm (readSigma J Kτ)) Gm hGsle hGm2 hGm1 f (fun x => gm (Ψm x))
      (fun n x => Ψ (idx n x) (K (idx n x) x)) hfi 1 (ae_of_all _ hfC) Eh (Ψm ⁻¹' E') ⟨E', hE', rfl⟩ hEB hg
      (fun n => {x | x ∈ W (idx n x)}) hGm3 ?_ ?_
    · filter_upwards [hlim, hgood] with x h5 h6 h7
      filter_upwards [(h5 h7).1] with n h8
      exact (h6 _).1.2 h8
    · filter_upwards [hlim, hgood, hΨae, hgmae] with x h5 h6 h7 h8 h9
      obtain ⟨h10, h11, h12⟩ := h5 h9
      have h13 : Tendsto (fun n => levelChar p c φ (K (idx n x) x)) atTop (𝓝 (gJ (Ψm x))) := by
        have h14 := (hcg.tendsto (N (a x, H x) φ,
          greenCov (points (win (pt ⁻¹' M.region)) \ (a x).trace (τ (a x))) φ φ)).comp
          (h11.prodMk_nhds h12)
        rw [← h7]
        exact h14
      rw [← h8]
      refine h13.congr' ?_
      filter_upwards [h10] with n h15
      exact ((h6 _).2 h15).symm
  -- back to the law of the exit pair
  set f' : ExitPair (win (pt ⁻¹' M.region)) → ℂ := fun y => cis (y.2 φ) with hf'
  have hf'm : Measurable f' := by
    have h5 : Measurable fun y : ExitPair (win (pt ⁻¹' M.region)) => y.2 φ :=
      (LQGMetric.measurable_distOn_apply φ).comp measurable_snd
    unfold f' cis
    exact Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp h5).mul_const _)
  have hf'i : Integrable f' J := Integrable.of_bound hf'm.aestronglyMeasurable 1
    (ae_of_all _ fun y => (Complex.norm_exp_ofReal_mul_I (y.2 φ)).le)
  set hcond : ExitPair (win (pt ⁻¹' M.region)) → ℂ := J[f' | (readSigma J Kτ)] with hhcond
  have hhm : StronglyMeasurable[(readSigma J Kτ)] hcond := stronglyMeasurable_condExp
  have hff' : ∀ᵐ x ∂L c, f x = f' (Ψm x) := by
    filter_upwards [hΨae] with x hx
    show cis (H x φ) = cis ((Ψm x).2 φ)
    rw [← hx]
  have hback : (fun x => hcond (Ψm x)) =ᵐ[L c] (L c)[f | (MeasurableSpace.comap Ψm (readSigma J Kτ))] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hGsle hfi ?_ ?_
      (hhm.comp_measurable (comap_measurable Ψm)).aestronglyMeasurable
    · intro S _ _
      have h5 : Integrable hcond ((L c).map Ψm) := hJ ▸ integrable_condExp
      exact (h5.comp_measurable hΨmm).integrableOn
    · rintro S ⟨T, hT, rfl⟩ _
      have hTm : MeasurableSet T := h𝒦le T hT
      have h5 : ∫ y in T, hcond y ∂J = ∫ y in T, f' y ∂J := setIntegral_condExp h𝒦le hf'i hT
      rw [hJ, setIntegral_map hTm (hhm.mono h𝒦le).aestronglyMeasurable hΨmm.aemeasurable,
        setIntegral_map hTm hf'm.aestronglyMeasurable hΨmm.aemeasurable] at h5
      refine h5.trans (setIntegral_congr_ae (hΨmm hTm) ?_)
      exact hff'.mono fun x h _ => h.symm
  have hfinal : ∀ᵐ y ∂J, y ∈ E' → hcond y = gm y := by
    have hm5 : MeasurableSet {y | y ∈ E' → hcond y = gm y} := by
      have h5 : MeasurableSet E' := h𝒦le E' hE'
      have h6 : MeasurableSet {y | hcond y = gm y} :=
        (hhm.mono h𝒦le).measurableSet_eq_fun (hgmm.mono h𝒦le)
      have h7 : {y | y ∈ E' → hcond y = gm y} = E'ᶜ ∪ {y | hcond y = gm y} := by
        ext y
        simp [imp_iff_not_or]
      rw [h7]
      exact h5.compl.union h6
    have hm6 : ∀ᵐ y ∂(L c).map Ψm, y ∈ E' → hcond y = gm y := by
      refine (ae_map_iff hΨmm.aemeasurable hm5).2 ?_
      filter_upwards [hback, key, hEB] with x h5 h6 h7 h8
      have h9 : x ∈ Eh := h7.2 h8
      rw [h5, h6 h9]
    rw [← hJ] at hm6
    exact hm6
  filter_upwards [hfinal, hEE', hgJm.ae_eq_mk] with y h5 h6 h7 h8
  have h9 : y ∈ E' := (show y ∈ {y | tsupport φ ⊆ y.1.exterior (τ y.1)} ↔ y ∈ E' from h6).1 h8
  show hcond y = gJ y
  rw [h5 h9, h7]

end IGBlueprint.Root80_5

#print axioms IGBlueprint.Root80_5.exteriorMarkovWith_of
#print axioms IGBlueprint.Root80_5.level_markov

end Levels

/-! # Reading the stopped exterior off the level cuts

`LevelReading p T` follows from four pieces and one proved statement. The pieces: the level cuts are
initial parts of one stub (`LevelStubs`, the only place where `T` matters), levels whose cuts approach
a record stop from above can be chosen from the stopped ray (`LevelApproach`), the stop has a grounded
mean which is read from the stopped ray (`GroundedReading`), and along cuts approaching the stop the
means tend to that grounded mean (`MeanLimit`). Proved here: along such cuts the windows exhaust the
exterior and the covariances tend to the covariance of the stop (`cov_limit`). -/

noncomputable section

section Reading

open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint IGBlueprint.Lib LQGMetric
open QuantumZipper
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Root80_5

/-! ## The covariance along an exhaustion -/

theorem dualNormSq_exhaust {V : Set ℂ} (Vn : ℕ → Set ℂ) (hVn : ∀ n, IsOpen (Vn n))
    (hsub : ∀ n, Vn n ⊆ V) (hex : ∀ C : Set ℂ, IsCompact C → C ⊆ V → ∀ᶠ n in atTop, C ⊆ Vn n)
    (μ : Measure ℂ) :
    Tendsto (fun n => dualNormSq (Vn n) (zeroSpace (Vn n)) μ) atTop
      (𝓝 (dualNormSq V (zeroSpace V) μ)) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · unfold dualNormSq at ha
    obtain ⟨f, hf⟩ := lt_iSup_iff.1 ha
    obtain ⟨hfm, hf⟩ := lt_iSup_iff.1 hf
    obtain ⟨hfZ, hE⟩ := hfm
    filter_upwards [hex _ hfZ.2.1 hfZ.2.2] with n hn
    have h1 : dirichletEnergyOn (Vn n) f = dirichletEnergyOn V f := by
      rw [QuantumZipper.K3.energy_eq_of_tsupport_subset hn,
        QuantumZipper.K3.energy_eq_of_tsupport_subset hfZ.2.2]
    have hmem : f ∈ {f ∈ zeroSpace (Vn n) | 0 < dirichletEnergyOn (Vn n) f} :=
      ⟨⟨hfZ.1, hfZ.2.1, hn⟩, h1.symm ▸ hE⟩
    unfold dualNormSq
    refine hf.trans_le ?_
    rw [← h1]
    exact le_iSup₂ (α := ℝ≥0∞)
      (f := fun g (_ : g ∈ {g ∈ zeroSpace (Vn n) | 0 < dirichletEnergyOn (Vn n) g}) =>
        ENNReal.ofReal ((∫ x, g x ∂μ) ^ 2 / dirichletEnergyOn (Vn n) g)) f hmem
  · exact Eventually.of_forall fun n =>
      (QuantumZipper.K3.dualNormSq_zeroSpace_mono (hVn n) (hsub n)).trans_lt ha

theorem greenCov_exhaust {U : Window} (hU : ZBAdmissible U) (φ : Test U) {V : Set ℂ}
    (hVU : V ⊆ points U) (Vn : ℕ → Set ℂ) (hVn : ∀ n, IsOpen (Vn n))
    (hsub : ∀ n, Vn n ⊆ V) (hex : ∀ C : Set ℂ, IsCompact C → C ⊆ V → ∀ᶠ n in atTop, C ⊆ Vn n)
    (hVo : IsOpen V) :
    Tendsto (fun n => greenCov (Vn n) φ φ) atTop (𝓝 (greenCov V φ φ)) := by
  obtain ⟨hAp, hAn⟩ := hU φ
  have hadd : ∀ μ ν : Measure ℂ, IsAdmissibleDual U (zeroSpace U) μ →
      IsAdmissibleDual U (zeroSpace U) ν → dualNormSq V (zeroSpace V) (μ + ν) ≠ ⊤ :=
    fun μ ν hμ hν => ((QuantumZipper.K3.dualNormSq_zeroSpace_mono hVo hVU).trans_lt
      (QuantumZipper.K3.IsAdmissibleDual.add (QuantumZipper.K3.isDNSpace_zeroSpace _) hμ hν).2.2).ne
  obtain ⟨hfp, -, hdp⟩ := id hAp
  obtain ⟨hfn, -, hdn⟩ := id hAn
  have := hfp
  have := hfn
  have hp : dualNormSq V (zeroSpace V) (testMeasPos φ) ≠ ⊤ :=
    ((QuantumZipper.K3.dualNormSq_zeroSpace_mono hVo hVU).trans_lt hdp).ne
  have hn : dualNormSq V (zeroSpace V) (testMeasNeg φ) ≠ ⊤ :=
    ((QuantumZipper.K3.dualNormSq_zeroSpace_mono hVo hVU).trans_lt hdn).ne
  have hT : ∀ μ : Measure ℂ, dualNormSq V (zeroSpace V) μ ≠ ⊤ →
      Tendsto (fun n => (dualNormSq (Vn n) (zeroSpace (Vn n)) μ).toReal) atTop
        (𝓝 (dualNormSq V (zeroSpace V) μ).toReal) := fun μ hμ =>
    (ENNReal.tendsto_toReal hμ).comp (dualNormSq_exhaust Vn hVn hsub hex μ)
  have hC : ∀ μ ν : Measure ℂ, IsAdmissibleDual U (zeroSpace U) μ →
      IsAdmissibleDual U (zeroSpace U) ν →
      dualNormSq V (zeroSpace V) μ ≠ ⊤ → dualNormSq V (zeroSpace V) ν ≠ ⊤ →
      Tendsto (fun n => dualCov (Vn n) (zeroSpace (Vn n)) μ ν) atTop
        (𝓝 (dualCov V (zeroSpace V) μ ν)) := by
    intro μ ν hμa hνa hμ hν
    unfold dualCov
    exact (((hT _ (hadd μ ν hμa hνa)).sub (hT μ hμ)).sub (hT ν hν)).div_const 2
  show Tendsto (fun n => zeroGFFTestCov (Vn n) φ φ) atTop (𝓝 (zeroGFFTestCov V φ φ))
  unfold zeroGFFTestCov
  exact (((hC _ _ hAp hAp hp hp).sub (hC _ _ hAp hAn hp hn)).sub (hC _ _ hAn hAp hn hp)).add
    (hC _ _ hAn hAn hn hn)

/-! ## The exteriors of a ray exhaust the exterior at the limit time -/

theorem isClosed_pt_trace {e : PlaneRay} (hg : e.generated) (t : ℝ) :
    IsClosed (pt '' e.trace t) := by
  have hη := IGBlueprint.Lib.N24_5.continuous_η_of_generated hg
  have h0 : Tendsto e.η atBot (𝓝 0) := (hg t).1
  have hc : IsCompact (e.trace t) := by
    refine isCompact_of_finite_subcover fun {ι} V hVo hcov => ?_
    obtain ⟨i0, hi0⟩ := mem_iUnion.1 (hcov (mem_insert 0 _))
    obtain ⟨a, ha⟩ := eventually_atBot.1 (h0.eventually ((hVo i0).mem_nhds hi0))
    have hK : IsCompact (e.η '' Icc a t) := isCompact_Icc.image hη
    obtain ⟨F, hF⟩ := hK.elim_finite_subcover V hVo
      (fun z hz => hcov (mem_insert_of_mem _ (image_mono Icc_subset_Iic_self hz)))
    refine ⟨insert i0 F, ?_⟩
    rintro z (rfl | ⟨u, hu, rfl⟩)
    · exact mem_biUnion (Finset.mem_insert_self _ _) hi0
    · by_cases hua : u ≤ a
      · exact mem_biUnion (Finset.mem_insert_self _ _) (ha u hua)
      · obtain ⟨i, hi, hz⟩ := mem_iUnion₂.1 (hF ⟨u, ⟨(not_le.1 hua).le, hu⟩, rfl⟩)
        exact mem_biUnion (Finset.mem_insert_of_mem hi) hz
  exact (hc.image OnePoint.continuous_coe).isClosed

theorem pole_notMem_pt (A : Set ℂ) : pole ∈ (pt '' A)ᶜ := by
  rintro ⟨z, -, hz⟩
  exact OnePoint.coe_ne_infty z hz

theorem domain_exhaust {e : PlaneRay} (hg : e.generated) {t : ℝ} {u : ℕ → ℝ} (htu : ∀ n, t ≤ u n)
    (hu : Tendsto u atTop (𝓝 t)) {C : Set ℂ} (hC : IsCompact C) (hCt : C ⊆ e.exterior t) :
    ∀ᶠ n in atTop, C ⊆ e.exterior (u n) := by
  haveI : LocallyConnectedSpace Sph := inferInstance
  have hη := IGBlueprint.Lib.N24_5.continuous_η_of_generated hg
  -- points with a neighbourhood which lies in the domains from some time on
  set D : Set Sph := {y | ∃ B : Set Sph, IsOpen B ∧ y ∈ B ∧ ∀ᶠ n in atTop, B ⊆ e.domain (u n)}
    with hD
  have hDo : IsOpen D := by
    refine isOpen_iff_mem_nhds.2 fun y ⟨B, hBo, hyB, hB⟩ => ?_
    exact mem_of_superset (hBo.mem_nhds hyB) fun z hz => ⟨B, hBo, hz, hB⟩
  -- a connected neighbourhood which avoids the trace from some time on
  have hnbhd : ∀ y ∈ (pt '' e.trace t)ᶜ, ∃ B : Set Sph, IsOpen B ∧ y ∈ B ∧ IsPreconnected B ∧
      ∀ᶠ n in atTop, B ⊆ (pt '' e.trace (u n))ᶜ := by
    intro y hy
    have hyt : y ≠ pt (e.η t) := fun h =>
      hy ⟨e.η t, mem_insert_of_mem _ ⟨t, mem_Iic.2 le_rfl, rfl⟩, h.symm⟩
    obtain ⟨N1, N2, hN1, hN2, hy1, h2, hdis⟩ := t2_separation hyt
    set N : Set Sph := N1 ∩ (pt '' e.trace t)ᶜ with hN
    have hNo : IsOpen N := hN1.inter (isClosed_pt_trace hg t).isOpen_compl
    have hyN : y ∈ N := ⟨hy1, hy⟩
    refine ⟨connectedComponentIn N y, hNo.connectedComponentIn, mem_connectedComponentIn hyN,
      isPreconnected_connectedComponentIn, ?_⟩
    have hc : Continuous fun s => pt (e.η s) := OnePoint.continuous_coe.comp hη
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hc.tendsto t (hN2.mem_nhds h2))
    filter_upwards [hu.eventually (gt_mem_nhds (show t < t + δ by linarith))] with n hn
    refine (connectedComponentIn_subset N y).trans ?_
    rintro w ⟨hw1, hwt⟩ ⟨z, hz, rfl⟩
    rcases hz with rfl | ⟨s, hs, rfl⟩
    · exact hwt ⟨0, mem_insert 0 _, rfl⟩
    · by_cases hst : s ≤ t
      · exact hwt ⟨e.η s, mem_insert_of_mem _ ⟨s, hst, rfl⟩, rfl⟩
      · have h3 : s ∈ ball t δ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          have h4 : s ≤ u n := hs
          constructor <;> linarith [not_le.1 hst]
        exact hdis.le_bot ⟨hw1, hball h3⟩
  have hsubD : e.domain t ⊆ D := by
    have hpre : IsPreconnected (e.domain t) := isPreconnected_connectedComponentIn
    refine hpre.subset_of_closure_inter_subset hDo ?_ ?_
    · refine ⟨pole, mem_connectedComponentIn (pole_notMem_pt _), ?_⟩
      obtain ⟨B, hBo, hyB, hBc, hB⟩ := hnbhd pole (pole_notMem_pt _)
      exact ⟨B, hBo, hyB, hB.mono fun n hn =>
        hBc.subset_connectedComponentIn hyB hn⟩
    · rintro y ⟨hycl, hyt⟩
      obtain ⟨B, hBo, hyB, hBc, hB⟩ := hnbhd y (connectedComponentIn_subset _ _ hyt)
      obtain ⟨w, hwB, B', -, hwB', hB'⟩ := mem_closure_iff.1 hycl B hBo hyB
      refine ⟨B, hBo, hyB, ?_⟩
      filter_upwards [hB, hB'] with n hn hn'
      have h1 : B ⊆ connectedComponentIn (pt '' e.trace (u n))ᶜ w :=
        hBc.subset_connectedComponentIn hwB hn
      show B ⊆ connectedComponentIn (pt '' e.trace (u n))ᶜ pole
      rwa [connectedComponentIn_eq (hn' hwB')]
  have hcov : ∀ z ∈ C, ∃ B : Set Sph, IsOpen B ∧ pt z ∈ B ∧ ∀ᶠ n in atTop, B ⊆ e.domain (u n) :=
    fun z hz => hsubD (hCt hz)
  choose! B hBo hzB hB using hcov
  obtain ⟨F, hFC, hF⟩ := hC.elim_nhds_subcover (fun z => pt ⁻¹' B z)
    (fun z hz => ((hBo z hz).preimage OnePoint.continuous_coe).mem_nhds (hzB z hz))
  filter_upwards [(eventually_all_finset F).2 fun z hz => hB z (hFC z hz)] with n hn
  intro w hw
  obtain ⟨z, hz, hwz⟩ := mem_iUnion₂.1 (hF hw)
  exact hn z hz hwz

theorem outer_admissible {I : AnnularCut} (hI : I.marked) :
    ZBAdmissible (win (pt ⁻¹' I.outer.region)) := by
  obtain ⟨e, hg, hs, -⟩ := hI.2.2.2.2.2.2.2.1
  obtain ⟨-, -, -, -, -, -, -, hpole, hc, -, -⟩ := IGBlueprint.QLines.cut_data hI hg hs
  have hc' : Extended I.outer.diskChart (pt '' Metric.ball (0 : ℂ) 1) I.outer.region := hc
  obtain ⟨-, hpt, hφd, hφi⟩ := IGBlueprint.Lib.N79_2.plane_chart Metric.isOpen_ball hc' hpole
  set φ : ℂ → ℂ := localCoord I.outer.diskChart with hφ
  have hsub : points (win (pt ⁻¹' I.outer.region)) ⊆ φ '' Metric.ball (0 : ℂ) 1 := by
    intro z hz
    have h : pt z ∈ I.outer.region := interior_subset (s := pt ⁻¹' I.outer.region) hz
    obtain ⟨x, ⟨b, hb, rfl⟩, hbz⟩ := hc'.1.2.2.1.surjOn h
    exact ⟨b, hb, OnePoint.coe_injective ((hpt b hb).trans hbz)⟩
  set g : ℂ → ℂ := Function.invFunOn φ (Metric.ball 0 1) with hgdef
  have hgd : DifferentiableOn ℂ g (points (win (pt ⁻¹' I.outer.region))) := by
    intro z hz
    obtain ⟨b, hb, rfl⟩ := hsub hz
    exact (QuantumZipper.CA.Koebe.hasDerivAt_invFunOn_of_injOn Metric.isOpen_ball hφd hφi
      hb).differentiableAt.differentiableWithinAt
  have hgi : InjOn g (points (win (pt ⁻¹' I.outer.region))) := by
    intro a ha b hb h
    obtain ⟨a', ha', rfl⟩ := hsub ha
    obtain ⟨b', hb', rfl⟩ := hsub hb
    have e1 : g (φ a') = a' := hφi.leftInvOn_invFunOn ha'
    have e2 : g (φ b') = b' := hφi.leftInvOn_invFunOn hb'
    rw [e1, e2] at h
    rw [h]
  have hgD : MapsTo g (points (win (pt ⁻¹' I.outer.region))) (Metric.ball 0 1) := fun z hz =>
    Function.invFunOn_mem (hsub hz)
  exact SupercriticalConformalCovariance.ZBConformal.zbAdmissible_of_conf
    (IGBlueprint.Lib.N4_1.bij_imgWin hgd hgi)
    (IGBlueprint.Lib.N79_2.zbAdmissible_of_subset_disk hgD.image_subset)

/-! ## Cuts which approach a stop -/

/-- The cuts `J n` have stubs along one ray which follows `e0` to time `t`, and their times decrease
to `t` from above. -/
def Approaches (M : OuterObservation) (e0 : PlaneRay) (t : ℝ) (J : ℕ → AnnularCut) : Prop :=
  ∃ e : PlaneRay, e.generated ∧ (∀ s ≤ t, e.η s = e0.η s) ∧
    (∀ n, (J n).marked ∧ (J n).outer = M ∧ (J n).stub = e.prefixTo (J n).time ∧ t ≤ (J n).time) ∧
    Tendsto (fun n => (J n).time) atTop (𝓝 t)

/-- The windows of approaching cuts exhaust the exterior, and the covariances tend to the covariance
off the stopped trace. -/
theorem cov_limit (M : OuterObservation) (e0 : PlaneRay) (t : ℝ) (J : ℕ → AnnularCut)
    (hJ : Approaches M e0 t J) (φ : Test (win (pt ⁻¹' M.region)))
    (hφ : tsupport φ ⊆ e0.exterior t) :
    (∀ᶠ n in atTop, tsupport φ ⊆ points (J n).window) ∧
      Tendsto (fun n => levelCov φ (J n)) atTop
        (𝓝 (greenCov (points (win (pt ⁻¹' M.region)) \ e0.trace t) φ φ)) := by
  obtain ⟨e, hg, hag, hn, hu⟩ := hJ
  have htr : e.trace t = e0.trace t := by
    unfold PlaneRay.trace
    exact congrArg (insert 0) (image_congr fun s hs => hag s (mem_Iic.1 hs))
  have hext : e.exterior t = e0.exterior t := by
    unfold PlaneRay.exterior PlaneRay.domain
    rw [htr]
  have hdata : ∀ n, (J n).region = M.region ∩ e.domain (J n).time ∧ IsOpen M.region := by
    intro n
    obtain ⟨-, -, -, -, hreg, ho, -⟩ := IGBlueprint.QLines.cut_data (hn n).1 hg (hn n).2.2.1
    rw [(hn n).2.1] at hreg ho
    exact ⟨hreg, ho⟩
  have hMo : IsOpen (pt ⁻¹' M.region) := (hdata 0).2.preimage OnePoint.continuous_coe
  have hUp : points (win (pt ⁻¹' M.region)) = pt ⁻¹' M.region := hMo.interior_eq
  have hEo : ∀ s, IsOpen (e.exterior s) := fun s =>
    (IGBlueprint.Lib.N24_5Ray.atTip_of_generated hg s).1.1.1.2.1.1.preimage OnePoint.continuous_coe
  set V : Set ℂ := pt ⁻¹' M.region ∩ e.exterior t with hV
  have hVn : ∀ n, points (J n).window = pt ⁻¹' M.region ∩ e.exterior (J n).time := by
    intro n
    have h1 : pt ⁻¹' (J n).region = pt ⁻¹' M.region ∩ e.exterior (J n).time := by
      rw [(hdata n).1]; rfl
    show interior (pt ⁻¹' (J n).region) = _
    rw [h1]
    exact (hMo.inter (hEo _)).interior_eq
  have hmono : ∀ n, e.exterior (J n).time ⊆ e.exterior t := by
    intro n
    have h1 : e.trace t ⊆ e.trace (J n).time :=
      insert_subset_insert (image_mono (Iic_subset_Iic.2 (hn n).2.2.2))
    exact preimage_mono (connectedComponentIn_mono pole
      (compl_subset_compl.2 (image_mono h1)))
  have hsub : ∀ n, points (J n).window ⊆ V := fun n => by
    rw [hVn n]; exact inter_subset_inter_right _ (hmono n)
  have hex : ∀ C : Set ℂ, IsCompact C → C ⊆ V → ∀ᶠ n in atTop, C ⊆ points (J n).window := by
    intro C hC hCV
    filter_upwards [domain_exhaust hg (fun n => (hn n).2.2.2) hu hC
      (hCV.trans inter_subset_right)] with n h
    rw [hVn n]
    exact subset_inter (hCV.trans inter_subset_left) h
  have hφU : tsupport φ ⊆ pt ⁻¹' M.region := φ.tsupport_subset.trans (subset_of_eq hUp)
  have hφV : tsupport φ ⊆ V := subset_inter hφU (hφ.trans (subset_of_eq hext.symm))
  have hcpt : IsCompact (tsupport φ) := φ.hasCompactSupport
  refine ⟨hex _ hcpt hφV, ?_⟩
  have hVU : V ⊆ points (win (pt ⁻¹' M.region)) := by rw [hUp]; exact inter_subset_left
  have hadm : ZBAdmissible (win (pt ⁻¹' M.region)) := by
    have h := outer_admissible (hn 0).1
    rwa [(hn 0).2.1] at h
  have h1 := greenCov_exhaust hadm φ hVU (fun n => points (J n).window)
    (fun n => (J n).window.isOpen) hsub hex (hMo.inter (hEo t))
  have h2 : greenCov (points (win (pt ⁻¹' M.region)) \ e0.trace t) φ φ = greenCov V φ φ := by
    rw [hUp, ← htr]
    refine IGBlueprint.Lib.N21_3.zeroGFFTestCov_eq_of_isClopen_general (C := V) (hMo.inter (hEo t))
      ?_ ?_ ?_
    · rintro z ⟨hz1, hz2⟩
      refine ⟨hz1, fun h => ?_⟩
      exact connectedComponentIn_subset _ _ hz2 ⟨z, h, rfl⟩
    · have hcl : IsClosed (pt '' e.trace t) := isClosed_pt_trace hg t
      refine isOpen_iff_mem_nhds.2 fun z hz => ?_
      obtain ⟨⟨hzM, hzt⟩, hzV⟩ := hz
      have hzc : pt z ∈ (pt '' e.trace t)ᶜ := by
        rintro ⟨w, hw, h⟩
        exact hzt (OnePoint.coe_injective h ▸ hw)
      have hopen : IsOpen (pt ⁻¹' (pt '' e.trace t)ᶜ) :=
        hcl.isOpen_compl.preimage OnePoint.continuous_coe
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hMo.inter hopen) z ⟨hzM, hzc⟩
      refine mem_of_superset (ball_mem_nhds z hr) fun w hw => ?_
      refine ⟨⟨(hball hw).1, fun h => (hball hw).2 ⟨w, h, rfl⟩⟩, fun hwV => hzV ⟨hzM, ?_⟩⟩
      have hB : IsPreconnected (pt '' ball z r) :=
        (convex_ball z r).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
      have h3 : pt '' ball z r ⊆ connectedComponentIn (pt '' e.trace t)ᶜ (pt w) :=
        hB.subset_connectedComponentIn (mem_image_of_mem _ hw)
          (image_subset_iff.2 fun y hy => (hball hy).2)
      rw [← connectedComponentIn_eq hwV.2] at h3
      exact h3 (mem_image_of_mem _ (mem_ball_self hr))
    · intro z hz
      exact image_eq_zero_of_notMem_tsupport fun h => hz (hφV h)
  rw [h2]
  exact h1

/-! ## The pieces and the assembly -/

/-- The hypotheses of `ExteriorMarkov`, with the extra premise `T` on almost every fibre, in front of
a conclusion on the fibre. -/
def UnderExit (p : PairParameters)
    (T : (M : OuterObservation) → (ℕ → ℝ) → Measure (markedHistory M) → Prop)
    (Q : (M : OuterObservation) → (ℕ → ℝ) → Measure (markedHistory M) → ℝ →
      (markedHistory M → PlaneRay) → (ℂ → ℝ) →
      (markedHistory M → Fld (win (pt ⁻¹' M.region))) → (PlaneRay → ℝ) → Prop) : Prop :=
  ∀ M : OuterObservation, M.good → M.matched p → ∀ (s : ℕ → ℝ) (μ : ℕ → Measure AnnularCut),
    selectedTransitions p M s μ → ∀ R : Measure (markedHistory M), unselectedEntrance p M s μ R →
    ∀ ζ : Measure ℝ, SlopeLimit p ζ (R.map Prod.fst) →
    ∀ L : Kernel ℝ (markedHistory M), IsMarkovKernel L → R = Measure.bind ζ L →
    (∀ᵐ c ∂ζ, IsProbabilityMeasure (L c) ∧
      (∀ᵐ x ∂L c, Tendsto (fun n => (x.1 n).slope p) atTop (𝓝 c)) ∧
      (∀ n, Conditional (L c) (fun x => x.1 n) id
        (fun I J => HasLawOn J (fun x => restrictField I.window x.2) (I.gaussian p))) ∧
      (∀ i n, i < n → Given (L c) (fun x => x.1 n) (fun x => x.1 i) (fun J => J.growthLaw p (s i)))) →
    (∀ᵐ c ∂ζ, T M s (L c)) →
    ∀ᵐ c ∂ζ,
      HasLawOn (L c) (fun x => M.diskFieldAtZero p x.2)
        ((M.regularDisk p c).map (restrictField (win (D \ {0})))) →
      ∀ (V : Window) (a : markedHistory M → PlaneRay), exitWindow V (win (pt ⁻¹' M.region)) →
      AEMeasurable a (L c) →
      (∀ᵐ x ∂L c, (a x).stoppedAt V ∧ (a x).canonicalTo ((a x).exitTime V) ∧
        (∀ s ≤ (a x).exitTime V, (a x).η s = ((x.1 0).geometricRay).η s) ∧
        ∃ s ≤ (x.1 0).time, ((x.1 0).geometricRay).η s ∉ points V) →
      ∀ (m : ℂ → ℝ) (H : markedHistory M → Fld (win (pt ⁻¹' M.region))),
        properData (win (pt ⁻¹' M.region)) m → Measurable H → GFF (L c) H m →
        (∀ᵐ x ∂L c, restrictField (win (pt ⁻¹' (M.region \ {pt 0}))) (H x) =
          x.2 + regular (win (pt ⁻¹' (M.region \ {pt 0}))) (fun z => c * Real.log ‖z‖)) →
        ∀ τ, exitStop V ((L c).map (fun x => (a x, H x))) τ → Q M s (L c) c a m H τ

/-- The joint law of the ray and the field. -/
abbrev stopLaw {M : OuterObservation} (P : Measure (markedHistory M)) (a : markedHistory M → PlaneRay)
    (H : markedHistory M → Fld (win (pt ⁻¹' M.region))) :
    Measure (ExitPair (win (pt ⁻¹' M.region))) :=
  P.map (fun x => (a x, H x))

/-- What is read at the stop: the time and the stopped ray. -/
abbrev stopRead {U : Window} (τ : PlaneRay → ℝ) (y : ExitPair U) : ℝ × PlaneRay :=
  (τ y.1, y.1.absolute (τ y.1))

/-- The level cuts at one point: marked, over the same outer observation, at their modulus, and all
initial parts of one stub which follows the listed ray. -/
def StubsAt (M : OuterObservation) (s : ℕ → ℝ) (K : LevelIndex s → markedHistory M → AnnularCut)
    (x : markedHistory M) : Prop :=
  (∀ i, (K i x).marked ∧ (K i x).outer = M ∧ (K i x).modulus = (i.1.2 : ℝ)) ∧
  ∀ i : LevelIndex s, ∃ e : PlaneRay, e.generated ∧
    (∀ t ≤ (x.1 0).time, e.η t = ((x.1 0).geometricRay).η t) ∧
    ∀ j : LevelIndex s, i.1.2 ≤ j.1.2 → (K j x).stub = e.prefixTo (K j x).time

/-- PIECE `LevelStubs` (the only place of `T`): the level cuts are initial parts of one stub. -/
def LevelStubs (p : PairParameters)
    (T : (M : OuterObservation) → (ℕ → ℝ) → Measure (markedHistory M) → Prop) : Prop :=
  UnderExit p T fun M s P _ _ _ _ _ =>
    ∀ K : LevelIndex s → markedHistory M → AnnularCut, (∀ i, IsLevelCut p s P i (K i)) →
      ∀ᵐ x ∂P, StubsAt M s K x

/-- PIECE `LevelApproach`: levels whose cuts approach the record stop from above, chosen so that on
the event of a level everything read at the stop is known from that level cut. -/
def LevelApproach (p : PairParameters)
    (T : (M : OuterObservation) → (ℕ → ℝ) → Measure (markedHistory M) → Prop) : Prop :=
  UnderExit p T fun M s P _ a _ H τ =>
    ∀ K : LevelIndex s → markedHistory M → AnnularCut, (∀ i, IsLevelCut p s P i (K i)) →
      ∃ idx : ℕ → markedHistory M → LevelIndex s,
        (∀ n i (E : Set (ExitPair (win (pt ⁻¹' M.region)))),
          MeasurableSet[readSigma (stopLaw P a H) (stopRead τ)] E →
          Known P (MeasurableSpace.comap (K i) inferInstance) {x | (a x, H x) ∈ E ∧ idx n x = i}) ∧
        ∀ᵐ x ∂P, (∀ n, (idx 0 x).1.2 ≤ (idx n x).1.2) ∧
          (∀ n, τ (a x) ≤ (K (idx n x) x).time) ∧
          Tendsto (fun n => (K (idx n x) x).time) atTop (𝓝 (τ (a x)))

/-- PIECE `GroundedReading`: the stop has a grounded mean, and it, the exterior and the covariance
are read from the stopped ray. -/
def GroundedReading (p : PairParameters)
    (T : (M : OuterObservation) → (ℕ → ℝ) → Measure (markedHistory M) → Prop) : Prop :=
  UnderExit p T fun M _ P c a m H τ =>
    let J := stopLaw P a H
    ∃ N : ExitPair (win (pt ⁻¹' M.region)) → Fld (win (pt ⁻¹' M.region)),
      (∀ᵐ y ∂J, y.1.grounded (p.seed c) m (τ y.1) (N y)) ∧ AEMeasurable N J ∧
      (∀ B : Set (Fld (win (pt ⁻¹' M.region))), MeasurableSet B →
        Known J (readSigma J (stopRead τ)) (N ⁻¹' B)) ∧
      (∀ φ : Test (win (pt ⁻¹' M.region)),
        Known J (readSigma J (stopRead τ)) {y | tsupport φ ⊆ y.1.exterior (τ y.1)} ∧
        AEStronglyMeasurable[readSigma J (stopRead τ)]
          (fun y => greenCov (points (win (pt ⁻¹' M.region)) \ y.1.trace (τ y.1)) φ φ) J)

/-- PIECE `MeanLimit`: along level cuts which approach the stop, the means tend to the grounded
mean. -/
def MeanLimit (p : PairParameters)
    (T : (M : OuterObservation) → (ℕ → ℝ) → Measure (markedHistory M) → Prop) : Prop :=
  UnderExit p T fun M s P c a m H τ =>
    ∀ K : LevelIndex s → markedHistory M → AnnularCut, (∀ i, IsLevelCut p s P i (K i)) →
    ∀ N : ExitPair (win (pt ⁻¹' M.region)) → Fld (win (pt ⁻¹' M.region)),
      (∀ᵐ y ∂stopLaw P a H, y.1.grounded (p.seed c) m (τ y.1) (N y)) →
      ∀ φ : Test (win (pt ⁻¹' M.region)), ∀ᵐ x ∂P, ∀ idx : ℕ → LevelIndex s,
        Approaches M (a x) (τ (a x)) (fun n => K (idx n) x) →
        tsupport φ ⊆ (a x).exterior (τ (a x)) →
        Tendsto (fun n => levelMean p c φ (K (idx n) x)) atTop (𝓝 (N (a x, H x) φ))

/-- The exit time of a ray which tends to the origin is at most any time at which it is outside. -/
theorem exitTime_le {V : Window} (hV : (0 : ℂ) ∈ points V) {a b : PlaneRay}
    (ha : Tendsto a.η atBot (𝓝 0)) (hab : ∀ s ≤ a.exitTime V, a.η s = b.η s) {s : ℝ}
    (hs : b.η s ∉ points V) : a.exitTime V ≤ s := by
  obtain ⟨r, hr⟩ := eventually_atBot.1 (ha.eventually (V.isOpen.mem_nhds hV))
  have hbdd : BddBelow {s | a.η s ∉ points V} :=
    ⟨r, fun w hw => le_of_not_gt fun h => hw (hr w h.le)⟩
  by_contra h
  have h' := (not_le.1 h).le
  exact h (csInf_le hbdd (show a.η s ∉ points V by rw [hab s h']; exact hs))

theorem levelReading_of (p : PairParameters)
    (T : (M : OuterObservation) → (ℕ → ℝ) → Measure (markedHistory M) → Prop)
    (hS : LevelStubs p T) (hA : LevelApproach p T) (hG : GroundedReading p T)
    (hM : MeanLimit p T) : LevelReading p T := by
  intro M hMg hMm s μ hsel R hR ζ hζ L hL hRL hfib hT
  filter_upwards [hS M hMg hMm s μ hsel R hR ζ hζ L hL hRL hfib hT,
    hA M hMg hMm s μ hsel R hR ζ hζ L hL hRL hfib hT,
    hG M hMg hMm s μ hsel R hR ζ hζ L hL hRL hfib hT,
    hM M hMg hMm s μ hsel R hR ζ hζ L hL hRL hfib hT] with c hSc hAc hGc hMc
  intro hdisk V a hV ha hax m H hmd hH hgff hres τ hτ
  have hS1 := hSc hdisk V a hV ha hax m H hmd hH hgff hres τ hτ
  have hA1 := hAc hdisk V a hV ha hax m H hmd hH hgff hres τ hτ
  have hG1 := hGc hdisk V a hV ha hax m H hmd hH hgff hres τ hτ
  have hM1 := hMc hdisk V a hV ha hax m H hmd hH hgff hres τ hτ
  intro J Kτ K hK
  obtain ⟨idx, hidx, happ⟩ := hA1 K hK
  obtain ⟨N, hN1, hN2, hN3, hN4⟩ := hG1
  refine ⟨N, hN1, hN2, hN3, hN4, fun φ => ⟨idx, hidx, ?_⟩⟩
  have hτle : ∀ᵐ x ∂L c, τ (a x) ≤ (a x).exitTime V :=
    ae_of_ae_map (ha.prodMk hH.aemeasurable) hτ.2
  filter_upwards [hS1 K hK, happ, hM1 K hK N hN1 φ, hax, hτle] with x hSx hax' hMx hx hτx hsupp
  have hcan : Tendsto (a x).η atBot (𝓝 0) := (hx.2.1.1).1
  obtain ⟨sx, hsx, hout⟩ := hx.2.2.2
  have hexit : (a x).exitTime V ≤ sx := exitTime_le hV.1 hcan hx.2.2.1 hout
  have hApp : Approaches M (a x) (τ (a x)) (fun n => K (idx n x) x) := by
    obtain ⟨e, hg, hag, hst⟩ := hSx.2 (idx 0 x)
    refine ⟨e, hg, fun t ht => ?_, fun n => ?_, hax'.2.2⟩
    · rw [hag t (ht.trans (hτx.trans (hexit.trans hsx))), hx.2.2.1 t (ht.trans hτx)]
    · exact ⟨(hSx.1 _).1, (hSx.1 _).2.1, hst _ (hax'.1 n), hax'.2.1 n⟩
  have hcov := cov_limit M (a x) (τ (a x)) _ hApp φ hsupp
  exact ⟨hcov.1, hMx (fun n => idx n x) hApp hsupp, hcov.2⟩

end IGBlueprint.Root80_5

#print axioms IGBlueprint.Root80_5.levelReading_of
#print axioms IGBlueprint.Root80_5.cov_limit

end Reading

/-! # Measurable versions of the grown cuts

`LevelGrowth p` follows from three pieces and `CutMeasurable p`: every good cut can be grown
(`GrowsSome`), the growth has a jointly measurable version read from the coded field (`GrowthVersion`),
and the marked cuts are universally measurable (`MarkedNull`). -/

noncomputable section

section Growth

open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint IGBlueprint.Lib LQGMetric
open QuantumZipper
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Root80_5

/-! The rational discs and the field code of `Lib.N79_1CrossSets` and `Lib.N79_1FieldCode`, word for
word (those modules import node texts which this file carries in a copy). -/

abbrev Disc := (ℚ × ℚ) × ℚ

def centre (i : Disc) : ℂ := (i.1.1 : ℝ) + (i.1.2 : ℝ) * Complex.I

def disc (i : Disc) : Set ℂ := Metric.closedBall (centre i) (i.2 : ℝ)

theorem exists_disc {U : Set ℂ} (hU : IsOpen U) {z : ℂ} (hz : z ∈ U) :
    ∃ i : Disc, z ∈ Metric.ball (centre i) (i.2 : ℝ) ∧ disc i ⊆ U := by
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hU z hz
  obtain ⟨r, hr0, hr1⟩ := exists_rat_btwn (show ε/4 < ε/2 by linarith)
  obtain ⟨a, ha0, ha1⟩ := exists_rat_btwn (show z.re - ε/8 < z.re + ε/8 by linarith)
  obtain ⟨b, hb0, hb1⟩ := exists_rat_btwn (show z.im - ε/8 < z.im + ε/8 by linarith)
  have hd : dist z (centre ((a, b), r)) < ε/4 := by
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
    have h1 : |(z - centre ((a, b), r)).re| < ε/8 := by
      simp [centre, abs_lt]; constructor <;> linarith
    have h2 : |(z - centre ((a, b), r)).im| < ε/8 := by
      simp [centre, abs_lt]; constructor <;> linarith
    linarith
  refine ⟨((a, b), r), ?_, fun w hw => hsub ?_⟩
  · exact Metric.mem_ball.2 (lt_trans hd hr0)
  · have hw' : dist w (centre ((a, b), r)) ≤ r := Metric.mem_closedBall.1 hw
    rw [Metric.mem_ball]
    have := dist_triangle_right w z (centre ((a, b), r))
    linarith

def block (l : List Disc) : TopologicalSpace.Compacts ℂ :=
  ⟨⋃ i ∈ {i | i ∈ l}, disc i, (List.finite_toSet l).isCompact_biUnion fun _ _ => isCompact_closedBall _ _⟩

open scoped Distributions in
def denseTest (l : List Disc) : ℕ → 𝓓^{⊤}_{block l}(ℂ, ℝ) :=
  Classical.choose (TopologicalSpace.exists_dense_seq 𝓓^{⊤}_{block l}(ℂ, ℝ))

abbrev FieldCode := List Disc × ℕ → ℝ

open scoped Classical in
def code (U : Window) (h : Fld U) : FieldCode := fun j =>
  if hj : (block j.1 : Set ℂ) ⊆ U then h (TestFunction.ofSupportedIn hj (denseTest j.1 j.2)) else 0

theorem exists_block {U : Set ℂ} (hU : IsOpen U) {C : Set ℂ} (hC : IsCompact C) (hCU : C ⊆ U) :
    ∃ l : List Disc, C ⊆ block l ∧ (block l : Set ℂ) ⊆ U := by
  have h : ∀ x : C, ∃ i : Disc, (x : ℂ) ∈ Metric.ball (centre i) (i.2 : ℝ) ∧ disc i ⊆ U := fun x =>
    exists_disc hU (hCU x.2)
  choose i hi hiU using h
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover (fun x : C => Metric.ball (centre (i x)) ((i x).2 : ℝ))
    (fun x => Metric.isOpen_ball) (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hi _⟩)
  refine ⟨t.toList.map i, fun x hx => ?_, ?_⟩
  · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht hx)
    refine mem_biUnion (x := i y) ?_ (Metric.ball_subset_closedBall hxy)
    exact List.mem_map_of_mem (Finset.mem_toList.2 hy)
  · refine iUnion₂_subset fun k hk => ?_
    obtain ⟨y, _, rfl⟩ := List.mem_map.1 hk
    exact hiU y

/-- PIECE `GrowsSome` (a clause of node 79.1). -/
def GrowsSome (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → I.outer.matched p →
    ∀ s ∈ Ioo 0 I.modulus, I.grows p s (I.unselectedGrowth p s)

/-- PIECE `GrowthVersion`. Under a finite law of good cuts and levels, the grown cut is a Borel function
of the cut, the level and the coded field. -/
def GrowthVersion (p : PairParameters) : Prop :=
  ∀ R : Measure (AnnularCut × ℝ), IsFiniteMeasure R →
    (∀ᵐ z ∂R, z.1.marked ∧ z.1.separated ∧ z.1.outer.matched p ∧ z.2 ∈ Ioo 0 z.1.modulus) →
    ∃ G : (AnnularCut × ℝ) × FieldCode → AnnularCut, Measurable G ∧
      ∀ᵐ z ∂R, ∀ᵐ h ∂z.1.gaussian p,
        G (z, code z.1.window h) = z.1.unselectedGrowth p z.2 h

/-- PIECE `MarkedNull`: the marked cuts are universally measurable. -/
def MarkedNull : Prop :=
  ∀ μ : Measure AnnularCut, IsFiniteMeasure μ → NullMeasurableSet {J : AnnularCut | J.marked} μ

/-- A property of the histories which holds on almost every fibre holds almost surely, when its set is
null measurable. -/
theorem ae_of_fibres {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {P : Measure X}
    {ν : Measure Y} {κ : Y → Measure X} (hmix : ∀ S, MeasurableSet S → P S = ∫⁻ y, κ y S ∂ν)
    {Q : X → Prop} (hQ : NullMeasurableSet {x | ¬ Q x} P) (h : ∀ᵐ y ∂ν, ∀ᵐ x ∂κ y, Q x) :
    ∀ᵐ x ∂P, Q x := by
  obtain ⟨B, hBsub, hBm, hB⟩ := hQ.exists_measurable_subset_ae_eq
  have h0 : P B = 0 := by
    rw [hmix B hBm]
    refine (lintegral_congr_ae (g := fun _ => 0) (h.mono fun y hy => ?_)).trans (by simp)
    exact measure_mono_null hBsub (ae_iff.1 hy)
  rw [ae_iff, ← measure_congr hB]
  exact h0

theorem ae_map_standard {α β : Type*} [MeasurableSpace α] [StandardBorelSpace α] [MeasurableSpace β]
    [StandardBorelSpace β] {μ : Measure α} [IsFiniteMeasure μ] {f : α → β} (hf : AEMeasurable f μ)
    {P : β → Prop} (h : ∀ᵐ x ∂μ, P (f x)) : ∀ᵐ y ∂μ.map f, P y := by
  set g := hf.mk f with hg
  have hgm : Measurable g := hf.measurable_mk
  have h' : ∀ᵐ x ∂μ, P (g x) := by
    filter_upwards [h, hf.ae_eq_mk] with x hx e
    rwa [hg, ← e]
  set s := (toMeasurable μ {x | ¬ P (g x)})ᶜ with hs
  have hsm : MeasurableSet s := (measurableSet_toMeasurable _ _).compl
  have hs0 : μ sᶜ = 0 := by
    rw [hs, compl_compl, measure_toMeasurable]
    exact ae_iff.1 h'
  have hsub : ∀ y ∈ g '' s, P y := by
    rintro _ ⟨x, hx, rfl⟩
    exact not_not.1 fun hn => hx (subset_toMeasurable _ _ hn)
  have hnull : NullMeasurableSet (g '' s) (μ.map g) := by
    obtain ⟨tα, hbα, hpα⟩ := StandardBorelSpace.polish (α := α)
    obtain ⟨tβ, hbβ, hpβ⟩ := StandardBorelSpace.polish (α := β)
    letI := tα
    letI := tβ
    exact InteractingSLE.analyticSet_nullMeasurableSet (hsm.analyticSet_image hgm) _
  have h0 : μ.map g (g '' s)ᶜ = 0 := by
    rw [Measure.map_apply₀ hgm.aemeasurable hnull.compl]
    exact measure_mono_null (fun x (hx : g x ∉ g '' s) hxs => hx ⟨x, hxs, rfl⟩) hs0
  rw [Measure.map_congr hf.ae_eq_mk, ← hg]
  refine ae_iff.2 (measure_mono_null (fun y (hy : ¬ P y) hmem => hy (hsub y hmem)) h0)

/-- A property which holds almost surely under a mixture holds almost surely in almost every part. -/
theorem ae_ae_of_bind {X : Type*} [MeasurableSpace X] {ζ : Measure ℝ} (L : Kernel ℝ X)
    {R : Measure X} (hR : R = Measure.bind ζ L) {Q : X → Prop} (h : ∀ᵐ x ∂R, Q x) :
    ∀ᵐ c ∂ζ, ∀ᵐ x ∂L c, Q x := by
  set N := toMeasurable R {x | ¬ Q x} with hN
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have h0 : R N = 0 := by rw [hN, measure_toMeasurable]; exact ae_iff.1 h
  rw [hR, Measure.bind_apply hNm L.measurable.aemeasurable,
    lintegral_eq_zero_iff (L.measurable_coe hNm)] at h0
  filter_upwards [h0] with c hc
  exact ae_iff.2 (measure_mono_null (subset_toMeasurable _ _) hc)

/-- A cut with a longer stub and the same outer lines has a smaller window. -/
theorem window_le_of_stub {I J : AnnularCut} (ho : J.outer = I.outer)
    (hs : I.stub.StrictPrefix J.stub) : J.window ≤ I.window := by
  have htr : I.stub.trace ⊆ J.stub.trace := by
    obtain ⟨⟨t, ht, h⟩, -⟩ := hs
    rw [← h, IGBlueprint.Lib.N15_1.trace_part J.stub le_rfl ht.1 ht.2]
    exact image_mono (Icc_subset_Icc le_rfl ht.2)
  have hfill : I.fill ⊆ J.fill :=
    compl_subset_compl.2 (connectedComponentIn_mono pole (compl_subset_compl.2 htr))
  have hreg : J.region ⊆ I.region := by
    unfold AnnularCut.region
    rw [ho]
    exact diff_subset_diff_right hfill
  exact interior_mono (preimage_mono hreg)

/-- For a random marked cut, whether a given finite union of discs lies in its window is, almost
surely, a Borel condition on the cut. -/
theorem blocks_borel (p : PairParameters) (hW : CutMeasurable p) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (K : Ω → AnnularCut) (hK : Measurable K)
    (hm : ∀ᵐ x ∂P, (K x).marked) :
    ∃ A : List Disc → Set AnnularCut, (∀ l, MeasurableSet (A l)) ∧
      ∀ᵐ x ∂P, ∀ l, (K x ∈ A l ↔
        (block l : Set ℂ) ⊆ points (K x).window) := by
  set U : Window := win univ with hU
  have hUp : points U = univ := interior_univ
  have htest : ∀ (l : List Disc) (m : ℕ), ∃ φ : Test U,
      (block l : Set ℂ) ⊆ tsupport φ ∧
      tsupport φ ⊆ cthickening (1 / (m + 1 : ℝ)) (block l : Set ℂ) := by
    intro l m
    set B : Set ℂ := (block l : Set ℂ) with hB
    have hBc : IsCompact B := (block l).isCompact
    have hδ : (0 : ℝ) < 1 / (m + 1 : ℝ) := by positivity
    obtain ⟨f, hf, hfc, -⟩ := (isOpen_thickening (δ := 1 / (m + 1 : ℝ)) (E := B)).exists_contDiff_support_eq
      (n := (⊤ : ℕ∞))
    have hts : tsupport f = closure (thickening (1 / (m + 1 : ℝ)) B) := by
      unfold tsupport; rw [hf]
    have hsub : tsupport f ⊆ cthickening (1 / (m + 1 : ℝ)) B :=
      hts ▸ closure_thickening_subset_cthickening _ _
    have hcs : HasCompactSupport f :=
      hBc.cthickening.of_isClosed_subset (isClosed_tsupport f) hsub
    refine ⟨⟨f, hfc, hcs, by rw [show (U : Set ℂ) = univ from hUp]; exact subset_univ _⟩, ?_, hsub⟩
    show B ⊆ tsupport f
    rw [hts]
    exact (self_subset_thickening hδ B).trans subset_closure
  choose φ hφ1 hφ2 using htest
  have h := fun (j : List Disc × ℕ) =>
    hW 0 U (φ j.1 j.2) Ω P K hK hm
  choose C Z Ψ hC hZ hΨ hKZ hiff using h
  refine ⟨fun l => ⋃ m, C (l, m), fun l => MeasurableSet.iUnion fun m => hC (l, m), ?_⟩
  filter_upwards [hm, ae_all_iff.2 hKZ] with x hx hxZ l
  rw [mem_iUnion]
  constructor
  · rintro ⟨m, hm'⟩
    exact (hφ1 l m).trans ((hiff (l, m) (K x) hx (hxZ (l, m))).1.1 hm')
  · intro hsub
    obtain ⟨δ, hδ, hδs⟩ :=
      (block l).isCompact.exists_cthickening_subset_open
        (K x).window.isOpen hsub
    obtain ⟨m, hm'⟩ := exists_nat_one_div_lt hδ
    exact ⟨m, (hiff (l, m) (K x) hx (hxZ (l, m))).1.2
      ((hφ2 l m).trans ((cthickening_mono hm'.le _).trans hδs))⟩

theorem levelGrowth_of (p : PairParameters) (hGr : GrowsSome p) (hV : GrowthVersion p)
    (hMN : MarkedNull) (hW : CutMeasurable p) : LevelGrowth p := by
  intro M hMg hMm s μ hsel R hR ζ hζ L hL hRL hfib
  have : StandardBorelSpace AnnularCut := cut_standard
  have : StandardBorelSpace (markedHistory M) :=
    have : StandardBorelSpace (Fld (win (pt ⁻¹' (M.region \ {pt 0})))) :=
      LQGMetric.standardBorelSpace_distOn _
    inferInstance
  -- the listed cuts are good under the whole entrance law
  have hgoodR : ∀ᵐ x ∂R, (∀ n, (x.1 n).marked ∧ (x.1 n).separated ∧ (x.1 n).outer = M ∧
      (x.1 n).modulus = s n) ∧ (⋃ n, (x.1 n).region) = M.region \ {pt 0} := by
    have h1 : ∀ n, ∀ᵐ x ∂R, (x.1 n).marked ∧ (x.1 n).separated ∧ (x.1 n).outer = M ∧
        (x.1 n).modulus = s n := by
      intro n
      have hev : Measurable (fun x : markedHistory M => x.1 n) :=
        (measurable_pi_apply n).comp measurable_fst
      refine ae_of_ae_map (p := fun I : AnnularCut => I.marked ∧ I.separated ∧ I.outer = M ∧
        I.modulus = s n) hev.aemeasurable ?_
      rw [(hR.1 n).1]
      refine (withDensity_absolutelyContinuous _ _).ae_le ?_
      exact (hsel.2.2.1 n).2.mono fun I h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
    filter_upwards [ae_all_iff.2 h1, hR.2.2.1] with x hx hx2
    exact ⟨hx, hx2.2.1⟩
  filter_upwards [hfib, ae_ae_of_bind L hRL hgoodR] with c hc hgood
  intro i
  obtain ⟨hPp, -, hcond, -⟩ := hc
  have := hPp
  set P := L c with hPdef
  set n := i.1.1 with hn
  set q : ℝ := (i.1.2 : ℝ) with hq
  set I : markedHistory M → AnnularCut := fun x => x.1 n with hI
  have hIm : Measurable I := (measurable_pi_apply n).comp measurable_fst
  set U0 : Window := win (pt ⁻¹' (M.region \ {pt 0})) with hU0
  have hIgood : ∀ᵐ x ∂P, (I x).marked ∧ (I x).separated ∧ (I x).outer.matched p ∧
      q ∈ Ioo 0 (I x).modulus := by
    filter_upwards [hgood] with x hx
    obtain ⟨h1, h2, h3, h4⟩ := hx.1 n
    refine ⟨h1, h2, ?_, ?_⟩
    · show (x.1 n).outer.matched p
      rw [h3]; exact hMm
    · show q ∈ Ioo 0 (x.1 n).modulus
      rw [h4]; exact i.2
  have hIU0 : ∀ᵐ x ∂P, (I x).window ≤ U0 := by
    filter_upwards [hgood] with x hx
    refine interior_mono (preimage_mono ?_)
    exact (subset_iUnion (fun n => (x.1 n).region) n).trans hx.2.subset
  -- the joint version of the growth
  have hfm : Measurable fun x : markedHistory M => (I x, q) := hIm.prodMk measurable_const
  obtain ⟨G, hGm, hG⟩ := hV (P.map fun x => (I x, q)) inferInstance
    (ae_map_standard (f := fun x : markedHistory M => (I x, q))
      (P := fun z : AnnularCut × ℝ => z.1.marked ∧ z.1.separated ∧ z.1.outer.matched p ∧
        z.2 ∈ Ioo 0 z.1.modulus) hfm.aemeasurable hIgood)
  set ν : Measure AnnularCut := P.map I with hν
  have hGν : ∀ᵐ J ∂ν, ∀ᵐ h ∂J.gaussian p,
      G ((J, q), code J.window h) = J.unselectedGrowth p q h := by
    have hmap : P.map (fun x => (I x, q)) = ν.map (fun J => (J, q)) := by
      rw [hν, Measure.map_map (show Measurable fun J : AnnularCut => (J, q) from
        measurable_id.prodMk measurable_const) hIm]
      rfl
    rw [hmap] at hG
    exact ae_of_ae_map (show Measurable fun J : AnnularCut => (J, q) from
      measurable_id.prodMk measurable_const).aemeasurable hG
  -- the coded field of the window of the listed cut, as a measurable function of the history
  obtain ⟨A, hA, hAiff⟩ := blocks_borel p hW P I hIm (hIgood.mono fun _ h => h.1)
  set D : markedHistory M → FieldCode := fun x j =>
    if I x ∈ A j.1 then
      (if hj : (block j.1 : Set ℂ) ⊆ U0 then
        x.2 (TestFunction.ofSupportedIn hj (denseTest j.1 j.2)) else 0)
    else 0 with hD
  have hDm : Measurable D := by
    refine measurable_pi_iff.2 fun j => Measurable.ite (hIm (hA j.1)) ?_ measurable_const
    by_cases hj : (block j.1 : Set ℂ) ⊆ U0
    · simp only [dif_pos hj]
      exact (LQGMetric.measurable_distOn_apply _).comp measurable_snd
    · simp only [dif_neg hj]
      exact measurable_const
  have hDae : ∀ᵐ x ∂P, D x = code (I x).window
      (restrictField (I x).window x.2) := by
    filter_upwards [hAiff, hIU0] with x hx hle
    funext j
    by_cases hj : (block j.1 : Set ℂ) ⊆ (I x).window
    · have hj0 : (block j.1 : Set ℂ) ⊆ U0 := hj.trans hle
      simp only [hD, code, if_pos ((hx j.1).2 hj), dif_pos hj0, dif_pos hj]
      rw [IGBlueprint.Lib.N4_7.restrictField_apply hle]
      exact congrArg x.2 (DFunLike.ext _ _ fun z => (IGBlueprint.Lib.N4_7.asTest_apply hle
        (TestFunction.ofSupportedIn hj (denseTest j.1 j.2)) z).symm)
    · have h1 : I x ∉ A j.1 := fun h => hj ((hx j.1).1 h)
      simp only [hD, code, if_neg h1, dif_neg hj]
  set K : markedHistory M → AnnularCut := fun x => G ((I x, q), D x) with hK
  have hKm : Measurable K := hGm.comp ((hIm.prodMk measurable_const).prodMk hDm)
  -- on the fibres over the listed cut, `K` is the growth
  have heq : ∀ κ : AnnularCut → Measure (markedHistory M), Given P I id κ →
      (∀ᵐ J ∂ν, HasLawOn (κ J) (fun x => restrictField J.window x.2) (J.gaussian p)) →
      ∀ᵐ J ∂ν, ∀ᵐ x ∂κ J, K x = J.unselectedGrowth p q (restrictField J.window x.2) := by
    intro κ hGiven hlaw
    obtain ⟨-, hfibre⟩ := fibre_facts P I hIm κ hGiven
    filter_upwards [hfibre _ hDae, hlaw, hGν] with J h1 h2 h3
    have h4 : ∀ᵐ x ∂κ J, G ((J, q), code J.window
        (restrictField J.window x.2)) = J.unselectedGrowth p q (restrictField J.window x.2) := by
      rw [← h2.2] at h3
      exact ae_of_ae_map h2.1 h3
    filter_upwards [h1, h4] with x hx hx4
    obtain ⟨hxD, hxI⟩ := hx
    subst hxI
    show G ((I x, q), D x) = _
    rw [hxD]
    exact hx4
  obtain ⟨κ, hGiven, hlaw⟩ := hcond n
  have hlaw' : ∀ᵐ J ∂ν, HasLawOn (κ J) (fun x => restrictField J.window x.2) (J.gaussian p) := hlaw
  obtain ⟨hmix, hfibre⟩ := fibre_facts P I hIm κ hGiven
  have hgrown : ∀ᵐ J ∂ν, ∀ᵐ x ∂κ J, I x = J ∧ (K x).marked ∧ (K x).window ≤ J.window := by
    have hJg : ∀ᵐ J ∂ν, J.marked ∧ J.separated ∧ J.outer.matched p ∧ q ∈ Ioo 0 J.modulus :=
      ae_map_standard (f := I)
        (P := fun J : AnnularCut => J.marked ∧ J.separated ∧ J.outer.matched p ∧
          q ∈ Ioo 0 J.modulus) hIm.aemeasurable hIgood
    filter_upwards [hJg, heq κ hGiven hlaw', hlaw', hfibre (fun _ => True) (by simp)]
      with J hJ h1 h2 h3
    have hgr := hGr J hJ.1 hJ.2.1 hJ.2.2.1 q hJ.2.2.2
    have h4 : ∀ᵐ x ∂κ J, J.grownIn p (restrictField J.window x.2) q
        (J.unselectedGrowth p q (restrictField J.window x.2)) := by
      have h5 := hgr.2.1
      rw [← h2.2] at h5
      exact ae_of_ae_map h2.1 h5
    filter_upwards [h1, h3, h4] with x hx hx3 hx4
    obtain ⟨B, -, hcut⟩ := hx4
    rw [hx]
    exact ⟨hx3.2, hcut.2.1, window_le_of_stub hcut.1 hcut.2.2.2.2.1⟩
  have hKmk : ∀ᵐ x ∂P, (K x).marked := by
    have h1 : NullMeasurableSet (K ⁻¹' {J : AnnularCut | J.marked}) P :=
      (hMN (P.map K) inferInstance).preimage ⟨hKm, Measure.AbsolutelyContinuous.rfl⟩
    exact ae_of_fibres hmix h1.compl (hgrown.mono fun J h => h.mono fun x hx => hx.2.1)
  have hKw : ∀ᵐ x ∂P, (K x).window ≤ (I x).window := by
    obtain ⟨A', hA', hA'iff⟩ := blocks_borel p hW P K hKm hKmk
    have hB : ∀ᵐ x ∂P, ∀ l, K x ∈ A' l → I x ∈ A l := by
      have hQm : MeasurableSet {x : markedHistory M | ¬ ∀ l, K x ∈ A' l → I x ∈ A l} := by
        have e : {x : markedHistory M | ¬ ∀ l, K x ∈ A' l → I x ∈ A l} =
            (⋂ l, (K ⁻¹' (A' l))ᶜ ∪ I ⁻¹' (A l))ᶜ := by
          ext x
          simp only [mem_setOf_eq, mem_compl_iff, mem_iInter, mem_union, mem_preimage, imp_iff_not_or]
        rw [e]
        exact (MeasurableSet.iInter fun l => (hKm (hA' l)).compl.union (hIm (hA l))).compl
      refine ae_of_fibres hmix hQm.nullMeasurableSet ?_
      filter_upwards [hgrown, hfibre _ (hA'iff.and hAiff)] with J h1 h2
      filter_upwards [h1, h2] with x hx hx2 l hl
      have h3 : (block l : Set ℂ) ⊆ points (I x).window := by
        rw [hx.1]
        exact ((hx2.1.1 l).1 hl).trans hx.2.2
      exact (hx2.1.2 l).2 h3
    filter_upwards [hB, hAiff, hA'iff] with x h1 h2 h3
    intro z hz
    obtain ⟨l, hl, hlU⟩ := exists_block (K x).window.isOpen
      (isCompact_singleton (x := z)) (singleton_subset_iff.2 hz)
    exact (show (block l : Set ℂ) ⊆ points (I x).window from (h2 l).1 (h1 l ((h3 l).2 hlU)))
      (hl rfl)
  refine ⟨K, hKm, ?_, heq⟩
  filter_upwards [hIgood, hKmk, hKw] with x h1 h2 h3
  exact ⟨h1.1, hGr _ h1.1 h1.2.1 h1.2.2.1 q h1.2.2.2, h2, h3⟩

end IGBlueprint.Root80_5

#print axioms IGBlueprint.Root80_5.levelGrowth_of

end Growth

/-! # The level cuts are initial parts of one stub: statements and lemmas on rays

Toward `LevelStubs p (TailCoupled p)`, which is not proved here. The pieces meant to give it are
stated (`RestartsSome`, `GrowthNested`, `TailCoupled`), and the deterministic facts on stubs of one
ray are proved. -/

noncomputable section

section Stubs

open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint IGBlueprint.Lib LQGMetric
open QuantumZipper
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Root80_5

/-- Given the whole tail of cuts from `n + 1` on, the cut `n` and the field off the cut `n + 1` are
the growth of a field with the law of the cut `n + 1`, and that field. -/
def TailCoupled (p : PairParameters) (M : OuterObservation) (s : ℕ → ℝ)
    (R : Measure (markedHistory M)) : Prop :=
  ∀ n, Conditional R (fun x => fun k => x.1 (n + 1 + k)) (fun x => (x.1 n, x.2))
    (fun T Q => HasLawOn Q (fun y => (y.1, restrictField (T 0).window y.2))
      (((T 0).gaussian p).map (fun h => ((T 0).unselectedGrowth p (s n) h, h))))

/-- PIECE `RestartsSome` (the restart clause of node 79.1). -/
def RestartsSome (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → I.outer.matched p →
    ∀ s ∈ Ioo 0 I.modulus, I.restarts p s

/-- PIECE `GrowthNested`. Two levels of one cut are reached along one line: the stub at the higher
level is an initial part of the stub at the lower level. -/
def GrowthNested (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → I.outer.matched p →
    ∀ u ∈ Ioo 0 I.modulus, ∀ s ∈ Ioo 0 I.modulus, u < s →
      ∀ᵐ h ∂I.gaussian p,
        (I.unselectedGrowth p s h).stub.Prefix (I.unselectedGrowth p u h).stub

/-! ## Initial parts of curves -/

attribute [-instance] IGBlueprint.curveTopology in
theorem measurable_prefixRel : MeasurableSet {q : Curve × Curve | q.1.Prefix q.2} := by
  have key : ∀ D q : Curve, D.Prefix q ↔ ∀ n : ℕ, ∃ m : ℕ,
      dist D (q.part 0 ((TopologicalSpace.denseSeq unitInterval m : unitInterval) : ℝ)) < 1 / ((n : ℝ) + 1) := by
    intro D q
    have hg : Continuous fun t : unitInterval => q.part 0 (t : ℝ) :=
      (IGBlueprint.Lib.N5_4.continuous_prefix q).comp continuous_subtype_val
    have h1 : D.Prefix q ↔ D ∈ range fun t : unitInterval => q.part 0 (t : ℝ) :=
      ⟨fun ⟨t, ht, e⟩ => ⟨⟨t, ht⟩, e⟩, fun ⟨t, e⟩ => ⟨t, t.2, e⟩⟩
    have h2 : (range fun t : unitInterval => q.part 0 (t : ℝ)) =
        closure (range ((fun t : unitInterval => q.part 0 (t : ℝ)) ∘
          TopologicalSpace.denseSeq unitInterval)) := by
      apply Subset.antisymm
      · rw [range_comp]
        exact hg.range_subset_closure_image_dense (TopologicalSpace.denseRange_denseSeq _)
      · exact closure_minimal (range_comp_subset_range _ _) (isCompact_range hg).isClosed
    rw [h1, h2, Metric.mem_closure_iff]
    constructor
    · intro h n
      obtain ⟨y, ⟨m, rfl⟩, hm⟩ := h (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨m, hm⟩
    · intro h ε hε
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨m, hm⟩ := h n
      exact ⟨_, ⟨m, rfl⟩, hm.trans hn⟩
  have e : {q : Curve × Curve | q.1.Prefix q.2} =
      (⋂ n : ℕ, ⋃ m : ℕ, {z : Curve × Curve |
        dist z.1 (z.2.part 0 ((TopologicalSpace.denseSeq unitInterval m : unitInterval) : ℝ)) <
          1 / ((n : ℝ) + 1)}) := by
    ext z
    simp only [mem_setOf_eq, key z.1 z.2, mem_iInter, mem_iUnion]
  rw [e]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m => ?_
  have hf : Measurable fun q : Curve × Curve =>
      (q.1, q.2.part 0 ((TopologicalSpace.denseSeq unitInterval m : unitInterval) : ℝ)) :=
    measurable_fst.prodMk
      (IGBlueprint.Lib.CurveMeas.measurable_part.comp
        (measurable_snd.prodMk (measurable_const.prodMk measurable_const)))
  exact hf (isOpen_lt (by fun_prop : Continuous fun y : Curve × Curve => dist y.1 y.2)
    continuous_const).measurableSet

/-- The curve of a stopped ray has the trace of the ray. -/
theorem trace_prefixTo {e : PlaneRay} {t : ℝ} (he : e.geometricTo t) :
    (e.prefixTo t).trace = pt '' IGBlueprint.Lib.N81_2Fin.initial e.η t := by
  have htd : t + 0 ≤ t := (add_zero t).le
  have hζ : ∀ u ≤ t, (IGBlueprint.Lib.N81_2Fin.shifted e t he t 0 htd).1 u = e.η u := by
    intro u hu
    rw [IGBlueprint.Lib.N81_2Fin.shifted_apply e he htd hu, add_zero]
  rw [← IGBlueprint.Lib.N81_2Fin.cut_eq t e _ (IGBlueprint.Lib.N81_2Fin.shifted e t he t 0 htd).2 hζ]
  unfold IGBlueprint.Lib.N81_2Fin.cut
  rw [dif_pos (IGBlueprint.Lib.N81_2Fin.shifted e t he t 0 htd).2, IGBlueprint.Lib.N15_3G1Cut.trace_ofRaw]
  have h1 : IGBlueprint.Lib.N81_2Fin.initial (IGBlueprint.Lib.N81_2Fin.shifted e t he t 0 htd).1 t =
      IGBlueprint.Lib.N81_2Fin.initial e.η t := by
    unfold IGBlueprint.Lib.N81_2Fin.initial
    rw [image_congr fun u hu => hζ u (mem_Iic.1 hu)]
  rw [← h1, ← IGBlueprint.Lib.N81_2Fin.range_run, ← range_comp]
  rfl

/-- A generated ray is at a point other than `0` somewhere below each level. -/
theorem exists_ne_zero {e : PlaneRay} {t : ℝ} (he : e.geometricTo t) :
    ∃ r ≤ t, e.η r ≠ 0 := by
  have htd : t + 0 ≤ t := (add_zero t).le
  have h := IGBlueprint.Lib.N81_2Fin.clocked_shifted e he t 0 htd
  obtain ⟨q, hq⟩ := exists_rat_lt t
  obtain ⟨⟨r, hr, h0⟩, -⟩ := h.2 q hq
  have hrt : (r : ℝ) ≤ t := hr.trans hq.le
  refine ⟨r, hrt, ?_⟩
  rwa [IGBlueprint.Lib.N81_2Fin.shifted_apply e he htd hrt, add_zero] at h0

/-- **An initial part of a generated stub which is itself a stub is that of the same ray.** -/
theorem prefix_ray {e e' : PlaneRay} {t t' : ℝ} (he : e.geometricTo t) (he' : e'.geometricTo t')
    (hg : e.generated) (h : (e'.prefixTo t').Prefix (e.prefixTo t)) :
    e'.prefixTo t' = e.prefixTo t' ∧ ∀ u ≤ t', e'.η u = e.η u := by
  set F : ℝ → Sph := fun x => if x ≤ 0 then pt 0 else pt (e.η (t + Real.log x)) with hFdef
  have hc : e.prefixTo t = Curve.ofFun F := rfl
  have htd : t + 0 ≤ t := (add_zero t).le
  set ζ := IGBlueprint.Lib.N81_2Fin.shifted e t he t 0 htd with hζdef
  have hζ : ∀ u ≤ t, ζ.1 u = e.η u := by
    intro u hu
    rw [hζdef, IGBlueprint.Lib.N81_2Fin.shifted_apply e he htd hu, add_zero]
  have hF : ContinuousOn F unitInterval := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 : unitInterval.domRestrict F =
        fun u : unitInterval => pt (IGBlueprint.Lib.N81_2Fin.run ζ.1 t u) := by
      funext u
      show F u = pt (IGBlueprint.Lib.N81_2Fin.run ζ.1 t u)
      unfold IGBlueprint.Lib.N81_2Fin.run
      rcases u.2.1.eq_or_lt with h0 | h0
      · rw [if_pos h0.symm, hFdef]
        simp only [if_pos h0.symm.le]
      · rw [if_neg h0.ne', hFdef]
        simp only [if_neg (not_le.2 h0)]
        rw [hζ _ (by have := Real.log_nonpos h0.le u.2.2; linarith)]
    rw [h1]
    exact OnePoint.continuous_coe.comp
      (IGBlueprint.Lib.N81_2Fin.continuous_run ζ.1.continuous ζ.2 t)
  obtain ⟨w, hw, hpw⟩ := h
  -- the initial part is not the constant curve
  have hw0 : 0 < w := by
    rcases hw.1.eq_or_lt with h0 | h0
    swap
    · exact h0
    exfalso
    have h1 : (e'.prefixTo t').trace = (e.prefixTo t).run '' Icc 0 0 := by
      rw [← hpw, ← h0]
      exact IGBlueprint.Lib.N15_1.trace_part _ le_rfl le_rfl zero_le_one
    rw [Icc_self, image_singleton, trace_prefixTo he'] at h1
    obtain ⟨r, hr, hne⟩ := exists_ne_zero he'
    have h2 : pt (e'.η r) = (e.prefixTo t).run 0 := by
      have : pt (e'.η r) ∈ ({(e.prefixTo t).run 0} : Set Sph) :=
        h1 ▸ mem_image_of_mem pt (mem_insert_of_mem _ (mem_image_of_mem _ (mem_Iic.2 hr)))
      exact this
    have h3 : pt 0 = (e.prefixTo t).run 0 := by
      have : (pt 0 : Sph) ∈ ({(e.prefixTo t).run 0} : Set Sph) :=
        h1 ▸ mem_image_of_mem pt (mem_insert _ _)
      exact this
    exact hne (OnePoint.coe_injective (h2.trans h3.symm))
  -- so it is the stub of `e` at an earlier level
  obtain ⟨s, hs⟩ : ∃ s : ℝ, (e.prefixTo t).part 0 w = e.prefixTo s := by
    set P : RawCurve := IGBlueprint.Lib.N5_2.rawOf F with hPdef
    have hP : ∀ u : unitInterval, P u = F u := fun u => IGBlueprint.Lib.N1_2.ofFun_spec hF u
    obtain ⟨r, hr, hne⟩ := exists_ne_zero he
    set U1 : unitInterval := ⟨Real.exp (r - t), (Real.exp_pos _).le,
      Real.exp_le_one_iff.2 (by linarith)⟩ with hU1
    have hPne : P U1 ≠ P 0 := by
      rw [hP, hP]
      have h1 : F U1 = pt (e.η r) := by
        show (if Real.exp (r - t) ≤ 0 then pt 0 else pt (e.η (t + Real.log (Real.exp (r - t))))) = _
        rw [if_neg (Real.exp_pos _).not_ge, Real.log_exp]
        congr 2
        ring
      have h2 : F ((0 : unitInterval) : ℝ) = pt 0 := if_pos le_rfl
      rw [h1, h2]
      exact fun hh => hne (OnePoint.coe_injective hh)
    have hL : 0 < Curve.clock P 1 := IGBlueprint.Lib.N5_2.clock_pos_of_ne P hPne
    have h0 : IGBlueprint.Lib.N4_3Rep.Phi P 0 = 0 := IGBlueprint.Lib.N4_3Rep.Phi_zero P hL
    have h1 : IGBlueprint.Lib.N4_3Rep.Phi P 1 = 1 := IGBlueprint.Lib.N4_3Rep.Phi_one P hL
    have hsurj : (⟨w, hw⟩ : unitInterval) ∈ range (IGBlueprint.Lib.N4_3Rep.Phi P) := by
      refine intermediate_value_univ (0 : unitInterval) 1 (IGBlueprint.Lib.N4_3Rep.Phi_continuous P) ?_
      rw [h0, h1]
      exact ⟨hw.1, hw.2⟩
    obtain ⟨U, hU⟩ := hsurj
    have hU0 : 0 < (U : ℝ) := by
      rcases U.2.1.eq_or_lt with h | h
      swap
      · exact h
      exfalso
      have : U = 0 := Subtype.ext h.symm
      rw [this, h0] at hU
      exact hw0.ne (congrArg Subtype.val hU)
    refine ⟨t + Real.log U, ?_⟩
    have hPhi : (IGBlueprint.Lib.N4_3Rep.Phi P U : ℝ) = w := congrArg Subtype.val hU
    rw [hc, ← hPhi, IGBlueprint.Lib.N1_1J.part0_Phi hF hL U (hPhi ▸ hw0)]
    show Curve.ofFun (fun x => F (U * x)) =
      Curve.ofFun fun x => if x ≤ 0 then pt 0 else pt (e.η (t + Real.log U + Real.log x))
    congr 1
    funext x
    by_cases hx : x ≤ 0
    · have hUx : (U : ℝ) * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hU0.le hx
      rw [if_pos hx]
      exact if_pos hUx
    · have hx' : 0 < x := lt_of_not_ge hx
      rw [if_neg hx]
      show (if (U : ℝ) * x ≤ 0 then pt 0 else pt (e.η (t + Real.log ((U : ℝ) * x)))) = _
      rw [if_neg (mul_pos hU0 hx').not_ge, Real.log_mul hU0.ne' hx'.ne', add_assoc]
  have heq : e'.prefixTo t' = e.prefixTo s := by rw [← hpw, hs]
  -- the levels agree
  have hes : e.geometricTo s := hg s
  have hst : t' = s := by
    have h1 : pt '' IGBlueprint.Lib.N81_2Fin.initial e'.η t' =
        pt '' IGBlueprint.Lib.N81_2Fin.initial e.η s := by
      rw [← trace_prefixTo he', ← trace_prefixTo hes, heq]
    have h2 : IGBlueprint.Lib.N81_2Fin.initial e'.η t' = IGBlueprint.Lib.N81_2Fin.initial e.η s :=
      image_injective.2 OnePoint.coe_injective h1
    have a1 := (he'.2.2.2 t' le_rfl).2.1.1
    have a2 := (hes.2.2.2 s le_rfl).2.1.1
    change reciprocalDisk (IGBlueprint.Lib.N81_2Fin.initial e'.η t') t' _ at a1
    change reciprocalDisk (IGBlueprint.Lib.N81_2Fin.initial e.η s) s _ at a2
    rw [h2] at a1
    exact IGBlueprint.Lib.N26_1.reciprocalDisk_time_unique (mem_insert 0 _) a1 a2
  subst hst
  refine ⟨heq, fun u hu => ?_⟩
  have htd' : t' + 0 ≤ t' := (add_zero t').le
  set a := IGBlueprint.Lib.N81_2Fin.shifted e' t' he' t' 0 htd' with hadef
  set b := IGBlueprint.Lib.N81_2Fin.shifted e t' hes t' 0 htd' with hbdef
  have ha : ∀ u ≤ t', a.1 u = e'.η u := by
    intro u hu
    rw [hadef, IGBlueprint.Lib.N81_2Fin.shifted_apply e' he' htd' hu, add_zero]
  have hb : ∀ u ≤ t', b.1 u = e.η u := by
    intro u hu
    rw [hbdef, IGBlueprint.Lib.N81_2Fin.shifted_apply e hes htd' hu, add_zero]
  have hab : Curve.ofRaw (IGBlueprint.Lib.N81_2Fin.raw t' a) =
      Curve.ofRaw (IGBlueprint.Lib.N81_2Fin.raw t' b) := by
    have h1 := IGBlueprint.Lib.N81_2Fin.cut_eq t' e' a.1 a.2 ha
    have h2 := IGBlueprint.Lib.N81_2Fin.cut_eq t' e b.1 b.2 hb
    unfold IGBlueprint.Lib.N81_2Fin.cut at h1 h2
    rw [dif_pos a.2] at h1
    rw [dif_pos b.2] at h2
    exact h1.trans (heq.trans h2.symm)
  have h := IGBlueprint.Lib.N81_2Fin.eq_of_curve_eq
    (IGBlueprint.Lib.N81_2Fin.clocked_shifted e' he' t' 0 htd')
    (IGBlueprint.Lib.N81_2Fin.clocked_shifted e hes t' 0 htd') hab
  rw [← ha u hu, ← hb u hu]
  exact congrArg (fun z : IGBlueprint.Lib.N81_2Fin.From0 => z.1 u) h

end IGBlueprint.Root80_5

#print axioms IGBlueprint.Root80_5.measurable_prefixRel
#print axioms IGBlueprint.Root80_5.trace_prefixTo
#print axioms IGBlueprint.Root80_5.exists_ne_zero
#print axioms IGBlueprint.Root80_5.prefix_ray

end Stubs
