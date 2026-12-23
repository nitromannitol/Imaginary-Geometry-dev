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
import IGBlueprint.Lib.N4_6Transfer
import IGBlueprint.Lib.N4_5ZQ
import IGBlueprint.Lib.N21_2PlaneCode
import IGBlueprint.Lib.N36_3Order
import Mathlib.Probability.Kernel.Representation
import Mathlib.Probability.Kernel.CondDistrib
import IGBlueprint.Lib.CurveRepMeasurable
import IGBlueprint.Lib.N21_2FinOut
import LQGMetric.Field.StandardBorelDistOn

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














/-! # Root of the piece `ExitField` of node 80.5 (writer x3)

Everything above this line is a copy of `board2/x2/BlockQ2.lean` behind some extra imports.
`ExitField` is word for word the statement of `tasks/80.5/RootDomination.lean`.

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


/-! # The piece `RayLift` (writer x3)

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

/-- The slopes of the cuts converge and the limit has the law `ζ`: the first two clauses of
`gaussianSteps`. Nothing below the entrance law reads more of the Gaussian steps than this. -/
def SlopeLimit (p : PairParameters) (ζ : Measure ℝ) (R : Measure (ℕ → AnnularCut)) : Prop :=
  (∀ᵐ I ∂R, Tendsto (fun n => (I n).slope p) atTop
      (𝓝 (limUnder atTop (fun n => (I n).slope p)))) ∧
    R.map (fun I => limUnder atTop (fun n => (I n).slope p)) = ζ

/-- PIECE `FieldExtend`. The field of the history lives on the domain without the origin and carries the
singularity `c * log (1 / ‖z‖)`. With `c * log ‖z‖` added it is the restriction of a free field on the
whole domain with a harmonic mean. (Without that term the statement is false for `c ≠ 0`.) -/
def FieldExtend (p : PairParameters) : Prop :=
  ∀ M : OuterObservation, M.good → M.matched p → ∀ (s : ℕ → ℝ) (μ : ℕ → Measure AnnularCut),
    selectedTransitions p M s μ → ∀ R : Measure (markedHistory M), unselectedEntrance p M s μ R →
    ∀ ζ : Measure ℝ, SlopeLimit p ζ (R.map Prod.fst) →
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
    ∀ ζ : Measure ℝ, SlopeLimit p ζ (R.map Prod.fst) →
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
    ∀ ζ : Measure ℝ, SlopeLimit p ζ (R.map Prod.fst) →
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
  have h1 := hF M hM hm s μ hs R hR ζ ⟨hζ.1, hζ.2.1⟩ L hL hRL hfib
  have h2 := hE M hM hm s μ hs R hR ζ ⟨hζ.1, hζ.2.1⟩ L hL hRL hfib
  have h3 := hD M hM hm s μ hs R hR ζ ⟨hζ.1, hζ.2.1⟩ L hL hRL hfib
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

/-! ## Block Q: the lines in the strip (igx-s4). Paper: board2/s4/q-lines.md -/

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


end Levels


set_option autoImplicit false

noncomputable section

namespace IGBlueprint.Root80_5

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

/-! ### The words -/

/-- Given the whole tail of cuts from `n + 1` on, the cut `n` and the field off the cut `n + 1` are
the growth of a field with the law of the cut `n + 1`, and that field. -/
def TailCoupled (p : PairParameters) (M : OuterObservation) (s : ℕ → ℝ)
    (R : Measure (markedHistory M)) : Prop :=
  ∀ n, Conditional R (fun x => fun k => x.1 (n + 1 + k)) (fun x => (x.1 n, x.2))
    (fun T Q => HasLawOn Q (fun y => (y.1, restrictField (T 0).window y.2))
      (((T 0).gaussian p).map (fun h => ((T 0).unselectedGrowth p (s n) h, h))))

/-- PIECE `ChainCoupling`: from an entrance law whose slopes have Gaussian steps, one gets an
entrance law of the same data, with a slope limit again, that is coupled along its whole tail. -/
def ChainCoupling (p : PairParameters) : Prop :=
  ∀ M : OuterObservation, M.good → M.matched p → ∀ (s : ℕ → ℝ) (μ : ℕ → Measure AnnularCut),
    selectedTransitions p M s μ → ∀ R₀ : Measure (markedHistory M), unselectedEntrance p M s μ R₀ →
    ∀ ζ₀ : Measure ℝ, gaussianSteps p s ζ₀ (R₀.map Prod.fst) →
    ∃ R : Measure (markedHistory M), unselectedEntrance p M s μ R ∧
      (∃ ζ : Measure ℝ, SlopeLimit p ζ (R.map Prod.fst)) ∧
      (∀ n, Conditional R (fun x => fun k => x.1 (n + k)) id
        (fun T Q => HasLawOn Q (fun x => restrictField (T 0).window x.2) ((T 0).gaussian p))) ∧
      (∀ i n, i < n → Given R (fun x => fun k => x.1 (n + k)) (fun x => x.1 i)
        (fun T => (T 0).growthLaw p (s i))) ∧
      TailCoupled p M s R

/-- PIECE `EdgeAngleBorel`, the words of node 80.4. -/
def EdgeAngleBorel : Prop :=
  ∀ μ : Measure AnnularCut, IsFiniteMeasure μ → (∀ᵐ I ∂μ, I.marked) →
    ∃ θ : AnnularCut × ℝ → ℝ, Measurable θ ∧ ∀ᵐ I ∂μ, ∀ y, θ (I, y) = I.edgeAngle y


/-! ### Measurability of the cut's coordinates and of the slope (as in node 80.4) -/

theorem xc_cut_tuple : Measurable
    (fun I : AnnularCut => (I.outer, I.stub, I.time, I.modulus, I.driver, I.force)) :=
  comap_measurable _

theorem xc_cut_modulus : Measurable (fun I : AnnularCut => I.modulus) :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp xc_cut_tuple)))

theorem xc_cut_driver : Measurable (fun I : AnnularCut => I.driver) :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_snd.comp xc_cut_tuple))))

theorem xc_cut_force : Measurable (fun I : AnnularCut => I.force) :=
  measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_snd.comp xc_cut_tuple))))

theorem xc_stepSum (l : List (ℝ × ℝ)) :
    Measurable (fun x : ℝ => (l.map fun m => if m.1 ≤ x then m.2 else 0).sum) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (Measurable.ite measurableSet_Ici measurable_const measurable_const).add ih

theorem xc_slope_aemeasurable (hEdge : EdgeAngleBorel) (p : PairParameters) (M : OuterObservation)
    (lam' : Measure AnnularCut) [IsFiniteMeasure lam'] (h : ∀ᵐ I ∂lam', I.marked ∧ I.outer = M) :
    AEMeasurable (fun I : AnnularCut => I.slope p) lam' := by
  obtain ⟨θ, hθm, hθ⟩ := hEdge lam' inferInstance (h.mono fun I hI => hI.1)
  have hfl : Measurable (fun a : AnnularCut × ℝ => ((⌊a.2/fullTurn⌋ : ℤ) : ℝ)) :=
    (measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp
      (Int.measurable_floor.comp (measurable_snd.div_const _))
  have hy' : Measurable (fun a : AnnularCut × ℝ => a.2 - fullTurn*((⌊a.2/fullTurn⌋ : ℤ) : ℝ)) :=
    measurable_snd.sub (measurable_const.mul hfl)
  let gR : AnnularCut × ℝ → ℝ := fun a =>
    (if a.2 - fullTurn*((⌊a.2/fullTurn⌋ : ℤ) : ℝ) ∈ Ioo 0 fullTurn then
      (M.boundary).value (θ (a.1, a.2 - fullTurn*((⌊a.2/fullTurn⌋ : ℤ) : ℝ))) else 0)
      - ((⌊a.2/fullTurn⌋ : ℤ) : ℝ)*p.r + AnnularCut.γ p*a.2
  have hgR : Measurable gR := by
    refine ((Measurable.ite (hy' measurableSet_Ioo) ?_ measurable_const).sub
      (hfl.mul_const _)).add (measurable_const.mul measurable_snd)
    exact (xc_stepSum M.jumps).comp (hθm.comp (measurable_fst.prodMk hy'))
  have hfl2 : Measurable (fun a : AnnularCut × ℝ => ((⌊(a.2-a.1.driver)/fullTurn⌋ : ℤ) : ℝ)) :=
    (measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp (Int.measurable_floor.comp
      ((measurable_snd.sub (xc_cut_driver.comp measurable_fst)).div_const _))
  let gL : AnnularCut × ℝ → ℝ := fun a =>
    (-π*chi p.q/2) + (if a.2 - fullTurn*((⌊(a.2-a.1.driver)/fullTurn⌋ : ℤ) : ℝ) < a.1.force
      then -lam p.q else lam p.q-p.r) - ((⌊(a.2-a.1.driver)/fullTurn⌋ : ℤ) : ℝ)*p.r + AnnularCut.γ p*a.2
  have hgL : Measurable gL := by
    refine ((measurable_const.add (Measurable.ite ?_ measurable_const measurable_const)).sub
      (hfl2.mul_const _)).add (measurable_const.mul measurable_snd)
    exact measurableSet_lt (measurable_snd.sub (measurable_const.mul hfl2))
      (xc_cut_force.comp measurable_fst)
  have hint : ∀ g : AnnularCut × ℝ → ℝ, Measurable g →
      Measurable (fun I : AnnularCut => AnnularCut.bankMean (fun y => g (I, y))) := by
    intro g hg
    have h2 : (0:ℝ) ≤ fullTurn := by
      unfold fullTurn; positivity
    simp only [AnnularCut.bankMean, intervalIntegral.integral_of_le h2]
    exact (hg.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioc (0:ℝ) fullTurn))).measurable.div_const _
  refine ⟨fun I => (AnnularCut.bankMean (fun y => gL (I, y)) - AnnularCut.bankMean (fun y => gR (I, y)))/I.modulus,
    ((hint gL hgL).sub (hint gR hgR)).div xc_cut_modulus, ?_⟩
  filter_upwards [h, hθ] with I hI hIθ
  have eL : (fun y => AnnularCut.leftHeight p I y+AnnularCut.γ p*y) = fun y => gL (I, y) := rfl
  have eR : (fun y => AnnularCut.rightHeight p I y+AnnularCut.γ p*y) = fun y => gR (I, y) := by
    funext y
    simp only [AnnularCut.rightHeight, AnnularCut.rightBank, gR, hIθ, hI.2]
  unfold AnnularCut.slope
  rw [eL, eR]

instance xc_stdCut : StandardBorelSpace AnnularCut := cut_standard

instance xc_stdFld (U : Window) : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn _

/-! ### Laws of fibres -/

theorem xc_ae_map_fibre {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] (ζ : Measure ℝ)
    (L : Kernel ℝ Ω) {F : Ω → α} (hF : Measurable F) {P : α → Prop}
    (h : ∀ᵐ a ∂(ζ.bind L).map F, P a) : ∀ᵐ c ∂ζ, ∀ᵐ a ∂(L c).map F, P a := by
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  rw [Measure.map_apply hF hNm, Measure.bind_apply (hF hNm) L.measurable.aemeasurable,
    lintegral_eq_zero_iff (L.measurable_coe (hF hNm))] at hN0
  filter_upwards [hN0] with c hc
  rw [ae_iff]
  refine measure_mono_null hN ?_
  rw [Measure.map_apply hF hNm]
  exact hc

theorem xc_bind_fibre {Ω : Type*} [MeasurableSpace Ω] (ζ : Measure ℝ) (L : Kernel ℝ Ω)
    {c0 : Ω → ℝ} (hc : ∀ᵐ c ∂ζ, ∀ᵐ x ∂L c, c0 x = c) (hc0 : Measurable c0)
    {f : Ω → ℝ≥0∞} (hf : Measurable f) {C : Set ℝ} (hC : MeasurableSet C) :
    ∫⁻ x, (c0 ⁻¹' C).indicator f x ∂ζ.bind L = ∫⁻ c in C, ∫⁻ x, f x ∂L c ∂ζ := by
  rw [Measure.lintegral_bind L.measurable.aemeasurable (hf.indicator (hc0 hC)).aemeasurable,
    ← lintegral_indicator hC]
  refine lintegral_congr_ae ?_
  filter_upwards [hc] with c h
  by_cases hcC : c ∈ C
  · rw [indicator_of_mem hcC]
    refine lintegral_congr_ae ?_
    filter_upwards [h] with x hx
    exact indicator_of_mem (s := c0 ⁻¹' C)
      (show x ∈ c0 ⁻¹' C by rw [mem_preimage, hx]; exact hcC) f
  · rw [indicator_of_notMem hcC]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [h] with x hx
    have h' : x ∉ c0 ⁻¹' C := fun h'' => hcC (by rw [← hx]; exact h'')
    show (c0 ⁻¹' C).indicator f x = 0
    exact indicator_of_notMem h' f

theorem xc_bind_fibre_set {Ω : Type*} [MeasurableSpace Ω] (ζ : Measure ℝ) (L : Kernel ℝ Ω)
    {c0 : Ω → ℝ} (hc : ∀ᵐ c ∂ζ, ∀ᵐ x ∂L c, c0 x = c) (hc0 : Measurable c0)
    {S : Set Ω} (hS : MeasurableSet S) {C : Set ℝ} (hC : MeasurableSet C) :
    (ζ.bind L) (c0 ⁻¹' C ∩ S) = ∫⁻ c in C, L c S ∂ζ := by
  have h := xc_bind_fibre ζ L hc hc0 (f := S.indicator 1) (measurable_one.indicator hS) hC
  rw [indicator_indicator, lintegral_indicator_one ((hc0 hC).inter hS)] at h
  simp only [lintegral_indicator_one hS] at h
  exact h

theorem xc_countable_pi (α : Type*) [MeasurableSpace α] [MeasurableSpace.CountablyGenerated α] :
    ∃ C : Set (Set α), C.Countable ∧ IsPiSystem C ∧
      ‹MeasurableSpace α› = MeasurableSpace.generateFrom C ∧ univ ∈ C ∧
      ∀ s ∈ C, MeasurableSet s := by
  set G := MeasurableSpace.countableGeneratingSet α with hG
  set C := sInter '' {t : Set (Set α) | t.Finite ∧ t ⊆ G} with hC
  have hmeas : ∀ s ∈ C, MeasurableSet s := by
    rintro _ ⟨t, ⟨ht, htG⟩, rfl⟩
    exact ht.measurableSet_sInter fun s hs =>
      MeasurableSpace.measurableSet_countableGeneratingSet (htG hs)
  refine ⟨C, ?_, ?_, ?_, ⟨∅, ⟨finite_empty, empty_subset _⟩, sInter_empty⟩, hmeas⟩
  · exact (countable_setOf_finite_subset
      (MeasurableSpace.countable_countableGeneratingSet (α := α))).image _
  · rintro _ ⟨t1, ⟨h1, h1G⟩, rfl⟩ _ ⟨t2, ⟨h2, h2G⟩, rfl⟩ -
    exact ⟨t1 ∪ t2, ⟨h1.union h2, union_subset h1G h2G⟩, sInter_union _ _⟩
  · refine le_antisymm ?_ (MeasurableSpace.generateFrom_le hmeas)
    conv_lhs => rw [← MeasurableSpace.generateFrom_countableGeneratingSet (α := α)]
    refine MeasurableSpace.generateFrom_mono fun s hs => ?_
    exact ⟨{s}, ⟨finite_singleton s, singleton_subset_iff.2 hs⟩, sInter_singleton s⟩

theorem xc_ae_kernel_eq {α : Type*} [MeasurableSpace α] (ζ : Measure ℝ) [SigmaFinite ζ]
    (κ η : Kernel ℝ α) [IsMarkovKernel κ] [IsFiniteKernel η] (C : Set (Set α)) (hCc : C.Countable)
    (hCp : IsPiSystem C) (hCg : ‹MeasurableSpace α› = MeasurableSpace.generateFrom C)
    (hCu : univ ∈ C) (hCm : ∀ s ∈ C, MeasurableSet s)
    (h : ∀ A ∈ C, ∀ D : Set ℝ, MeasurableSet D → ∫⁻ c in D, κ c A ∂ζ = ∫⁻ c in D, η c A ∂ζ) :
    ∀ᵐ c ∂ζ, κ c = η c := by
  have h1 : ∀ᵐ c ∂ζ, ∀ A ∈ C, κ c A = η c A := by
    refine (ae_ball_iff hCc).2 fun A hA => ?_
    exact ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (κ.measurable_coe (hCm A hA))
      (η.measurable_coe (hCm A hA)) fun D hD _ => h A hA D hD
  filter_upwards [h1] with c hc
  exact ext_of_generate_finite C hCg hCp hc (hc univ hCu)

/-! ### Conditional laws in fibres and along a coarser variable -/

theorem xc_given_rect {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Ω} {F : Ω → X} {G : Ω → Y} {K : X → Measure Y} (h : Given P F G K)
    (hF : Measurable F) {A : Set X} {B : Set Y} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    P {ω | F ω ∈ A ∧ G ω ∈ B} = ∫⁻ a in A, K a B ∂P.map F := by
  have hK : AEMeasurable (fun a => K a B) ((P.restrict (F ⁻¹' A)).map F) := by
    rw [← Measure.restrict_map hF hA]
    exact ((Measure.measurable_coe hB).comp_aemeasurable h.2.2.1).restrict
  rw [h.2.2.2.2 A B hA hB, Measure.restrict_map hF hA, lintegral_map' hK hF.aemeasurable]

theorem xc_given_congr {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Ω} {F : Ω → X} {G : Ω → Y} {K K' : X → Measure Y} (h : Given P F G K)
    (hK : ∀ᵐ a ∂P.map F, K' a = K a) : Given P F G K' := by
  refine ⟨h.1, h.2.1, h.2.2.1.congr (Filter.EventuallyEq.symm hK), ?_, fun A B hA hB => ?_⟩
  · filter_upwards [h.2.2.2.1, hK] with a h1 h2
    rw [h2]; exact h1
  · rw [h.2.2.2.2 A B hA hB]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [ae_of_ae_map h.1 hK] with ω hω
    rw [hω]

theorem xc_given_fibre {Ω α β : Type} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace.CountablyGenerated α] [MeasurableSpace β]
    [MeasurableSpace.CountablyGenerated β] [Nonempty β]
    (ζ : Measure ℝ) [SigmaFinite ζ] (L : Kernel ℝ Ω) [IsMarkovKernel L] {F : Ω → α} {G : Ω → β}
    (hF : Measurable F) (hG : Measurable G) {φ : α → ℝ} (hφ : Measurable φ)
    (hfib : ∀ᵐ c ∂ζ, ∀ᵐ x ∂L c, φ (F x) = c)
    {K : α → Measure β} (h : Given (ζ.bind L) F G K) :
    ∃ K' : Kernel α β, IsMarkovKernel K' ∧ (∀ᵐ a ∂(ζ.bind L).map F, K' a = K a) ∧
      ∀ᵐ c ∂ζ, Given (L c) F G K' := by
  set b0 : β := Classical.arbitrary β
  set K1 := h.2.2.1.mk K with hK1
  have hK1m : Measurable K1 := h.2.2.1.measurable_mk
  set K2 : α → Measure β := fun a => if K1 a univ = 1 then K1 a else Measure.dirac b0 with hK2
  have hK2m : Measurable K2 := Measurable.ite
    (measurableSet_eq_fun ((Measure.measurable_coe MeasurableSet.univ).comp hK1m) measurable_const)
    hK1m measurable_const
  let K' : Kernel α β := ⟨K2, hK2m⟩
  have hM : IsMarkovKernel K' := by
    refine ⟨fun a => ⟨?_⟩⟩
    show K2 a univ = 1
    simp only [hK2]
    split
    · assumption
    · exact measure_univ
  have hae : ∀ᵐ a ∂(ζ.bind L).map F, K' a = K a := by
    filter_upwards [h.2.2.1.ae_eq_mk, h.2.2.2.1] with a h1 h2
    have e : K1 a = K a := h1.symm
    show K2 a = K a
    simp only [hK2, e, h2.measure_univ, if_true]
  have hg : Given (ζ.bind L) F G K' := xc_given_congr h hae
  refine ⟨K', hM, hae, ?_⟩
  obtain ⟨Cα, hac, hap, hag, hau, ham⟩ := xc_countable_pi α
  obtain ⟨Cβ, hbc, hbp, hbg, hbu, hbm⟩ := xc_countable_pi β
  have hFG : Measurable (fun x => (F x, G x)) := hF.prodMk hG
  set κ : Kernel ℝ (α × β) := L.map (fun x => (F x, G x)) with hκ
  set η : Kernel ℝ (α × β) := (L.map F) ⊗ₖ (Kernel.prodMkLeft ℝ K') with hη
  have : IsMarkovKernel κ := Kernel.IsMarkovKernel.map L hFG
  have : IsMarkovKernel (L.map F) := Kernel.IsMarkovKernel.map L hF
  have key : ∀ᵐ c ∂ζ, κ c = η c := by
    refine xc_ae_kernel_eq ζ κ η (image2 (· ×ˢ ·) Cα Cβ) (hac.image2 hbc _) (hap.prod hbp) ?_
      ⟨univ, hau, univ, hbu, univ_prod_univ⟩ ?_ ?_
    · exact (generateFrom_eq_prod hag.symm hbg.symm ⟨fun _ => univ, fun _ => hau, iUnion_const _⟩
        ⟨fun _ => univ, fun _ => hbu, iUnion_const _⟩).symm
    · rintro _ ⟨A, hA, B, hB, rfl⟩
      exact (ham A hA).prod (hbm B hB)
    · rintro _ ⟨A, hA, B, hB, rfl⟩ D hD
      have hA' := ham A hA
      have hB' := hbm B hB
      have hS : MeasurableSet (F ⁻¹' A ∩ G ⁻¹' B) := (hF hA').inter (hG hB')
      have hKm : Measurable (fun x => K' (F x) B) := (K'.measurable_coe hB').comp hF
      have l1 : ∫⁻ c in D, κ c (A ×ˢ B) ∂ζ = (ζ.bind L) ((φ ∘ F) ⁻¹' D ∩ (F ⁻¹' A ∩ G ⁻¹' B)) := by
        rw [xc_bind_fibre_set ζ L (c0 := φ ∘ F) hfib (hφ.comp hF) hS hD]
        refine lintegral_congr fun c => ?_
        rw [hκ, Kernel.map_apply' _ hFG _ (hA'.prod hB')]
        rfl
      have e2 : (φ ∘ F) ⁻¹' D ∩ (F ⁻¹' A ∩ G ⁻¹' B)
          = {ω | F ω ∈ A ∩ φ ⁻¹' D ∧ G ω ∈ B} := by
        ext x
        simp only [mem_inter_iff, mem_preimage, Function.comp, mem_setOf_eq]
        tauto
      have e3 : F ⁻¹' (A ∩ φ ⁻¹' D) = (φ ∘ F) ⁻¹' D ∩ F ⁻¹' A := by
        rw [preimage_inter, inter_comm]; rfl
      rw [l1, e2, hg.2.2.2.2 _ _ (hA'.inter (hφ hD)) hB',
        ← lintegral_indicator (hF (hA'.inter (hφ hD))), e3, ← indicator_indicator,
        xc_bind_fibre ζ L (c0 := φ ∘ F) hfib (hφ.comp hF) (hKm.indicator (hF hA')) hD]
      refine lintegral_congr fun c => ?_
      rw [hη, Kernel.compProd_apply_prod hA' hB', lintegral_indicator (hF hA'),
        Kernel.map_apply _ hF, setLIntegral_map hA' (by exact K'.measurable_coe hB') hF]
      rfl
  filter_upwards [key] with c hc
  refine ⟨hF.aemeasurable, hG.aemeasurable, hK2m.aemeasurable,
    ae_of_all _ (fun a => hM.isProbabilityMeasure a), fun A B hA hB => ?_⟩
  have h1 : κ c (A ×ˢ B) = η c (A ×ˢ B) := by rw [hc]
  rw [hκ, hη, Kernel.map_apply' _ hFG _ (hA.prod hB), Kernel.compProd_apply_prod hA hB,
    Kernel.map_apply _ hF, setLIntegral_map hA (by exact K'.measurable_coe hB) hF] at h1
  exact h1

theorem xc_cond_fibre {Ω α β : Type} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace.CountablyGenerated α] [MeasurableSpace β]
    [MeasurableSpace.CountablyGenerated β] [Nonempty β]
    (ζ : Measure ℝ) [SigmaFinite ζ] (L : Kernel ℝ Ω) [IsMarkovKernel L] {F : Ω → α} {G : Ω → β}
    (hF : Measurable F) (hG : Measurable G) {φ : α → ℝ} (hφ : Measurable φ)
    (hfib : ∀ᵐ c ∂ζ, ∀ᵐ x ∂L c, φ (F x) = c)
    {Q : α → Measure β → Prop} (h : Conditional (ζ.bind L) F G Q) :
    ∀ᵐ c ∂ζ, Conditional (L c) F G Q := by
  obtain ⟨K, hK, hQ⟩ := h
  obtain ⟨K', -, hae, hg⟩ := xc_given_fibre ζ L hF hG hφ hfib hK
  have h2 : ∀ᵐ a ∂(ζ.bind L).map F, Q a (K' a) := by
    filter_upwards [hQ, hae] with a h1 h2
    rw [h2]; exact h1
  filter_upwards [hg, xc_ae_map_fibre ζ L hF h2] with c h1 h3
  exact ⟨K', h1, h3⟩

theorem xc_given_tower {Ω τ α β : Type} [MeasurableSpace Ω] [MeasurableSpace τ]
    [StandardBorelSpace τ] [Nonempty τ] [MeasurableSpace α] [StandardBorelSpace α]
    [MeasurableSpace β] (P : Measure Ω) [IsFiniteMeasure P] {T : Ω → τ} {G : Ω → β}
    (hT : Measurable T) (hG : Measurable G) {e : τ → α} (he : Measurable e)
    (K : Kernel τ β) [IsMarkovKernel K] (hK : Given P T G K) {P' : τ → Prop}
    (hP' : ∀ᵐ t ∂P.map T, P' t) :
    ∃ K' : Kernel α β, Given P (fun ω => e (T ω)) G K' ∧
      ∀ᵐ a ∂P.map (fun ω => e (T ω)), ∃ σ : Measure τ, IsProbabilityMeasure σ ∧
        K' a = σ.bind K ∧ ∀ᵐ t ∂σ, e t = a ∧ P' t := by
  have hE : Measurable (fun ω => e (T ω)) := he.comp hT
  set E : Ω → α := fun ω => e (T ω) with hEdef
  set κ := condDistrib T E P with hκ
  have hcp : P.map E ⊗ₘ κ = P.map (fun ω => (E ω, T ω)) :=
    compProd_map_condDistrib hE.aemeasurable hT.aemeasurable
  have hET : Measurable (fun ω => (E ω, T ω)) := hE.prodMk hT
  refine ⟨K ∘ₖ κ, ⟨hE.aemeasurable, hG.aemeasurable, (K ∘ₖ κ).measurable.aemeasurable,
    ae_of_all _ (fun a => inferInstance), fun A B hA hB => ?_⟩, ?_⟩
  · have hKB : Measurable (fun t => K t B) := K.measurable_coe hB
    have h1 : P {ω | E ω ∈ A ∧ G ω ∈ B} = ∫⁻ ω in T ⁻¹' (e ⁻¹' A), K (T ω) B ∂P :=
      hK.2.2.2.2 (e ⁻¹' A) B (he hA) hB
    have h2 : ∫⁻ ω in E ⁻¹' A, (K ∘ₖ κ) (E ω) B ∂P = ∫⁻ a in A, (K ∘ₖ κ) a B ∂P.map E :=
      (setLIntegral_map hA ((K ∘ₖ κ).measurable_coe hB) hE).symm
    have h3 : ∫⁻ a in A, (K ∘ₖ κ) a B ∂P.map E = ∫⁻ a in A, ∫⁻ t in univ, K t B ∂κ a ∂P.map E := by
      refine lintegral_congr fun a => ?_
      rw [Measure.restrict_univ, Kernel.comp_apply' _ _ _ hB]
    have h4 : ∫⁻ z in A ×ˢ univ, K z.2 B ∂(P.map E ⊗ₘ κ)
        = ∫⁻ a in A, ∫⁻ t in univ, K t B ∂κ a ∂P.map E :=
      Measure.setLIntegral_compProd (hKB.comp measurable_snd) hA MeasurableSet.univ
    have h5 : ∫⁻ z in A ×ˢ univ, K z.2 B ∂(P.map E ⊗ₘ κ)
        = ∫⁻ ω in (fun ω => (E ω, T ω)) ⁻¹' (A ×ˢ univ), K (T ω) B ∂P := by
      rw [hcp]
      exact setLIntegral_map (hA.prod MeasurableSet.univ) (hKB.comp measurable_snd) hET
    have h6 : (fun ω => (E ω, T ω)) ⁻¹' (A ×ˢ univ) = T ⁻¹' (e ⁻¹' A) := by
      ext ω; simp [hEdef]
    rw [h1, h2, h3, ← h4, h5, h6]
  · obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hP')
    have hD : MeasurableSet {z : α × τ | e z.2 = z.1} :=
      measurableSet_eq_fun (he.comp measurable_snd) measurable_fst
    have hbad : MeasurableSet ({z : α × τ | e z.2 = z.1}ᶜ ∪ univ ×ˢ N) :=
      hD.compl.union (MeasurableSet.univ.prod hNm)
    have h0 : (P.map E ⊗ₘ κ) ({z : α × τ | e z.2 = z.1}ᶜ ∪ univ ×ˢ N) = 0 := by
      rw [hcp, Measure.map_apply hET hbad]
      refine measure_mono_null (t := T ⁻¹' N) (fun ω hω => ?_) ?_
      · rcases hω with h | h
        · exact absurd rfl h
        · exact h.2
      · rw [← Measure.map_apply hT hNm]; exact hN0
    have h1 : ∀ᵐ z ∂(P.map E ⊗ₘ κ), e z.2 = z.1 ∧ z.2 ∉ N := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with z hz
      refine ⟨not_not.1 fun h => hz (Or.inl h), fun h => hz (Or.inr ⟨trivial, h⟩)⟩
    filter_upwards [Measure.ae_ae_of_ae_compProd h1] with a ha
    refine ⟨κ a, inferInstance, Kernel.comp_apply _ _ _, ?_⟩
    filter_upwards [ha] with t ht
    exact ⟨ht.1, not_not.1 fun h => ht.2 (hN h)⟩

theorem xc_bind_map_const {τ β γ : Type} [MeasurableSpace τ] [MeasurableSpace β]
    [MeasurableSpace γ] (σ : Measure τ) [IsProbabilityMeasure σ] (K : Kernel τ β) {f : β → γ}
    (hf : Measurable f) {m : Measure γ} (h : ∀ᵐ t ∂σ, (K t).map f = m) : (σ.bind K).map f = m := by
  refine Measure.ext fun S hS => ?_
  rw [Measure.map_apply hf hS, Measure.bind_apply (hf hS) K.measurable.aemeasurable,
    lintegral_congr_ae (g := fun _ => m S), lintegral_const, measure_univ, mul_one]
  filter_upwards [h] with t ht
  rw [← ht, Measure.map_apply hf hS]

/-! ### Fibres along a measurable limit -/

theorem xc_exists_fibres {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    (R : Measure Ω) {c0 : Ω → ℝ} (hc : Measurable c0) [SigmaFinite (R.map c0)] :
    ∃ K : Kernel ℝ Ω, IsMarkovKernel K ∧ R = (R.map c0).bind K ∧
      ∀ᵐ c ∂R.map c0, ∀ᵐ x ∂K c, c0 x = c := by
  obtain ⟨w, hw0, hwm, hwi⟩ := exists_pos_lintegral_lt_of_sigmaFinite (R.map c0) one_ne_zero
  have hwm' : Measurable (fun c => (w c : ℝ≥0∞)) := hwm.coe_nnreal_ennreal
  have hpair : Measurable (fun x => (c0 x, x)) := hc.prodMk measurable_id
  set ρ : Measure (ℝ × Ω) := (R.withDensity fun x => (w (c0 x) : ℝ≥0∞)).map (fun x => (c0 x, x))
    with hρ
  have hfin : IsFiniteMeasure (R.withDensity fun x => (w (c0 x) : ℝ≥0∞)) := by
    refine isFiniteMeasure_withDensity ?_
    rw [lintegral_map hwm' hc] at hwi
    exact (hwi.trans ENNReal.one_lt_top).ne
  have : IsFiniteMeasure ρ := by rw [hρ]; infer_instance
  have hfst : ρ.fst = (R.map c0).withDensity (fun c => (w c : ℝ≥0∞)) := by
    refine Measure.ext fun S hS => ?_
    rw [Measure.fst_apply hS, hρ, Measure.map_apply hpair (measurable_fst hS),
      withDensity_apply _ hS]
    rw [withDensity_apply _ (show MeasurableSet ((fun x => (c0 x, x)) ⁻¹' (Prod.fst ⁻¹' S)) from
      hpair (measurable_fst hS)), setLIntegral_map hS hwm' hc]
    rfl
  set K := ρ.condKernel with hK
  have key : ∀ H : ℝ × Ω → ℝ≥0∞, Measurable H →
      ∫⁻ x, H (c0 x, x) ∂R = ∫⁻ c, ∫⁻ x, H (c, x) ∂K c ∂R.map c0 := by
    intro H hH
    set G : ℝ × Ω → ℝ≥0∞ := fun z => (w z.1 : ℝ≥0∞)⁻¹ * H z with hG
    have hGm : Measurable G := (hwm'.comp measurable_fst).inv.mul hH
    have hcancel : ∀ c : ℝ, (w c : ℝ≥0∞) * (w c : ℝ≥0∞)⁻¹ = 1 := fun c =>
      ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.2 (hw0 c).ne') ENNReal.coe_ne_top
    have l : ∫⁻ z, G z ∂ρ = ∫⁻ x, H (c0 x, x) ∂R := by
      rw [hρ, lintegral_map hGm hpair, lintegral_withDensity_eq_lintegral_mul R
        (f := fun x => (w (c0 x) : ℝ≥0∞)) (g := fun x => G (c0 x, x)) (hwm'.comp hc)
        (hGm.comp hpair)]
      refine lintegral_congr fun x => ?_
      simp only [Pi.mul_apply, hG, ← mul_assoc, hcancel, one_mul]
    have r : ∫⁻ z, G z ∂ρ = ∫⁻ c, ∫⁻ x, H (c, x) ∂K c ∂R.map c0 := by
      conv_lhs => rw [← ρ.disintegrate ρ.condKernel]
      rw [Measure.lintegral_compProd hGm, hfst,
        lintegral_withDensity_eq_lintegral_mul (R.map c0) (f := fun c => (w c : ℝ≥0∞))
          (g := fun c => ∫⁻ x, G (c, x) ∂ρ.condKernel c) hwm' hGm.lintegral_kernel_prod_right']
      refine lintegral_congr fun c => ?_
      have e : ∫⁻ x, G (c, x) ∂ρ.condKernel c = (w c : ℝ≥0∞)⁻¹ * ∫⁻ x, H (c, x) ∂K c :=
        by
          simp only [hG]
          exact lintegral_const_mul _ (hH.comp measurable_prodMk_left)
      simp only [Pi.mul_apply, e, ← mul_assoc, hcancel, one_mul]
    rw [← l, r]
  refine ⟨K, inferInstance, ?_, ?_⟩
  · refine Measure.ext fun S hS => ?_
    rw [Measure.bind_apply hS K.measurable.aemeasurable]
    have h := key (fun z => S.indicator 1 z.2) ((measurable_one.indicator hS).comp measurable_snd)
    simpa only [lintegral_indicator_one hS] using h
  · have hD : MeasurableSet {z : ℝ × Ω | c0 z.2 = z.1} :=
      measurableSet_eq_fun (hc.comp measurable_snd) measurable_fst
    set H : ℝ × Ω → ℝ≥0∞ := {z : ℝ × Ω | c0 z.2 = z.1}ᶜ.indicator 1 with hH
    have hHm : Measurable H := measurable_one.indicator hD.compl
    have h := key H hHm
    have h0 : ∫⁻ x, H (c0 x, x) ∂R = 0 := by
      refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun x => ?_)
      simp [hH]
    rw [h0, eq_comm, lintegral_eq_zero_iff hHm.lintegral_kernel_prod_right'] at h
    filter_upwards [h] with c hc'
    have h2 : ∫⁻ x, H (c, x) ∂K c = 0 := hc'
    rw [lintegral_eq_zero_iff (show Measurable (fun x => H (c, x)) from
      hHm.comp measurable_prodMk_left)] at h2
    filter_upwards [h2] with x hx
    by_contra hne
    simp [hH, hne] at hx

/-! ### The histories -/

theorem xc_limit_measurable {Ω : Type*} [MeasurableSpace Ω] {f : ℕ → Ω → ℝ}
    (hf : ∀ m, Measurable (f m)) : Measurable (fun x => limUnder atTop (fun m => f m x)) :=
  (StronglyMeasurable.limUnder (l := atTop) (f := f) fun m => (hf m).stronglyMeasurable).measurable

theorem xc_entrance_facts (p : PairParameters) (M : OuterObservation) (s : ℕ → ℝ)
    (μ : ℕ → Measure AnnularCut) (g : ℕ → AnnularCut → ℝ) (hgm : ∀ m, Measurable (g m))
    (hg : ∀ m, ∀ᵐ I ∂removeSelection p (μ m), I.slope p = g m I)
    (R : Measure (markedHistory M)) (hR : unselectedEntrance p M s μ R)
    (ζ : Measure ℝ) (hζ : SlopeLimit p ζ (R.map Prod.fst)) :
    (∀ᵐ x ∂R, (∀ m, (x.1 m).slope p = g m (x.1 m)) ∧
      Tendsto (fun m => g m (x.1 m)) atTop (𝓝 (limUnder atTop (fun m => g m (x.1 m))))) ∧
    R.map (fun x => limUnder atTop (fun m => g m (x.1 m))) = ζ := by
  have hx : ∀ m, Measurable (fun x : markedHistory M => x.1 m) := fun m =>
    (measurable_pi_apply m).comp measurable_fst
  have hsl : ∀ᵐ x ∂R, ∀ m, (x.1 m).slope p = g m (x.1 m) := by
    refine ae_all_iff.2 fun m => ae_of_ae_map (f := fun x : markedHistory M => x.1 m)
      (p := fun I => I.slope p = g m I) (hx m).aemeasurable ?_
    rw [(hR.1 m).1]; exact hg m
  have hten : ∀ᵐ x ∂R, Tendsto (fun m => g m (x.1 m)) atTop
      (𝓝 (limUnder atTop (fun m => g m (x.1 m)))) := by
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hζ.1, hsl] with x h1 h2
    have e : (fun m => (x.1 m).slope p) = fun m => g m (x.1 m) := funext h2
    rw [e] at h1
    exact h1
  refine ⟨hsl.and hten, ?_⟩
  have hcbar : Measurable (fun I : ℕ → AnnularCut => limUnder atTop (fun m => g m (I m))) :=
    xc_limit_measurable fun m => (hgm m).comp (measurable_pi_apply m)
  have hQg : ∀ᵐ I ∂R.map Prod.fst, limUnder atTop (fun m => (I m).slope p)
      = limUnder atTop (fun m => g m (I m)) := by
    have h : ∀ᵐ I ∂R.map Prod.fst, ∀ m, (I m).slope p = g m (I m) := by
      refine ae_all_iff.2 fun m =>
        ae_of_ae_map (f := fun I : ℕ → AnnularCut => I m) (p := fun I => I.slope p = g m I)
          (measurable_pi_apply m).aemeasurable ?_
      rw [Measure.map_map (measurable_pi_apply m) measurable_fst]
      have e : ((fun I : ℕ → AnnularCut => I m) ∘ (Prod.fst : markedHistory M → _))
          = fun x => x.1 m := rfl
      rw [e, (hR.1 m).1]; exact hg m
    filter_upwards [h] with I hI
    exact congrArg _ (funext hI)
  have h := hζ.2
  rw [Measure.map_congr hQg, Measure.map_map hcbar measurable_fst] at h
  exact h

theorem xc_pair_laws (p : PairParameters) (M : OuterObservation) (s : ℕ → ℝ)
    (μ : ℕ → Measure AnnularCut) (hν : ∀ m, SigmaFinite (removeSelection p (μ m)))
    (R R' : Measure (markedHistory M)) (hR : unselectedEntrance p M s μ R)
    (hR' : unselectedEntrance p M s μ R') (n m : ℕ) (hnm : n < m) :
    R.map (fun x => (x.1 m, x.1 n)) = R'.map (fun x => (x.1 m, x.1 n)) := by
  have hx : ∀ k, Measurable (fun x : markedHistory M => x.1 k) := fun k =>
    (measurable_pi_apply k).comp measurable_fst
  have hpair : Measurable (fun x : markedHistory M => (x.1 m, x.1 n)) := (hx m).prodMk (hx n)
  have : SigmaFinite (removeSelection p (μ m)) := hν m
  set ν := removeSelection p (μ m) with hνm
  have rect : ∀ (R : Measure (markedHistory M)), unselectedEntrance p M s μ R →
      ∀ A B : Set AnnularCut, MeasurableSet A → MeasurableSet B →
      R.map (fun x => (x.1 m, x.1 n)) (A ×ˢ B) = ∫⁻ a in A, (a.growthLaw p (s n)) B ∂ν := by
    intro R hR A B hA hB
    rw [Measure.map_apply hpair (hA.prod hB)]
    have h := xc_given_rect (hR.2.1 n m hnm) (hx m) hA hB
    rw [(hR.1 m).1] at h
    exact h
  refine Measure.ext_of_generateFrom_of_iUnion
    (C := image2 (· ×ˢ ·) {A : Set AnnularCut | MeasurableSet A} {B : Set AnnularCut | MeasurableSet B})
    (B := fun k => spanningSets ν k ×ˢ univ) generateFrom_prod.symm isPiSystem_prod
    (by rw [← iUnion_prod_const, iUnion_spanningSets, univ_prod_univ])
    (fun k => ⟨_, measurableSet_spanningSets ν k, univ,
      (by simp), rfl⟩) (fun k => ?_) ?_
  · rw [Measure.map_apply hpair ((measurableSet_spanningSets ν k).prod MeasurableSet.univ),
      mk_preimage_prod, preimage_univ, inter_univ,
      ← Measure.map_apply (hx m) (measurableSet_spanningSets ν k), (hR.1 m).1]
    exact (measure_spanningSets_lt_top ν k).ne
  · rintro _ ⟨A, hA, B, hB, rfl⟩
    rw [rect R hR A B hA hB, rect R' hR' A B hA hB]

theorem xc_joint (p : PairParameters) (M : OuterObservation) (s : ℕ → ℝ)
    (μ : ℕ → Measure AnnularCut) (hν : ∀ m, SigmaFinite (removeSelection p (μ m)))
    (g : ℕ → AnnularCut → ℝ) (hgm : ∀ m, Measurable (g m))
    (R R' : Measure (markedHistory M)) (hR : unselectedEntrance p M s μ R)
    (hR' : unselectedEntrance p M s μ R')
    (hl : ∀ᵐ x ∂R, Tendsto (fun m => g m (x.1 m)) atTop
      (𝓝 (limUnder atTop (fun m => g m (x.1 m)))))
    (hl' : ∀ᵐ x ∂R', Tendsto (fun m => g m (x.1 m)) atTop
      (𝓝 (limUnder atTop (fun m => g m (x.1 m))))) (n : ℕ) :
    R.map (fun x => (x.1 n, limUnder atTop (fun m => g m (x.1 m))))
      = R'.map (fun x => (x.1 n, limUnder atTop (fun m => g m (x.1 m)))) := by
  set c0 : markedHistory M → ℝ := fun x => limUnder atTop (fun m => g m (x.1 m)) with hc0def
  have hx : ∀ k, Measurable (fun x : markedHistory M => x.1 k) := fun k =>
    (measurable_pi_apply k).comp measurable_fst
  have hc0 : Measurable c0 := xc_limit_measurable fun m => (hgm m).comp (hx m)
  have : SigmaFinite (removeSelection p (μ n)) := hν n
  set ν := removeSelection p (μ n) with hνn
  obtain ⟨w, hw0, hwm, hwi⟩ := exists_pos_lintegral_lt_of_sigmaFinite ν one_ne_zero
  have hwm' : Measurable (fun a => (w a : ℝ≥0∞)) := hwm.coe_nnreal_ennreal
  have hΦ : Measurable (fun x : markedHistory M => (x.1 n, c0 x)) := (hx n).prodMk hc0
  set W : markedHistory M → ℝ≥0∞ := fun x => (w (x.1 n) : ℝ≥0∞) with hW
  have hWm : Measurable W := hwm'.comp (hx n)
  have hfin : ∀ (R : Measure (markedHistory M)), unselectedEntrance p M s μ R →
      IsFiniteMeasure (R.withDensity W) := by
    intro R hR
    refine isFiniteMeasure_withDensity ?_
    have e : ∫⁻ x, W x ∂R = ∫⁻ a, (w a : ℝ≥0∞) ∂ν := by
      have e1 : R.map (fun x => x.1 n) = removeSelection p (μ n) := (hR.1 n).1
      rw [hνn, ← e1, lintegral_map hwm' (hx n)]
    rw [e]
    exact (hwi.trans ENNReal.one_lt_top).ne
  have : IsFiniteMeasure (R.withDensity W) := hfin R hR
  have : IsFiniteMeasure (R'.withDensity W) := hfin R' hR'
  have hρ : (R.withDensity W).map (fun x => (x.1 n, c0 x))
      = (R'.withDensity W).map (fun x => (x.1 n, c0 x)) := by
    refine Measure.ext_prod fun {A B} hA hB => ?_
    set S : Set (markedHistory M) := (fun x => x.1 n) ⁻¹' A with hS
    have hSm : MeasurableSet S := hx n hA
    have side : ∀ (R : Measure (markedHistory M)),
        (R.withDensity W).map (fun x => (x.1 n, c0 x)) (A ×ˢ B)
          = ((R.withDensity W).restrict S).map c0 B := by
      intro R
      rw [Measure.map_apply hΦ (hA.prod hB), Measure.map_apply hc0 hB,
        Measure.restrict_apply (hc0 hB), inter_comm]
      rfl
    rw [side R, side R']
    congr 1
    refine ext_of_forall_lintegral_eq_of_IsFiniteMeasure fun f => ?_
    have hfm : Measurable (fun t : ℝ => (f t : ℝ≥0∞)) := f.continuous.measurable.coe_nnreal_ennreal
    rw [lintegral_map hfm hc0, lintegral_map hfm hc0]
    have conv : ∀ (R : Measure (markedHistory M)), IsFiniteMeasure (R.withDensity W) →
        (∀ᵐ x ∂R, Tendsto (fun m => g m (x.1 m)) atTop (𝓝 (c0 x))) →
        Tendsto (fun m => ∫⁻ x in S, (f (g m (x.1 m)) : ℝ≥0∞) ∂R.withDensity W) atTop
          (𝓝 (∫⁻ x in S, (f (c0 x) : ℝ≥0∞) ∂R.withDensity W)) := by
      intro R hfinR hlR
      refine tendsto_lintegral_of_dominated_convergence (fun _ => (nndist f 0 : ℝ≥0∞))
        (fun m => hfm.comp ((hgm m).comp (hx m))) (fun m => ae_of_all _ fun x => ?_) ?_ ?_
      · exact ENNReal.coe_le_coe.2 (BoundedContinuousFunction.NNReal.upper_bound f _)
      · rw [lintegral_const]
        exact ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)
      · refine ae_restrict_of_ae ((withDensity_absolutelyContinuous R W).ae_le ?_)
        filter_upwards [hlR] with x h
        exact (ENNReal.continuous_coe.comp f.continuous).continuousAt.tendsto.comp h
    have step : ∀ m, n < m →
        ∫⁻ x in S, (f (g m (x.1 m)) : ℝ≥0∞) ∂R.withDensity W
          = ∫⁻ x in S, (f (g m (x.1 m)) : ℝ≥0∞) ∂R'.withDensity W := by
      intro m hm
      set H : AnnularCut × AnnularCut → ℝ≥0∞ := fun z =>
        (w z.2 : ℝ≥0∞) * A.indicator (fun _ => (f (g m z.1) : ℝ≥0∞)) z.2 with hH
      have hHm : Measurable H := by
        refine (hwm'.comp measurable_snd).mul ?_
        have e : (fun z : AnnularCut × AnnularCut => A.indicator (fun _ => (f (g m z.1) : ℝ≥0∞)) z.2)
            = (Prod.snd ⁻¹' A).indicator (fun z => (f (g m z.1) : ℝ≥0∞)) := rfl
        rw [e]
        exact (hfm.comp ((hgm m).comp measurable_fst)).indicator (measurable_snd hA)
      have side : ∀ (R : Measure (markedHistory M)),
          ∫⁻ x in S, (f (g m (x.1 m)) : ℝ≥0∞) ∂R.withDensity W
            = ∫⁻ z, H z ∂R.map (fun x => (x.1 m, x.1 n)) := by
        intro R
        have hf1 : Measurable (fun x : markedHistory M => (f (g m (x.1 m)) : ℝ≥0∞)) :=
          hfm.comp ((hgm m).comp (hx m))
        rw [← lintegral_indicator hSm,
          lintegral_withDensity_eq_lintegral_mul R hWm (hf1.indicator hSm),
          lintegral_map hHm ((hx m).prodMk (hx n))]
        rfl
      rw [side R, side R', xc_pair_laws p M s μ hν R R' hR hR' n m hm]
    refine tendsto_nhds_unique (conv R (hfin R hR) hl) ((conv R' (hfin R' hR') hl').congr' ?_)
    filter_upwards [eventually_gt_atTop n] with m hm
    exact (step m hm).symm
  refine Measure.ext fun T hT => ?_
  have back : ∀ (R : Measure (markedHistory M)),
      R.map (fun x => (x.1 n, c0 x)) T
        = ∫⁻ z, T.indicator (fun z => (w z.1 : ℝ≥0∞)⁻¹) z
            ∂(R.withDensity W).map (fun x => (x.1 n, c0 x)) := by
    intro R
    have hFm : Measurable (T.indicator (fun z : AnnularCut × ℝ => (w z.1 : ℝ≥0∞)⁻¹)) :=
      (hwm'.comp measurable_fst).inv.indicator hT
    rw [lintegral_map hFm hΦ, lintegral_withDensity_eq_lintegral_mul R (f := W)
      (g := fun x => T.indicator (fun z => (w z.1 : ℝ≥0∞)⁻¹) (x.1 n, c0 x)) hWm (hFm.comp hΦ),
      Measure.map_apply hΦ hT, ← lintegral_indicator_one (hΦ hT)]
    refine lintegral_congr fun x => ?_
    have hcancel : W x * (w (x.1 n) : ℝ≥0∞)⁻¹ = 1 :=
      ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.2 (hw0 _).ne') ENNReal.coe_ne_top
    by_cases h : (x.1 n, c0 x) ∈ T
    · simp only [Pi.mul_apply, indicator_of_mem h]
      rw [indicator_of_mem (show x ∈ (fun x => (x.1 n, c0 x)) ⁻¹' T from h)]
      exact hcancel.symm
    · simp only [Pi.mul_apply, indicator_of_notMem h, mul_zero]
      exact indicator_of_notMem (show x ∉ (fun x => (x.1 n, c0 x)) ⁻¹' T from h) _
  rw [back R, back R', hρ]

theorem xc_fibre_law {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace.CountablyGenerated α] (ζ : Measure ℝ) [SigmaFinite ζ]
    (L L' : Kernel ℝ Ω) [IsMarkovKernel L] [IsMarkovKernel L'] {c0 : Ω → ℝ} (hc0 : Measurable c0)
    (hc : ∀ᵐ c ∂ζ, ∀ᵐ x ∂L c, c0 x = c) (hc' : ∀ᵐ c ∂ζ, ∀ᵐ x ∂L' c, c0 x = c)
    {F : Ω → α} (hF : Measurable F)
    (h : (ζ.bind L).map (fun x => (F x, c0 x)) = (ζ.bind L').map (fun x => (F x, c0 x))) :
    ∀ᵐ c ∂ζ, (L c).map F = (L' c).map F := by
  obtain ⟨C, hCc, hCp, hCg, hCu, hCm⟩ := xc_countable_pi α
  have : IsMarkovKernel (L.map F) := Kernel.IsMarkovKernel.map L hF
  have : IsMarkovKernel (L'.map F) := Kernel.IsMarkovKernel.map L' hF
  have key : ∀ᵐ c ∂ζ, L.map F c = L'.map F c := by
    refine xc_ae_kernel_eq ζ (L.map F) (L'.map F) C hCc hCp hCg hCu hCm fun A hA D hD => ?_
    have hA' := hCm A hA
    have side : ∀ (L : Kernel ℝ Ω), (∀ᵐ c ∂ζ, ∀ᵐ x ∂L c, c0 x = c) →
        ∫⁻ c in D, L.map F c A ∂ζ = (ζ.bind L).map (fun x => (F x, c0 x)) (A ×ˢ D) := by
      intro L hc
      rw [Measure.map_apply (hF.prodMk hc0) (hA'.prod hD), mk_preimage_prod, inter_comm,
        xc_bind_fibre_set ζ L hc hc0 (hF hA') hD]
      exact lintegral_congr fun c => Kernel.map_apply' _ hF _ hA'
    rw [side L hc, side L' hc', h]
  filter_upwards [key] with c hcc
  rwa [Kernel.map_apply _ hF, Kernel.map_apply _ hF] at hcc

/-! ### Geometry of the cuts -/

theorem xc_cut_geom (M : OuterObservation) {I : AnnularCut} (hI : I.marked) (hM : I.outer = M) :
    I.region ⊆ M.region \ {pt 0} ∧ IsOpen (pt ⁻¹' I.region) := by
  obtain ⟨e, hg, hs, -⟩ := hI.2.2.2.2.2.2.2.1
  obtain ⟨hf, -, -, -, hreg, hO, -⟩ := IGBlueprint.QLines.cut_data hI hg hs
  have h0 : pt 0 ∉ I.region := by
    have h := IGBlueprint.Lib.N79_2.pt_zero_mem_fill hg I.time
    rw [← hs] at h
    exact fun h' => h'.2 h
  refine ⟨fun z hz => ⟨?_, fun h => h0 (mem_singleton_iff.1 h ▸ hz)⟩, ?_⟩
  · rw [← hM]; exact hz.1
  · have hdom : IsOpen (e.domain I.time) := hf.1.1.2.1.1
    rw [hreg]
    exact (hO.inter hdom).preimage IGBlueprint.Lib.N4_1.continuous_pt

theorem xc_cut_window (M : OuterObservation) {I : AnnularCut} (hI : I.marked) (hM : I.outer = M) :
    points I.window = pt ⁻¹' I.region ∧ I.window ≤ win (pt ⁻¹' (M.region \ {pt 0})) := by
  obtain ⟨h1, h2⟩ := xc_cut_geom M hI hM
  refine ⟨h2.interior_eq, ?_⟩
  exact interior_mono (preimage_mono h1)

/-! ### The field off the centre has the same law in the two fibres -/

theorem xc_field_law (p : PairParameters) (M : OuterObservation)
    (m1 m2 : Measure (markedHistory M)) [IsProbabilityMeasure m1] [IsProbabilityMeasure m2]
    (hlam : ∀ n, m1.map (fun x => x.1 n) = m2.map (fun x => x.1 n))
    (hcut : ∀ n, ∀ᵐ a ∂m1.map (fun x => x.1 n), a.marked ∧ a.outer = M)
    (h1 : ∀ n, Conditional m1 (fun x => x.1 n) id
      (fun I J => HasLawOn J (fun x => restrictField I.window x.2) (I.gaussian p)))
    (h2 : ∀ n, Conditional m2 (fun x => x.1 n) id
      (fun I J => HasLawOn J (fun x => restrictField I.window x.2) (I.gaussian p)))
    (hr1 : ∀ᵐ x ∂m1, Monotone (fun n => (x.1 n).region) ∧
      (⋃ n, (x.1 n).region) = M.region \ {pt 0})
    (hr2 : ∀ᵐ x ∂m2, Monotone (fun n => (x.1 n).region) ∧
      (⋃ n, (x.1 n).region) = M.region \ {pt 0}) :
    m1.map (fun x => x.2) = m2.map (fun x => x.2) := by
  set W := win (pt ⁻¹' (M.region \ {pt 0})) with hW
  have hx : ∀ k, Measurable (fun x : markedHistory M => x.1 k) := fun k =>
    (measurable_pi_apply k).comp measurable_fst
  have hev : ∀ (U : Window) (φ : Test U), Measurable (fun h : Fld U => h φ) := fun U φ =>
    (measurable_pi_apply φ).comp (comap_measurable (fun h : Fld U => fun φ => h φ))
  set ev : Fld W → (Test W → ℝ) := fun h φ => h φ with hevdef
  have hevm : Measurable ev := comap_measurable _
  have fin : ∀ t : Finset (Test W),
      m1.map (fun x => fun i : t => x.2 (i : Test W))
        = m2.map (fun x => fun i : t => x.2 (i : Test W)) := by
    intro t
    have hΨ : Measurable (fun x : markedHistory M => fun i : t => x.2 (i : Test W)) :=
      Measurable.of_eval fun i => (hev W (i : Test W)).comp measurable_snd
    refine Measure.ext fun B hB => ?_
    rw [Measure.map_apply hΨ hB, Measure.map_apply hΨ hB]
    set S : Set (markedHistory M) := (fun x => fun i : t => x.2 (i : Test W)) ⁻¹' B with hS
    have hSm : MeasurableSet S := hΨ hB
    set K : Set ℂ := ⋃ φ ∈ t, tsupport (φ : ℂ → ℝ) with hK
    have hKc : IsCompact K := t.isCompact_biUnion fun φ _ => φ.hasCompactSupport
    have hKW : K ⊆ pt ⁻¹' (M.region \ {pt 0}) :=
      iUnion₂_subset fun φ _ => φ.tsupport_subset.trans interior_subset
    have key : ∀ n, ∃ An : Set AnnularCut, MeasurableSet An ∧
        m1 ((fun x => x.1 n) ⁻¹' An ∩ S) = m2 ((fun x => x.1 n) ⁻¹' An ∩ S) ∧
        ∀ᵐ a ∂m1.map (fun x => x.1 n),
          (K ⊆ pt ⁻¹' a.region ∧ a.marked ∧ a.outer = M) → a ∈ An := by
      intro n
      obtain ⟨K1, hK1, hQ1⟩ := h1 n
      obtain ⟨K2, hK2, hQ2⟩ := h2 n
      set lamn := m1.map (fun x => x.1 n) with hlamn
      have hlam2 : m2.map (fun x => x.1 n) = lamn := (hlam n).symm
      have hK2a : AEMeasurable K2 lamn := hlam2 ▸ hK2.2.2.1
      set G1 := hK1.2.2.1.mk K1 with hG1
      set G2 := hK2a.mk K2 with hG2
      have hG1m : Measurable G1 := hK1.2.2.1.measurable_mk
      have hG2m : Measurable G2 := hK2a.measurable_mk
      set An : Set AnnularCut := {a | G1 a S = G2 a S} with hAn
      have hAm : MeasurableSet An := measurableSet_eq_fun
        ((Measure.measurable_coe hSm).comp hG1m) ((Measure.measurable_coe hSm).comp hG2m)
      refine ⟨An, hAm, ?_, ?_⟩
      · have e1 : ∀ᵐ a ∂lamn, G1 a = K1 a := hK1.2.2.1.ae_eq_mk.mono fun a h => h.symm
        have e2 : ∀ᵐ a ∂lamn, G2 a = K2 a := hK2a.ae_eq_mk.mono fun a h => h.symm
        have r1 := xc_given_rect hK1 (hx n) hAm hSm
        have r2 := xc_given_rect hK2 (hx n) hAm hSm
        rw [hlam2] at r2
        refine Eq.trans r1 (Eq.trans ?_ r2.symm)
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae e1, ae_restrict_of_ae e2,
          ae_restrict_mem hAm] with a ha1 ha2 ha
        rw [← ha1, ← ha2]
        exact ha
      · have hQ2' : ∀ᵐ a ∂lamn, HasLawOn (K2 a) (fun x => restrictField a.window x.2)
            (a.gaussian p) := hlam2 ▸ hQ2
        filter_upwards [hK1.2.2.1.ae_eq_mk, hK2a.ae_eq_mk, hQ1, hQ2'] with a ha1 ha2 hq1 hq2
        rintro ⟨hKa, ham, haM⟩
        obtain ⟨hpts, haW⟩ := xc_cut_window M ham haM
        have hsub : ∀ φ : t, tsupport ((φ : Test W) : ℂ → ℝ) ⊆ points a.window := fun φ => by
          rw [hpts]
          refine Subset.trans ?_ hKa
          exact subset_biUnion_of_mem (u := fun φ : Test W => tsupport (φ : ℂ → ℝ)) φ.2
        let χ : t → Test a.window := fun φ =>
          ⟨((φ : Test W) : ℂ → ℝ), (φ : Test W).contDiff, (φ : Test W).hasCompactSupport, hsub φ⟩
        set T : Set (Fld a.window) := (fun h => fun i : t => h (χ i)) ⁻¹' B with hT
        have hTm : MeasurableSet T :=
          (Measurable.of_eval fun i => hev a.window (χ i)) hB
        have hf : Measurable (fun y : markedHistory M => restrictField a.window y.2) :=
          (IGBlueprint.Lib.N2_3R.measurable_restrictField haW).comp measurable_snd
        have hST : S = (fun y : markedHistory M => restrictField a.window y.2) ⁻¹' T := by
          ext y
          have e : (fun i : t => y.2 (i : Test W))
              = fun i : t => restrictField a.window y.2 (χ i) := by
            funext i
            rw [IGBlueprint.Lib.N2_3R.restrictField_apply haW]
            congr 1
            refine DFunLike.ext _ _ fun z => ?_
            exact (IGBlueprint.Lib.N4_7.asTest_apply haW (χ i) z).symm
          simp only [hS, hT, mem_preimage, e]
        have val : ∀ (κ : Measure (markedHistory M)),
            HasLawOn κ (fun x => restrictField a.window x.2) (a.gaussian p) →
            κ S = a.gaussian p T := by
          intro κ hκ
          rw [hST, ← Measure.map_apply hf hTm, hκ.2]
        show G1 a S = G2 a S
        rw [hG1, hG2, ← ha1, ← ha2, val _ hq1, val _ hq2]
    choose An hAm heq hmem using key
    have conv : ∀ (m : Measure (markedHistory M)) [IsProbabilityMeasure m],
        (∀ n, m.map (fun x => x.1 n) = m1.map (fun x => x.1 n)) →
        (∀ᵐ x ∂m, Monotone (fun n => (x.1 n).region) ∧
          (⋃ n, (x.1 n).region) = M.region \ {pt 0}) →
        Tendsto (fun n => m ((fun x => x.1 n) ⁻¹' An n ∩ S)) atTop (𝓝 (m S)) := by
      intro m _ hm hr
      refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop hSm
        (fun n => (hx n (hAm n)).inter hSm) ?_
      have hA : ∀ᵐ x ∂m, ∀ n, (x.1 n).marked ∧ (x.1 n).outer = M ∧
          (K ⊆ pt ⁻¹' (x.1 n).region → x.1 n ∈ An n) := by
        refine ae_all_iff.2 fun n => ?_
        have h0 : ∀ᵐ a ∂m.map (fun x => x.1 n), (a.marked ∧ a.outer = M) ∧
            ((K ⊆ pt ⁻¹' a.region ∧ a.marked ∧ a.outer = M) → a ∈ An n) := by
          rw [hm n]; exact (hcut n).and (hmem n)
        filter_upwards [ae_of_ae_map (hx n).aemeasurable h0] with x h
        exact ⟨h.1.1, h.1.2, fun hk => h.2 ⟨hk, h.1⟩⟩
      filter_upwards [hA, hr] with x hxA hxr
      have hopen : ∀ n, IsOpen (pt ⁻¹' (x.1 n).region) := fun n =>
        (xc_cut_geom M (hxA n).1 (hxA n).2.1).2
      have hcov : K ⊆ ⋃ n, pt ⁻¹' (x.1 n).region := by
        rw [← preimage_iUnion, hxr.2]; exact hKW
      have hdir : Directed (· ⊆ ·) (fun n => pt ⁻¹' (x.1 n).region) :=
        Monotone.directed_le fun i j hij => preimage_mono (hxr.1 hij)
      obtain ⟨N, hN⟩ := hKc.elim_directed_cover _ hopen hcov hdir
      filter_upwards [eventually_ge_atTop N] with n hn
      have hn' : x.1 n ∈ An n :=
        (hxA n).2.2 (hN.trans (preimage_mono (hxr.1 hn)))
      exact ⟨fun h => h.2, fun h => ⟨hn', h⟩⟩
    refine tendsto_nhds_unique (conv m1 (fun _ => rfl) hr1)
      ((conv m2 (fun n => (hlam n).symm) hr2).congr fun n => (heq n).symm)
  set μ1 : Measure (Test W → ℝ) := (m1.map (fun x => x.2)).map ev with hμ1
  set μ2 : Measure (Test W → ℝ) := (m2.map (fun x => x.2)).map ev with hμ2
  have hμ : μ1 = μ2 := by
    have : ∀ t : Finset (Test W), IsFiniteMeasure (μ1.map t.restrict) := fun t => by
      rw [hμ1]; infer_instance
    refine IsProjectiveLimit.unique (P := fun t => μ1.map t.restrict) (fun _ => rfl) fun t => ?_
    have e : ∀ (m : Measure (markedHistory M)),
        ((m.map (fun x => x.2)).map ev).map t.restrict
          = m.map (fun x => fun i : t => x.2 (i : Test W)) := by
      intro m
      rw [Measure.map_map (Finset.measurable_restrict t) hevm,
        Measure.map_map ((Finset.measurable_restrict t).comp hevm) measurable_snd]
      rfl
    show μ2.map t.restrict = μ1.map t.restrict
    rw [hμ1, hμ2, e, e, fin]
  refine Measure.ext fun T hT => ?_
  obtain ⟨T', hT', rfl⟩ := hT
  change (m1.map fun x => x.2) (ev ⁻¹' T') = (m2.map fun x => x.2) (ev ⁻¹' T')
  rw [← Measure.map_apply hevm hT', ← Measure.map_apply hevm hT']
  exact congrArg (fun ν : Measure (Test W → ℝ) => ν T') hμ

/-! ### A choice that depends only on one coordinate -/

theorem xc_section {Ω X Y : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace X]
    [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (P : Measure Ω) [IsFiniteMeasure P] {f : Ω → X} (hf : Measurable f) {v : Ω → Y}
    (hv : AEMeasurable v P) {Good : X → Y → Prop} (h : ∀ᵐ ω ∂P, Good (f ω) (v ω)) :
    ∃ g : X → Y, Measurable g ∧ ∀ᵐ x ∂P.map f, Good x (g x) := by
  set v' := hv.mk v with hv'
  have hv'm : Measurable v' := hv.measurable_mk
  have h' : ∀ᵐ ω ∂P, Good (f ω) (v' ω) := by
    filter_upwards [h, hv.ae_eq_mk] with ω h1 h2
    have e : v' ω = v ω := h2.symm
    rw [e]; exact h1
  set σ : Measure (X × Y) := P.map (fun ω => (f ω, v' ω)) with hσ
  have h2 : ∀ᵐ z ∂σ, Good z.1 z.2 :=
    IGBlueprint.Lib.N4_6.ae_map_of_injOn (P := P) (f := fun ω => (f ω, v' ω)) (hf.prodMk hv'm)
      (e := id) measurable_id (C := univ) MeasurableSet.univ (injOn_id _)
      (ae_of_all _ fun _ => trivial) (Q := fun z => Good z.1 z.2) h'
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h2)
  have hfst : σ.fst = P.map f := by
    rw [hσ]; exact Measure.fst_map_prodMk hf hv'm
  have h3 : ∀ᵐ x ∂σ.fst, ∀ᵐ y ∂σ.condKernel x, (x, y) ∈ Nᶜ := by
    refine Measure.ae_ae_of_ae_compProd (p := fun z => z ∈ Nᶜ) ?_
    rw [σ.disintegrate σ.condKernel]
    exact measure_eq_zero_iff_ae_notMem.1 hN0
  obtain ⟨g2, hg2, hmap⟩ := Kernel.exists_measurable_map_eq_unitInterval σ.condKernel
  have h4 : ∀ᵐ x ∂σ.fst, ∀ᵐ u ∂(volume : Measure unitInterval), (x, g2 x u) ∈ Nᶜ := by
    filter_upwards [h3] with x hx
    rw [← hmap x] at hx
    exact ae_of_ae_map (hg2.comp measurable_prodMk_left).aemeasurable hx
  have hS : MeasurableSet {z : X × unitInterval | (z.1, g2 z.1 z.2) ∈ Nᶜ} :=
    (measurable_fst.prodMk hg2) hNm.compl
  have h5 := (Measure.ae_ae_comm (μ := σ.fst) (ν := (volume : Measure unitInterval))
    (p := fun x u => (x, g2 x u) ∈ Nᶜ) hS).1 h4
  obtain ⟨u, hu⟩ := h5.exists
  refine ⟨fun x => g2 x u, hg2.comp measurable_prodMk_right, ?_⟩
  rw [← hfst]
  filter_upwards [hu] with x hx
  by_contra hc
  exact hx (hN hc)

theorem xc_stopped_η {r1 r2 : PlaneRay} {V : Window} {γ : ℝ → ℂ} (h1 : r1.stoppedAt V)
    (h2 : r2.stoppedAt V) (e1 : ∀ s ≤ r1.exitTime V, r1.η s = γ s)
    (e2 : ∀ s ≤ r2.exitTime V, r2.η s = γ s) : r1.η = r2.η := by
  have nlt : ∀ (a b : PlaneRay), a.stoppedAt V → b.stoppedAt V →
      (∀ s ≤ a.exitTime V, a.η s = γ s) → (∀ s ≤ b.exitTime V, b.η s = γ s) →
      ¬ a.exitTime V < b.exitTime V := by
    intro a b ha hb ea eb hlt
    refine ha.1 ?_
    rw [ea _ le_rfl, ← eb _ hlt.le]
    exact hb.2.1 _ hlt
  have ht : r1.exitTime V = r2.exitTime V :=
    le_antisymm (not_lt.1 (nlt r2 r1 h2 h1 e2 e1)) (not_lt.1 (nlt r1 r2 h1 h2 e1 e2))
  have st : ∀ (r : PlaneRay), r.stoppedAt V → ∀ s, r.η s = r.η (min (r.exitTime V) s) := by
    intro r hr s
    exact (congrFun (congrArg PlaneRay.η hr.2.2) s).symm
  funext s
  rw [st r1 h1 s, st r2 h2 s, e1 _ (min_le_left _ _), e2 _ (min_le_left _ _), ht]

/-! ### The assembly -/

theorem exteriorExit_of_coupled (p : PairParameters) (hEdge : EdgeAngleBorel)
    (hC : ChainCoupling p) (hE : ExteriorMarkovWith p (TailCoupled p)) : ExteriorExit p := by
  intro M hM hm s μ hs R hR ζ hζ L hL hRL hfib
  obtain ⟨R', hR', ⟨ζ', hζ'⟩, hTfield, hTgrow, hTC⟩ := hC M hM hm s μ hs R hR ζ hζ
  have hμ : ∀ n, IsProbabilityMeasure (μ n) := fun n => (hs.2.2.1 n).1
  have : Nonempty AnnularCut := by
    have := hμ 0
    exact nonempty_of_isProbabilityMeasure (μ 0)
  have : Nonempty (markedHistory M) := ⟨(fun _ => Classical.arbitrary _, 0)⟩
  have hx : ∀ k, Measurable (fun x : markedHistory M => x.1 k) := fun k =>
    (measurable_pi_apply k).comp measurable_fst
  -- the laws of the cuts are sigma-finite, and the slope is measurable for them
  have hν : ∀ m, SigmaFinite (removeSelection p (μ m)) := by
    intro m
    refine Measure.sigmaFinite_of_countable
      (S := range fun k : ℕ => {J : AnnularCut | |J.slope p| ≤ (k : ℝ)}) (countable_range _) ?_ ?_
    · rintro _ ⟨k, rfl⟩
      exact (hR.1 m).2.1 k
    · rw [sUnion_range]
      refine iUnion_eq_univ_iff.2 fun J => ?_
      obtain ⟨k, hk⟩ := exists_nat_ge (|J.slope p|)
      exact ⟨k, hk⟩
  have hcutμ : ∀ m, ∀ᵐ I ∂μ m, I.marked ∧ I.outer = M := fun m =>
    (hs.2.2.1 m).2.mono fun I h => ⟨h.1, h.2.2.1⟩
  have hac : ∀ m, removeSelection p (μ m) ≪ μ m := fun m => withDensity_absolutelyContinuous _ _
  have hcut : ∀ m, ∀ᵐ I ∂removeSelection p (μ m), I.marked ∧ I.outer = M := fun m =>
    (hac m).ae_le (hcutμ m)
  have hsm : ∀ m, AEMeasurable (fun I : AnnularCut => I.slope p) (removeSelection p (μ m)) := by
    intro m
    have := hμ m
    exact (xc_slope_aemeasurable hEdge p M (μ m) (hcutμ m)).mono_ac (hac m)
  set g : ℕ → AnnularCut → ℝ := fun m => (hsm m).mk _ with hgdef
  have hgm : ∀ m, Measurable (g m) := fun m => (hsm m).measurable_mk
  have hg : ∀ m, ∀ᵐ I ∂removeSelection p (μ m), I.slope p = g m I := fun m => (hsm m).ae_eq_mk
  set c0 : markedHistory M → ℝ := fun x => limUnder atTop (fun m => g m (x.1 m)) with hc0def
  have hc0 : Measurable c0 := xc_limit_measurable fun m => (hgm m).comp (hx m)
  obtain ⟨hRa, hRz⟩ := xc_entrance_facts p M s μ g hgm hg R hR ζ ⟨hζ.1, hζ.2.1⟩
  obtain ⟨hRa', hRz'⟩ := xc_entrance_facts p M s μ g hgm hg R' hR' ζ' hζ'
  have hjoint : ∀ n, R.map (fun x => (x.1 n, c0 x)) = R'.map (fun x => (x.1 n, c0 x)) := fun n =>
    xc_joint p M s μ hν g hgm R R' hR hR' (hRa.mono fun x h => h.2) (hRa'.mono fun x h => h.2) n
  have hzz : ζ' = ζ := by
    have h := congrArg (fun m => m.map Prod.snd) (hjoint 0)
    rw [Measure.map_map measurable_snd ((hx 0).prodMk hc0),
      Measure.map_map measurable_snd ((hx 0).prodMk hc0)] at h
    exact (hRz'.symm.trans h.symm).trans hRz
  subst hzz
  -- the law of the slope is sigma-finite
  have hLp : ∀ c, IsProbabilityMeasure (L c) := fun c => hL.isProbabilityMeasure c
  have hζσ : SigmaFinite ζ' := by
    set S : ℕ → Set (markedHistory M) := fun k => {x | |g 0 (x.1 0)| ≤ (k : ℝ)} with hS
    have hSm : ∀ k, MeasurableSet (S k) := fun k =>
      measurableSet_le ((hgm 0).comp (hx 0)).abs measurable_const
    have hSf : ∀ k, R (S k) ≠ ⊤ := by
      intro k
      have h1 : R (S k) = removeSelection p (μ 0) {J | |g 0 J| ≤ (k : ℝ)} := by
        have e1 : R.map (fun x => x.1 0) = removeSelection p (μ 0) := (hR.1 0).1
        rw [← e1, Measure.map_apply (hx 0)
          (measurableSet_le (hgm 0).abs measurable_const)]
        rfl
      have h2 : removeSelection p (μ 0) {J | |g 0 J| ≤ (k : ℝ)}
          = removeSelection p (μ 0) {J | |J.slope p| ≤ (k : ℝ)} := by
        refine measure_congr ?_
        filter_upwards [hg 0] with J hJ
        show (|g 0 J| ≤ (k : ℝ)) = (|J.slope p| ≤ (k : ℝ))
        rw [hJ]
      rw [h1, h2]
      exact ((hR.1 0).2.1 k).ne
    refine Measure.sigmaFinite_of_countable
      (S := range fun k => {c | (2⁻¹ : ℝ≥0∞) ≤ L c (S k)}) (countable_range _) ?_ ?_
    · rintro _ ⟨k, rfl⟩
      have h := mul_meas_ge_le_lintegral (μ := ζ') (L.measurable_coe (hSm k)) (2⁻¹ : ℝ≥0∞)
      rw [← Measure.bind_apply (hSm k) L.measurable.aemeasurable, ← hRL] at h
      refine lt_top_iff_ne_top.2 fun htop => ?_
      rw [htop, ENNReal.mul_top (by simp)] at h
      exact hSf k (top_le_iff.1 h)
    · rw [sUnion_range]
      refine iUnion_eq_univ_iff.2 fun c => ?_
      have hmono : Monotone S := fun i j hij x (h : |g 0 (x.1 0)| ≤ (i : ℝ)) =>
        show |g 0 (x.1 0)| ≤ (j : ℝ) from le_trans h (Nat.cast_le.2 hij)
      have hU : (⋃ k, S k) = univ := iUnion_eq_univ_iff.2 fun x => by
        obtain ⟨k, hk⟩ := exists_nat_ge (|g 0 (x.1 0)|)
        exact ⟨k, hk⟩
      have ht := tendsto_measure_iUnion_atTop (μ := L c) hmono
      have := hLp c
      rw [hU, measure_univ] at ht
      obtain ⟨k, hk⟩ := (ht.eventually_const_lt
        (show (2⁻¹ : ℝ≥0∞) < 1 from ENNReal.inv_lt_one.2 (by norm_num : (1 : ℝ≥0∞) < 2))).exists
      exact ⟨k, hk.le⟩
  -- the fibres of the given law sit on their slope
  have hfibL : ∀ᵐ c ∂ζ', ∀ᵐ x ∂L c, c0 x = c := by
    have h0 : ∀ᵐ x ∂R, Tendsto (fun n => (x.1 n).slope p) atTop (𝓝 (c0 x)) := by
      filter_upwards [hRa] with x h
      have e : (fun m => (x.1 m).slope p) = fun m => g m (x.1 m) := funext h.1
      rw [e]; exact h.2
    rw [hRL] at h0
    filter_upwards [ae_bind_fibre ζ' L h0, hfib] with c h1 h2
    filter_upwards [h1, h2.2.1] with x a b
    exact tendsto_nhds_unique a b
  -- the fibres of the coupled law
  have : SigmaFinite (R'.map c0) := by rw [hRz']; exact hζσ
  obtain ⟨L', hL', hRL', hfibL'⟩ := xc_exists_fibres R' hc0
  rw [hRz'] at hRL' hfibL'
  have hLp' : ∀ c, IsProbabilityMeasure (L' c) := fun c => hL'.isProbabilityMeasure c
  have hlam : ∀ᵐ c ∂ζ', ∀ n, (L c).map (fun x => x.1 n) = (L' c).map (fun x => x.1 n) := by
    refine ae_all_iff.2 fun n => ?_
    refine xc_fibre_law ζ' L L' hc0 hfibL hfibL' (hx n) ?_
    rw [← hRL, ← hRL']; exact hjoint n
  have hcutL' : ∀ᵐ c ∂ζ', ∀ n, ∀ᵐ a ∂(L' c).map (fun x => x.1 n), a.marked ∧ a.outer = M := by
    refine ae_all_iff.2 fun n => ?_
    refine xc_ae_map_fibre ζ' L' (hx n) ?_
    rw [← hRL', (hR'.1 n).1]; exact hcut n
  -- the tail of the cuts from `n` on
  set T : ℕ → markedHistory M → (ℕ → AnnularCut) := fun n x k => x.1 (n + k) with hTdef
  have hTm : ∀ n, Measurable (T n) := fun n => Measurable.of_eval fun k => hx (n + k)
  set φ : ℕ → (ℕ → AnnularCut) → ℝ := fun n t => limUnder atTop (fun k => g (n + k) (t k)) with hφdef
  have hφm : ∀ n, Measurable (φ n) := fun n =>
    xc_limit_measurable fun k => (hgm (n + k)).comp (measurable_pi_apply k)
  have hφR : ∀ᵐ x ∂R', ∀ n, φ n (T n x) = c0 x := by
    filter_upwards [hRa'] with x h
    intro n
    have h1 : Tendsto (fun k => g (n + k) (x.1 (n + k))) atTop (𝓝 (c0 x)) := by
      have h2 := h.2.comp (tendsto_add_atTop_nat n)
      refine h2.congr fun k => ?_
      show g (k + n) (x.1 (k + n)) = g (n + k) (x.1 (n + k))
      rw [Nat.add_comm]
    exact h1.limUnder_eq
  have hφL : ∀ᵐ c ∂ζ', ∀ n, ∀ᵐ x ∂L' c, φ n (T n x) = c := by
    refine ae_all_iff.2 fun n => ?_
    have h0 : ∀ᵐ x ∂ζ'.bind L', φ n (T n x) = c0 x := by
      rw [← hRL']; exact hφR.mono fun x h => h n
    filter_upwards [ae_bind_fibre ζ' L' h0, hfibL'] with c h1 h2
    filter_upwards [h1, h2] with x a b
    exact a.trans b
  have hfield : ∀ n, ∀ᵐ c ∂ζ', Conditional (L' c) (fun x => x.1 n) id
      (fun I J => HasLawOn J (fun x => restrictField I.window x.2) (I.gaussian p)) := by
    intro n
    obtain ⟨K, hK, hQ⟩ := hTfield n
    have hK' : Given (ζ'.bind L') (T n) id K := hRL' ▸ hK
    obtain ⟨K1, hK1m, hae, hgiv⟩ := xc_given_fibre ζ' L' (hTm n) measurable_id (hφm n)
      (hφL.mono fun c h => h n) hK'
    have hP : ∀ᵐ t ∂(ζ'.bind L').map (T n), HasLawOn (K1 t)
        (fun x => restrictField (t 0).window x.2) ((t 0).gaussian p) := by
      rw [← hRL'] at hae ⊢
      filter_upwards [hQ, hae] with t h1 h2
      rw [h2]; exact h1
    filter_upwards [hgiv, xc_ae_map_fibre ζ' L' (hTm n) hP, hcutL'] with c h1 h2 h3
    have := hLp' c
    obtain ⟨K2, hK2, hK2a⟩ := xc_given_tower (L' c) (hTm n) measurable_id
      (e := fun t => t 0) (measurable_pi_apply 0) K1 h1 h2
    refine ⟨K2, hK2, ?_⟩
    have h3' : ∀ᵐ a ∂(L' c).map (fun x => (T n x) 0), a.marked ∧ a.outer = M := h3 n
    have goal : ∀ᵐ a ∂(L' c).map (fun x => (T n x) 0),
        HasLawOn (K2 a) (fun x => restrictField a.window x.2) (a.gaussian p) := by
      filter_upwards [hK2a, h3'] with a ha haM
      obtain ⟨σ, hσ, e, hσa⟩ := ha
      have hf : Measurable (fun y : markedHistory M => restrictField a.window y.2) :=
        (IGBlueprint.Lib.N2_3R.measurable_restrictField
          (xc_cut_window M haM.1 haM.2).2).comp measurable_snd
      refine ⟨hf.aemeasurable, ?_⟩
      rw [e]
      refine xc_bind_map_const σ K1 hf ?_
      filter_upwards [hσa] with t ht
      rw [← ht.1]; exact ht.2.2
    exact goal
  have hgrow : ∀ i n, i < n → ∀ᵐ c ∂ζ', Given (L' c) (fun x => x.1 n) (fun x => x.1 i)
      (fun J => J.growthLaw p (s i)) := by
    intro i n hin
    have hK' : Given (ζ'.bind L') (T n) (fun x => x.1 i) (fun t => (t 0).growthLaw p (s i)) :=
      hRL' ▸ hTgrow i n hin
    obtain ⟨K1, hK1m, hae, hgiv⟩ := xc_given_fibre ζ' L' (hTm n) (hx i) (hφm n)
      (hφL.mono fun c h => h n) hK'
    filter_upwards [hgiv, xc_ae_map_fibre ζ' L' (hTm n) hae] with c h1 h2
    have := hLp' c
    obtain ⟨K2, hK2, hK2a⟩ := xc_given_tower (L' c) (hTm n) (hx i)
      (e := fun t => t 0) (measurable_pi_apply 0) K1 h1 h2
    have goal : ∀ᵐ a ∂(L' c).map (fun x => (T n x) 0), a.growthLaw p (s i) = K2 a := by
      filter_upwards [hK2a] with a ha
      obtain ⟨σ, hσ, e, hσa⟩ := ha
      have h := xc_bind_map_const σ K1 measurable_id (m := a.growthLaw p (s i))
        (by
          filter_upwards [hσa] with t ht
          rw [Measure.map_id, ht.2, ht.1])
      rw [Measure.map_id] at h
      rw [e, h]
    exact xc_given_congr hK2 goal
  have htail : ∀ n, ∀ᵐ c ∂ζ', Conditional (L' c) (fun x => fun k => x.1 (n + 1 + k))
      (fun x => (x.1 n, x.2))
      (fun T Q => HasLawOn Q (fun y => (y.1, restrictField (T 0).window y.2))
        (((T 0).gaussian p).map (fun h => ((T 0).unselectedGrowth p (s n) h, h)))) := by
    intro n
    exact xc_cond_fibre ζ' L' (hTm (n + 1)) ((hx n).prodMk measurable_snd) (hφm (n + 1))
      (hφL.mono fun c h => h (n + 1)) (hRL' ▸ hTC n)
  have hfib' : ∀ᵐ c ∂ζ', IsProbabilityMeasure (L' c) ∧
      (∀ᵐ x ∂L' c, Tendsto (fun n => (x.1 n).slope p) atTop (𝓝 c)) ∧
      (∀ n, Conditional (L' c) (fun x => x.1 n) id
        (fun I J => HasLawOn J (fun x => restrictField I.window x.2) (I.gaussian p))) ∧
      (∀ i n, i < n → Given (L' c) (fun x => x.1 n) (fun x => x.1 i)
        (fun J => J.growthLaw p (s i))) ∧
      TailCoupled p M s (L' c) := by
    have h0 : ∀ᵐ x ∂ζ'.bind L', Tendsto (fun n => (x.1 n).slope p) atTop (𝓝 (c0 x)) := by
      rw [← hRL']
      filter_upwards [hRa'] with x h
      have e : (fun m => (x.1 m).slope p) = fun m => g m (x.1 m) := funext h.1
      rw [e]; exact h.2
    have hgrow' : ∀ᵐ c ∂ζ', ∀ i n, i < n → Given (L' c) (fun x => x.1 n) (fun x => x.1 i)
        (fun J => J.growthLaw p (s i)) := by
      refine ae_all_iff.2 fun i => ae_all_iff.2 fun n => ?_
      by_cases h : i < n
      · exact (hgrow i n h).mono fun c hc _ => hc
      · exact ae_of_all _ fun c hc => absurd hc h
    filter_upwards [ae_bind_fibre ζ' L' h0, hfibL', ae_all_iff.2 hfield, hgrow',
      ae_all_iff.2 htail] with c h1 h2 h3 h4 h5
    refine ⟨hLp' c, ?_, h3, h4, h5⟩
    filter_upwards [h1, h2] with x a b
    rw [← b]; exact a
  have hfib'' := hfib'.mono fun c h => (⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩ :
    IsProbabilityMeasure (L' c) ∧
      (∀ᵐ x ∂L' c, Tendsto (fun n => (x.1 n).slope p) atTop (𝓝 c)) ∧
      (∀ n, Conditional (L' c) (fun x => x.1 n) id
        (fun I J => HasLawOn J (fun x => restrictField I.window x.2) (I.gaussian p))) ∧
      (∀ i n, i < n → Given (L' c) (fun x => x.1 n) (fun x => x.1 i)
        (fun J => J.growthLaw p (s i))))
  have h1 := fieldExtend_of p M hM hm s μ hs R' hR' ζ' hζ' L' hL' hRL' hfib''
  have h2 := hE M hM hm s μ hs R' hR' ζ' hζ' L' hL' hRL' hfib''
    (hfib'.mono fun c h => h.2.2.2.2)
  have h3 := pathDescent_of p M hM hm s μ hs R' hR' ζ' hζ' L' hL' hRL' hfib''
  -- the regions increase and fill the punctured region
  have hreg : ∀ (R : Measure (markedHistory M)), unselectedEntrance p M s μ R →
      ∀ᵐ x ∂R, Monotone (fun n => (x.1 n).region) ∧ (⋃ n, (x.1 n).region) = M.region \ {pt 0} := by
    intro R hR
    have ho : ∀ᵐ x ∂R, ∀ n, (x.1 n).marked ∧ (x.1 n).outer = M := by
      refine ae_all_iff.2 fun n => ae_of_ae_map (f := fun x : markedHistory M => x.1 n)
        (p := fun I => I.marked ∧ I.outer = M) (hx n).aemeasurable ?_
      rw [(hR.1 n).1]; exact hcut n
    filter_upwards [ho, hR.2.2.1] with x h1 h2
    refine ⟨monotone_nat_of_le_succ fun n => ?_, h2.2.1⟩
    have hsub : (x.1 (n + 1)).stub.trace ⊆ (x.1 n).stub.trace := by
      exact IGBlueprint.Lib.N36_3.trace_prefix_subset (h2.2.2 n (n + 1) (Nat.lt_succ_self n)).1
    intro z hz
    refine ⟨?_, fun hf => hz.2 fun hc => hf ?_⟩
    · have h := hz.1
      rw [(h1 n).2] at h
      rw [(h1 (n + 1)).2]; exact h
    · exact connectedComponentIn_mono pole (compl_subset_compl.2 hsub) hc
  have hregL : ∀ᵐ c ∂ζ', ∀ᵐ x ∂L c, Monotone (fun n => (x.1 n).region) ∧
      (⋃ n, (x.1 n).region) = M.region \ {pt 0} := by
    refine ae_bind_fibre ζ' L ?_
    rw [← hRL]; exact hreg R hR
  have hregL' : ∀ᵐ c ∂ζ', ∀ᵐ x ∂L' c, Monotone (fun n => (x.1 n).region) ∧
      (⋃ n, (x.1 n).region) = M.region \ {pt 0} := by
    refine ae_bind_fibre ζ' L' ?_
    rw [← hRL']; exact hreg R' hR'
  filter_upwards [hfib, hfib', hlam, hregL, hregL', h1, h2, h3, hcutL'] with c hc hc' hl hr hr'
    hc1 hc2 hc3 hcc
  intro hlaw V a hV ha haP
  have := hLp c
  have := hLp' c
  -- the field off the centre
  have hfl : (L c).map (fun x => x.2) = (L' c).map (fun x => x.2) := by
    refine xc_field_law p M (L c) (L' c) hl (fun n => ?_) hc.2.2.1 hc'.2.2.1 hr hr'
    rw [hl n]; exact hcc n
  have hlaw' : HasLawOn (L' c) (fun x => M.diskFieldAtZero p x.2)
      ((M.regularDisk p c).map (restrictField (win (D \ {0})))) := by
    obtain ⟨G, hG, hGa⟩ := xc_section (L c) (f := fun x : markedHistory M => x.2) measurable_snd
      (v := fun x => M.diskFieldAtZero p x.2) hlaw.1
      (Good := fun h w => w = M.diskFieldAtZero p h) (ae_of_all _ fun _ => rfl)
    have e : ∀ (m : Measure (markedHistory M)), m.map (fun x => x.2) = (L c).map (fun x => x.2) →
        (fun x => M.diskFieldAtZero p x.2) =ᵐ[m] fun x => G x.2 := by
      intro m hm
      rw [← hm] at hGa
      filter_upwards [ae_of_ae_map measurable_snd.aemeasurable hGa] with x h
      exact h.symm
    refine ⟨(hG.comp measurable_snd).aemeasurable.congr (e (L' c) hfl.symm).symm, ?_⟩
    rw [Measure.map_congr (e (L' c) hfl.symm), ← hlaw.2, Measure.map_congr (e (L c) rfl)]
    have m1 : (L' c).map (fun x => G x.2) = ((L' c).map (fun x => x.2)).map G :=
      (Measure.map_map hG measurable_snd).symm
    have m2 : (L c).map (fun x => G x.2) = ((L c).map (fun x => x.2)).map G :=
      (Measure.map_map hG measurable_snd).symm
    rw [m1, m2, hfl]
  -- the path, chosen again from the first cut alone
  set Good : AnnularCut → IGBlueprint.Lib.N21_2.PlaneCode → Prop := fun I code =>
    (IGBlueprint.Lib.N21_2.decodePlane code).stoppedAt V ∧
    (IGBlueprint.Lib.N21_2.decodePlane code).canonicalTo
      ((IGBlueprint.Lib.N21_2.decodePlane code).exitTime V) ∧
    (∀ s ≤ (IGBlueprint.Lib.N21_2.decodePlane code).exitTime V,
      (IGBlueprint.Lib.N21_2.decodePlane code).η s = I.geometricRay.η s) ∧
    ∃ s ≤ I.time, I.geometricRay.η s ∉ points V with hGood
  have hdec : ∀ᵐ x ∂L c, IGBlueprint.Lib.N21_2.decodePlane
      (IGBlueprint.Lib.N21_2.encodePlane (a x)) = a x := by
    filter_upwards [haP] with x h
    exact IGBlueprint.Lib.N21_2.decodePlane_encode
      (stopped_mem_planeCont h.1 ⟨h.2.1.1, h.2.1.2.1⟩)
  have hv : AEMeasurable (fun x => IGBlueprint.Lib.N21_2.encodePlane (a x)) (L c) :=
    IGBlueprint.Lib.N21_2.measurable_encodePlane.comp_aemeasurable ha
  have : Nonempty IGBlueprint.Lib.N21_2.PlaneCode :=
    ⟨IGBlueprint.Lib.N21_2.encodePlane default⟩
  have hGoodL : ∀ᵐ x ∂L c, Good (x.1 0) (IGBlueprint.Lib.N21_2.encodePlane (a x)) := by
    filter_upwards [haP, hdec] with x h e
    simp only [hGood, e]
    exact h
  obtain ⟨G, hG, hGa⟩ := xc_section (L c) (hx 0) hv (Good := Good) hGoodL
  set a' : markedHistory M → PlaneRay := fun x => IGBlueprint.Lib.N21_2.decodePlane (G (x.1 0))
    with ha'def
  have ha'm : Measurable a' := IGBlueprint.Lib.N21_2.measurable_decodePlane.comp (hG.comp (hx 0))
  have haP' : ∀ᵐ x ∂L' c, (a' x).stoppedAt V ∧ (a' x).canonicalTo ((a' x).exitTime V) ∧
      (∀ s ≤ (a' x).exitTime V, (a' x).η s = ((x.1 0).geometricRay).η s) ∧
      ∃ s ≤ (x.1 0).time, ((x.1 0).geometricRay).η s ∉ points V := by
    rw [hl 0] at hGa
    exact ae_of_ae_map (hx 0).aemeasurable hGa
  have hrayQ : Measurable rayQ :=
    Measurable.of_eval fun r => N22_1Fin.measurable_rayη (r : ℝ)
  have hpath : (L c).map (fun x => rayQ (a x)) = (L' c).map (fun x => rayQ (a' x)) := by
    set F : AnnularCut → ℚ → ℂ := fun I => rayQ (IGBlueprint.Lib.N21_2.decodePlane (G I)) with hF
    have hFm : Measurable F := hrayQ.comp (IGBlueprint.Lib.N21_2.measurable_decodePlane.comp hG)
    have h1 : (fun x => rayQ (a x)) =ᵐ[L c] fun x => F (x.1 0) := by
      filter_upwards [haP, ae_of_ae_map (hx 0).aemeasurable hGa] with x h h'
      have e := xc_stopped_η h.1 h'.1 h.2.2.1 h'.2.2.1
      show rayQ (a x) = rayQ _
      funext r
      exact congrFun e r
    have m1 : (L c).map (fun x => F (x.1 0)) = ((L c).map (fun x => x.1 0)).map F :=
      (Measure.map_map hFm (hx 0)).symm
    have m2 : (L' c).map (fun x => F (x.1 0)) = ((L' c).map (fun x => x.1 0)).map F :=
      (Measure.map_map hFm (hx 0)).symm
    have h2 : (fun x => rayQ (a' x)) = fun x => F (x.1 0) := rfl
    rw [Measure.map_congr h1, h2, m1, m2, hl 0]
  obtain ⟨m, H, hU, hH, hG', hres⟩ := hc1 hlaw'
  have haa : AEMeasurable a' (L' c) := ha'm.aemeasurable
  have hpair : AEMeasurable (fun x => (a' x, H x)) (L' c) := haa.prodMk hH.aemeasurable
  set J := (L' c).map (fun x => (a' x, H x)) with hJdef
  have hsnd : J.map Prod.snd = (L' c).map H := by
    rw [hJdef, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hpair]
    rfl
  have hfst : J.map Prod.fst = (L' c).map a' := by
    rw [hJdef, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hpair]
    rfl
  have hm' : LocallyIntegrableOn m (points (win (pt ⁻¹' M.region))) :=
    ContinuousOn.locallyIntegrableOn (fun z hz => (hU.2.2.2.2 z hz).1.continuousAt.continuousWithinAt)
      (win (pt ⁻¹' M.region)).isOpen.measurableSet
  have hGJ : GFF J Prod.snd m :=
    N22_1Fin.gff_map hm' hG' ((Measure.isProbabilityMeasure_map_iff hpair).2 (hLp' c))
      measurable_snd hsnd
  refine ⟨m, J, hU, ⟨hGJ, ?_, fun τ hτ => hc2 hlaw' V a' hV haa haP' m H hU hH hG' hres τ hτ⟩, ?_⟩
  · have h4 := hc3 hlaw' V a' hV haa haP'
    rw [← hfst] at h4
    exact ae_of_ae_map measurable_fst.aemeasurable h4
  · show J.map (rayQ ∘ Prod.fst) = _
    rw [hpath, hJdef,
      AEMeasurable.map_map_of_aemeasurable (hrayQ.comp measurable_fst).aemeasurable hpair]
    rfl

/-- `ExitField` of node 80.5 from the coupled entrance law, the Markov property of the exterior given
that coupling, and the uniqueness of the exterior ray. -/
theorem exitField_of_coupled (p : PairParameters) (hp : p.good) (hEdge : EdgeAngleBorel)
    (hC : ChainCoupling p) (hE : ExteriorMarkovWith p (TailCoupled p)) (hUniq : ExteriorRayUnique) :
    ExitField p :=
  exitField_of_parts p hp (exteriorExit_of_coupled p hEdge hC hE) hUniq (cutField_of p)

/-- The same with the Markov property cut into its three pieces; the coupling enters `LevelReading`
only. -/
theorem exitField_of_levels (p : PairParameters) (hp : p.good) (hEdge : EdgeAngleBorel)
    (hC : ChainCoupling p) (hM0 : CutMeasurable p) (hG : LevelGrowth p)
    (hR : LevelReading p (TailCoupled p)) (hUniq : ExteriorRayUnique) : ExitField p :=
  exitField_of_coupled p hp hEdge hC (exteriorMarkovWith_of p (TailCoupled p) hM0 hG hR) hUniq

end IGBlueprint.Root80_5

#print axioms IGBlueprint.Root80_5.exitField_of_levels

#print axioms IGBlueprint.Root80_5.exitField_of_coupled
#print axioms IGBlueprint.Root80_5.exteriorExit_of_coupled


/-! `ChainCoupling` from the piece `CoupledExtension` (P40). The cuts of the given entrance law are replaced
by the free Markov chain with the same pair laws (the construction of the root of 80.4), so nothing about the
joint law of the given cuts is used. From a deep level on the slopes of the chain have independent Gaussian
increments given the tail, so they converge (piece `Entrance`). -/

set_option autoImplicit false

noncomputable section

namespace IGBlueprint.Root80_5

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

/-! ### The words -/

/-- Node 79.1, the words of `tasks/80.4/Root80_4.lean` and of P40. -/
def N79_1 : Prop :=
  ∀ (p : PairParameters) (I : AnnularCut) (hp : p.good)
    (hI : I.marked) (hs : I.separated) (hm : I.outer.matched p),
    I.twoGraphs p (I.experiment p) ∧
      (∀ A, I.twoGraphs p A → A =ᵐ[I.gaussian p] I.experiment p) ∧
      0 < I.successProbability p ∧
      I.twoRules p (I.selected p) ∧
      (∀ R, I.twoRules p R → R = I.selected p) ∧
      (∀ R : Measure OuterTrial, OuterTrial.observationKernel p R →
        Given (normalize (R.restrict {x | x.test = true})) OuterTrial.data OuterTrial.crossing
          (fun J => J.selected p)) ∧
      AnnularCut.growthMeasurable p ∧
      ∀ s ∈ Ioo 0 I.modulus, I.grows p s (I.unselectedGrowth p s) ∧ I.restarts p s ∧ I.growsAlong p s

/-- PIECE `CoupledExtension`, the words of `80.4/P40_coupledExtension.lean`. -/
def CoupledExtension (p : PairParameters) : Prop :=
  N79_1 → ∀ M : OuterObservation, M.good → M.matched p → ∀ s : ℕ → ℝ, (∀ n, 0 < s n) → StrictMono s →
    Tendsto s atTop atTop → ∀ Q : Measure (ℕ → AnnularCut), SigmaFinite Q →
    (∀ n, SigmaFinite (Q.map fun I => I n)) →
    (∀ᵐ I ∂Q, (∀ n, (I n).marked ∧ (I n).separated ∧ (I n).outer = M ∧ (I n).modulus = s n) ∧
      (⋃ n, (I n).region) = M.region \ {pt 0} ∧ ∀ i n, i < n → (I n).stub.StrictPrefix (I i).stub) →
    (∀ i n, i < n → Given Q (fun I => I n) (fun I => I i) (fun J => J.growthLaw p (s i))) →
    (∀ i (f : (ℕ → AnnularCut) × AnnularCut → ℝ≥0∞), Measurable f →
      ∫⁻ I, f (fun k => I (i+1+k), I i) ∂Q =
        ∫⁻ I, ∫⁻ J, f (fun k => I (i+1+k), J) ∂(I (i+1)).growthLaw p (s i) ∂Q) →
    ∃ R : Measure (markedHistory M), R.map Prod.fst = Q ∧
      (∀ n, Conditional R (fun x => fun k => x.1 (n + k)) id
        (fun T P => HasLawOn P (fun x => restrictField (T 0).window x.2) ((T 0).gaussian p))) ∧
      TailCoupled p M s R

/-! ### Nodes 80.1 and 80.2 and the entrance theorem, the words of the root of 80.4 -/

def N80_1 : Prop :=
  ∀ (p : PairParameters) (hp : p.good) (M : OuterObservation) (hM : M.good) (hm : M.matched p),
    (∃ c s₀, 0 < c ∧ ∀ I : AnnularCut, I.marked → I.outer = M → s₀ ≤ I.modulus →
      let K := pt ⁻¹' I.fill
      let U := win (pt ⁻¹' M.region)
      |I.modulus+I.time-Real.log I.radius| ≤ c*Real.exp I.time ∧
      Metric.diam ((localCoord (InverseOn M.diskChart disc)) '' K) ≤ 8*Real.exp (-I.modulus) ∧
      ENNReal.ofReal I.modulus =
        sInf {v | ∃ ν : Measure ℂ, IsProbabilityMeasure ν ∧ ν Kᶜ = 0 ∧ v = greenEnergy U ν}) ∧
    (∀ (C : ℝ → AnnularCut) (a b : ℝ),
      (∀ t ∈ Icc a b, (C t).marked ∧ (C t).time = t ∧ (C t).outer = M) →
      (∀ t u, t ∈ Icc a b → u ∈ Icc a b → t < u → (C t).stub.StrictPrefix (C u).stub) →
      annClockLaw M C a b ∧
        ∀ E ⊆ Icc a b, volume E = 0 → volume ((fun t => (C t).modulus) '' E) = 0) ∧
    ∀ I : AnnularCut, I.marked → I.separated → I.outer = M →
      ∀ᵐ s ∂(volume.restrict (Ioo 0 I.modulus)),
        ∀ᵐ h ∂I.gaussian p,
          let J := I.unselectedGrowth p s h
          J.separated ∧ J.stub.finish ∉ I.fill ∧
            ∀ A, I.lineBefore p h false A → ((A.map (I.logPoint ∘ value)).times J.stub.finish).encard ≤ 1

def N80_2 : Prop :=
  ∀ (p : PairParameters) (hp : p.good) (M : OuterObservation) (hM : M.good) (hm : M.matched p)
    (a : ℝ) (ha : a ∈ Ioo 0 1),
    let L := Real.log a⁻¹
    ∃ s₀ > L, ∀ I : AnnularCut, I.marked → I.separated → I.outer = M →
      s₀ ≤ I.modulus → testCircle I a →
      NormalAt ((I.gaussian p).map (fixedCircle p I a))
        (L*I.slope p) (L-L^2/I.modulus) ∧
      (∀ s ∈ Ioo s₀ I.modulus,
        (∀ᵐ J ∂I.growthLaw p s, testCircle J a ∧ J.separated) →
        NormalAt ((I.growthLaw p s).map (fun J => J.slope p-I.slope p)) 0
          (s⁻¹-I.modulus⁻¹)) ∧
      ∀ F : Fld I.window → AnnularCut, AEMeasurable F (I.gaussian p) →
        (∀ᵐ h ∂I.gaussian p, I.grownIn p h (F h).modulus (F h) ∧
          (F h).modulus ∈ Icc (I.modulus-2) I.modulus ∧ testCircle (F h) a) →
        Conditional (I.gaussian p) F id
          (fun J R => HasLawOn R (restrictField J.window) (J.gaussian p)) →
        2 < I.modulus →
        (∫ h, ((F h).slope p-I.slope p)^2 ∂I.gaussian p) ≤
          (I.modulus-2)⁻¹-I.modulus⁻¹

def Entrance : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (R : Measure Ω) (C : ℕ → Ω → ℝ) (u : ℕ → ℝ),
    (∀ n, 0 < u n) → StrictAnti u → Tendsto u atTop (𝓝 0) → (∀ n, AEMeasurable (C n) R) →
    (∀ c : ℝ, R {x | |C 0 x| ≤ c} < ⊤) →
    (∀ n (f : ℝ × (Fin n → ℝ) → ℝ≥0∞), Measurable f →
      ∫⁻ x, f (C n x, fun i => C i x - C (i+1) x) ∂R =
        ∫⁻ x, ∫⁻ y, f (C n x, y) ∂(Measure.pi fun i : Fin n => gaussianReal 0 (u i - u (i+1)).toNNReal) ∂R) →
    ∃ c : Ω → ℝ, AEMeasurable c R ∧ (∀ᵐ x ∂R, Tendsto (fun n => C n x) atTop (𝓝 (c x))) ∧
      (∀ a : ℝ, R {x | |c x| ≤ a} < ⊤) ∧
      ∀ P : Measure (ℝ≥0 → ℝ),
        (∃ (N : Experiment) (B : ℝ≥0 → N.space → ℝ),
          IsBrownianReal B N.law ∧ HasLawOn N.law (fun ω t => B t ω) P) →
        ∀ n (f : ℝ × (Fin (n+1) → ℝ) → ℝ≥0∞), Measurable f →
          ∫⁻ x, f (c x, fun i => C i x) ∂R = ∫⁻ x, ∫⁻ X, f (c x, fun i => c x + X (u i).toNNReal) ∂P ∂R

/-! ### Facts copied from the root of 80.4 -/

namespace Free

theorem cut_tuple : Measurable
    (fun I : AnnularCut => (I.outer, I.stub, I.time, I.modulus, I.driver, I.force)) :=
  comap_measurable _

theorem cut_outer : Measurable (fun I : AnnularCut => I.outer) := measurable_fst.comp cut_tuple
theorem cut_stub : Measurable (fun I : AnnularCut => I.stub) :=
  measurable_fst.comp (measurable_snd.comp cut_tuple)
theorem cut_modulus : Measurable (fun I : AnnularCut => I.modulus) :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp cut_tuple)))
theorem cut_driver : Measurable (fun I : AnnularCut => I.driver) :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_snd.comp cut_tuple))))
theorem cut_force : Measurable (fun I : AnnularCut => I.force) :=
  measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_snd.comp cut_tuple))))

/-! ## The strict prefix relation is Borel (proof of `Lib.N42_2.measurable_prefix`, whose module cannot be
imported here) -/

attribute [-instance] IGBlueprint.curveTopology in
theorem measurable_strictPrefix : MeasurableSet {q : Curve × Curve | q.1.StrictPrefix q.2} := by
  have key : ∀ D q : Curve, D.Prefix q ↔ ∀ n : ℕ, ∃ m : ℕ,
      dist D (q.part 0 ((TopologicalSpace.denseSeq unitInterval m : unitInterval) : ℝ)) < 1 / ((n : ℝ) + 1) := by
    intro D q
    have hg : Continuous fun t : unitInterval => q.part 0 (t : ℝ) :=
      (N5_4.continuous_prefix q).comp continuous_subtype_val
    have h1 : D.Prefix q ↔ D ∈ range fun t : unitInterval => q.part 0 (t : ℝ) :=
      ⟨fun ⟨t, ht, e⟩ => ⟨⟨t, ht⟩, e⟩, fun ⟨t, e⟩ => ⟨t, t.2, e⟩⟩
    have h2 : (range fun t : unitInterval => q.part 0 (t : ℝ)) =
        closure (range ((fun t : unitInterval => q.part 0 (t : ℝ)) ∘
          TopologicalSpace.denseSeq unitInterval)) := by
      refine Subset.antisymm ?_
        (closure_minimal (by rintro _ ⟨m, rfl⟩; exact ⟨_, rfl⟩) (isCompact_range hg).isClosed)
      exact hg.range_subset_closure_image_dense (TopologicalSpace.denseRange_denseSeq unitInterval) |>.trans
        (closure_mono (by rw [range_comp]))
    rw [h1, h2, Metric.mem_closure_iff]
    constructor
    · intro h n
      obtain ⟨_, ⟨m, rfl⟩, h3⟩ := h (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨m, h3⟩
    · intro h ε hε
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨m, hm⟩ := h n
      exact ⟨_, ⟨m, rfl⟩, hm.trans hn⟩
  have e : {q : Curve × Curve | q.1.Prefix q.2} = ⋂ n : ℕ, ⋃ m : ℕ,
      {q : Curve × Curve | dist q.1
        (q.2.part 0 ((TopologicalSpace.denseSeq unitInterval m : unitInterval) : ℝ)) < 1 / ((n : ℝ) + 1)} := by
    ext q
    simp only [mem_setOf_eq, mem_iInter, mem_iUnion]
    exact key q.1 q.2
  have hpre : MeasurableSet {q : Curve × Curve | q.1.Prefix q.2} := by
    rw [e]
    have hp : ∀ t : ℝ, Measurable fun c : Curve => c.part 0 t := fun t =>
      CurveMeas.measurable_part.comp (measurable_id.prodMk (measurable_const (a := ((0, t) : ℝ × ℝ))))
    refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m => ?_
    exact measurableSet_lt (measurable_fst.dist ((hp _).comp measurable_snd)) measurable_const
  exact hpre.inter (isClosed_eq continuous_fst continuous_snd).measurableSet.compl

section Chain

variable {X : Type} [MeasurableSpace X]

def gl (n : ℕ) (a : X × (ℕ → X)) : ℕ → X := fun j => if j ≤ n then a.2 j else a.1
def ct (n : ℕ) (g : ℕ → X) : ℕ → X := fun j => if j ≤ n then g j else g n
def fl (i : ℕ) (x : ℕ → X) : ℕ → X := fun j => if j ≤ i then x i else x j
def sw (i : ℕ) (x : ℕ → X) (y : X) : ℕ → X := fun j => if j ≤ i then y else x j

theorem measurable_gl (n : ℕ) : Measurable (gl (X := X) n) := by
  refine measurable_pi_iff.2 fun j => ?_
  by_cases h : j ≤ n
  · simp only [gl, if_pos h]; exact (measurable_pi_apply j).comp measurable_snd
  · simp only [gl, if_neg h]; exact measurable_fst

theorem measurable_ct (n : ℕ) : Measurable (ct (X := X) n) := by
  refine measurable_pi_iff.2 fun j => ?_
  by_cases h : j ≤ n
  · simp only [ct, if_pos h]; exact measurable_pi_apply j
  · simp only [ct, if_neg h]; exact measurable_pi_apply n

theorem measurable_fl (i : ℕ) : Measurable (fl (X := X) i) := by
  refine measurable_pi_iff.2 fun j => ?_
  by_cases h : j ≤ i
  · simp only [fl, if_pos h]; exact measurable_pi_apply i
  · simp only [fl, if_neg h]; exact measurable_pi_apply j

theorem measurable_sw (i : ℕ) : Measurable (fun a : (ℕ → X) × X => sw i a.1 a.2) := by
  refine measurable_pi_iff.2 fun j => ?_
  by_cases h : j ≤ i
  · simp only [sw, if_pos h]; exact measurable_snd
  · simp only [sw, if_neg h]; exact (measurable_pi_apply j).comp measurable_fst

theorem measurable_sw_right (i : ℕ) (x : ℕ → X) : Measurable (fun y : X => sw i x y) :=
  (measurable_sw i).comp measurable_prodMk_left

theorem ct_ct {n m : ℕ} (h : n ≤ m) (g : ℕ → X) : ct n (ct m g) = ct n g := by
  funext j
  by_cases hj : j ≤ n
  · simp only [ct, if_pos hj, if_pos (hj.trans h)]
  · simp only [ct, if_neg hj, if_pos h]

/-- Two finite laws of sequences with the same images under all the stoppings are equal. -/
theorem ext_ct (M₁ M₂ : Measure (ℕ → X)) [IsFiniteMeasure M₁] (N : ℕ)
    (h : ∀ n, N ≤ n → M₁.map (ct n) = M₂.map (ct n)) : M₁ = M₂ := by
  let C : Set (Set (ℕ → X)) := {S | ∃ n, N ≤ n ∧ ∃ A : Set (ℕ → X), MeasurableSet A ∧ S = ct n ⁻¹' A}
  have hgen : (MeasurableSpace.pi : MeasurableSpace (ℕ → X)) = MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · refine iSup_le fun j => ?_
      rintro S ⟨B, hB, rfl⟩
      refine MeasurableSpace.measurableSet_generateFrom
        ⟨max N j, le_max_left _ _, (fun g => g j) ⁻¹' B, measurable_pi_apply j hB, ?_⟩
      ext g
      simp only [mem_preimage, ct, if_pos (le_max_right N j)]
    · rintro S ⟨n, -, A, hA, rfl⟩
      exact measurable_ct n hA
  have hpi : IsPiSystem C := by
    have key : ∀ n m, n ≤ m → N ≤ m → ∀ A B : Set (ℕ → X), MeasurableSet A → MeasurableSet B →
        ct n ⁻¹' A ∩ ct m ⁻¹' B ∈ C := by
      intro n m hnm hm A B hA hB
      refine ⟨m, hm, ct n ⁻¹' A ∩ B, (measurable_ct n hA).inter hB, ?_⟩
      ext g
      simp only [mem_inter_iff, mem_preimage, ct_ct hnm]
    rintro _ ⟨n, hn, A, hA, rfl⟩ _ ⟨m, hm, B, hB, rfl⟩ -
    rcases le_total n m with h' | h'
    · exact key n m h' hm A B hA hB
    · rw [inter_comm]; exact key m n h' hn B A hB hA
  have huniv : M₁ univ = M₂ univ := by
    have := congrArg (fun m : Measure (ℕ → X) => m univ) (h N le_rfl)
    simpa only [Measure.map_apply (measurable_ct N) MeasurableSet.univ, preimage_univ] using this
  refine ext_of_generate_finite C hgen hpi ?_ huniv
  rintro _ ⟨n, hn, A, hA, rfl⟩
  rw [← Measure.map_apply (measurable_ct n) hA, ← Measure.map_apply (measurable_ct n) hA, h n hn]

variable (κ : ℕ → Kernel X X)

noncomputable def pathK : ℕ → Kernel X (ℕ → X)
  | 0 => Kernel.deterministic (fun z _ => z) (measurable_pi_iff.2 fun _ => measurable_id)
  | n+1 => (Kernel.id ×ₖ (pathK n ∘ₖ κ n)).map (gl n)

variable [∀ n, IsMarkovKernel (κ n)]

instance pathK_markov (n : ℕ) : IsMarkovKernel (pathK κ n) := by
  induction n with
  | zero => unfold pathK; infer_instance
  | succ n ih =>
    unfold pathK
    exact Kernel.IsMarkovKernel.map _ (measurable_gl n)

theorem lint_path_zero (z : X) {g : (ℕ → X) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ t, g t ∂pathK κ 0 z = g (fun _ => z) := by
  rw [pathK]
  exact Kernel.lintegral_deterministic' _ hg

theorem lint_path_succ (n : ℕ) (z : X) {g : (ℕ → X) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ t, g t ∂pathK κ (n+1) z = ∫⁻ w, ∫⁻ t, g (gl n (z, t)) ∂pathK κ n w ∂κ n z := by
  have hg' : Measurable (fun a : X × (ℕ → X) => g (gl n a)) := hg.comp (measurable_gl n)
  rw [pathK, Kernel.lintegral_map _ (measurable_gl n) _ hg, Kernel.lintegral_prod _ _ _ hg',
    Kernel.id_apply, lintegral_dirac' z (Measurable.lintegral_prod_right' (ν := (pathK κ n ∘ₖ κ n) z) hg')]
  exact Kernel.lintegral_comp _ _ _ (hg'.comp measurable_prodMk_left)

variable [MeasurableSingletonClass X]

theorem path_const (n : ℕ) (z : X) : ∀ᵐ t ∂pathK κ n z, ∀ j, n ≤ j → t j = z := by
  have hS : ∀ m (w : X), MeasurableSet {t : ℕ → X | ∀ j, m ≤ j → t j = w} := by
    intro m w
    simp only [setOf_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      show MeasurableSet ((fun t : ℕ → X => t j) ⁻¹' {w}) from
        measurable_pi_apply j (measurableSet_singleton w)
  rw [ae_iff]
  change pathK κ n z {t : ℕ → X | ∀ j, n ≤ j → t j = z}ᶜ = 0
  rw [← lintegral_indicator_one (hS n z).compl]
  have hm : Measurable (({t : ℕ → X | ∀ j, n ≤ j → t j = z}ᶜ).indicator (1 : (ℕ → X) → ℝ≥0∞)) :=
    measurable_one.indicator (hS n z).compl
  cases n with
  | zero =>
    rw [lint_path_zero κ z hm, indicator_of_notMem]
    simp
  | succ n =>
    rw [lint_path_succ κ n z hm]
    have : ∀ t : ℕ → X, gl n (z, t) ∈ {t : ℕ → X | ∀ j, n+1 ≤ j → t j = z} := by
      intro t j hj
      simp only [gl, if_neg (show ¬ j ≤ n by omega)]
    have h0 : ∀ t : ℕ → X, ({t : ℕ → X | ∀ j, n+1 ≤ j → t j = z}ᶜ).indicator (1 : (ℕ → X) → ℝ≥0∞)
        (gl n (z, t)) = 0 := fun t => indicator_of_notMem
        (fun h : gl n (z, t) ∈ {t : ℕ → X | ∀ j, n+1 ≤ j → t j = z}ᶜ => h (this t)) _
    simp only [h0, lintegral_zero]

/-- Below the level `n` the coordinates up to `i` can be drawn again from the one above. -/
theorem path_step (i n : ℕ) (hn : i+1 ≤ n) (z : X) (g : (ℕ → X) → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ t, g (fl i t) ∂pathK κ n z = ∫⁻ t, ∫⁻ y, g (sw i t y) ∂κ i (t (i+1)) ∂pathK κ n z := by
  have hK : ∀ g : (ℕ → X) → ℝ≥0∞, Measurable g →
      Measurable (fun t : ℕ → X => ∫⁻ y, g (sw i t y) ∂κ i (t (i+1))) := by
    intro g hg
    exact Measurable.lintegral_kernel_prod_right (κ := (κ i).comap (fun t : ℕ → X => t (i+1))
      (measurable_pi_apply _)) (f := fun t y => g (sw i t y)) (hg.comp (measurable_sw i))
  induction n, hn using Nat.le_induction generalizing z g with
  | base =>
    have hfl : Measurable (fun t : ℕ → X => g (fl i t)) := hg.comp (measurable_fl i)
    have e1 : ∀ w, ∫⁻ t, g (fl i (gl i (z, t))) ∂pathK κ i w = g (fun j => if j ≤ i then w else z) := by
      intro w
      have : ∀ᵐ t ∂pathK κ i w, g (fl i (gl i (z, t))) = g (fun j => if j ≤ i then w else z) := by
        filter_upwards [path_const κ i w] with t ht
        congr 1
        funext j
        by_cases hj : j ≤ i
        · simp only [fl, gl, if_pos hj, if_pos le_rfl, ht i le_rfl]
        · simp only [fl, gl, if_neg hj]
      rw [lintegral_congr_ae this, lintegral_const, measure_univ, mul_one]
    have e2 : ∀ w, ∫⁻ t, ∫⁻ y, g (sw i (gl i (z, t)) y) ∂κ i ((gl i (z, t)) (i+1)) ∂pathK κ i w =
        ∫⁻ y, g (fun j => if j ≤ i then y else z) ∂κ i z := by
      intro w
      have : ∀ t : ℕ → X, ∫⁻ y, g (sw i (gl i (z, t)) y) ∂κ i ((gl i (z, t)) (i+1)) =
          ∫⁻ y, g (fun j => if j ≤ i then y else z) ∂κ i z := by
        intro t
        have h1 : (gl i (z, t)) (i+1) = z := by simp [gl]
        rw [h1]
        refine lintegral_congr fun y => ?_
        congr 1
        funext j
        by_cases hj : j ≤ i
        · simp only [sw, if_pos hj]
        · simp only [sw, gl, if_neg hj]
      simp only [this, lintegral_const, measure_univ, mul_one]
    rw [lint_path_succ κ i z hfl, lint_path_succ κ i z (hK g hg)]
    simp only [e1, e2, lintegral_const, measure_univ, mul_one]
  | succ n hn ih =>
    have hfl : Measurable (fun t : ℕ → X => g (fl i t)) := hg.comp (measurable_fl i)
    rw [lint_path_succ κ n z hfl, lint_path_succ κ n z (hK g hg)]
    refine lintegral_congr fun w => ?_
    have hg' : Measurable (fun t : ℕ → X => g (gl n (z, t))) :=
      hg.comp ((measurable_gl n).comp measurable_prodMk_left)
    have e1 : ∀ t : ℕ → X, fl i (gl n (z, t)) = gl n (z, fl i t) := by
      intro t
      funext j
      by_cases hj : j ≤ i
      · have h1 : j ≤ n := by omega
        have h2 : i ≤ n := by omega
        simp only [fl, gl, if_pos hj, if_pos h1, if_pos h2]
      · simp only [fl, gl, if_neg hj]
    have e2 : ∀ (t : ℕ → X) (y : X), sw i (gl n (z, t)) y = gl n (z, sw i t y) := by
      intro t y
      funext j
      by_cases hj : j ≤ i
      · have h1 : j ≤ n := by omega
        simp only [sw, gl, if_pos hj, if_pos h1]
      · simp only [sw, gl, if_neg hj]
    have e3 : ∀ t : ℕ → X, (gl n (z, t)) (i+1) = t (i+1) := by
      intro t
      simp only [gl, if_pos hn]
    simp only [e1, e2, e3]
    exact ih w _ hg'

end Chain

theorem chain {X : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    (ν : ℕ → Measure X) [∀ n, SigmaFinite (ν n)] (κ : ℕ → Kernel X X) [∀ n, IsMarkovKernel (κ n)]
    (hν : ∀ n, ν n = (ν (n+1)).bind (κ n)) :
    ∃ Q : Measure (ℕ → X), (∀ n, Q.map (fun x => x n) = ν n) ∧
      ∀ i (f : (ℕ → X) × X → ℝ≥0∞), Measurable f →
        ∫⁻ x, f (fun k => x (i+1+k), x i) ∂Q =
          ∫⁻ x, ∫⁻ y, f (fun k => x (i+1+k), y) ∂κ i (x (i+1)) ∂Q := by
  have htot : ∀ n, ν n univ = ν 0 univ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← ih, hν n, Measure.bind_apply MeasurableSet.univ (κ n).aemeasurable]
      simp
  by_cases h0 : ν 0 = 0
  · have hz : ∀ n, ν n = 0 := fun n => by
      rw [← Measure.measure_univ_eq_zero, htot, h0]; rfl
    exact ⟨0, fun n => by rw [Measure.map_zero, hz n], fun i f _ => by simp⟩
  obtain ⟨w, hwpos, hwm, hwint⟩ := exists_pos_lintegral_lt_of_sigmaFinite (ν 0) (ε := 1) one_ne_zero
  have hWm : Measurable (fun z => (w z : ℝ≥0∞)) := hwm.coe_nnreal_ennreal
  have hW0 : ∀ z, (w z : ℝ≥0∞) ≠ 0 := fun z => by
    simpa using (hwpos z).ne'
  obtain ⟨m, hm⟩ : ∃ m, m = ∫⁻ z, (w z : ℝ≥0∞) ∂ν 0 := ⟨_, rfl⟩
  have hm0 : m ≠ 0 := by
    intro h
    rw [hm, lintegral_eq_zero_iff hWm] at h
    refine h0 (Measure.measure_univ_eq_zero.1 ?_)
    have : ∀ᵐ z ∂ν 0, False := h.mono fun z hz => hW0 z hz
    simpa using ae_iff.1 this
  have hmtop : m ≠ ⊤ := by
    rw [hm]; exact (hwint.trans ENNReal.one_lt_top).ne
  set lam : ℕ → Measure (ℕ → X) := fun n => (ν n).bind (pathK κ n) with hlam
  have lint_lam : ∀ n (g : (ℕ → X) → ℝ≥0∞), Measurable g →
      ∫⁻ t, g t ∂lam n = ∫⁻ z, ∫⁻ t, g t ∂pathK κ n z ∂ν n := fun n g hg =>
    Measure.lintegral_bind (pathK κ n).aemeasurable hg.aemeasurable
  have lint_down : ∀ n (g : X → ℝ≥0∞), Measurable g →
      ∫⁻ z, ∫⁻ y, g y ∂κ n z ∂ν (n+1) = ∫⁻ y, g y ∂ν n := by
    intro n g hg
    rw [hν n, Measure.lintegral_bind (κ n).aemeasurable hg.aemeasurable]
  have hm2 : ∀ n (g : (ℕ → X) → ℝ≥0∞), Measurable g →
      Measurable (fun z => ∫⁻ t, g t ∂pathK κ n z) := fun n g hg => hg.lintegral_kernel
  have lam_eval : ∀ n j, j ≤ n → ∀ g : X → ℝ≥0∞, Measurable g → ∫⁻ t, g (t j) ∂lam n = ∫⁻ y, g y ∂ν j := by
    intro n
    induction n with
    | zero =>
      intro j hj g hg
      obtain rfl : j = 0 := by omega
      have hg0 : Measurable (fun t : ℕ → X => g (t 0)) := hg.comp (measurable_pi_apply 0)
      rw [lint_lam 0 _ hg0]
      exact lintegral_congr fun z => lint_path_zero κ z hg0
    | succ n ih =>
      intro j hj g hg
      have hgj : Measurable (fun t : ℕ → X => g (t j)) := hg.comp (measurable_pi_apply j)
      rw [lint_lam (n+1) _ hgj]
      simp only [lint_path_succ κ n _ hgj]
      rcases Nat.lt_or_ge n j with h | h
      · obtain rfl : j = n+1 := by omega
        have : ∀ (z : X) (t : ℕ → X), (gl n (z, t)) (n+1) = z := fun z t => by simp [gl]
        simp only [this, lintegral_const, measure_univ, mul_one]
      · have : ∀ (z : X) (t : ℕ → X), (gl n (z, t)) j = t j := fun z t => by simp [gl, h]
        simp only [this]
        rw [lint_down n _ (hm2 n _ hgj), ← lint_lam n _ hgj]
        exact ih j h g hg
  have lam_ct : ∀ n (g : (ℕ → X) → ℝ≥0∞), Measurable g →
      ∫⁻ t, g (ct n t) ∂lam (n+1) = ∫⁻ t, g t ∂lam n := by
    intro n g hg
    have hgc : Measurable (fun t : ℕ → X => g (ct n t)) := hg.comp (measurable_ct n)
    have e : ∀ (z w : X), ∫⁻ t, g (ct n (gl n (z, t))) ∂pathK κ n w = ∫⁻ t, g t ∂pathK κ n w := by
      intro z w
      refine lintegral_congr_ae ?_
      filter_upwards [path_const κ n w] with t ht
      congr 1
      funext j
      by_cases hj : j ≤ n
      · simp only [ct, gl, if_pos hj]
      · have h1 : n ≤ j := by omega
        simp only [ct, gl, if_neg hj, if_pos le_rfl, ht n le_rfl, ht j h1]
    rw [lint_lam (n+1) _ hgc]
    simp only [lint_path_succ κ n _ hgc, e]
    rw [lint_down n _ (hm2 n _ hg), ← lint_lam n _ hg]
  set ρ : ℕ → Measure (ℕ → X) := fun n => m⁻¹ • (lam n).withDensity (fun t => (w (t 0) : ℝ≥0∞)) with hρ
  have hW0m : Measurable (fun t : ℕ → X => (w (t 0) : ℝ≥0∞)) := hWm.comp (measurable_pi_apply 0)
  have lint_ρ : ∀ n (g : (ℕ → X) → ℝ≥0∞), Measurable g →
      ∫⁻ t, g t ∂ρ n = m⁻¹ * ∫⁻ t, (w (t 0) : ℝ≥0∞) * g t ∂lam n := by
    intro n g hg
    rw [hρ]
    simp only [lintegral_smul_measure, smul_eq_mul]
    rw [lintegral_withDensity_eq_lintegral_mul _ hW0m hg]
    rfl
  have hρprob : ∀ n, IsProbabilityMeasure (ρ n) := by
    intro n
    refine ⟨?_⟩
    have := lint_ρ n (fun _ => 1) measurable_const
    rw [lintegral_one] at this
    rw [this]
    simp only [mul_one]
    rw [lam_eval n 0 (Nat.zero_le _) _ hWm, ← hm, ENNReal.inv_mul_cancel hm0 hmtop]
  have hρct : ∀ n, (ρ (n+1)).map (ct n) = ρ n := by
    intro n
    refine Measure.ext_of_lintegral _ fun g hg => ?_
    have hgc : Measurable (fun t : ℕ → X => g (ct n t)) := hg.comp (measurable_ct n)
    rw [lintegral_map hg (measurable_ct n), lint_ρ (n+1) _ hgc, lint_ρ n _ hg]
    congr 1
    have e : ∀ t : ℕ → X, (w (t 0) : ℝ≥0∞) * g (ct n t) =
        (fun u : ℕ → X => (w (u 0) : ℝ≥0∞) * g u) (ct n t) := by
      intro t
      have : (ct n t) 0 = t 0 := by simp [ct]
      simp only [this]
    simp only [e]
    exact lam_ct n _ (hW0m.mul hg)
  obtain ⟨Q₀, hQ₀, hmarg, hcomp⟩ := IGBlueprint.Lib.N21_2.exists_compatible_sequence
    (X := fun _ : ℕ => ℕ → X) ρ (fun n => ct n) (fun n => measurable_ct n) hρct
  let Φ : (ℕ → ℕ → X) → (ℕ → X) := fun z j => z j j
  have hΦ : Measurable Φ := measurable_pi_iff.2 fun j =>
    (measurable_pi_apply j).comp (measurable_pi_apply j)
  have hQΦ : ∀ᵐ z ∂Q₀, ∀ n, ct n (Φ z) = z n := by
    filter_upwards [hcomp] with z hz n
    have hdiag : ∀ j n, j ≤ n → z n j = z j j := by
      intro j n hjn
      induction n, hjn using Nat.le_induction with
      | base => rfl
      | succ n hjn ih =>
        rw [← ih, ← hz n]
        simp only [ct, if_pos hjn]
    funext j
    by_cases hj : j ≤ n
    · simp only [ct, if_pos hj, Φ]
      exact (hdiag j n hj).symm
    · simp only [ct, if_neg hj, Φ]
      have h1 : z n j = z (n+1) n := by
        conv_lhs => rw [← hz n]
        simp only [ct, if_neg hj]
      rw [← hz n]
      simp only [ct, if_neg hj, ite_self]
  set Q₁ : Measure (ℕ → X) := Q₀.map Φ with hQ₁
  set Q : Measure (ℕ → X) := Q₁.withDensity (fun x => m / (w (x 0) : ℝ≥0∞)) with hQ
  have hdm : Measurable (fun x : ℕ → X => m / (w (x 0) : ℝ≥0∞)) := measurable_const.div hW0m
  have lint_Q : ∀ g : (ℕ → X) → ℝ≥0∞, Measurable g →
      ∫⁻ x, g x ∂Q = ∫⁻ x, m / (w (x 0) : ℝ≥0∞) * g x ∂Q₁ := by
    intro g hg
    rw [hQ, lintegral_withDensity_eq_lintegral_mul _ hdm hg]
    rfl
  have lint_Q₁ : ∀ n (g : (ℕ → X) → ℝ≥0∞), Measurable g → ∫⁻ x, g (ct n x) ∂Q₁ = ∫⁻ t, g t ∂ρ n := by
    intro n g hg
    have h1 : Measurable (fun x : ℕ → X => g (ct n x)) := hg.comp (measurable_ct n)
    rw [hQ₁, lintegral_map h1 hΦ, ← hmarg n, lintegral_map hg (measurable_pi_apply n)]
    refine lintegral_congr_ae ?_
    filter_upwards [hQΦ] with z hz
    rw [hz n]
  have Qct : ∀ n (g : (ℕ → X) → ℝ≥0∞), Measurable g → ∫⁻ x, g (ct n x) ∂Q = ∫⁻ t, g t ∂lam n := by
    intro n g hg
    have h1 : Measurable (fun x : ℕ → X => g (ct n x)) := hg.comp (measurable_ct n)
    have hF : Measurable (fun y : ℕ → X => m / (w (y 0) : ℝ≥0∞) * g y) := hdm.mul hg
    have e : ∀ x : ℕ → X, m / (w (x 0) : ℝ≥0∞) * g (ct n x) =
        (fun y : ℕ → X => m / (w (y 0) : ℝ≥0∞) * g y) (ct n x) := by
      intro x
      have : (ct n x) 0 = x 0 := by simp [ct]
      simp only [this]
    rw [lint_Q _ h1]
    simp only [e]
    rw [lint_Q₁ n _ hF, lint_ρ n _ hF]
    have e' : ∀ t : ℕ → X, (w (t 0) : ℝ≥0∞) * (m / (w (t 0) : ℝ≥0∞) * g t) = m * g t := by
      intro t
      rw [← mul_assoc, ENNReal.mul_div_cancel (hW0 _) ENNReal.coe_ne_top]
    simp only [e']
    rw [lintegral_const_mul _ hg, ← mul_assoc, ENNReal.inv_mul_cancel hm0 hmtop, one_mul]
  have Qeval : ∀ j (g : X → ℝ≥0∞), Measurable g → ∫⁻ x, g (x j) ∂Q = ∫⁻ y, g y ∂ν j := by
    intro j g hg
    have h1 : Measurable (fun t : ℕ → X => g (t j)) := hg.comp (measurable_pi_apply j)
    have e : ∀ x : ℕ → X, g (x j) = (fun t : ℕ → X => g (t j)) (ct j x) := by
      intro x; simp [ct]
    calc ∫⁻ x, g (x j) ∂Q = ∫⁻ x, (fun t : ℕ → X => g (t j)) (ct j x) ∂Q := lintegral_congr e
      _ = ∫⁻ t, g (t j) ∂lam j := Qct j _ h1
      _ = ∫⁻ y, g y ∂ν j := lam_eval j j le_rfl g hg
  refine ⟨Q, fun n => ?_, fun i f hf => ?_⟩
  · refine Measure.ext_of_lintegral _ fun g hg => ?_
    rw [lintegral_map hg (measurable_pi_apply n)]
    exact Qeval n g hg
  obtain ⟨v, hvpos, hvm, hvint⟩ :=
    exists_pos_lintegral_lt_of_sigmaFinite (ν (i+1)) (ε := 1) one_ne_zero
  have hVm : Measurable (fun z => (v z : ℝ≥0∞)) := hvm.coe_nnreal_ennreal
  have hV1 : Measurable (fun x : ℕ → X => (v (x (i+1)) : ℝ≥0∞)) := hVm.comp (measurable_pi_apply _)
  have hV0 : ∀ z, (v z : ℝ≥0∞) ≠ 0 := fun z => by
    simpa using (hvpos z).ne'
  set R : Measure (ℕ → X) := Q.withDensity (fun x => (v (x (i+1)) : ℝ≥0∞)) with hR
  have lint_R : ∀ g : (ℕ → X) → ℝ≥0∞, Measurable g →
      ∫⁻ x, g x ∂R = ∫⁻ x, (v (x (i+1)) : ℝ≥0∞) * g x ∂Q := by
    intro g hg
    rw [hR, lintegral_withDensity_eq_lintegral_mul _ hV1 hg]
    rfl
  have hRfin : IsFiniteMeasure R := by
    refine ⟨?_⟩
    have := lint_R (fun _ => 1) measurable_const
    rw [lintegral_one] at this
    rw [this]
    simp only [mul_one]
    rw [Qeval (i+1) _ hVm]
    exact hvint.trans ENNReal.one_lt_top
  set K : Kernel (ℕ → X) X := (κ i).comap (fun x => x (i+1)) (measurable_pi_apply _) with hK
  have hKm : IsMarkovKernel K := by rw [hK]; infer_instance
  have hinner : ∀ g : (ℕ → X) → ℝ≥0∞, Measurable g →
      Measurable (fun t : ℕ → X => ∫⁻ y, g (sw i t y) ∂κ i (t (i+1))) := by
    intro g hg
    exact Measurable.lintegral_kernel_prod_right (κ := K) (f := fun t y => g (sw i t y))
      (hg.comp (measurable_sw i))
  set M₁ : Measure (ℕ → X) := R.map (fl i) with hM₁
  set M₂ : Measure (ℕ → X) := (R ⊗ₘ K).map (fun a => sw i a.1 a.2) with hM₂
  have lint_M₁ : ∀ g : (ℕ → X) → ℝ≥0∞, Measurable g →
      ∫⁻ x, g x ∂M₁ = ∫⁻ x, (v (x (i+1)) : ℝ≥0∞) * g (fl i x) ∂Q := by
    intro g hg
    have h1 : Measurable (fun x : ℕ → X => g (fl i x)) := hg.comp (measurable_fl i)
    rw [hM₁, lintegral_map hg (measurable_fl i), lint_R _ h1]
  have lint_M₂ : ∀ g : (ℕ → X) → ℝ≥0∞, Measurable g →
      ∫⁻ x, g x ∂M₂ = ∫⁻ x, (v (x (i+1)) : ℝ≥0∞) * ∫⁻ y, g (sw i x y) ∂κ i (x (i+1)) ∂Q := by
    intro g hg
    have h1 : Measurable (fun a : (ℕ → X) × X => g (sw i a.1 a.2)) := hg.comp (measurable_sw i)
    rw [hM₂, lintegral_map hg (measurable_sw i), Measure.lintegral_compProd h1]
    exact lint_R _ (hinner g hg)
  have hM₁fin : IsFiniteMeasure M₁ := by rw [hM₁]; infer_instance
  have hM : M₁ = M₂ := by
    refine ext_ct M₁ M₂ (i+1) fun n hn => ?_
    refine Measure.ext_of_lintegral _ fun φ hφ => ?_
    have hφc : Measurable (fun x : ℕ → X => φ (ct n x)) := hφ.comp (measurable_ct n)
    rw [lintegral_map hφ (measurable_ct n), lintegral_map hφ (measurable_ct n), lint_M₁ _ hφc,
      lint_M₂ _ hφc]
    have hi1 : ∀ x : ℕ → X, (ct n x) (i+1) = x (i+1) := fun x => by simp only [ct, if_pos hn]
    have e1 : ∀ x : ℕ → X, ct n (fl i x) = fl i (ct n x) := by
      intro x
      funext j
      have hin : i ≤ n := by omega
      by_cases hj : j ≤ i
      · have h1 : j ≤ n := by omega
        simp only [ct, fl, if_pos hj, if_pos h1, if_pos hin]
      · by_cases h2 : j ≤ n
        · simp only [ct, fl, if_neg hj, if_pos h2]
        · have h3 : ¬ n ≤ i := by omega
          simp only [ct, fl, if_neg hj, if_neg h2, if_neg h3]
    have e2 : ∀ (x : ℕ → X) (y : X), ct n (sw i x y) = sw i (ct n x) y := by
      intro x y
      funext j
      by_cases hj : j ≤ i
      · have h1 : j ≤ n := by omega
        simp only [ct, sw, if_pos hj, if_pos h1]
      · by_cases h2 : j ≤ n
        · simp only [ct, sw, if_neg hj, if_pos h2]
        · have h3 : ¬ n ≤ i := by omega
          simp only [ct, sw, if_neg hj, if_neg h2, if_neg h3]
    have hF1 : Measurable (fun t : ℕ → X => (v (t (i+1)) : ℝ≥0∞) * φ (fl i t)) :=
      hV1.mul (hφ.comp (measurable_fl i))
    have hF2 : Measurable (fun t : ℕ → X => (v (t (i+1)) : ℝ≥0∞) *
        ∫⁻ y, φ (sw i t y) ∂κ i (t (i+1))) := hV1.mul (hinner φ hφ)
    have a1 : ∫⁻ x, (v (x (i+1)) : ℝ≥0∞) * φ (ct n (fl i x)) ∂Q =
        ∫⁻ t, (v (t (i+1)) : ℝ≥0∞) * φ (fl i t) ∂lam n := by
      rw [← Qct n _ hF1]
      refine lintegral_congr fun x => ?_
      simp only [e1, hi1]
    have a2 : ∫⁻ x, (v (x (i+1)) : ℝ≥0∞) * ∫⁻ y, φ (ct n (sw i x y)) ∂κ i (x (i+1)) ∂Q =
        ∫⁻ t, (v (t (i+1)) : ℝ≥0∞) * ∫⁻ y, φ (sw i t y) ∂κ i (t (i+1)) ∂lam n := by
      rw [← Qct n _ hF2]
      refine lintegral_congr fun x => ?_
      simp only [e2, hi1]
    rw [a1, a2, lint_lam n _ hF1, lint_lam n _ hF2]
    refine lintegral_congr fun z => ?_
    have hg : Measurable (fun t : ℕ → X => (v (t (i+1)) : ℝ≥0∞) * φ t) := hV1.mul hφ
    have := path_step κ i n hn z _ hg
    have f1 : ∀ t : ℕ → X, (fl i t) (i+1) = t (i+1) := fun t => by
      simp only [fl, if_neg (show ¬ i+1 ≤ i by omega)]
    have f2 : ∀ (t : ℕ → X) (y : X), (sw i t y) (i+1) = t (i+1) := fun t y => by
      simp only [sw, if_neg (show ¬ i+1 ≤ i by omega)]
    simp only [f1, f2] at this
    rw [this]
    refine lintegral_congr fun t => ?_
    exact lintegral_const_mul _ (hφ.comp (measurable_sw_right i t))
  set F₀ : (ℕ → X) → ℝ≥0∞ := fun x => f (fun k => x (i+1+k), x i) * ((v (x (i+1)) : ℝ≥0∞))⁻¹ with hF₀
  have htail : Measurable (fun x : ℕ → X => fun k => x (i+1+k)) :=
    measurable_pi_iff.2 fun k => measurable_pi_apply _
  have hF₀m : Measurable F₀ := (hf.comp (htail.prodMk (measurable_pi_apply i))).mul hV1.inv
  have hcancel : ∀ (z : X) (a : ℝ≥0∞), (v z : ℝ≥0∞) * (a * (v z : ℝ≥0∞)⁻¹) = a := by
    intro z a
    rw [mul_comm a, ← mul_assoc, ENNReal.mul_inv_cancel (hV0 z) ENNReal.coe_ne_top, one_mul]
  have s1 : ∀ x : ℕ → X, (fun k => (fl i x) (i+1+k)) = fun k => x (i+1+k) := by
    intro x; funext k
    simp only [fl, if_neg (show ¬ i+1+k ≤ i by omega)]
  have s2 : ∀ (x : ℕ → X) (y : X), (fun k => (sw i x y) (i+1+k)) = fun k => x (i+1+k) := by
    intro x y; funext k
    simp only [sw, if_neg (show ¬ i+1+k ≤ i by omega)]
  have s3 : ∀ x : ℕ → X, (fl i x) i = x i := fun x => by simp [fl]
  have s4 : ∀ x : ℕ → X, (fl i x) (i+1) = x (i+1) := fun x => by
    simp only [fl, if_neg (show ¬ i+1 ≤ i by omega)]
  have s5 : ∀ (x : ℕ → X) (y : X), (sw i x y) i = y := fun x y => by simp [sw]
  have s6 : ∀ (x : ℕ → X) (y : X), (sw i x y) (i+1) = x (i+1) := fun x y => by
    simp only [sw, if_neg (show ¬ i+1 ≤ i by omega)]
  have key := congrArg (fun P : Measure (ℕ → X) => ∫⁻ x, F₀ x ∂P) hM
  simp only [lint_M₁ F₀ hF₀m, lint_M₂ F₀ hF₀m] at key
  have k1 : ∀ x : ℕ → X, (v (x (i+1)) : ℝ≥0∞) * F₀ (fl i x) = f (fun k => x (i+1+k), x i) := by
    intro x
    simp only [hF₀, s1, s3, s4, hcancel]
  have k2 : ∀ x : ℕ → X, (v (x (i+1)) : ℝ≥0∞) * ∫⁻ y, F₀ (sw i x y) ∂κ i (x (i+1)) =
      ∫⁻ y, f (fun k => x (i+1+k), y) ∂κ i (x (i+1)) := by
    intro x
    have hfm : Measurable (fun y : X => f (fun k => x (i+1+k), y)) := hf.comp measurable_prodMk_left
    simp only [hF₀, s2, s5, s6]
    rw [lintegral_mul_const _ hfm, hcancel]
  simp only [k1, k2] at key
  exact key

/-! ## Conditional laws and growth -/

theorem markov_version {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Nonempty Y] (ν : Measure X)
    (K : X → Measure Y) (hK : AEMeasurable K ν) (hp : ∀ᵐ x ∂ν, IsProbabilityMeasure (K x)) :
    ∃ κ : Kernel X Y, IsMarkovKernel κ ∧ ∀ᵐ x ∂ν, κ x = K x := by
  have hm := hK.measurable_mk
  have hs : MeasurableSet {x | hK.mk K x univ = 1} :=
    ((Measure.measurable_coe MeasurableSet.univ).comp hm) (measurableSet_singleton 1)
  let κ : Kernel X Y :=
    ⟨fun x => if hK.mk K x univ = 1 then hK.mk K x else Measure.dirac (Classical.arbitrary Y),
      Measurable.ite hs hm measurable_const⟩
  have hκ : ∀ x, κ x = if hK.mk K x univ = 1 then hK.mk K x else Measure.dirac (Classical.arbitrary Y) :=
    fun _ => rfl
  refine ⟨κ, ⟨fun x => ⟨?_⟩⟩, ?_⟩
  · rw [hκ]
    split_ifs with h
    · exact h
    · exact measure_univ
  · filter_upwards [hK.ae_eq_mk, hp] with x hx hpx
    rw [hκ, ← hx, if_pos hpx.measure_univ]

theorem setLintegral_law {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] (P : Measure Ω) (F : Ω → X)
    (hF : AEMeasurable F P) (g : X → ℝ≥0∞) (hg : AEMeasurable g (P.map F)) (A : Set X) (hA : MeasurableSet A) :
    ∫⁻ x in A, g x ∂P.map F = ∫⁻ ω in F ⁻¹' A, g (F ω) ∂P := by
  have h1 : (P.map F).restrict A = (P.restrict (F ⁻¹' A)).map F :=
    Measure.restrict_map_of_aemeasurable hF hA
  have h2 : AEMeasurable g ((P.restrict (F ⁻¹' A)).map F) := h1 ▸ hg.restrict
  rw [h1, lintegral_map' h2 hF.restrict]

theorem given_unique {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountablyGenerated Y] [Nonempty Y] (P : Measure Ω) (F : Ω → X) (G : Ω → Y)
    (K₁ K₂ : X → Measure Y) [IsFiniteMeasure (P.map F)] (h₁ : Given P F G K₁) (h₂ : Given P F G K₂) :
    ∀ᵐ x ∂P.map F, K₁ x = K₂ x := by
  obtain ⟨κ₁, hm₁, e₁⟩ := markov_version _ K₁ h₁.2.2.1 h₁.2.2.2.1
  obtain ⟨κ₂, hm₂, e₂⟩ := markov_version _ K₂ h₂.2.2.1 h₂.2.2.2.1
  have key : ∀ (K : X → Measure Y) (κ : Kernel X Y) [IsMarkovKernel κ], Given P F G K →
      (∀ᵐ x ∂P.map F, κ x = K x) → ∀ (A : Set X) (B : Set Y), MeasurableSet A → MeasurableSet B →
      (P.map F ⊗ₘ κ) (A ×ˢ B) = P {ω | F ω ∈ A ∧ G ω ∈ B} := by
    intro K κ _ h e A B hA hB
    have hKB : AEMeasurable (fun x => K x B) (P.map F) :=
      (Measure.measurable_coe hB).comp_aemeasurable h.2.2.1
    rw [Measure.compProd_apply_prod hA hB, h.2.2.2.2 A B hA hB,
      ← setLintegral_law P F h.1 _ hKB A hA]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [e] with x hx
    rw [hx]
  have heq : P.map F ⊗ₘ κ₁ = P.map F ⊗ₘ κ₂ := by
    refine Measure.ext_prod fun {A B} hA hB => ?_
    rw [key K₁ κ₁ h₁ e₁ A B hA hB, key K₂ κ₂ h₂ e₂ A B hA hB]
  have := Kernel.ae_eq_of_compProd_eq heq
  filter_upwards [this, e₁, e₂] with x hx h1 h2
  rw [← h1, ← h2, hx]

theorem given_bind {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] (P : Measure Ω)
    (F : Ω → X) (G : Ω → Y) (K : X → Measure Y) (h : Given P F G K) : P.map G = (P.map F).bind K := by
  ext B hB
  rw [Measure.bind_apply hB h.2.2.1, Measure.map_apply_of_aemeasurable h.2.1 hB]
  have hKB : AEMeasurable (fun x => K x B) (P.map F) :=
    (Measure.measurable_coe hB).comp_aemeasurable h.2.2.1
  have := h.2.2.2.2 univ B MeasurableSet.univ hB
  rw [← setLintegral_law P F h.1 _ hKB univ MeasurableSet.univ, Measure.restrict_univ] at this
  simp only [mem_univ, true_and] at this
  exact this

theorem ae_of_bind {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (m : Measure X) (K : X → Measure Y)
    (hK : AEMeasurable K m) {P : Y → Prop} (h : ∀ᵐ y ∂m.bind K, P y) : ∀ᵐ x ∂m, ∀ᵐ y ∂K x, P y := by
  obtain ⟨N, hsub, hN, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  rw [Measure.bind_apply hN hK,
    lintegral_eq_zero_iff' (by exact (Measure.measurable_coe hN).comp_aemeasurable hK)] at h0
  filter_upwards [h0] with x hx
  exact ae_iff.2 (measure_mono_null hsub hx)

/-- Growth to `u` is growth to `s₁` followed by growth to `u` (from `grows` and `restarts`). -/
theorem growth_semigroup (p : PairParameters) (I : AnnularCut) (s₁ u : ℝ)
    [IsProbabilityMeasure (I.gaussian p)]
    (hF : I.grows p s₁ (I.unselectedGrowth p s₁)) (hG : I.grows p u (I.unselectedGrowth p u))
    (hr : I.restarts p s₁) (hu : u ∈ Ioo 0 s₁)
    (hJ : ∀ᵐ J ∂I.growthLaw p s₁, J.separated ∧ J.grows p u (J.unselectedGrowth p u))
    (B : Set AnnularCut) (hB : MeasurableSet B) :
    I.growthLaw p u B = ∫⁻ J, J.growthLaw p u B ∂I.growthLaw p s₁ := by
  have : StandardBorelSpace (Fld I.window) := LQGMetric.standardBorelSpace_distOn I.window
  have : Nonempty (Fld I.window) := ⟨0⟩
  obtain ⟨K₁, hK₁, hR₁⟩ := hF.2.2
  obtain ⟨K₂, hK₂, hR₂⟩ := hr.2 u hu
  have hfin : IsFiniteMeasure ((I.gaussian p).map (I.unselectedGrowth p s₁)) := inferInstance
  have h12 := given_unique _ _ _ K₁ K₂ hK₁ hK₂
  have hbind := given_bind _ _ _ K₂ hK₂
  rw [Measure.map_id] at hbind
  have hGm : AEMeasurable (I.unselectedGrowth p u) (I.gaussian p) := hG.1
  have hae : ∀ᵐ J ∂I.growthLaw p s₁, ∀ᵐ h ∂K₂ J,
      I.unselectedGrowth p u h = hGm.mk (I.unselectedGrowth p u) h := by
    have h0 := hGm.ae_eq_mk
    generalize hGm.mk (I.unselectedGrowth p u) = g at h0 ⊢
    rw [hbind] at h0
    exact ae_of_bind _ K₂ hK₂.2.2.1 h0
  have hL : I.growthLaw p u B = ∫⁻ J, K₂ J (hGm.mk (I.unselectedGrowth p u) ⁻¹' B) ∂I.growthLaw p s₁ := by
    have hB' := hGm.measurable_mk hB
    unfold AnnularCut.growthLaw
    rw [Measure.map_congr hGm.ae_eq_mk, Measure.map_apply hGm.measurable_mk hB]
    refine (congrArg (fun m : Measure (Fld I.window) =>
      m (hGm.mk (I.unselectedGrowth p u) ⁻¹' B)) hbind).trans ?_
    exact Measure.bind_apply hB' hK₂.2.2.1
  rw [hL]
  refine lintegral_congr_ae ?_
  have h12' : ∀ᵐ J ∂I.growthLaw p s₁, K₁ J = K₂ J := h12
  have hR₁' : ∀ᵐ J ∂I.growthLaw p s₁, HasLawOn (K₁ J) (restrictField J.window) (J.gaussian p) ∧
      (J.separated → J.twoGraphs p (J.experiment p)) := hR₁
  have hR₂' : ∀ᵐ J ∂I.growthLaw p s₁, J.separated →
      ∀ᵐ h ∂K₂ J, I.unselectedGrowth p u h = J.unselectedGrowth p u (restrictField J.window h) := hR₂
  filter_upwards [hJ, h12', hR₁', hR₂', hae] with J hJJ h12J h1J h2J haeJ
  have hlaw : HasLawOn (K₂ J) (restrictField J.window) (J.gaussian p) := h12J ▸ h1J.1
  have hFJ : AEMeasurable (J.unselectedGrowth p u) ((K₂ J).map (restrictField J.window)) := by
    rw [hlaw.2]; exact hJJ.2.1
  have hcomp : AEMeasurable (J.unselectedGrowth p u ∘ restrictField J.window) (K₂ J) :=
    hFJ.comp_aemeasurable hlaw.1
  have e : J.growthLaw p u = (K₂ J).map (J.unselectedGrowth p u ∘ restrictField J.window) := by
    unfold AnnularCut.growthLaw
    rw [← hlaw.2, AEMeasurable.map_map_of_aemeasurable hFJ hlaw.1]
  rw [e, Measure.map_apply_of_aemeasurable hcomp hB]
  refine measure_congr ?_
  filter_upwards [h2J hJJ.1, haeJ] with h h2 h3
  change (hGm.mk (I.unselectedGrowth p u) h ∈ B) =
    (J.unselectedGrowth p u (restrictField J.window h) ∈ B)
  rw [← h3, h2]

/-! ## Geometry and the slope -/

theorem cut_geometry (M : OuterObservation) (hM : M.good) (I : AnnularCut) (hI : I.marked) (hIM : I.outer = M)
    (hd : Metric.diam ((localCoord (InverseOn M.diskChart disc)) '' (pt ⁻¹' I.fill)) ≤
      8*Real.exp (-I.modulus)) :
    pt 0 ∈ I.fill ∧ I.fill ⊆ M.region ∧
      ∀ z ∈ I.fill, ∃ v : ℂ, v ∈ D ∧ ‖v‖ ≤ 8*Real.exp (-I.modulus) ∧ M.diskChart (pt v) = z := by
  obtain ⟨-, hsub, -, -, -, -, -, ⟨e, he, hstub, -⟩, -⟩ := hI
  rw [hIM] at hsub
  have hbij : BijOn M.diskChart disc M.region := hM.2.2.2.1.1.2.2.1
  have hpole : pole ∉ M.region := by
    intro h
    have h1 : pole ∈ (M.paths.1.trace ∪ M.paths.2.trace)ᶜ :=
      connectedComponentIn_subset _ _ h
    exact h1 (Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, hM.1⟩)
  have h0 : pt 0 ∈ I.fill := by
    have h1 : pt 0 ∈ I.stub.trace := by
      rw [hstub]
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, N27_1.PrefixState.start_prefixTo he I.time⟩
    intro h2
    exact (connectedComponentIn_subset _ _ h2) h1
  have h0D : (0 : ℂ) ∈ D := Metric.mem_ball_self zero_lt_one
  have key : ∀ z ∈ I.fill, ∃ v : ℂ, v ∈ D ∧ M.diskChart (pt v) = z ∧
      v ∈ (localCoord (InverseOn M.diskChart disc)) '' (pt ⁻¹' I.fill) := by
    intro z hz
    have hzp : z ≠ pole := fun h => hpole (h ▸ hsub hz)
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 hzp
    obtain ⟨x, hx, hfx⟩ := hbij.surjOn (hsub hz)
    obtain ⟨v, hv, rfl⟩ := hx
    refine ⟨v, hv, hfx, w, ?_, ?_⟩
    · change pt w ∈ I.fill
      rw [show pt w = z from hw]; exact hz
    · have hex : ∃ x, x ∈ disc ∧ M.diskChart x = pt w :=
        ⟨pt v, ⟨v, hv, rfl⟩, hfx.trans hw.symm⟩
      have hsp := Classical.epsilon_spec hex
      have hinv : InverseOn M.diskChart disc (pt w) = pt v :=
        hbij.injOn hsp.1 ⟨v, hv, rfl⟩ (hsp.2.trans (hw.trans hfx.symm))
      change value (InverseOn M.diskChart disc (pt w)) = v
      rw [hinv]
      rfl
  have hbdd : Bornology.IsBounded ((localCoord (InverseOn M.diskChart disc)) '' (pt ⁻¹' I.fill)) := by
    refine (Metric.isBounded_ball (x := (0 : ℂ)) (r := 1)).subset ?_
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨x, hx, hfx⟩ := hbij.surjOn (hsub hw)
    have hex : ∃ x, x ∈ disc ∧ M.diskChart x = pt w := ⟨x, hx, hfx⟩
    have hsp := Classical.epsilon_spec hex
    obtain ⟨v, hv, hv'⟩ := hsp.1
    change value (InverseOn M.diskChart disc (pt w)) ∈ D
    rw [show InverseOn M.diskChart disc (pt w) = pt v from hv'.symm]
    exact hv
  have h0S : (0 : ℂ) ∈ (localCoord (InverseOn M.diskChart disc)) '' (pt ⁻¹' I.fill) := by
    obtain ⟨v, hv, hfv, hvS⟩ := key _ h0
    have : pt v = pt 0 := hbij.injOn ⟨v, hv, rfl⟩ ⟨0, h0D, rfl⟩ (hfv.trans hM.2.2.1.symm)
    rwa [OnePoint.coe_injective this] at hvS
  refine ⟨h0, hsub, fun z hz => ?_⟩
  obtain ⟨v, hv, hfv, hvS⟩ := key z hz
  refine ⟨v, hv, ?_, hfv⟩
  have := (Metric.dist_le_diam_of_mem hbdd hvS h0S).trans hd
  rwa [dist_zero_right] at this

theorem normal_map (μ : Measure ℝ) (v : ℝ) (h : NormalAt μ 0 v) : μ = gaussianReal 0 v.toNNReal := by
  have := h.1
  refine Measure.ext_of_charFun ?_
  funext t
  have h1 := h.2.2 t
  rw [charFun_apply_real, charFun_gaussianReal]
  have h2 : ∀ x : ℝ, Complex.exp (t * x * Complex.I) = cis (t*x) := by
    intro x
    unfold cis
    push_cast
    ring_nf
  simp only [h2, h1, charGaussian]
  congr 1
  rw [Real.coe_toNNReal _ h.2.1]
  push_cast
  ring

end Free

/-! ### General facts on conditional laws -/

/-- A conditional law read on test functions. -/
theorem xw_given_lintegral {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] {P : Measure Ω} {F : Ω → X} {G : Ω → Y} {K : X → Measure Y}
    (h : Given P F G K) (hF : Measurable F) (hG : Measurable G) {φ : X → ℝ≥0∞}
    (hφ : Measurable φ) {B : Set Y} (hB : MeasurableSet B) :
    ∫⁻ ω in G ⁻¹' B, φ (F ω) ∂P = ∫⁻ a, φ a * K a B ∂P.map F := by
  obtain ⟨-, -, hK, -, hI⟩ := h
  have hKB : AEMeasurable (fun a => K a B) (P.map F) :=
    (Measure.measurable_coe hB).comp_aemeasurable hK
  have e : (P.restrict (G ⁻¹' B)).map F = (P.map F).withDensity (fun a => K a B) := by
    ext A hA
    rw [Measure.map_apply hF hA, Measure.restrict_apply (hF hA), withDensity_apply _ hA,
      Measure.restrict_map hF hA, lintegral_map' _ hF.aemeasurable]
    · exact hI A B hA hB
    · rw [← Measure.restrict_map hF hA]
      exact hKB.restrict
  calc ∫⁻ ω in G ⁻¹' B, φ (F ω) ∂P = ∫⁻ a, φ a ∂(P.restrict (G ⁻¹' B)).map F :=
        (lintegral_map hφ hF).symm
    _ = ∫⁻ a, φ a ∂(P.map F).withDensity (fun a => K a B) := by rw [e]
    _ = ∫⁻ a, ((fun a => K a B) * φ) a ∂P.map F :=
        lintegral_withDensity_eq_lintegral_mul₀ hKB hφ.aemeasurable
    _ = ∫⁻ a, φ a * K a B ∂P.map F := lintegral_congr fun a => mul_comm _ _

theorem xw_map_withDensity {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] (P : Measure Ω)
    {F : Ω → X} (hF : Measurable F) {w : X → ℝ≥0∞} (hw : AEMeasurable w (P.map F)) :
    (P.withDensity fun ω => w (F ω)).map F = (P.map F).withDensity w := by
  ext A hA
  rw [Measure.map_apply hF hA, withDensity_apply _ (hF hA), withDensity_apply _ hA,
    Measure.restrict_map hF hA, lintegral_map' _ hF.aemeasurable]
  rw [← Measure.restrict_map hF hA]
  exact hw.restrict

/-- A conditional law does not change under a density that is read from the condition. -/
theorem xw_given_withDensity {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] {P : Measure Ω} {F : Ω → X} {G : Ω → Y} {K : X → Measure Y}
    (h : Given P F G K) (hF : Measurable F) (hG : Measurable G) {w : X → ℝ≥0∞}
    (hw : Measurable w) : Given (P.withDensity fun ω => w (F ω)) F G K := by
  have hm : (P.withDensity fun ω => w (F ω)).map F = (P.map F).withDensity w :=
    xw_map_withDensity P hF hw.aemeasurable
  have hac : (P.map F).withDensity w ≪ P.map F := withDensity_absolutelyContinuous _ _
  refine ⟨hF.aemeasurable, hG.aemeasurable, ?_, ?_, fun A B hA hB => ?_⟩
  · rw [hm]; exact h.2.2.1.mono_ac hac
  · rw [hm]; exact hac.ae_le h.2.2.2.1
  have hKB : AEMeasurable (fun a => K a B) (P.map F) :=
    (Measure.measurable_coe hB).comp_aemeasurable h.2.2.1
  have l : (P.withDensity fun ω => w (F ω)) {ω | F ω ∈ A ∧ G ω ∈ B}
      = ∫⁻ a, A.indicator w a * K a B ∂P.map F := by
    have e : {ω | F ω ∈ A ∧ G ω ∈ B} = F ⁻¹' A ∩ G ⁻¹' B := rfl
    rw [← xw_given_lintegral h hF hG (hw.indicator hA) hB, e,
      withDensity_apply _ ((hF hA).inter (hG hB)), ← Measure.restrict_restrict (hF hA),
      ← lintegral_indicator (hF hA)]
    rfl
  rw [l]
  refine Eq.trans ?_ (lintegral_map' (f := fun a => K a B) (g := F) ?_ hF.aemeasurable)
  swap
  · rw [← Measure.restrict_map hF hA, hm]
    exact (hKB.mono_ac hac).restrict
  rw [← Measure.restrict_map hF hA, hm, restrict_withDensity hA,
    lintegral_withDensity_eq_lintegral_mul₀ hw.aemeasurable hKB.restrict, ← lintegral_indicator hA]
  refine lintegral_congr fun a => ?_
  by_cases ha : a ∈ A
  · simp [ha]
  · simp [ha]

/-- A Markov version of an almost everywhere probability kernel. -/
theorem xw_kernel {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [Nonempty β]
    (μ : Measure α) (K : α → Measure β) (hK : AEMeasurable K μ)
    (hp : ∀ᵐ a ∂μ, IsProbabilityMeasure (K a)) :
    ∃ κ : Kernel α β, IsMarkovKernel κ ∧ ∀ᵐ a ∂μ, κ a = K a := by
  set K' := hK.mk K
  have hm : Measurable K' := hK.measurable_mk
  have hS : MeasurableSet {a | K' a univ = 1} :=
    (measurableSet_singleton 1).preimage ((Measure.measurable_coe MeasurableSet.univ).comp hm)
  set f : α → Measure β := fun a =>
    if K' a univ = 1 then K' a else Measure.dirac (Classical.arbitrary β) with hf
  have hfm : Measurable f := Measurable.ite hS hm measurable_const
  refine ⟨⟨f, hfm⟩, ⟨fun a => ?_⟩, ?_⟩
  · show IsProbabilityMeasure (f a)
    by_cases h : K' a univ = 1
    · rw [hf]; simp only [h, if_true]; exact ⟨h⟩
    · rw [hf]; simp only [h, if_false]; infer_instance
  · filter_upwards [hK.ae_eq_mk, hp] with a h1 h2
    have h : K' a univ = 1 := by
      show (hK.mk K a) univ = 1
      rw [← h1]; exact h2.measure_univ
    show f a = K a
    rw [hf]; simp only [h, if_true]; exact h1.symm

/-- The chain read down `d` steps: a function of the cut `i` becomes, against every function of the
tail from `i + d` on, a function of the cut `i + d`. -/
theorem xw_descend {α : Type} [MeasurableSpace α] (Q : Measure (ℕ → α)) (κ : ℕ → Kernel α α)
    [∀ i, IsMarkovKernel (κ i)]
    (hQ : ∀ i (f : (ℕ → α) × α → ℝ≥0∞), Measurable f →
      ∫⁻ I, f (fun k => I (i+1+k), I i) ∂Q = ∫⁻ I, ∫⁻ J, f (fun k => I (i+1+k), J) ∂κ i (I (i+1)) ∂Q)
    (d : ℕ) : ∀ (i : ℕ) (h : α → ℝ≥0∞), Measurable h → ∃ h' : α → ℝ≥0∞, Measurable h' ∧
      ∀ F : (ℕ → α) → ℝ≥0∞, Measurable F →
        ∫⁻ I, F (fun k => I (i+d+k)) * h (I i) ∂Q
          = ∫⁻ I, F (fun k => I (i+d+k)) * h' (I (i+d)) ∂Q := by
  induction d with
  | zero => exact fun i h hh => ⟨h, hh, fun F _ => rfl⟩
  | succ d ih =>
    intro i h hh
    set h1 : α → ℝ≥0∞ := fun J => ∫⁻ x, h x ∂κ i J with hh1
    have h1m : Measurable h1 := hh.lintegral_kernel
    obtain ⟨h', h'm, H⟩ := ih (i+1) h1 h1m
    refine ⟨h', h'm, fun F hF => ?_⟩
    have e : i+(d+1) = i+1+d := by omega
    set f : (ℕ → α) × α → ℝ≥0∞ := fun a => F (fun k => a.1 (d+k)) * h a.2 with hf
    have hfm : Measurable f :=
      (hF.comp ((Measurable.of_eval fun k => measurable_pi_apply (d+k)).comp measurable_fst)).mul
        (hh.comp measurable_snd)
    have step := hQ i f hfm
    have a1 : ∀ I : ℕ → α, (fun k => I (i+1+(d+k))) = fun k => I (i+(d+1)+k) := by
      intro I; funext k; congr 1; omega
    simp only [hf, a1] at step
    rw [step]
    have a2 : ∀ I : ℕ → α, ∫⁻ J, F (fun k => I (i+(d+1)+k)) * h J ∂κ i (I (i+1))
        = F (fun k => I (i+(d+1)+k)) * h1 (I (i+1)) := fun I => lintegral_const_mul _ hh
    simp only [a2]
    rw [e]
    exact H F hF

/-! ### The wiring -/

set_option maxHeartbeats 1600000 in
theorem chainCoupling_of (p : PairParameters) (hp : p.good) (h79 : N79_1) (h801 : N80_1)
    (h802 : N80_2) (hEnt : Entrance) (hEdge : EdgeAngleBorel) (hCE : CoupledExtension p) :
    ChainCoupling p := by
  intro M hM hm s μ hs R₀ hR _ _
  have : StandardBorelSpace AnnularCut := cut_standard
  have : StandardBorelSpace OuterObservation := outer_standard
  have hsel := hs
  obtain ⟨hsmono, hstop, hμ, -⟩ := hsel
  have hμp : ∀ n, IsProbabilityMeasure (μ n) := fun n => (hμ n).1
  have hμae : ∀ n, ∀ᵐ I ∂μ n, I.marked ∧ I.separated ∧ I.outer = M ∧ I.modulus = s n ∧
      0 < I.successProbability p ∧
      ∀ i < n, ∀ᵐ J ∂I.growthLaw p (s i), J.marked ∧ J.separated := fun n => (hμ n).2
  have hmatched : ∀ I : AnnularCut, I.outer = M → I.outer.matched p := fun I h => h ▸ hm
  obtain ⟨I₀, h₀⟩ := (hμae 0).exists
  have : Nonempty AnnularCut := ⟨I₀⟩
  have : Nonempty (markedHistory M) := ⟨(fun _ => I₀, 0)⟩
  have hx : ∀ k, Measurable (fun x : markedHistory M => x.1 k) := fun k =>
    (measurable_pi_apply k).comp measurable_fst
  have hspos : ∀ n, 0 < s n := by
    intro n
    obtain ⟨I, h⟩ := (hμae n).exists
    have := h.1.2.2.2.1
    rwa [h.2.2.2.1] at this
  -- growth measurability
  have hgm : AnnularCut.growthMeasurable p :=
    (h79 p I₀ hp h₀.1 h₀.2.1 (hmatched _ h₀.2.2.1)).2.2.2.2.2.2.1
  have meas : ∀ (lam' : Measure AnnularCut) [IsFiniteMeasure lam'] (c : ℝ), 0 < c →
      (∀ᵐ I ∂lam', I.marked ∧ I.separated ∧ I.outer = M ∧ c < I.modulus) →
      AEMeasurable (fun I => I.growthLaw p c) lam' ∧
        AEMeasurable (fun I => I.successProbability p) lam' := by
    intro lam' _ c hc hae
    have he : MeasurableEmbedding (fun I : AnnularCut => (I, c)) := measurableEmbedding_prod_mk_right c
    have h1 := hgm (lam'.map (fun I => (I, c))) inferInstance (by
      rw [he.ae_map_iff]
      filter_upwards [hae] with I hI
      exact ⟨hI.1, hI.2.1, hmatched _ hI.2.2.1, hc, hI.2.2.2⟩)
    exact ⟨he.aemeasurable_map_iff.1 h1.1, he.aemeasurable_map_iff.1 h1.2⟩
  have hμg : ∀ n, ∀ᵐ I ∂μ n, IsProbabilityMeasure (I.gaussian p) := fun n =>
    (hμae n).mono fun I h => IGBlueprint.QLines.gaussian_prob p I h.1
  have hHμ : ∀ n, AEMeasurable (fun I => I.successProbability p) (μ n) := by
    intro n
    have := hμp n
    refine (meas (μ n) (s n/2) (half_pos (hspos n)) ((hμae n).mono fun I h => ?_)).2
    exact ⟨h.1, h.2.1, h.2.2.1, by rw [h.2.2.2.1]; exact half_lt_self (hspos n)⟩
  have hKμ : ∀ i n, i < n → AEMeasurable (fun I => I.growthLaw p (s i)) (μ n) := by
    intro i n hin
    have := hμp n
    refine (meas (μ n) (s i) (hspos i) ((hμae n).mono fun I h => ?_)).1
    exact ⟨h.1, h.2.1, h.2.2.1, by rw [h.2.2.2.1]; exact hsmono hin⟩
  have hHle : ∀ n, ∀ᵐ I ∂μ n, I.successProbability p ≤ 1 := by
    intro n
    filter_upwards [hμg n] with I hI
    unfold AnnularCut.successProbability
    exact prob_le_one
  obtain ⟨ν, hνdef⟩ : ∃ ν : ℕ → Measure AnnularCut, ν = fun n => removeSelection p (μ n) := ⟨_, rfl⟩
  have hνd : ∀ n, ν n = (μ n).withDensity (fun I => (I.successProbability p)⁻¹) := fun n => by
    rw [hνdef]; rfl
  have hνμ : ∀ n, ν n ≪ μ n := fun n => by
    rw [hνd]; exact withDensity_absolutelyContinuous _ _
  have hνσ : ∀ n, SigmaFinite (ν n) := by
    intro n
    have := hμp n
    rw [hνd]
    refine SigmaFinite.withDensity_of_ne_top ?_
    filter_upwards [hμae n] with I hI
    exact ENNReal.inv_ne_top.2 hI.2.2.2.2.1.ne'
  -- the cuts grown from a cut of level n
  have hG : ∀ n, ∀ᵐ I ∂μ n, ∀ i < n, IsProbabilityMeasure (I.growthLaw p (s i)) ∧
      ∀ᵐ J ∂I.growthLaw p (s i), (J.marked ∧ J.separated ∧ J.outer = M ∧ J.modulus = s i) ∧
        I.stub.StrictPrefix J.stub := by
    intro n
    filter_upwards [hμae n, hμg n] with I hI hIg i hin
    have hsi : s i ∈ Ioo 0 I.modulus := ⟨hspos i, by rw [hI.2.2.2.1]; exact hsmono hin⟩
    have hgr := ((h79 p I hp hI.1 hI.2.1 (hmatched _ hI.2.2.1)).2.2.2.2.2.2.2 (s i) hsi).1
    have hprob : IsProbabilityMeasure (I.growthLaw p (s i)) :=
      (Measure.isProbabilityMeasure_map_iff hgr.1).2 hIg
    refine ⟨hprob, ?_⟩
    have hS : MeasurableSet {J : AnnularCut | J.outer = M ∧ J.modulus = s i ∧ I.stub.StrictPrefix J.stub} := by
      refine (Free.cut_outer (measurableSet_singleton M)).inter
        ((Free.cut_modulus (measurableSet_singleton (s i))).inter ?_)
      exact (measurable_const.prodMk Free.cut_stub :
        Measurable (fun J : AnnularCut => (I.stub, J.stub))) Free.measurable_strictPrefix
    have h4 : ∀ᵐ J ∂I.growthLaw p (s i),
        J.outer = M ∧ J.modulus = s i ∧ I.stub.StrictPrefix J.stub := by
      unfold AnnularCut.growthLaw
      rw [ae_map_iff hgr.1 hS]
      filter_upwards [hgr.2.1] with h hh
      obtain ⟨A, -, hA⟩ := hh
      exact ⟨hA.1.trans hI.2.2.1, hA.2.2.1, hA.2.2.2.2.1⟩
    filter_upwards [h4, hI.2.2.2.2.2 i hin] with J hJ hJ'
    exact ⟨⟨hJ'.1, hJ'.2, hJ.1, hJ.2.1⟩, hJ.2.2⟩
  -- the pair laws of the given entrance law determine one level from a higher one
  have hbindν : ∀ i n, i < n → ν i = (ν n).bind (fun I => I.growthLaw p (s i)) := by
    intro i n hin
    obtain ⟨-, -, hK, -, hI⟩ := hR.2.1 i n hin
    have hn : R₀.map (fun x => x.1 n) = ν n := by rw [hνdef]; exact (hR.1 n).1
    have hi : R₀.map (fun x => x.1 i) = ν i := by rw [hνdef]; exact (hR.1 i).1
    rw [hn] at hK
    ext B hB
    rw [Measure.bind_apply hB hK, ← hi, Measure.map_apply (hx i) hB]
    have h := hI univ B MeasurableSet.univ hB
    simp only [mem_univ, true_and, preimage_univ, Measure.restrict_univ] at h
    refine h.trans ?_
    rw [← hn, lintegral_map']
    · rw [hn]; exact (Measure.measurable_coe hB).comp_aemeasurable hK
    · exact (hx n).aemeasurable
  -- the free Markov chain with these pair laws
  have hsemi : ∀ i n, i+1 < n → ∀ᵐ I ∂μ n, I.growthLaw p (s i) =
      (I.growthLaw p (s (i+1))).bind (fun J => J.growthLaw p (s i)) := by
    intro i n hin
    filter_upwards [hμae n, hμg n, hG n] with I hI hIg hIG
    have hmI := hmatched _ hI.2.2.1
    have hsi1 : s (i+1) ∈ Ioo 0 I.modulus := ⟨hspos _, by rw [hI.2.2.2.1]; exact hsmono hin⟩
    have hsi : s i ∈ Ioo 0 I.modulus :=
      ⟨hspos _, by rw [hI.2.2.2.1]; exact hsmono (by omega)⟩
    have hsii : s i < s (i+1) := hsmono (Nat.lt_succ_self i)
    have h791 := (h79 p I hp hI.1 hI.2.1 hmI).2.2.2.2.2.2.2
    obtain ⟨hprob, hJ⟩ := hIG (i+1) hin
    have hKi : AEMeasurable (fun J => J.growthLaw p (s i)) (I.growthLaw p (s (i+1))) := by
      refine (meas _ (s i) (hspos i) (hJ.mono fun J h => ?_)).1
      exact ⟨h.1.1, h.1.2.1, h.1.2.2.1, by rw [h.1.2.2.2]; exact hsii⟩
    ext B hB
    rw [Measure.bind_apply hB hKi]
    refine Free.growth_semigroup p I (s (i+1)) (s i) (h791 _ hsi1).1 (h791 _ hsi).1 (h791 _ hsi1).2.1
      ⟨hspos i, hsii⟩ (hJ.mono fun J h => ⟨h.1.2.1, ?_⟩) B hB
    exact ((h79 p J hp h.1.1 h.1.2.1 (hmatched _ h.1.2.2.1)).2.2.2.2.2.2.2 (s i)
      ⟨hspos i, by rw [h.1.2.2.2]; exact hsii⟩).1
  have hGν : ∀ n, ∀ᵐ I ∂ν n, ∀ i < n, IsProbabilityMeasure (I.growthLaw p (s i)) ∧
      ∀ᵐ J ∂I.growthLaw p (s i), (J.marked ∧ J.separated ∧ J.outer = M ∧ J.modulus = s i) ∧
        I.stub.StrictPrefix J.stub := fun n => (hνμ n).ae_le (hG n)
  -- the chain
  have hne : Nonempty AnnularCut := ⟨I₀⟩
  have hκ : ∀ i, ∃ κ : Kernel AnnularCut AnnularCut, IsMarkovKernel κ ∧
      ∀ᵐ I ∂ν (i+1), κ I = I.growthLaw p (s i) := fun i =>
    Free.markov_version _ _ ((hKμ i (i+1) (Nat.lt_succ_self i)).mono_ac (hνμ _))
      ((hGν (i+1)).mono fun I h => (h i (Nat.lt_succ_self i)).1)
  choose κ hκm hκe using hκ
  have hνκ : ∀ n, ν n = (ν (n+1)).bind (κ n) := by
    intro n
    rw [hbindν n (n+1) (Nat.lt_succ_self n)]
    exact Measure.bind_congr_right (Filter.EventuallyEq.symm (hκe n))
  obtain ⟨Q, hQe, hQm⟩ := Free.chain ν κ hνκ
  have hQae : ∀ (n : ℕ) (P : AnnularCut → Prop), (∀ᵐ I ∂ν n, P I) → ∀ᵐ x ∂Q, P (x n) := by
    intro n P h
    rw [← hQe n] at h
    exact ae_of_ae_map (measurable_pi_apply n).aemeasurable h
  have hQmarkov : ∀ i (f : (ℕ → AnnularCut) × AnnularCut → ℝ≥0∞), Measurable f →
      ∫⁻ x, f (fun k => x (i+1+k), x i) ∂Q =
        ∫⁻ x, ∫⁻ J, f (fun k => x (i+1+k), J) ∂(x (i+1)).growthLaw p (s i) ∂Q := by
    intro i f hf
    rw [hQm i f hf]
    refine lintegral_congr_ae ?_
    filter_upwards [hQae (i+1) _ (hκe i)] with x hx
    rw [hx]
  have hpair : ∀ d i (Φ : AnnularCut × AnnularCut → ℝ≥0∞), Measurable Φ →
      ∫⁻ x, Φ (x (i+1+d), x i) ∂Q = ∫⁻ I, ∫⁻ J, Φ (I, J) ∂I.growthLaw p (s i) ∂ν (i+1+d) := by
    intro d
    induction d with
    | zero =>
      intro i Φ hΦ
      have hΦ' : Measurable (fun a : AnnularCut × AnnularCut => ∫⁻ y, Φ (a.1, y) ∂κ i a.2) :=
        Measurable.lintegral_kernel_prod_right (κ := (κ i).comap Prod.snd measurable_snd)
          (f := fun a y => Φ (a.1, y))
          (hΦ.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      have h1 := hQm i (fun a => Φ (a.1 0, a.2))
        (hΦ.comp (((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd))
      simp only [Nat.add_zero] at h1 ⊢
      have h2 : ∫⁻ x, ∫⁻ y, Φ (x (i+1), y) ∂κ i (x (i+1)) ∂Q =
          ∫⁻ I, ∫⁻ y, Φ (I, y) ∂κ i I ∂ν (i+1) := by
        rw [← hQe (i+1)]
        exact (lintegral_map (hΦ'.comp (measurable_id.prodMk measurable_id))
          (measurable_pi_apply (i+1))).symm
      rw [h1, h2]
      refine lintegral_congr_ae ?_
      filter_upwards [hκe i] with I hI
      rw [hI]
    | succ d ih =>
      intro i Φ hΦ
      have hΦ' : Measurable (fun a : AnnularCut × AnnularCut => ∫⁻ y, Φ (a.1, y) ∂κ i a.2) :=
        Measurable.lintegral_kernel_prod_right (κ := (κ i).comap Prod.snd measurable_snd)
          (f := fun a y => Φ (a.1, y))
          (hΦ.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      have h1 := hQm i (fun a => Φ (a.1 (d+1), a.2))
        (hΦ.comp (((measurable_pi_apply (d+1)).comp measurable_fst).prodMk measurable_snd))
      have e : i+1+(d+1) = i+1+1+d := by omega
      have h2 := ih (i+1) _ hΦ'
      rw [← e] at h2
      rw [h1, h2]
      have hin : i+1 < i+1+(d+1) := by omega
      refine lintegral_congr_ae ?_
      have h3 : ∀ᵐ I ∂ν (i+1+(d+1)), ∀ᵐ J ∂I.growthLaw p (s (i+1)), κ i J = J.growthLaw p (s i) := by
        have h4 := hκe i
        rw [hbindν (i+1) (i+1+(d+1)) hin] at h4
        exact Free.ae_of_bind _ _ ((hKμ (i+1) _ hin).mono_ac (hνμ _)) h4
      filter_upwards [h3, (hνμ _).ae_le (hsemi i _ hin), hGν (i+1+(d+1))] with I h3I h4I h5I
      have hKi : AEMeasurable (fun J => J.growthLaw p (s i)) (I.growthLaw p (s (i+1))) := by
        obtain ⟨hprob, hJ⟩ := h5I (i+1) hin
        refine (meas _ (s i) (hspos i) (hJ.mono fun J h => ?_)).1
        exact ⟨h.1.1, h.1.2.1, h.1.2.2.1, by rw [h.1.2.2.2]; exact hsmono (Nat.lt_succ_self i)⟩
      have hΦI : Measurable (fun y : AnnularCut => Φ (I, y)) := hΦ.comp measurable_prodMk_left
      rw [h4I, Measure.lintegral_bind hKi hΦI.aemeasurable]
      refine lintegral_congr_ae ?_
      filter_upwards [h3I] with J hJ
      rw [hJ]
  have hpair' : ∀ i n, i < n → ∀ (Φ : AnnularCut × AnnularCut → ℝ≥0∞), Measurable Φ →
      ∫⁻ x, Φ (x n, x i) ∂Q = ∫⁻ I, ∫⁻ J, Φ (I, J) ∂I.growthLaw p (s i) ∂ν n := by
    intro i n hin Φ hΦ
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hin)
    exact hpair d i Φ hΦ
  have hQσ : SigmaFinite Q := by
    have : SigmaFinite (Q.map fun x => x 0) := by rw [hQe 0]; exact hνσ 0
    exact SigmaFinite.of_map Q (measurable_pi_apply 0).aemeasurable this
  have hgiven : ∀ i n, i < n → Given Q (fun x => x n) (fun x => x i) (fun J => J.growthLaw p (s i)) := by
    intro i n hin
    have hKν : AEMeasurable (fun I => I.growthLaw p (s i)) (ν n) := (hKμ i n hin).mono_ac (hνμ n)
    refine ⟨(measurable_pi_apply n).aemeasurable, (measurable_pi_apply i).aemeasurable, ?_, ?_, ?_⟩
    · rw [hQe n]; exact hKν
    · rw [hQe n]; exact (hGν n).mono fun I h => (h i hin).1
    intro A B hA hB
    have h1 := hpair' i n hin ((A ×ˢ B).indicator 1) (measurable_one.indicator (hA.prod hB))
    have e1 : ∫⁻ x, (A ×ˢ B).indicator (1 : AnnularCut × AnnularCut → ℝ≥0∞) (x n, x i) ∂Q =
        Q {x | x n ∈ A ∧ x i ∈ B} := by
      have hm : Measurable (fun x : ℕ → AnnularCut => (x n, x i)) :=
        (measurable_pi_apply n).prodMk (measurable_pi_apply i)
      have : MeasurableSet {x : ℕ → AnnularCut | x n ∈ A ∧ x i ∈ B} := hm (hA.prod hB)
      rw [← lintegral_indicator_one this]
      refine lintegral_congr fun x => ?_
      simp only [indicator_apply, mem_prod, mem_setOf_eq, Pi.one_apply]
    have e2 : ∀ I : AnnularCut, ∫⁻ J, (A ×ˢ B).indicator (1 : AnnularCut × AnnularCut → ℝ≥0∞) (I, J)
        ∂I.growthLaw p (s i) = A.indicator (fun I => I.growthLaw p (s i) B) I := by
      intro I
      by_cases hI : I ∈ A
      · rw [indicator_of_mem hI, ← lintegral_indicator_one hB]
        refine lintegral_congr fun J => ?_
        simp only [indicator_apply, mem_prod, hI, true_and, Pi.one_apply]
      · rw [indicator_of_notMem hI]
        have : ∀ J, (A ×ˢ B).indicator (1 : AnnularCut × AnnularCut → ℝ≥0∞) (I, J) = 0 := fun J =>
          indicator_of_notMem (fun h => hI h.1) _
        simp only [this, lintegral_zero]
    rw [e1] at h1
    rw [h1]
    simp only [e2]
    have hKB : AEMeasurable (fun I => I.growthLaw p (s i) B) (Q.map fun x => x n) := by
      rw [hQe n]; exact (Measure.measurable_coe hB).comp_aemeasurable hKν
    rw [lintegral_indicator hA, ← hQe n]
    exact Free.setLintegral_law Q (fun x => x n) (measurable_pi_apply n).aemeasurable _ hKB A hA
  have hQn : ∀ n, Q.map (fun I => I n) = removeSelection p (μ n) := fun n => by rw [hQe n, hνdef]
  have hν : ∀ m, SigmaFinite (removeSelection p (μ m)) := fun m => by
    have := hνσ m
    rwa [hνdef] at this
  have hQσn : ∀ n, SigmaFinite (Q.map fun I => I n) := fun n => by rw [hQn n]; exact hν n
  have hac : ∀ m, removeSelection p (μ m) ≪ μ m := fun m => withDensity_absolutelyContinuous _ _
  have hcut : ∀ m, ∀ᵐ I ∂removeSelection p (μ m),
      I.marked ∧ I.separated ∧ I.outer = M ∧ I.modulus = s m := fun m =>
    (hac m).ae_le ((hμae m).mono fun I h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
  -- the geometry of the deep cuts
  obtain ⟨c1, s1, -, hfill⟩ := (h801 p hp M hM hm).1
  obtain ⟨s2, -, h2⟩ := h802 p hp M hM hm (1/2) ⟨by norm_num, by norm_num⟩
  obtain ⟨n0, hn0⟩ := eventually_atTop.1
    (hstop.eventually_ge_atTop (max (max s1 (s2+1)) (Real.log 16 + 1)))
  have hn1 : ∀ n, n0 ≤ n → s1 ≤ s n := fun n hn =>
    (le_max_left _ _).trans ((le_max_left _ _).trans (hn0 n hn))
  have hn2 : ∀ n, n0 ≤ n → s2 + 1 ≤ s n := fun n hn =>
    (le_max_right _ _).trans ((le_max_left _ _).trans (hn0 n hn))
  have hn3 : ∀ n, n0 ≤ n → Real.log 16 + 1 ≤ s n := fun n hn => (le_max_right _ _).trans (hn0 n hn)
  have hzero : ∀ I : AnnularCut, I.marked → pt 0 ∈ I.fill := by
    intro I hI
    obtain ⟨-, -, -, -, -, -, -, ⟨e, he, hstub, -⟩, -⟩ := hI
    have h1 : pt 0 ∈ I.stub.trace := by
      rw [hstub]
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, N27_1.PrefixState.start_prefixTo he I.time⟩
    intro h2
    exact (connectedComponentIn_subset _ _ h2) h1
  have hgeom : ∀ (n : ℕ) (I : AnnularCut), n0 ≤ n → I.marked → I.outer = M → I.modulus = s n →
      pt 0 ∈ I.fill ∧ I.fill ⊆ M.region ∧ ∀ z ∈ I.fill, ∃ v : ℂ, v ∈ D ∧
        ‖v‖ ≤ 8*Real.exp (-I.modulus) ∧ M.diskChart (pt v) = z := by
    intro n I hn h1 h2 h3
    exact Free.cut_geometry M hM I h1 h2 (hfill I h1 h2 (by rw [h3]; exact hn1 n hn)).2.1
  have hGood : ∀ n, ∀ᵐ I ∂ν n, I.marked ∧ I.separated ∧ I.outer = M ∧ I.modulus = s n := fun n =>
    (hνμ n).ae_le ((hμae n).mono fun I h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
  have hpre : ∀ i n, i < n → ∀ᵐ x ∂Q, (x n).stub.StrictPrefix (x i).stub := by
    intro i n hin
    have hT : MeasurableSet {a : AnnularCut × AnnularCut | a.1.stub.StrictPrefix a.2.stub}ᶜ :=
      (((Free.cut_stub.comp measurable_fst).prodMk (Free.cut_stub.comp measurable_snd) :
        Measurable (fun a : AnnularCut × AnnularCut => (a.1.stub, a.2.stub)))
          Free.measurable_strictPrefix).compl
    have h1 := hpair' i n hin _ (measurable_one.indicator hT)
    have h2 : ∫⁻ I, ∫⁻ J, ({a : AnnularCut × AnnularCut | a.1.stub.StrictPrefix a.2.stub}ᶜ).indicator
        (1 : AnnularCut × AnnularCut → ℝ≥0∞) (I, J) ∂I.growthLaw p (s i) ∂ν n = 0 := by
      rw [← lintegral_zero (μ := ν n)]
      refine lintegral_congr_ae ?_
      filter_upwards [hGν n] with I hI
      rw [← lintegral_zero (μ := I.growthLaw p (s i))]
      refine lintegral_congr_ae ?_
      filter_upwards [(hI i hin).2] with J hJ
      exact indicator_of_notMem (fun h : (I, J) ∈ {a : AnnularCut × AnnularCut | a.1.stub.StrictPrefix a.2.stub}ᶜ =>
        h hJ.2) _
    rw [h2, lintegral_eq_zero_iff (by
      exact (measurable_one.indicator hT).comp
        ((measurable_pi_apply n).prodMk (measurable_pi_apply i)))] at h1
    filter_upwards [h1] with x hx
    by_contra hc
    have : (x n, x i) ∈ {a : AnnularCut × AnnularCut | a.1.stub.StrictPrefix a.2.stub}ᶜ := hc
    rw [indicator_of_mem this] at hx
    exact one_ne_zero hx
  have hsupp : ∀ᵐ x ∂Q, (∀ n, (x n).marked ∧ (x n).separated ∧ (x n).outer = M ∧ (x n).modulus = s n) ∧
      (⋃ n, (x n).region) = M.region \ {pt 0} ∧ ∀ i n, i < n → (x n).stub.StrictPrefix (x i).stub := by
    have h1 : ∀ᵐ x ∂Q, ∀ n, (x n).marked ∧ (x n).separated ∧ (x n).outer = M ∧ (x n).modulus = s n :=
      ae_all_iff.2 fun n => hQae n _ (hGood n)
    have h2 : ∀ᵐ x ∂Q, ∀ i n, i < n → (x n).stub.StrictPrefix (x i).stub := by
      refine ae_all_iff.2 fun i => ae_all_iff.2 fun n => ?_
      by_cases h : i < n
      · exact (hpre i n h).mono fun x hx _ => hx
      · exact ae_of_all _ fun x h' => absurd h' h
    filter_upwards [h1, h2] with x hx hx2
    refine ⟨hx, ?_, hx2⟩
    have hreg : ∀ n, (x n).region = M.region \ (x n).fill := fun n => by
      unfold AnnularCut.region
      rw [(hx n).2.2.1]
    apply Subset.antisymm
    · refine iUnion_subset fun n => ?_
      rw [hreg n]
      intro z hz
      refine ⟨hz.1, fun h => hz.2 ?_⟩
      rw [mem_singleton_iff.1 h]
      exact hzero _ (hx n).1
    · rintro z ⟨hz, hz0⟩
      have hbij : BijOn M.diskChart disc M.region := hM.2.2.2.1.1.2.2.1
      obtain ⟨y, ⟨v, hv, rfl⟩, hfy⟩ := hbij.surjOn hz
      have hv0 : v ≠ 0 := by
        rintro rfl
        exact hz0 (mem_singleton_iff.2 (hfy.symm.trans hM.2.2.1))
      have htend : Tendsto (fun n => 8*Real.exp (-s n)) atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hstop).const_mul 8
      obtain ⟨n, hn, hn'⟩ := ((htend.eventually_lt_const (norm_pos_iff.2 hv0)).and
        (eventually_ge_atTop n0)).exists
      refine mem_iUnion.2 ⟨n, ?_⟩
      rw [hreg n]
      refine ⟨hz, fun hzf => ?_⟩
      obtain ⟨v', hv', hnv', hfv'⟩ := (hgeom n _ hn' (hx n).1 (hx n).2.2.1 (hx n).2.2.2).2.2 z hzf
      have : pt v' = pt v := hbij.injOn ⟨v', hv', rfl⟩ ⟨v, hv, rfl⟩ (hfv'.trans hfy.symm)
      rw [OnePoint.coe_injective this, (hx n).2.2.2] at hnv'
      exact absurd (hnv'.trans_lt hn) (lt_irrefl _)
  have hgiv := hgiven
  have hQm := hQmarkov
  obtain ⟨R, hRQ, hTf, hTC⟩ := hCE h79 M hM hm s hspos hsmono hstop Q hQσ hQσn hsupp hgiv hQm
  have hRn : ∀ n, R.map (fun x : markedHistory M => x.1 n) = removeSelection p (μ n) := by
    intro n
    rw [← hQn n, ← hRQ, Measure.map_map (measurable_pi_apply n) measurable_fst]
    rfl
  -- the conditional law of the field given one cut
  have hfield : ∀ n, Conditional R (fun x => x.1 n) id
      (fun J P => HasLawOn P (fun x => restrictField J.window x.2) (J.gaussian p)) := by
    intro n
    obtain ⟨K, hK, hKP⟩ := hTf n
    set T : markedHistory M → (ℕ → AnnularCut) := fun x k => x.1 (n + k) with hTdef
    have hTm : Measurable T := Measurable.of_eval fun k => hx (n + k)
    obtain ⟨K1, hK1m, hK1⟩ := xw_kernel (R.map T) K hK.2.2.1 hK.2.2.2.1
    have hG1 : Given R T id K1 := xc_given_congr hK hK1
    have := hν n
    obtain ⟨g, hg0, hgm, hgi⟩ :=
      exists_pos_lintegral_lt_of_sigmaFinite (removeSelection p (μ n)) (ε := 1) one_ne_zero
    set ρ : AnnularCut → ℝ≥0∞ := fun J => (g J : ℝ≥0∞) with hρ
    have hρm : Measurable ρ := hgm.coe_nnreal_ennreal
    set w : (ℕ → AnnularCut) → ℝ≥0∞ := fun t => ρ (t 0) with hw
    have hwm : Measurable w := hρm.comp (measurable_pi_apply 0)
    set R' := R.withDensity (fun x => w (T x)) with hR'
    have : IsFiniteMeasure R' := by
      refine isFiniteMeasure_withDensity (ne_of_lt ?_)
      have e : ∫⁻ x, w (T x) ∂R = ∫⁻ J, ρ J ∂removeSelection p (μ n) := by
        rw [← hRn n, lintegral_map hρm (hx n)]
        rfl
      rw [e]
      exact hgi.trans ENNReal.one_lt_top
    have hG2 : Given R' T id K1 := xw_given_withDensity hG1 hTm measurable_id hwm
    have hP' : ∀ᵐ t ∂R'.map T, HasLawOn (K1 t) (fun x => restrictField (t 0).window x.2)
        ((t 0).gaussian p) := by
      have h1 : ∀ᵐ t ∂R.map T, HasLawOn (K1 t) (fun x => restrictField (t 0).window x.2)
          ((t 0).gaussian p) := by
        filter_upwards [hKP, hK1] with t a b
        rw [b]; exact a
      have hac' : R'.map T ≪ R.map T := by
        rw [hR', xw_map_withDensity R hTm hwm.aemeasurable]
        exact withDensity_absolutelyContinuous _ _
      exact hac'.ae_le h1
    obtain ⟨K2, hK2, hK2a⟩ := xc_given_tower R' hTm measurable_id
      (e := fun t => t 0) (measurable_pi_apply 0) K1 hG2 hP'
    simp only [hTdef, Nat.add_zero] at hK2 hK2a
    have hback : R'.withDensity (fun x => (ρ (x.1 n))⁻¹) = R := by
      have e : (fun x : markedHistory M => (ρ (x.1 n))⁻¹) = (fun x => w (T x))⁻¹ := rfl
      rw [e, hR']
      refine withDensity_inv_same (hwm.comp hTm) (ae_of_all _ fun x => ?_)
        (ae_of_all _ fun x => ENNReal.coe_ne_top)
      exact ENNReal.coe_ne_zero.2 (hg0 _).ne'
    have hG3 : Given (R'.withDensity (fun x => (ρ (x.1 n))⁻¹)) (fun x => x.1 n) id K2 :=
      xw_given_withDensity (F := fun x : markedHistory M => x.1 n) (w := fun J => (ρ J)⁻¹)
        hK2 (hx n) measurable_id hρm.inv
    rw [hback] at hG3
    refine ⟨K2, hG3, ?_⟩
    have hcut' : ∀ᵐ J ∂removeSelection p (μ n), J.marked ∧ J.outer = M :=
      (hcut n).mono fun J h => ⟨h.1, h.2.2.1⟩
    have hR'n : R'.map (fun x => x.1 n) = (removeSelection p (μ n)).withDensity ρ := by
      rw [← hRn n]
      exact xw_map_withDensity R (hx n) hρm.aemeasurable
    have hequiv : removeSelection p (μ n) ≪ R'.map (fun x => x.1 n) := by
      rw [hR'n]
      exact withDensity_absolutelyContinuous' hρm.aemeasurable
        (ae_of_all _ fun J => ENNReal.coe_ne_zero.2 (hg0 J).ne')
    rw [hRn n]
    filter_upwards [hequiv.ae_le (show ∀ᵐ a ∂R'.map (fun x => x.1 n), ∃ σ : Measure (ℕ → AnnularCut),
        IsProbabilityMeasure σ ∧ K2 a = σ.bind K1 ∧ ∀ᵐ t ∂σ, t 0 = a ∧
          HasLawOn (K1 t) (fun x => restrictField (t 0).window x.2) ((t 0).gaussian p) from hK2a),
      hcut'] with a ha haM
    obtain ⟨σ, hσ, e, hσa⟩ := ha
    have hf : Measurable (fun y : markedHistory M => restrictField a.window y.2) :=
      (IGBlueprint.Lib.N2_3R.measurable_restrictField
        (xc_cut_window M haM.1 haM.2).2).comp measurable_snd
    refine ⟨hf.aemeasurable, ?_⟩
    rw [e]
    refine xc_bind_map_const σ K1 hf ?_
    filter_upwards [hσa] with t ht
    rw [← ht.1]; exact ht.2.2
  -- the growth given the whole tail
  have hgrowtail : ∀ i n, i < n → Given R (fun x => fun k => x.1 (n + k)) (fun x => x.1 i)
      (fun T => (T 0).growthLaw p (s i)) := by
    intro i n hin
    have hκ : ∀ j, ∃ κ : Kernel AnnularCut AnnularCut, IsMarkovKernel κ ∧
        ∀ᵐ J ∂removeSelection p (μ (j+1)), κ J = J.growthLaw p (s j) := by
      intro j
      have h := hgiv j (j+1) (Nat.lt_succ_self j)
      refine xw_kernel _ _ ?_ ?_
      · rw [← hQn (j+1)]; exact h.2.2.1
      · rw [← hQn (j+1)]; exact h.2.2.2.1
    choose κ hκm hκ using hκ
    have hchain : ∀ j (f : (ℕ → AnnularCut) × AnnularCut → ℝ≥0∞), Measurable f →
        ∫⁻ I, f (fun k => I (j+1+k), I j) ∂Q
          = ∫⁻ I, ∫⁻ J, f (fun k => I (j+1+k), J) ∂κ j (I (j+1)) ∂Q := by
      intro j f hf
      rw [hQm j f hf]
      refine lintegral_congr_ae ?_
      have h : ∀ᵐ I ∂Q, κ j (I (j+1)) = (I (j+1)).growthLaw p (s j) :=
        ae_of_ae_map (f := fun I : ℕ → AnnularCut => I (j+1))
          (p := fun J => κ j J = J.growthLaw p (s j))
          (measurable_pi_apply (j+1)).aemeasurable (by rw [hQn (j+1)]; exact hκ j)
      filter_upwards [h] with I hI
      rw [hI]
    obtain ⟨d, rfl⟩ : ∃ d, n = i + d := ⟨n - i, by omega⟩
    have hpair := hgiv i (i+d) hin
    set T : (ℕ → AnnularCut) → (ℕ → AnnularCut) := fun I k => I (i + d + k) with hTdef
    have hTm : Measurable T := Measurable.of_eval fun k => measurable_pi_apply (i + d + k)
    have hmapT : R.map (fun x => fun k => x.1 (i + d + k)) = Q.map T := by
      rw [← hRQ, Measure.map_map hTm measurable_fst]
      rfl
    have hmap0 : (Q.map T).map (fun t => t 0) = removeSelection p (μ (i+d)) := by
      rw [Measure.map_map (measurable_pi_apply 0) hTm]
      exact hQn (i+d)
    have hgl : AEMeasurable (fun J : AnnularCut => J.growthLaw p (s i))
        (removeSelection p (μ (i+d))) := by rw [← hQn (i+d)]; exact hpair.2.2.1
    have hgp : ∀ᵐ J ∂removeSelection p (μ (i+d)), IsProbabilityMeasure (J.growthLaw p (s i)) := by
      rw [← hQn (i+d)]; exact hpair.2.2.2.1
    have hKT : AEMeasurable (fun t : ℕ → AnnularCut => (t 0).growthLaw p (s i)) (Q.map T) := by
      refine AEMeasurable.comp_measurable (f := fun t : ℕ → AnnularCut => t 0)
        (g := fun J : AnnularCut => J.growthLaw p (s i)) ?_ (measurable_pi_apply 0)
      rw [hmap0]; exact hgl
    refine ⟨(Measurable.of_eval fun k => hx (i + d + k)).aemeasurable, (hx i).aemeasurable,
      by rw [hmapT]; exact hKT, ?_, fun A B hA hB => ?_⟩
    · rw [hmapT]
      refine ae_of_ae_map (f := fun t : ℕ → AnnularCut => t 0)
        (p := fun J => IsProbabilityMeasure (J.growthLaw p (s i)))
        (measurable_pi_apply 0).aemeasurable ?_
      rw [hmap0]; exact hgp
    obtain ⟨h', h'm, H⟩ := xw_descend Q κ hchain d i (B.indicator 1) (measurable_one.indicator hB)
    have hν' := hν (i+d)
    obtain ⟨κ2, hκ2m, hκ2⟩ := xw_kernel _ _ hgl hgp
    -- the law of the cut `i` given the cut `i + d`, read through the chain and read from the pair
    have hone : ∀ φ : AnnularCut → ℝ≥0∞, Measurable φ →
        ∫⁻ I, φ (I (i+d)) * B.indicator 1 (I i) ∂Q
          = ∫⁻ J, φ J * κ2 J B ∂removeSelection p (μ (i+d)) := by
      intro φ hφ
      have h1 := xw_given_lintegral hpair (measurable_pi_apply (i+d)) (measurable_pi_apply i) hφ hB
      rw [hQn (i+d), ← lintegral_indicator ((measurable_pi_apply i) hB)] at h1
      have h2 : ∫⁻ J, φ J * J.growthLaw p (s i) B ∂removeSelection p (μ (i+d))
          = ∫⁻ J, φ J * κ2 J B ∂removeSelection p (μ (i+d)) :=
        lintegral_congr_ae (hκ2.mono fun J h => by simp only [h])
      rw [← h2, ← h1]
      refine lintegral_congr fun I => ?_
      by_cases h : I i ∈ B
      · rw [indicator_of_mem h, indicator_of_mem (show I ∈ (fun I : ℕ → AnnularCut => I i) ⁻¹' B from h)]
        simp
      · rw [indicator_of_notMem h,
          indicator_of_notMem (show I ∉ (fun I : ℕ → AnnularCut => I i) ⁻¹' B from h)]
        simp
    have hh' : h' =ᵐ[removeSelection p (μ (i+d))] fun J => κ2 J B := by
      refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite h'm (Kernel.measurable_coe κ2 hB)
        fun S hS _ => ?_
      have a := H (fun t => S.indicator 1 (t 0))
        ((measurable_one.indicator hS).comp (measurable_pi_apply 0))
      have b := hone (S.indicator 1) (measurable_one.indicator hS)
      have c : ∫⁻ I, S.indicator 1 (I (i+d)) * h' (I (i+d)) ∂Q
          = ∫⁻ J, S.indicator 1 J * h' J ∂removeSelection p (μ (i+d)) := by
        have hf : Measurable fun J : AnnularCut => S.indicator (1 : AnnularCut → ℝ≥0∞) J * h' J :=
          (measurable_one.indicator hS).mul h'm
        rw [← hQn (i+d)]
        exact (lintegral_map hf (measurable_pi_apply (i+d))).symm
      have ind : ∀ u : AnnularCut → ℝ≥0∞, ∫⁻ J, S.indicator 1 J * u J ∂removeSelection p (μ (i+d))
          = ∫⁻ J in S, u J ∂removeSelection p (μ (i+d)) := by
        intro u
        rw [← lintegral_indicator hS]
        refine lintegral_congr fun J => ?_
        by_cases hJ : J ∈ S
        · simp [hJ]
        · simp [hJ]
      rw [← ind h', ← ind (fun J => κ2 J B), ← c, ← b]
      exact a.symm
    have hA1 : Measurable (A.indicator (1 : (ℕ → AnnularCut) → ℝ≥0∞)) := measurable_one.indicator hA
    have l : R {x | (fun k => x.1 (i + d + k)) ∈ A ∧ x.1 i ∈ B}
        = ∫⁻ I, A.indicator 1 (T I) * B.indicator 1 (I i) ∂Q := by
      have hm : MeasurableSet (T ⁻¹' A ∩ (fun I : ℕ → AnnularCut => I i) ⁻¹' B) :=
        (hTm hA).inter ((measurable_pi_apply i) hB)
      have e : R {x | (fun k => x.1 (i + d + k)) ∈ A ∧ x.1 i ∈ B}
          = Q (T ⁻¹' A ∩ (fun I : ℕ → AnnularCut => I i) ⁻¹' B) := by
        rw [← hRQ, Measure.map_apply measurable_fst hm]
        rfl
      rw [e, ← lintegral_indicator_one hm]
      refine lintegral_congr fun I => ?_
      by_cases h1 : T I ∈ A
      · by_cases h2 : I i ∈ B
        · rw [indicator_of_mem (show I ∈ T ⁻¹' A ∩ (fun I : ℕ → AnnularCut => I i) ⁻¹' B from ⟨h1, h2⟩),
            indicator_of_mem h1, indicator_of_mem h2]
          simp
        · rw [indicator_of_notMem (show I ∉ T ⁻¹' A ∩ (fun I : ℕ → AnnularCut => I i) ⁻¹' B from
            fun h => h2 h.2), indicator_of_notMem h2, mul_zero]
      · rw [indicator_of_notMem (show I ∉ T ⁻¹' A ∩ (fun I : ℕ → AnnularCut => I i) ⁻¹' B from
          fun h => h1 h.1), indicator_of_notMem h1, zero_mul]
    have r : ∫⁻ x in (fun x : markedHistory M => fun k => x.1 (i + d + k)) ⁻¹' A,
          (x.1 (i + d + 0)).growthLaw p (s i) B ∂R
        = ∫⁻ I, A.indicator 1 (T I) * κ2 (I (i+d)) B ∂Q := by
      have h1 : ∀ᵐ I ∂Q, κ2 (I (i+d)) = (I (i+d)).growthLaw p (s i) :=
        ae_of_ae_map (f := fun I : ℕ → AnnularCut => I (i+d))
          (p := fun J => κ2 J = J.growthLaw p (s i))
          (measurable_pi_apply (i+d)).aemeasurable (by rw [hQn (i+d)]; exact hκ2)
      have h2 : ∀ᵐ x ∂R, κ2 (x.1 (i+d)) = (x.1 (i+d)).growthLaw p (s i) := by
        refine ae_of_ae_map measurable_fst.aemeasurable (p := fun I : ℕ → AnnularCut =>
          κ2 (I (i+d)) = (I (i+d)).growthLaw p (s i)) ?_
        rw [hRQ]; exact h1
      have hF : Measurable (fun x : markedHistory M => fun k => x.1 (i + d + k)) :=
        Measurable.of_eval fun k => hx (i + d + k)
      have e : ∫⁻ x in (fun x : markedHistory M => fun k => x.1 (i + d + k)) ⁻¹' A,
            (x.1 (i + d + 0)).growthLaw p (s i) B ∂R
          = ∫⁻ x, A.indicator 1 (fun k => x.1 (i + d + k)) * κ2 (x.1 (i+d)) B ∂R := by
        rw [← lintegral_indicator (hF hA)]
        refine lintegral_congr_ae ?_
        filter_upwards [h2] with x hx2
        by_cases h : (fun k => x.1 (i + d + k)) ∈ A
        · rw [indicator_of_mem (show x ∈ (fun x : markedHistory M => fun k => x.1 (i + d + k)) ⁻¹' A from h),
            indicator_of_mem h, Pi.one_apply, one_mul, hx2]
          rfl
        · rw [indicator_of_notMem (show x ∉ (fun x : markedHistory M => fun k => x.1 (i + d + k)) ⁻¹' A from h),
            indicator_of_notMem h, zero_mul]
      rw [e, ← hRQ, lintegral_map _ measurable_fst]
      exact (hA1.comp hTm).mul ((Kernel.measurable_coe κ2 hB).comp (measurable_pi_apply (i+d)))
    refine l.trans (Eq.trans ?_ r.symm)
    have a := H (fun t => A.indicator 1 t) hA1
    refine a.trans (lintegral_congr_ae ?_)
    have h1 : ∀ᵐ I ∂Q, h' (I (i+d)) = κ2 (I (i+d)) B :=
      ae_of_ae_map (f := fun I : ℕ → AnnularCut => I (i+d)) (p := fun J => h' J = κ2 J B)
        (measurable_pi_apply (i+d)).aemeasurable (by rw [hQn (i+d)]; exact hh')
    filter_upwards [h1] with I hI
    rw [hI]
  -- the four parts of the entrance law
  obtain ⟨I₀, h₀⟩ := (hμ 0).2.exists
  have hmatched : ∀ I : AnnularCut, I.outer = M → I.outer.matched p := fun I h => h ▸ hm
  have hgm : AnnularCut.growthMeasurable p :=
    (h79 p I₀ hp h₀.1 h₀.2.1 (hmatched _ h₀.2.2.1)).2.2.2.2.2.2.1
  have hsp : ∀ n, AEMeasurable (fun I : AnnularCut => I.successProbability p) (μ n) := by
    intro n
    have := hμp n
    have he : MeasurableEmbedding (fun I : AnnularCut => (I, s n / 2)) :=
      measurableEmbedding_prod_mk_right _
    have h1 := hgm ((μ n).map (fun I => (I, s n / 2))) inferInstance (by
      rw [he.ae_map_iff]
      filter_upwards [(hμ n).2] with I hI
      refine ⟨hI.1, hI.2.1, hmatched _ hI.2.2.1, half_pos (hspos n), ?_⟩
      show s n / 2 < I.modulus
      rw [hI.2.2.2.1]; exact half_lt_self (hspos n))
    exact he.aemeasurable_map_iff.1 h1.2
  have hent : unselectedEntrance p M s μ R := by
    refine ⟨fun n => ⟨hRn n, (hR.1 n).2.1, hfield n⟩, fun i n hin => ?_, ?_, fun n => ?_⟩
    · have hmap : R.map (fun x => x.1 n) = Q.map (fun I => I n) := by rw [hRn n, hQn n]
      have h := hgiv i n hin
      refine ⟨(hx n).aemeasurable, (hx i).aemeasurable, by rw [hmap]; exact h.2.2.1,
        by rw [hmap]; exact h.2.2.2.1, fun A B hA hB => ?_⟩
      have e1 : R {x | x.1 n ∈ A ∧ x.1 i ∈ B} = Q {I | I n ∈ A ∧ I i ∈ B} := by
        have hSm : MeasurableSet {I : ℕ → AnnularCut | I n ∈ A ∧ I i ∈ B} :=
          (hA.preimage (measurable_pi_apply n)).inter (hB.preimage (measurable_pi_apply i))
        rw [← hRQ, Measure.map_apply measurable_fst hSm]
        rfl
      have hKB : AEMeasurable (fun J : AnnularCut => J.growthLaw p (s i) B)
          ((Q.map fun I => I n).restrict A) :=
        ((Measure.measurable_coe hB).comp_aemeasurable h.2.2.1).restrict
      have e2 : ∫⁻ I in (fun I : ℕ → AnnularCut => I n) ⁻¹' A, (I n).growthLaw p (s i) B ∂Q
          = ∫⁻ J in A, J.growthLaw p (s i) B ∂Q.map (fun I => I n) := by
        rw [Measure.restrict_map (measurable_pi_apply n) hA, lintegral_map' _
          (measurable_pi_apply n).aemeasurable]
        rw [← Measure.restrict_map (measurable_pi_apply n) hA]
        exact hKB
      have e3 : ∫⁻ x in (fun x : markedHistory M => x.1 n) ⁻¹' A, (x.1 n).growthLaw p (s i) B ∂R
          = ∫⁻ J in A, J.growthLaw p (s i) B ∂R.map (fun x => x.1 n) := by
        rw [Measure.restrict_map (hx n) hA, lintegral_map' _ (hx n).aemeasurable]
        rw [← Measure.restrict_map (hx n) hA, hmap]
        exact hKB
      rw [e1, e3, hmap, ← e2]
      exact h.2.2.2.2 A B hA hB
    · have h : ∀ᵐ x ∂R, (∀ n, (x.1 n).marked ∧ (x.1 n).separated ∧ (x.1 n).outer = M ∧
          (x.1 n).modulus = s n) ∧ (⋃ n, (x.1 n).region) = M.region \ {pt 0} ∧
          ∀ i n, i < n → (x.1 n).stub.StrictPrefix (x.1 i).stub := by
        refine ae_of_ae_map measurable_fst.aemeasurable
          (p := fun I : ℕ → AnnularCut => (∀ n, (I n).marked ∧ (I n).separated ∧ (I n).outer = M ∧
            (I n).modulus = s n) ∧ (⋃ n, (I n).region) = M.region \ {pt 0} ∧
            ∀ i n, i < n → (I n).stub.StrictPrefix (I i).stub) ?_
        rw [hRQ]; exact hsupp
      exact h.mono fun x h => ⟨fun n => (h.1 n).2.2.2, h.2.1, h.2.2⟩
    · have hf : AEMeasurable (fun I : AnnularCut => I.successProbability p)
          (removeSelection p (μ n)) := (hsp n).mono_ac (hac n)
      have e : ∀ P : Measure (markedHistory M), P.map (fun x => x.1 n) = removeSelection p (μ n) →
          (P.withDensity (fun x => (x.1 n).successProbability p)).map (fun x => x.1 n)
            = (removeSelection p (μ n)).withDensity (fun I => I.successProbability p) := by
        intro P hP
        rw [← hP]
        refine xw_map_withDensity P (hx n) (w := fun I : AnnularCut => I.successProbability p) ?_
        rw [hP]; exact hf
      rw [e R (hRn n), ← e R₀ (hR.1 n).1]
      exact hR.2.2.2 n
  -- the slopes converge: from the level `n0` on the increments are Gaussian given the tail
  have hslν : ∀ n, AEMeasurable (fun I : AnnularCut => I.slope p) (removeSelection p (μ n)) := by
    intro n
    have := hμp n
    exact (xc_slope_aemeasurable hEdge p M (μ n)
      ((hμae n).mono fun I h => ⟨h.1, h.2.2.1⟩)).mono_ac (hac n)
  obtain ⟨g, hg⟩ : ∃ g : ℕ → AnnularCut → ℝ, ∀ n, Measurable (g n) ∧
      ∀ᵐ I ∂removeSelection p (μ n), I.slope p = g n I :=
    ⟨fun n => (hslν n).mk _, fun n => ⟨(hslν n).measurable_mk, (hslν n).ae_eq_mk⟩⟩
  have hgQ : ∀ᵐ x ∂Q, ∀ n, (x n).slope p = g n (x n) := by
    refine ae_all_iff.2 fun n => hQae n (fun I => I.slope p = g n I) ?_
    rw [hνdef]; exact (hg n).2
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℝ, u = fun n => (s n)⁻¹ := ⟨_, rfl⟩
  have hupos : ∀ n, 0 < u n := fun n => by rw [hu]; exact inv_pos.2 (hspos n)
  have huanti : StrictAnti u := fun a b h => by
    rw [hu]; exact inv_strictAnti₀ (hspos a) (hsmono h)
  have hutend : Tendsto u atTop (𝓝 0) := by
    rw [hu]; exact tendsto_inv_atTop_zero.comp hstop
  have hstep : ∀ k, n0 ≤ k → ∀ᵐ x ∂Q, ((x (k+1)).growthLaw p (s k)).map (fun J => g k J - g (k+1) (x (k+1))) =
      gaussianReal 0 (u k - u (k+1)).toNNReal := by
    intro k hk0
    refine hQae (k+1) (fun I => (I.growthLaw p (s k)).map (fun J => g k J - g (k+1) I) =
      gaussianReal 0 (u k - u (k+1)).toNNReal) ?_
    have hk : k < k+1 := Nat.lt_succ_self k
    have h4 : ∀ᵐ I ∂ν (k+1), ∀ᵐ J ∂I.growthLaw p (s k), J.slope p = g k J := by
      have h5 : ∀ᵐ J ∂ν k, J.slope p = g k J := by rw [hνdef]; exact (hg k).2
      rw [hbindν k (k+1) hk] at h5
      exact Free.ae_of_bind _ _ ((hKμ k _ hk).mono_ac (hνμ _)) h5
    have h6 : ∀ᵐ I ∂ν (k+1), I.slope p = g (k+1) I := by rw [hνdef]; exact (hg (k+1)).2
    filter_upwards [h4, hGood (k+1), hGν (k+1), h6] with I hJs hI hIG hIs
    have htc : ∀ (n : ℕ) (J : AnnularCut), n0 ≤ n → J.marked → J.outer = M → J.modulus = s n → testCircle J (1/2) := by
      intro n J hn h1 h2' h3' z hz
      obtain ⟨v, -, hv, hfv⟩ := (hgeom n J hn h1 h2' h3').2.2 z hz
      refine ⟨pt v, ⟨v, ?_, rfl⟩, by rw [h2']; exact hfv⟩
      rw [mem_ball_zero_iff]
      refine hv.trans_lt ?_
      have h6 : Real.log 16 + 1 ≤ J.modulus := by rw [h3']; exact hn3 n hn
      have h7 : Real.exp (-J.modulus) ≤ Real.exp (-(Real.log 16 + 1)) :=
        Real.exp_le_exp.2 (neg_le_neg h6)
      have h8 : Real.exp (-(Real.log 16 + 1)) = (16:ℝ)⁻¹ * Real.exp (-1) := by
        rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 16)]
      have h9 : Real.exp (-1) < 1 := by
        rw [Real.exp_lt_one_iff]; norm_num
      rw [h8] at h7
      linarith
    have hs2k : s2 < s k := by
      have := hn2 k hk0
      linarith
    have hskI : s k < I.modulus := by rw [hI.2.2.2]; exact hsmono hk
    have hmod : s2 ≤ I.modulus := hs2k.le.trans hskI.le
    obtain ⟨hprob, hJ⟩ := hIG k hk
    have hN := (h2 I hI.1 hI.2.1 hI.2.2.1 hmod (htc (k+1) I (by omega) hI.1 hI.2.2.1 hI.2.2.2)).2.1 (s k)
      ⟨hs2k, hskI⟩ (hJ.mono fun J h => ⟨htc k J hk0 h.1.1 h.1.2.2.1 h.1.2.2.2, h.1.2.1⟩)
    have e : (I.growthLaw p (s k)).map (fun J => g k J - g (k+1) I) =
        (I.growthLaw p (s k)).map (fun J => J.slope p - I.slope p) := by
      refine Measure.map_congr ?_
      filter_upwards [hJs] with J hJ'
      rw [hJ', hIs]
    rw [e, Free.normal_map _ _ hN]
    congr 2
    rw [hu, hI.2.2.2]
  have hinc : ∀ d i, n0 ≤ i → ∀ (f : ℝ × (Fin d → ℝ) → ℝ≥0∞), Measurable f →
      ∫⁻ x, f (g (i+d) (x (i+d)), fun j : Fin d => g (i+j) (x (i+j)) - g (i+j+1) (x (i+j+1))) ∂Q =
        ∫⁻ x, ∫⁻ y, f (g (i+d) (x (i+d)), y)
          ∂(Measure.pi fun j : Fin d => gaussianReal 0 (u (i+j) - u (i+j+1)).toNNReal) ∂Q := by
    intro d
    induction d with
    | zero =>
      intro i _ f hf
      refine lintegral_congr fun x => ?_
      have : ∀ y : Fin 0 → ℝ, f (g (i+0) (x (i+0)), y) =
          f (g (i+0) (x (i+0)), fun j : Fin 0 => g (i+j) (x (i+j)) - g (i+j+1) (x (i+j+1))) := by
        intro y
        congr 2
        exact Subsingleton.elim _ _
      simp only [this, lintegral_const, measure_univ, mul_one]
    | succ d ih =>
      intro i hi f hf
      have hcons : Measurable (fun a : ℝ × (Fin d → ℝ) => (Fin.cons a.1 a.2 : Fin (d+1) → ℝ)) := by
        refine measurable_pi_iff.2 fun j => ?_
        refine Fin.cases ?_ (fun j => ?_) j
        · simp only [Fin.cons_zero]; exact measurable_fst
        · simp only [Fin.cons_succ]; exact (measurable_pi_apply j).comp measurable_snd
      have hid : i+(d+1) = i+1+d := by omega
      set c : (ℕ → AnnularCut) → ℝ := fun x => g (i+1+d) (x (i+1+d)) with hc
      set Δ : (ℕ → AnnularCut) → (Fin d → ℝ) := fun x j =>
        g (i+1+j) (x (i+1+j)) - g (i+1+j+1) (x (i+1+j+1)) with hΔ
      have hcm : Measurable c := (hg _).1.comp (measurable_pi_apply _)
      have hΔm : Measurable Δ := measurable_pi_iff.2 fun j =>
        ((hg _).1.comp (measurable_pi_apply _)).sub ((hg _).1.comp (measurable_pi_apply _))
      set γ0 := gaussianReal 0 (u i - u (i+1)).toNNReal with hγ0
      set π1 := Measure.pi fun j : Fin d => gaussianReal 0 (u (i+1+j) - u (i+1+j+1)).toNNReal with hπ1
      have hsplit : ∀ (x : ℕ → AnnularCut),
          (fun j : Fin (d+1) => g (i+j) (x (i+j)) - g (i+j+1) (x (i+j+1))) =
            Fin.cons (g i (x i) - g (i+1) (x (i+1))) (Δ x) := by
        intro x
        funext j
        refine Fin.cases ?_ (fun j => ?_) j
        · simp only [Fin.cons_zero, Fin.val_zero, Nat.add_zero]
        · have e : i + (j.succ : ℕ) = i+1+(j : ℕ) := by
            rw [Fin.val_succ]; omega
          simp only [Fin.cons_succ, hΔ, e]
      let F : (ℕ → AnnularCut) × AnnularCut → ℝ≥0∞ := fun a =>
        f (g (i+1+d) (a.1 d), Fin.cons (g i a.2 - g (i+1) (a.1 0))
          (fun j : Fin d => g (i+1+j) (a.1 j) - g (i+1+j+1) (a.1 (j+1))))
      have hFm : Measurable F := by
        refine hf.comp (Measurable.prodMk ((hg _).1.comp ((measurable_pi_apply d).comp measurable_fst)) ?_)
        refine hcons.comp (Measurable.prodMk
          (((hg _).1.comp measurable_snd).sub ((hg _).1.comp ((measurable_pi_apply 0).comp measurable_fst)))
          (measurable_pi_iff.2 fun j => ?_))
        exact ((hg _).1.comp ((measurable_pi_apply (j : ℕ)).comp measurable_fst)).sub
          ((hg _).1.comp ((measurable_pi_apply ((j : ℕ)+1)).comp measurable_fst))
      have hF : ∀ (x : ℕ → AnnularCut) (y : AnnularCut), F (fun k => x (i+1+k), y) =
          f (c x, Fin.cons (g i y - g (i+1) (x (i+1))) (Δ x)) := by
        intro x y
        simp only [F, hc, hΔ, Nat.add_zero, Nat.add_assoc]
      have hm2 : Measurable (fun a : (ℕ → AnnularCut) × ℝ => f (c a.1, Fin.cons a.2 (Δ a.1))) :=
        hf.comp ((hcm.comp measurable_fst).prodMk
          (hcons.comp (measurable_snd.prodMk (hΔm.comp measurable_fst))))
      have step1 : ∫⁻ x, f (g (i+(d+1)) (x (i+(d+1))),
            fun j : Fin (d+1) => g (i+j) (x (i+j)) - g (i+j+1) (x (i+j+1))) ∂Q =
          ∫⁻ x, ∫⁻ z, f (c x, Fin.cons z (Δ x)) ∂γ0 ∂Q := by
        have h1 := hQmarkov i F hFm
        have e1 : ∫⁻ x, f (g (i+(d+1)) (x (i+(d+1))),
              fun j : Fin (d+1) => g (i+j) (x (i+j)) - g (i+j+1) (x (i+j+1))) ∂Q =
            ∫⁻ x, F (fun k => x (i+1+k), x i) ∂Q := by
          refine lintegral_congr fun x => ?_
          rw [hF, hsplit, hc]
          simp only [hid]
        rw [e1, h1]
        refine lintegral_congr_ae ?_
        filter_upwards [hstep i hi, hQae (i+1) _ (hGν (i+1))] with x hx hxG
        have hym : Measurable (fun J : AnnularCut => g i J - g (i+1) (x (i+1))) :=
          (hg _).1.sub measurable_const
        have hzm : Measurable (fun z : ℝ => f (c x, Fin.cons z (Δ x))) :=
          hm2.comp (measurable_prodMk_left (x := x))
        simp only [hF]
        rw [← lintegral_map hzm hym, hx]
      have step2 : ∫⁻ x, ∫⁻ z, f (c x, Fin.cons z (Δ x)) ∂γ0 ∂Q =
          ∫⁻ x, ∫⁻ z, ∫⁻ y, f (c x, Fin.cons z y) ∂π1 ∂γ0 ∂Q := by
        have hm3 : Measurable (fun a : ((ℕ → AnnularCut) × ℝ) × (Fin d → ℝ) =>
            f (c a.1.1, Fin.cons a.1.2 a.2)) :=
          hf.comp ((hcm.comp (measurable_fst.comp measurable_fst)).prodMk
            (hcons.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
        have hm4 : Measurable (fun a : (ℕ → AnnularCut) × ℝ => ∫⁻ y, f (c a.1, Fin.cons a.2 y) ∂π1) :=
          hm3.lintegral_prod_right'
        rw [lintegral_lintegral_swap (f := fun x z => f (c x, Fin.cons z (Δ x))) hm2.aemeasurable,
          lintegral_lintegral_swap (f := fun x z => ∫⁻ y, f (c x, Fin.cons z y) ∂π1) hm4.aemeasurable]
        refine lintegral_congr fun z => ?_
        exact ih (i+1) (by omega) (fun a => f (a.1, Fin.cons z a.2))
          (hf.comp (measurable_fst.prodMk (hcons.comp (measurable_const.prodMk measurable_snd))))
      rw [step1, step2]
      refine lintegral_congr fun x => ?_
      have hcx : g (i+(d+1)) (x (i+(d+1))) = c x := by simp only [hc, hid]
      rw [hcx]
      have hmp := measurePreserving_piFinSuccAbove (n := d) (α := fun _ => ℝ)
        (fun j : Fin (d+1) => gaussianReal 0 (u (i+j) - u (i+j+1)).toNNReal) 0
      have h0 : gaussianReal 0 (u (i+((0 : Fin (d+1)) : ℕ)) - u (i+((0 : Fin (d+1)) : ℕ)+1)).toNNReal = γ0 := by
        rw [hγ0]
        simp only [Fin.val_zero, Nat.add_zero]
      have h1 : (Measure.pi fun j : Fin d => gaussianReal 0
          (u (i+((Fin.succAbove 0 j : Fin (d+1)) : ℕ)) -
            u (i+((Fin.succAbove 0 j : Fin (d+1)) : ℕ)+1)).toNNReal) = π1 := by
        rw [hπ1]
        congr 1
        funext j
        have e : i + ((Fin.succAbove (0 : Fin (d+1)) j : Fin (d+1)) : ℕ) = i+1+(j : ℕ) := by
          rw [Fin.zero_succAbove, Fin.val_succ]; omega
        rw [e]
      rw [h0, h1] at hmp
      have hfm : Measurable (fun a : ℝ × (Fin d → ℝ) => f (c x, Fin.cons a.1 a.2)) :=
        hf.comp (measurable_const.prodMk hcons)
      have h2' := hmp.symm.lintegral_comp (f := fun w : Fin (d+1) → ℝ => f (c x, w))
        (hf.comp (measurable_const.prodMk measurable_id))
      rw [← h2', lintegral_prod _ (by
        exact (hf.comp (measurable_const.prodMk (measurable_id.comp
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => ℝ) 0).symm.measurable))).aemeasurable)]
      refine lintegral_congr fun z => lintegral_congr fun y => ?_
      congr 2
      change Fin.cons z y = Fin.insertNth (α := fun _ : Fin (d+1) => ℝ) (0 : Fin (d+1)) z y
      rw [Fin.insertNth_zero']
  have hbase : ∀ n (f : ℝ × (Fin n → ℝ) → ℝ≥0∞), Measurable f →
      ∫⁻ x, f (g (n0+n) (x (n0+n)),
          fun i : Fin n => g (n0+i) (x (n0+i)) - g (n0+(i+1)) (x (n0+(i+1)))) ∂Q =
        ∫⁻ x, ∫⁻ y, f (g (n0+n) (x (n0+n)), y)
          ∂(Measure.pi fun i : Fin n => gaussianReal 0 (u (n0+i) - u (n0+(i+1))).toNNReal) ∂Q :=
    fun n f hf => hinc n n0 le_rfl f hf
  have hC0 : ∀ c : ℝ, Q {x : ℕ → AnnularCut | |g (n0+0) (x (n0+0))| ≤ c} < ⊤ := by
    intro c
    have h1 : Q {x : ℕ → AnnularCut | |g n0 (x n0)| ≤ c}
        = removeSelection p (μ n0) {J | |J.slope p| ≤ c} := by
      have hS : MeasurableSet {J : AnnularCut | |g n0 J| ≤ c} :=
        measurableSet_le (continuous_abs.measurable.comp (hg n0).1) measurable_const
      rw [show {x : ℕ → AnnularCut | |g n0 (x n0)| ≤ c}
          = (fun x : ℕ → AnnularCut => x n0) ⁻¹' {J | |g n0 J| ≤ c} from rfl,
        ← Measure.map_apply (measurable_pi_apply n0) hS, hQn n0]
      refine measure_congr ?_
      filter_upwards [(hg n0).2] with J hJ
      change (|g n0 J| ≤ c) = (|J.slope p| ≤ c)
      rw [hJ]
    rw [Nat.add_zero, h1]
    exact (hR.1 n0).2.1 c
  obtain ⟨c, -, hctend, -, -⟩ := hEnt (ℕ → AnnularCut) Q (fun n x => g (n0+n) (x (n0+n)))
    (fun n => u (n0+n)) (fun n => hupos _) (fun a b h => huanti (by omega))
    ((hutend.comp (tendsto_add_atTop_nat n0)).congr fun n => by simp [Nat.add_comm])
    (fun n => ((hg _).1.comp (measurable_pi_apply _)).aemeasurable) hC0 hbase
  have hconv : ∀ᵐ x ∂Q, Tendsto (fun n => (x n).slope p) atTop
      (𝓝 (limUnder atTop (fun n => (x n).slope p))) := by
    filter_upwards [hctend, hgQ] with x hcx hgx
    have h : Tendsto (fun n => (x (n + n0)).slope p) atTop (𝓝 (c x)) := by
      refine hcx.congr fun n => ?_
      rw [Nat.add_comm n n0, hgx]
    have h' := (tendsto_add_atTop_iff_nat (f := fun n => (x n).slope p) n0).1 h
    rwa [h'.limUnder_eq]
  refine ⟨R, hent, ⟨Q.map (fun I => limUnder atTop (fun n => (I n).slope p)), ?_⟩, hTf, hgrowtail,
    hTC⟩
  rw [SlopeLimit, hRQ]
  exact ⟨hconv, rfl⟩

end IGBlueprint.Root80_5


/-! # The window of a cut as a Borel event

The first helpers (Borel curves, chains of discs, `mem_component_iff`, `measurableSet_component`,
`measurableSet_exists_zero`) are copied from s3's `Lib/N80_4MapAnalytic` (team/s3), which cannot be imported
here because its data modules collide with the root. -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Root80_5.CW

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real

theorem sph_borel : BorelSpace Sph := ⟨rfl⟩

attribute [local instance] sph_borel IGBlueprint.Lib.CurveBorel.sphMetric
  IGBlueprint.Lib.CurveBorel.sph_secondCountable

theorem run_projIcc (c : Curve) (t : ℝ) (ht : t ∈ unitInterval) : c.run t = c.rep (projIcc 0 1 zero_le_one t) := by
  unfold Curve.run
  rw [dif_pos ht, projIcc_of_mem zero_le_one ht]

theorem measurable_rep_eval : Measurable fun p : Curve × ℝ => p.1.rep (projIcc 0 1 zero_le_one p.2) := by
  have hp : Continuous fun p : RawCurve × ℝ => projIcc (0:ℝ) 1 zero_le_one p.2 :=
    (continuous_projIcc (h := (zero_le_one : (0:ℝ) ≤ 1))).comp continuous_snd
  have h : Continuous fun p : RawCurve × ℝ => p.1 (projIcc 0 1 zero_le_one p.2) :=
    continuous_eval.comp (continuous_fst.prodMk hp)
  exact h.measurable.comp ((CurveRepMeasurable.measurable_rep.comp measurable_fst).prodMk measurable_snd)

theorem measurable_run : Measurable fun p : Curve × ℝ => p.1.run p.2 := by
  have h0 : Measurable fun p : Curve × ℝ => p.1.rep 0 := by
    have := measurable_rep_eval.comp (measurable_fst.prodMk (measurable_const (a := (0:ℝ)))
      : Measurable fun p : Curve × ℝ => (p.1, (0:ℝ)))
    have e : projIcc (0:ℝ) 1 zero_le_one 0 = (0 : unitInterval) := projIcc_left _
    simpa only [Function.comp_def, e] using this
  have h1 : Measurable fun p : Curve × ℝ => p.1.rep 1 := by
    have := measurable_rep_eval.comp (measurable_fst.prodMk (measurable_const (a := (1:ℝ)))
      : Measurable fun p : Curve × ℝ => (p.1, (1:ℝ)))
    have e : projIcc (0:ℝ) 1 zero_le_one 1 = (1 : unitInterval) := projIcc_right _
    simpa only [Function.comp_def, e] using this
  have e : (fun p : Curve × ℝ => p.1.run p.2) = fun p => if p.2 ∈ unitInterval then
      p.1.rep (projIcc 0 1 zero_le_one p.2) else if p.2 < 0 then p.1.rep 0 else p.1.rep 1 := by
    funext p
    by_cases h : p.2 ∈ unitInterval
    · rw [if_pos h, run_projIcc _ _ h]
    · rw [if_neg h]
      unfold Curve.run
      rw [dif_neg h]
  rw [e]
  refine Measurable.ite (measurable_snd measurableSet_Icc) measurable_rep_eval ?_
  exact Measurable.ite (measurable_snd measurableSet_Iio) h0 h1

theorem measurable_value : Measurable value := by
  classical
  refine measurable_of_isOpen fun U hU => ?_
  have e : value ⁻¹' U = OnePoint.some '' U ∪ ({OnePoint.infty} ∩ {_p | (0:ℂ) ∈ U}) := by
    ext p
    induction p using OnePoint.rec with
    | infty => simp [value]
    | coe z => simp [value]
  rw [e]
  refine ((OnePoint.isOpen_image_coe.2 hU).measurableSet).union (MeasurableSet.inter ?_ (MeasurableSet.const _))
  exact isClosed_singleton.measurableSet

theorem continuous_pt : Continuous pt := OnePoint.continuous_coe

theorem value_pt (z : ℂ) : value (pt z) = z := rfl

theorem pt_value {w : Sph} (h : w ≠ OnePoint.infty) : pt (value w) = w := by
  induction w using OnePoint.rec with
  | infty => exact absurd rfl h
  | coe z => rfl

theorem pt_ne (z : ℂ) : pt z ≠ OnePoint.infty := OnePoint.coe_ne_infty z

theorem pt_injective : Function.Injective pt := OnePoint.coe_injective

/-- The sets `G y` are closed, membership is Borel and so is missing a fixed compact set. -/
structure Code {Y : Type*} [MeasurableSpace Y] (G : Y → Set ℂ) : Prop where
  closed : ∀ y, IsClosed (G y)
  mem : MeasurableSet {p : Y × ℂ | p.2 ∈ G p.1}
  miss : ∀ K : Set ℂ, IsCompact K → MeasurableSet {y | Disjoint K (G y)}

/-- The countably many closed discs. -/
abbrev Disc := (ℚ × ℚ) × ℚ

def centre (i : Disc) : ℂ := (i.1.1 : ℝ) + (i.1.2 : ℝ) * Complex.I

def disc (i : Disc) : Set ℂ := Metric.closedBall (centre i) (i.2 : ℝ)

def inner (i : Disc) : Set ℂ := Metric.ball (centre i) (i.2 : ℝ)

/-- A chain of discs from `z` to `w`. -/
def Chain (l : List Disc) (z w : ℂ) : Prop :=
  ∃ h : l ≠ [], l.IsChain (fun i j => (inner i ∩ inner j).Nonempty) ∧ z ∈ inner (l.head h) ∧ w ∈ inner (l.getLast h)

theorem exists_disc {U : Set ℂ} (hU : IsOpen U) {z : ℂ} (hz : z ∈ U) :
    ∃ i : Disc, z ∈ inner i ∧ disc i ⊆ U := by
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

/-- In the complement of a closed set, one component is reached by chains of discs that miss the set. -/
theorem mem_component_iff {F : Set ℂ} (hF : IsClosed F) (z w : ℂ) :
    w ∈ connectedComponentIn Fᶜ z ↔ ∃ l : List Disc, (∀ i ∈ l, Disjoint (disc i) F) ∧ Chain l z w := by
  constructor
  · intro hw
    have hz : z ∈ Fᶜ := connectedComponentIn_nonempty_iff.1 ⟨w, hw⟩
    set R : Set ℂ := {w | ∃ l : List Disc, (∀ i ∈ l, Disjoint (disc i) F) ∧ Chain l z w} with hR
    have hRopen : IsOpen R := by
      rw [isOpen_iff_forall_mem_open]
      rintro x ⟨l, hl, h, hc, hzl, hxl⟩
      exact ⟨inner (l.getLast h), fun v hv => ⟨l, hl, h, hc, hzl, hv⟩, Metric.isOpen_ball, hxl⟩
    have hsub : ∀ i : Disc, disc i ⊆ Fᶜ → Disjoint (disc i) F := fun i hi =>
      disjoint_left.2 fun x hx => hi hx
    have hzR : z ∈ R := by
      obtain ⟨i, hi, hiU⟩ := exists_disc hF.isOpen_compl hz
      refine ⟨[i], by simpa using hsub i hiU, by simp, List.isChain_singleton _, hi, hi⟩
    have hcl : ∀ x ∈ Fᶜ, x ∈ closure R → x ∈ R := by
      intro x hx hxc
      obtain ⟨i, hi, hiU⟩ := exists_disc hF.isOpen_compl hx
      obtain ⟨v, hvi, l, hl, h, hc, hzl, hvl⟩ := mem_closure_iff.1 hxc (inner i) Metric.isOpen_ball hi
      refine ⟨l ++ [i], ?_, by simp, ?_, ?_, by simpa using hi⟩
      · intro j hj
        rcases List.mem_append.1 hj with h' | h'
        · exact hl j h'
        · rw [List.mem_singleton.1 h']; exact hsub i hiU
      · refine List.isChain_append.2 ⟨hc, List.isChain_singleton _, fun a ha b hb => ?_⟩
        rw [List.getLast?_eq_some_getLast h, Option.mem_some_iff] at ha
        simp only [List.head?_cons, Option.mem_some_iff] at hb
        subst ha hb
        exact ⟨v, hvl, hvi⟩
      · rw [List.head_append_of_ne_nil h]; exact hzl
    have hpre : IsPreconnected (connectedComponentIn Fᶜ z) := isPreconnected_connectedComponentIn
    have : connectedComponentIn Fᶜ z ⊆ R := by
      refine hpre.subset_of_closure_inter_subset hRopen ⟨z, mem_connectedComponentIn hz, hzR⟩ ?_
      rintro x ⟨hxc, hx⟩
      exact hcl x (connectedComponentIn_subset _ _ hx) hxc
    exact this hw
  · rintro ⟨l, hl, h, hc, hz, hw⟩
    have hin : ∀ i : Disc, inner i ⊆ disc i := fun i => Metric.ball_subset_closedBall
    have key : ∀ (l : List Disc) (h : l ≠ []), (∀ i ∈ l, Disjoint (disc i) F) →
        l.IsChain (fun i j => (inner i ∩ inner j).Nonempty) →
        IsPreconnected (⋃ i ∈ l, inner i) := by
      intro l
      induction l with
      | nil => intro h; exact absurd rfl h
      | cons a t ih =>
        intro _ hl hc
        by_cases ht : t = []
        · subst ht
          simpa [inner] using (convex_ball (centre a) (a.2 : ℝ)).isPreconnected
        have hu : (⋃ i ∈ a :: t, inner i) = inner a ∪ ⋃ i ∈ t, inner i := by simp
        rw [hu]
        obtain ⟨b, t', rfl⟩ := List.exists_cons_of_ne_nil ht
        rw [List.isChain_cons_cons] at hc
        obtain ⟨v, hva, hvb⟩ := hc.1
        refine IsPreconnected.union v hva ?_ (convex_ball _ _).isPreconnected
          (ih ht (fun i hi => hl i (List.mem_cons_of_mem _ hi)) hc.2)
        exact mem_biUnion (List.mem_cons_self) hvb
    have hsub : (⋃ i ∈ l, inner i) ⊆ Fᶜ := by
      refine iUnion₂_subset fun i hi x hx => ?_
      exact disjoint_left.1 (hl i hi) (hin i hx)
    exact (key l h hl hc).subset_connectedComponentIn (mem_biUnion (List.head_mem h) hz) hsub
      (mem_biUnion (List.getLast_mem h) hw)


variable {Y : Type*} [MeasurableSpace Y] {G : Y → Set ℂ}

theorem measurableSet_component (hG : Code G) (w : ℂ) :
    MeasurableSet {p : Y × ℂ | p.2 ∈ connectedComponentIn (G p.1)ᶜ w} := by
  have e : {p : Y × ℂ | p.2 ∈ connectedComponentIn (G p.1)ᶜ w} =
      ⋃ l : List Disc, (⋂ i ∈ {i | i ∈ l}, Prod.fst ⁻¹' {y | Disjoint (disc i) (G y)}) ∩
        Prod.snd ⁻¹' {z | Chain l w z} := by
    ext p
    simp only [mem_setOf_eq, mem_component_iff (hG.closed p.1), mem_iUnion, mem_inter_iff, mem_iInter, mem_preimage]
  rw [e]
  refine MeasurableSet.iUnion fun l => MeasurableSet.inter ?_ (measurable_snd ?_)
  · exact MeasurableSet.biInter (List.finite_toSet l).countable fun i _ =>
      measurable_fst (hG.miss _ (isCompact_closedBall _ _))
  · by_cases h : l ≠ [] ∧ l.IsChain (fun i j => (inner i ∩ inner j).Nonempty) ∧
        ∃ h : l ≠ [], w ∈ inner (l.head h)
    · have e : {z | Chain l w z} = inner (l.getLast h.1) := by
        ext z
        exact ⟨fun ⟨_, _, _, hz⟩ => hz, fun hz => ⟨h.1, h.2.1, h.2.2.2, hz⟩⟩
      rw [e]
      exact Metric.isOpen_ball.measurableSet
    · have e : {z | Chain l w z} = ∅ := by
        ext z
        exact ⟨fun ⟨h0, h1, h2, _⟩ => (h ⟨h0, h1, h0, h2⟩).elim, fun hz => hz.elim⟩
      rw [e]
      exact MeasurableSet.empty

theorem run_eq (B : Curve) : B.run = fun t => B.rep (projIcc 0 1 zero_le_one t) := by
  funext t
  by_cases h : t ∈ unitInterval
  · exact run_projIcc B t h
  · unfold Curve.run
    rw [dif_neg h]
    by_cases h0 : t < 0
    · rw [if_pos h0, projIcc_of_le_left _ h0.le]; rfl
    · have h1 : 1 ≤ t := by
        by_contra hc
        exact h ⟨not_lt.1 h0, (not_le.1 hc).le⟩
      rw [if_neg h0, projIcc_of_right_le _ h1]; rfl

theorem continuous_run (B : Curve) : Continuous B.run := by
  rw [run_eq]
  exact B.rep.continuous.comp continuous_projIcc

theorem trace_eq (B : Curve) : B.trace = B.run '' Icc 0 1 := rfl

theorem isCompact_trace (B : Curve) : IsCompact B.trace := by
  rw [trace_eq]
  exact isCompact_Icc.image (continuous_run B)


/-- A nonnegative function, continuous on a compact space and measurable in the parameter, vanishes
somewhere for a measurable set of parameters. -/
theorem measurableSet_exists_zero {X K : Type*} [MeasurableSpace X] [PseudoMetricSpace K]
    [CompactSpace K] {g : X → K → ℝ} (hc : ∀ x, Continuous (g x)) (hm : ∀ k, Measurable fun x => g x k)
    (h0 : ∀ x k, 0 ≤ g x k) : MeasurableSet {x | ∃ k, g x k = 0} := by
  cases isEmpty_or_nonempty K
  · have : {x : X | ∃ k : K, g x k = 0} = ∅ := by
      ext x
      simp
    rw [this]
    exact MeasurableSet.empty
  have e : {x | ∃ k, g x k = 0} = ⋂ n : ℕ, ⋃ i : ℕ, {x | g x (denseSeq K i) < 1 / (n + 1)} := by
    ext x
    simp only [mem_iInter, mem_iUnion]
    constructor
    · rintro ⟨k, hk⟩ n
      have ho : IsOpen {k | g x k < 1 / (n + 1)} := isOpen_lt (hc x) continuous_const
      obtain ⟨i, hi⟩ := (denseRange_denseSeq K).exists_mem_open ho
        ⟨k, by show g x k < 1 / (n + 1); rw [hk]; positivity⟩
      exact ⟨i, hi⟩
    · intro h
      choose i hi using h
      obtain ⟨k, -, φ, hφ, ht⟩ := isCompact_univ.tendsto_subseq (x := fun n => denseSeq K (i n))
        fun _ => mem_univ _
      refine ⟨k, ?_⟩
      have h1 : Tendsto (fun n => g x (denseSeq K (i (φ n)))) atTop (𝓝 (g x k)) :=
        ((hc x).tendsto k).comp ht
      have h2 : Tendsto (fun n => g x (denseSeq K (i (φ n)))) atTop (𝓝 0) := by
        refine squeeze_zero (fun n => h0 _ _) (fun n => (hi (φ n)).le) ?_
        exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
      exact tendsto_nhds_unique h1 h2
  rw [e]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun i =>
    measurableSet_lt (hm _) measurable_const


/-! ## Compact sets inside a component -/

/-- A compact set lies in the component of `w` in the complement of `F` if finitely many discs cover
it, each missing `F` and centred in that component. -/
theorem subset_component_iff {F : Set ℂ} (hF : IsClosed F) (w : ℂ) {K : Set ℂ} (hK : IsCompact K) :
    K ⊆ connectedComponentIn Fᶜ w ↔ ∃ l : List Disc, (K ⊆ ⋃ i ∈ {i | i ∈ l}, inner i) ∧
      ∀ i ∈ l, Disjoint (disc i) F ∧ centre i ∈ connectedComponentIn Fᶜ w := by
  constructor
  · intro h
    have ho : IsOpen (connectedComponentIn Fᶜ w) := hF.isOpen_compl.connectedComponentIn
    let J := {i : Disc // disc i ⊆ connectedComponentIn Fᶜ w ∧ (inner i).Nonempty}
    have hcov : K ⊆ ⋃ i : J, inner i.1 := by
      intro z hz
      obtain ⟨i, hi, hiU⟩ := exists_disc ho (h hz)
      exact mem_iUnion.2 ⟨⟨i, hiU, z, hi⟩, hi⟩
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun i : J => inner i.1) (fun _ => Metric.isOpen_ball) hcov
    refine ⟨t.toList.map Subtype.val, fun z hz => ?_, fun i hi => ?_⟩
    · obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (ht hz)
      exact mem_biUnion (List.mem_map.2 ⟨i, Finset.mem_toList.2 hi, rfl⟩) hzi
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hi
      obtain ⟨hsub, x, hx⟩ := j.2
      have hr : (0 : ℝ) ≤ (j.1.2 : ℝ) := (dist_nonneg.trans_lt (Metric.mem_ball.1 hx)).le
      refine ⟨disjoint_left.2 fun y hy hyF => connectedComponentIn_subset _ _ (hsub hy) hyF,
        hsub (Metric.mem_closedBall_self hr)⟩
  · rintro ⟨l, hcov, hl⟩ z hz
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (hcov hz)
    obtain ⟨hd, hc⟩ := hl i hi
    have hr : (0 : ℝ) ≤ (i.2 : ℝ) := (dist_nonneg.trans_lt (Metric.mem_ball.1 hzi)).le
    have hsub : disc i ⊆ connectedComponentIn Fᶜ (centre i) :=
      (convex_closedBall (centre i) (i.2 : ℝ)).isPreconnected.subset_connectedComponentIn
        (Metric.mem_closedBall_self hr) (fun y hy hyF => disjoint_left.1 hd hy hyF)
    rw [connectedComponentIn_eq hc]
    exact hsub (Metric.ball_subset_closedBall hzi)

theorem measurableSet_subset_component {Y : Type*} [MeasurableSpace Y] {G : Y → Set ℂ} (hG : Code G)
    (w : ℂ) {K : Set ℂ} (hK : IsCompact K) :
    MeasurableSet {y | K ⊆ connectedComponentIn (G y)ᶜ w} := by
  have e : {y | K ⊆ connectedComponentIn (G y)ᶜ w} =
      ⋃ l : List Disc, {_y : Y | K ⊆ ⋃ i ∈ {i | i ∈ l}, inner i} ∩
        ⋂ i ∈ {i | i ∈ l}, ({y | Disjoint (disc i) (G y)} ∩
          (fun y => (y, centre i)) ⁻¹' {p : Y × ℂ | p.2 ∈ connectedComponentIn (G p.1)ᶜ w}) := by
    ext y
    simp only [mem_setOf_eq, subset_component_iff (hG.closed y) w hK, mem_iUnion, mem_inter_iff,
      mem_iInter, mem_preimage]
  rw [e]
  refine MeasurableSet.iUnion fun l => (MeasurableSet.const _).inter ?_
  exact MeasurableSet.biInter (List.finite_toSet l).countable fun i _ =>
    (hG.miss _ (isCompact_closedBall _ _)).inter
      ((measurable_id.prodMk measurable_const) (measurableSet_component hG w))

/-! ## The traces of two curves, coded -/

theorem code_two {X : Type*} [MeasurableSpace X] {a b : X → Curve} (ha : Measurable a)
    (hb : Measurable b) : Code (fun x => pt ⁻¹' ((a x).trace ∪ (b x).trace)) where
  closed x := ((isCompact_trace _).isClosed.union (isCompact_trace _).isClosed).preimage continuous_pt
  mem := by
    have h : ∀ c : X → Curve, Measurable c → MeasurableSet {p : X × ℂ | pt p.2 ∈ (c p.1).trace} := by
      intro c hc
      have key := measurableSet_exists_zero (X := X × ℂ) (K := Icc (0:ℝ) 1)
        (g := fun p t => dist (pt p.2) ((c p.1).run (t : ℝ)))
        (fun p => continuous_const.dist ((continuous_run (c p.1)).comp continuous_subtype_val))
        (fun t => (continuous_pt.measurable.comp measurable_snd).dist
          (measurable_run.comp ((hc.comp measurable_fst).prodMk (measurable_const (a := (t : ℝ))))))
        (fun _ _ => dist_nonneg)
      have e : {p : X × ℂ | pt p.2 ∈ (c p.1).trace} =
          {p | ∃ t : Icc (0:ℝ) 1, dist (pt p.2) ((c p.1).run (t : ℝ)) = 0} := by
        ext p
        constructor
        · rintro ⟨t, ht, e⟩
          exact ⟨⟨t, ht⟩, dist_eq_zero.2 e.symm⟩
        · rintro ⟨t, ht⟩
          exact ⟨t, t.2, (dist_eq_zero.1 ht).symm⟩
      rw [e]
      exact key
    exact (h a ha).union (h b hb)
  miss K hK := by
    have h : ∀ c : X → Curve, Measurable c → MeasurableSet {x | ∃ z ∈ K, pt z ∈ (c x).trace} := by
      intro c hc
      have : CompactSpace K := isCompact_iff_compactSpace.1 hK
      have key := measurableSet_exists_zero (X := X) (K := K × Icc (0:ℝ) 1)
        (g := fun x k => dist (pt (k.1 : ℂ)) ((c x).run (k.2 : ℝ)))
        (fun x => (continuous_pt.comp (continuous_subtype_val.comp continuous_fst)).dist
          ((continuous_run (c x)).comp (continuous_subtype_val.comp continuous_snd)))
        (fun k => (measurable_const.dist (measurable_run.comp (hc.prodMk (measurable_const
          (a := (k.2 : ℝ))))))) (fun _ _ => dist_nonneg)
      have e : {x | ∃ z ∈ K, pt z ∈ (c x).trace} =
          {x | ∃ k : K × Icc (0:ℝ) 1, dist (pt (k.1 : ℂ)) ((c x).run (k.2 : ℝ)) = 0} := by
        ext x
        constructor
        · rintro ⟨z, hz, t, ht, e⟩
          exact ⟨(⟨z, hz⟩, ⟨t, ht⟩), dist_eq_zero.2 e.symm⟩
        · rintro ⟨⟨z, t⟩, h⟩
          exact ⟨z, z.2, t, t.2, (dist_eq_zero.1 h).symm⟩
      rw [e]
      exact key
    have e : {x | Disjoint K (pt ⁻¹' ((a x).trace ∪ (b x).trace))} =
        ({x | ∃ z ∈ K, pt z ∈ (a x).trace} ∪ {x | ∃ z ∈ K, pt z ∈ (b x).trace})ᶜ := by
      ext x
      simp only [mem_compl_iff, mem_union, not_or]
      constructor
      · intro hd
        exact ⟨fun ⟨z, hz, h⟩ => disjoint_left.1 hd hz (Or.inl h),
          fun ⟨z, hz, h⟩ => disjoint_left.1 hd hz (Or.inr h)⟩
      · rintro ⟨h1, h2⟩
        refine disjoint_left.2 fun z hz h => ?_
        rcases h with h | h
        exacts [h1 ⟨z, hz, h⟩, h2 ⟨z, hz, h⟩]
    rw [e]
    exact ((h a ha).union (h b hb)).compl

/-! ## The component of infinity, read in the plane -/

theorem isPreconnected_norm_gt (n : ℝ) (hn : 0 ≤ n) : IsPreconnected {z : ℂ | n < ‖z‖} := by
  have e : {z : ℂ | n < ‖z‖} =
      (fun q : ℝ × ℝ => (q.1 : ℂ) * Complex.exp (q.2 * Complex.I)) '' (Ioi n ×ˢ univ) := by
    ext z
    constructor
    · intro hz
      exact ⟨(‖z‖, z.arg), ⟨hz, mem_univ _⟩, Complex.norm_mul_exp_arg_mul_I z⟩
    · rintro ⟨⟨r, t⟩, ⟨hr, -⟩, rfl⟩
      have hr0 : 0 ≤ r := hn.trans (le_of_lt hr)
      simpa [Complex.norm_exp_ofReal_mul_I, abs_of_nonneg hr0] using hr
  rw [e]
  refine (isPreconnected_Ioi.prod isPreconnected_univ).image _ (Continuous.continuousOn ?_)
  fun_prop

/-- For a closed set `T` of the sphere that lies in a disc of radius `n`, the component of infinity in
the complement is, in the plane, the component of the point `n+1`. -/
theorem pole_component_iff {T : Set Sph} (hT : IsClosed T) (hp : pole ∉ T) {n : ℕ}
    (hn : ∀ z : ℂ, pt z ∈ T → ‖z‖ ≤ n) (z : ℂ) :
    pt z ∈ connectedComponentIn Tᶜ pole ↔ z ∈ connectedComponentIn (pt ⁻¹' T)ᶜ ((n : ℂ) + 1) := by
  set F := pt ⁻¹' T with hF
  have hFc : IsClosed F := hT.preimage continuous_pt
  have hw : ‖((n : ℂ) + 1)‖ = n + 1 := by
    rw [show ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
    push_cast; ring
  set E := {z : ℂ | (n : ℝ) < ‖z‖} with hE
  have hEF : E ⊆ Fᶜ := fun y hy hyF => not_lt.2 (hn y hyF) hy
  have hwE : ((n : ℂ) + 1) ∈ E := by simp only [hE, mem_setOf_eq, hw]; linarith
  set C := connectedComponentIn Fᶜ ((n : ℂ) + 1) with hC
  have hEC : E ⊆ C := (isPreconnected_norm_gt n (Nat.cast_nonneg n)).subset_connectedComponentIn hwE hEF
  have hwC : ((n : ℂ) + 1) ∈ C := hEC hwE
  have hCF : C ⊆ Fᶜ := connectedComponentIn_subset _ _
  have hptC : pt '' C ⊆ Tᶜ := by rintro _ ⟨y, hy, rfl⟩; exact hCF hy
  have hinf : ∀ U : Set Sph, IsOpen (pt ⁻¹' U) → pole ∈ U → E ⊆ pt ⁻¹' U → IsOpen U := by
    intro U hU hpU hEU
    refine (OnePoint.isOpen_iff_of_mem (s := U) hpU).2 ⟨?_, ?_⟩
    · exact hU.isClosed_compl
    · refine (isCompact_closedBall (0 : ℂ) n).of_isClosed_subset hU.isClosed_compl fun y hy => ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra h
      exact hy (hEU (not_le.1 h))
  set u : Set Sph := pt '' C ∪ {pole} with hu
  set v : Set Sph := pt '' (Fᶜ \ C) with hv
  have hpre_u : pt ⁻¹' u = C := by
    ext y
    simp only [hu, mem_preimage, mem_union, mem_singleton_iff]
    constructor
    · rintro (⟨x, hx, e⟩ | e)
      · rwa [← OnePoint.coe_injective e]
      · exact absurd e (OnePoint.coe_ne_infty y)
    · exact fun hy => Or.inl ⟨y, hy, rfl⟩
  have huo : IsOpen u := hinf u (by rw [hpre_u]; exact hFc.isOpen_compl.connectedComponentIn)
    (Or.inr rfl) (by rw [hpre_u]; exact hEC)
  have hvo : IsOpen v := by
    refine OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_iff_forall_mem_open.2 fun y hy => ?_)
    refine ⟨connectedComponentIn Fᶜ y, fun a ha => ⟨connectedComponentIn_subset _ _ ha, fun haC => hy.2 ?_⟩,
      hFc.isOpen_compl.connectedComponentIn, mem_connectedComponentIn hy.1⟩
    have h1 : connectedComponentIn Fᶜ y = connectedComponentIn Fᶜ a := connectedComponentIn_eq ha
    have h2 : C = connectedComponentIn Fᶜ a := connectedComponentIn_eq haC
    rw [h2, ← h1]
    exact mem_connectedComponentIn hy.1
  have huv : Disjoint u v := by
    refine disjoint_left.2 fun q hq hqv => ?_
    obtain ⟨y, hy, rfl⟩ := hqv
    have : y ∈ pt ⁻¹' u := hq
    rw [hpre_u] at this
    exact hy.2 this
  have hcov : connectedComponentIn Tᶜ pole ⊆ u ∪ v := by
    intro q hq
    have hqT : q ∈ Tᶜ := connectedComponentIn_subset _ _ hq
    induction q using OnePoint.rec with
    | infty => exact Or.inl (Or.inr rfl)
    | coe y =>
      by_cases hy : y ∈ C
      · exact Or.inl (Or.inl ⟨y, hy, rfl⟩)
      · exact Or.inr ⟨y, ⟨hqT, hy⟩, rfl⟩
  have hsubu : connectedComponentIn Tᶜ pole ⊆ u :=
    isPreconnected_connectedComponentIn.subset_left_of_subset_union huo hvo huv hcov
      ⟨pole, mem_connectedComponentIn hp, Or.inr rfl⟩
  have hclos : pole ∈ closure (pt '' C) := by
    refine mem_closure_iff.2 fun U hU hpU => ?_
    have hc := ((OnePoint.isOpen_iff_of_mem (s := U) hpU).1 hU).2
    obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall 0
    obtain ⟨m, hm⟩ := exists_nat_gt (max R n)
    have hmn : ‖(m : ℂ)‖ = m := Complex.norm_natCast m
    have hmC : (m : ℂ) ∈ C := hEC (by
      simp only [hE, mem_setOf_eq, hmn]; exact lt_of_le_of_lt (le_max_right _ _) hm)
    refine ⟨pt (m : ℂ), ?_, ⟨_, hmC, rfl⟩⟩
    by_contra h
    have := hR (show (m : ℂ) ∈ (OnePoint.some ⁻¹' U)ᶜ from h)
    rw [Metric.mem_closedBall, dist_zero_right, hmn] at this
    exact not_lt.2 this (lt_of_le_of_lt (le_max_left _ _) hm)
  have hconn : IsPreconnected u := by
    refine IsPreconnected.subset_closure
      (isPreconnected_connectedComponentIn.image pt continuous_pt.continuousOn :
        IsPreconnected (pt '' C)) subset_union_left ?_
    exact union_subset subset_closure (singleton_subset_iff.2 hclos)
  have husub : u ⊆ connectedComponentIn Tᶜ pole :=
    hconn.subset_connectedComponentIn (Or.inr rfl)
      (union_subset hptC (singleton_subset_iff.2 hp))
  have key : connectedComponentIn Tᶜ pole = u := Subset.antisymm hsubu husub
  rw [key]
  show z ∈ pt ⁻¹' u ↔ z ∈ C
  rw [hpre_u]

/-! ## The window event -/

/-- The component of `0` in the complement of the outer lines, in the plane. -/
def outerEvent (K : Set ℂ) : Set AnnularCut :=
  {J | K ⊆ connectedComponentIn (pt ⁻¹' (J.outer.paths.1.trace ∪ J.outer.paths.2.trace))ᶜ 0}

def stubFlat (J : AnnularCut) : Set ℂ := pt ⁻¹' (J.stub.trace ∪ J.stub.trace)

def stubEvent (K : Set ℂ) : Set AnnularCut :=
  ⋃ n : ℕ, {J | stubFlat J ⊆ Metric.closedBall 0 n} ∩
    {J | K ⊆ connectedComponentIn (stubFlat J)ᶜ ((n : ℂ) + 1)}

def windowEvent (K : Set ℂ) : Set AnnularCut := outerEvent K ∩ stubEvent K

theorem measurable_cut_data : Measurable (fun J : AnnularCut =>
    (J.outer, J.stub, J.time, J.modulus, J.driver, J.force)) := comap_measurable _

theorem measurable_outer_paths : Measurable (fun M : OuterObservation => M.paths) := by
  have : Measurable (fun M : OuterObservation =>
      (M.paths, M.receiverEnds, M.jumps, M.offsets, M.seeds, M.spots)) := comap_measurable _
  exact this.fst

theorem measurableSet_windowEvent {K : Set ℂ} (hK : IsCompact K) : MeasurableSet (windowEvent K) := by
  have hstub : Measurable (fun J : AnnularCut => J.stub) := measurable_cut_data.snd.fst
  have hp : Measurable (fun J : AnnularCut => J.outer.paths) :=
    measurable_outer_paths.comp measurable_cut_data.fst
  have ho := code_two (a := fun J : AnnularCut => J.outer.paths.1)
    (b := fun J : AnnularCut => J.outer.paths.2) hp.fst hp.snd
  have hs : Code stubFlat := code_two hstub hstub
  refine (measurableSet_subset_component ho 0 hK).inter (MeasurableSet.iUnion fun n => ?_)
  refine MeasurableSet.inter ?_ (measurableSet_subset_component hs _ hK)
  have e : {J : AnnularCut | stubFlat J ⊆ Metric.closedBall 0 n} =
      ⋂ m : ℕ, {J | Disjoint (Metric.closedBall (0 : ℂ) (n + m + 2) \
        Metric.ball 0 (n + 1 / ((m : ℝ) + 1))) (stubFlat J)} := by
    ext J
    simp only [mem_setOf_eq, mem_iInter]
    constructor
    · intro h m
      refine disjoint_left.2 fun z hz hzF => hz.2 ?_
      have h1 := h hzF
      rw [Metric.mem_closedBall] at h1
      rw [Metric.mem_ball]
      exact lt_of_le_of_lt h1 (lt_add_of_pos_right _ (by positivity))
    · intro h z hz
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hc
      rw [not_le] at hc
      obtain ⟨m1, hm1⟩ := exists_nat_one_div_lt (sub_pos.2 hc)
      obtain ⟨m2, hm2⟩ := exists_nat_ge ‖z‖
      set m := max m1 m2
      refine disjoint_left.1 (h m) ⟨?_, ?_⟩ hz
      · rw [Metric.mem_closedBall, dist_zero_right]
        have : (m2 : ℝ) ≤ m := by exact_mod_cast le_max_right m1 m2
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      · rw [Metric.mem_ball, dist_zero_right, not_lt]
        have : 1 / ((m : ℝ) + 1) ≤ 1 / ((m1 : ℝ) + 1) :=
          Nat.one_div_le_one_div (le_max_left m1 m2)
        linarith
  rw [e]
  exact MeasurableSet.iInter fun m => hs.miss _ ((isCompact_closedBall _ _).diff Metric.isOpen_ball)

/-- On marked cuts the event says that `K` lies in the window. -/
theorem mem_windowEvent {J : AnnularCut} (hJ : J.marked) {K : Set ℂ} (hK : IsCompact K) :
    J ∈ windowEvent K ↔ K ⊆ points J.window := by
  have hgood := hJ.1
  have hfill : J.fill ⊆ J.outer.region := hJ.2.1
  set T := J.stub.trace with hT
  have hTc : IsClosed T := (isCompact_trace _).isClosed
  have hpo : pole ∈ J.outer.paths.1.trace ∪ J.outer.paths.2.trace :=
    Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, hgood.1⟩
  have hpreg : pole ∉ J.outer.region := fun h => connectedComponentIn_subset _ _ h hpo
  have hpfill : pole ∉ J.fill := fun h => hpreg (hfill h)
  have hpC : pole ∈ connectedComponentIn Tᶜ pole := by
    by_contra h
    exact hpfill h
  have hpT : pole ∉ T := connectedComponentIn_nonempty_iff.1 ⟨_, hpC⟩
  have hflat : stubFlat J = pt ⁻¹' T := by rw [stubFlat, union_self]
  have hbdd : ∃ n : ℕ, ∀ z : ℂ, pt z ∈ T → ‖z‖ ≤ n := by
    have h1 := (OnePoint.isOpen_iff_of_mem (s := Tᶜ) hpT).1 hTc.isOpen_compl
    have h2 : IsCompact (pt ⁻¹' T) := by
      have := h1.2
      rwa [preimage_compl, compl_compl] at this
    obtain ⟨R, hR⟩ := h2.isBounded.subset_closedBall 0
    obtain ⟨n, hn⟩ := exists_nat_ge R
    refine ⟨n, fun z hz => ?_⟩
    have := hR (show z ∈ pt ⁻¹' T from hz)
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact this.trans hn
  set F0 := pt ⁻¹' (J.outer.paths.1.trace ∪ J.outer.paths.2.trace) with hF0
  have hF0c : IsClosed F0 :=
    ((isCompact_trace _).isClosed.union (isCompact_trace _).isClosed).preimage continuous_pt
  have houter : pt ⁻¹' J.outer.region = connectedComponentIn F0ᶜ 0 := by
    have hind : Topology.IsInducing pt := OnePoint.isOpenEmbedding_coe.isInducing
    set S := J.outer.paths.1.trace ∪ J.outer.paths.2.trace with hS
    have hreg : J.outer.region = connectedComponentIn Sᶜ (pt 0) := rfl
    rw [hreg]
    by_cases h0 : pt 0 ∈ S
    · rw [connectedComponentIn_eq_empty (not_not_intro h0),
        connectedComponentIn_eq_empty (F := F0ᶜ) (not_not_intro h0), preimage_empty]
    have hC : connectedComponentIn Sᶜ (pt 0) ⊆ Sᶜ := connectedComponentIn_subset _ _
    have hsub : Sᶜ ⊆ range pt := by
      intro q hq
      induction q using OnePoint.rec with
      | infty => exact absurd hpo hq
      | coe y => exact ⟨y, rfl⟩
    have himg : pt '' (pt ⁻¹' connectedComponentIn Sᶜ (pt 0)) = connectedComponentIn Sᶜ (pt 0) :=
      image_preimage_eq_of_subset (hC.trans hsub)
    apply Subset.antisymm
    · have hpre : IsPreconnected (pt ⁻¹' connectedComponentIn Sᶜ (pt 0)) := by
        rw [← hind.isPreconnected_image, himg]
        exact isPreconnected_connectedComponentIn
      exact hpre.subset_connectedComponentIn (mem_connectedComponentIn h0) fun y hy => hC hy
    · intro y hy
      have h1 : pt '' connectedComponentIn F0ᶜ 0 ⊆ connectedComponentIn Sᶜ (pt 0) := by
        refine (isPreconnected_connectedComponentIn.image pt continuous_pt.continuousOn
          ).subset_connectedComponentIn ⟨0, mem_connectedComponentIn h0, rfl⟩ ?_
        rintro _ ⟨x, hx, rfl⟩
        exact connectedComponentIn_subset F0ᶜ 0 hx
      exact h1 ⟨y, hy, rfl⟩
  -- the window is the intersection of the two components
  have hwin : ∀ n : ℕ, (∀ z : ℂ, pt z ∈ T → ‖z‖ ≤ n) → points J.window =
      connectedComponentIn F0ᶜ 0 ∩ connectedComponentIn (pt ⁻¹' T)ᶜ ((n : ℂ) + 1) := by
    intro n hn
    have e : pt ⁻¹' J.region =
        connectedComponentIn F0ᶜ 0 ∩ connectedComponentIn (pt ⁻¹' T)ᶜ ((n : ℂ) + 1) := by
      ext z
      have h1 : pt z ∈ J.outer.region ↔ z ∈ connectedComponentIn F0ᶜ 0 := by rw [← houter]; rfl
      have h2 : pt z ∉ J.fill ↔ z ∈ connectedComponentIn (pt ⁻¹' T)ᶜ ((n : ℂ) + 1) := by
        rw [← pole_component_iff hTc hpT hn z]
        exact not_not
      exact and_congr h1 h2
    show interior (pt ⁻¹' J.region) = _
    rw [e]
    exact (hF0c.isOpen_compl.connectedComponentIn.inter
      (hTc.preimage continuous_pt).isOpen_compl.connectedComponentIn).interior_eq
  constructor
  · rintro ⟨ho, hs⟩
    obtain ⟨n, hn1, hn2⟩ := mem_iUnion.1 hs
    rw [mem_setOf_eq, hflat] at hn1 hn2
    have hn : ∀ z : ℂ, pt z ∈ T → ‖z‖ ≤ n := fun z hz => by
      have := hn1 (show z ∈ pt ⁻¹' T from hz)
      rwa [Metric.mem_closedBall, dist_zero_right] at this
    rw [hwin n hn]
    exact subset_inter ho hn2
  · intro h
    obtain ⟨n, hn⟩ := hbdd
    rw [hwin n hn] at h
    refine ⟨h.trans inter_subset_left, mem_iUnion.2 ⟨n, ?_, ?_⟩⟩
    · rw [mem_setOf_eq, hflat]
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hn z hz
    · rw [mem_setOf_eq, hflat]
      exact h.trans inter_subset_right

end IGBlueprint.Root80_5.CW



/-! # `CutMeasurable` from the Borel mean of group L and `MarkedNull`

The window part is the Borel event of `CutWindow`. The covariance is Borel by the measurability of the Green
covariance of an open set whose compact subsets form Borel events (`N21_2FinOut`). The mean is the Borel version
of group L. The piece `MarkedNull` (x4) carries "marked" from the sample to the law of the cut. -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Root80_5

open MeasureTheory Set Filter Topology TopologicalSpace IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real

/-- PIECE `MeanBorel`: the words of `exists_mean_borel` of group L (`N79_1LwcMen`). -/
def MeanBorel (p : PairParameters) : Prop :=
  ∀ (μ : Measure AnnularCut) [IsFiniteMeasure μ], (∀ᵐ I ∂μ, I.marked) →
    ∃ (M : AnnularCut × ℂ → ℝ) (B : Set (AnnularCut × ℂ)), Measurable M ∧ MeasurableSet B ∧
      ∀ᵐ I ∂μ, I.marked ∧ (∀ z, (I, z) ∈ B ↔ z ∈ points I.window) ∧
        ∀ z ∈ points I.window, M (I, z) = I.physicalMean p z

/-- PIECE `MarkedNull` (the words of x4, `Root80_5Growth`): the marked cuts are universally measurable. -/
def MarkedNull : Prop :=
  ∀ μ : Measure AnnularCut, IsFiniteMeasure μ → NullMeasurableSet {J : AnnularCut | J.marked} μ

/-! Rational discs, as in `N79_1CrossSets`, which cannot be imported here. -/

abbrev CutM.Disc := (ℚ × ℚ) × ℚ

def CutM.centre (i : CutM.Disc) : ℂ := (i.1.1 : ℝ) + (i.1.2 : ℝ) * Complex.I

def CutM.disc (i : CutM.Disc) : Set ℂ := Metric.closedBall (CutM.centre i) (i.2 : ℝ)

def CutM.inner (i : CutM.Disc) : Set ℂ := Metric.ball (CutM.centre i) (i.2 : ℝ)

theorem CutM.exists_disc {U : Set ℂ} (hU : IsOpen U) {z : ℂ} (hz : z ∈ U) :
    ∃ i : CutM.Disc, z ∈ CutM.inner i ∧ CutM.disc i ⊆ U := by
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hU z hz
  obtain ⟨r, hr0, hr1⟩ := exists_rat_btwn (show ε/4 < ε/2 by linarith)
  obtain ⟨a, ha0, ha1⟩ := exists_rat_btwn (show z.re - ε/8 < z.re + ε/8 by linarith)
  obtain ⟨b, hb0, hb1⟩ := exists_rat_btwn (show z.im - ε/8 < z.im + ε/8 by linarith)
  have hd : dist z (CutM.centre ((a, b), r)) < ε/4 := by
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
    have h1 : |(z - CutM.centre ((a, b), r)).re| < ε/8 := by
      simp [CutM.centre, abs_lt]; constructor <;> linarith
    have h2 : |(z - CutM.centre ((a, b), r)).im| < ε/8 := by
      simp [CutM.centre, abs_lt]; constructor <;> linarith
    linarith
  refine ⟨((a, b), r), ?_, fun w hw => hsub ?_⟩
  · exact Metric.mem_ball.2 (lt_trans hd hr0)
  · have hw' : dist w (CutM.centre ((a, b), r)) ≤ r := Metric.mem_closedBall.1 hw
    rw [Metric.mem_ball]
    have := dist_triangle_right w z (CutM.centre ((a, b), r))
    linarith

theorem cutMeasurable_of (p : PairParameters) (hMean : MeanBorel p) (hMN : MarkedNull) :
    CutMeasurable p := by
  intro c U φ Ω _ P _ K hK hm
  -- the law of the cut is carried by the marked cuts
  have hmk : ∀ᵐ I ∂P.map K, I.marked := by
    have h0 := hMN (P.map K) inferInstance
    obtain ⟨T, hTs, hTm, hTe⟩ := h0.compl.exists_measurable_subset_ae_eq
    refine ae_iff.2 ?_
    change (P.map K) {I : AnnularCut | I.marked}ᶜ = 0
    rw [← measure_congr hTe, Measure.map_apply hK hTm]
    refine measure_mono_null (fun x hx => ?_) (ae_iff.1 hm)
    exact hTs hx
  obtain ⟨M, B, hM, -, hae⟩ := hMean (P.map K) hmk
  set Z : Set AnnularCut := toMeasurable (P.map K)
    {J : AnnularCut | ¬ ∀ z ∈ points J.window, M (J, z) = J.physicalMean p z} with hZ
  have hZm : MeasurableSet Z := measurableSet_toMeasurable _ _
  have hZ0 : (P.map K) Z = 0 := by
    rw [hZ, measure_toMeasurable]
    exact ae_iff.1 (hae.mono fun I h => h.2.2)
  have hKZ : ∀ᵐ x ∂P, K x ∉ Z :=
    ae_of_ae_map hK.aemeasurable (measure_eq_zero_iff_ae_notMem.1 hZ0)
  -- the window, read from the Borel events of discs
  set G : AnnularCut → Set ℂ := fun J =>
    ⋃ i : CutM.Disc, ⋃ _ : J ∈ CW.windowEvent (CutM.disc i), CutM.inner i with hG
  have hGo : ∀ J, IsOpen (G J) := fun J => isOpen_iUnion fun i => isOpen_iUnion fun _ => Metric.isOpen_ball
  have hdc : ∀ i : CutM.Disc, IsCompact (CutM.disc i) := fun i => isCompact_closedBall _ _
  have hGm : ∀ C : Set ℂ, IsCompact C → MeasurableSet {J | C ⊆ G J} := by
    intro C hC
    have e : {J | C ⊆ G J} = ⋃ s : Finset CutM.Disc, ⋃ _ : C ⊆ ⋃ i ∈ s, CutM.inner i,
        ⋂ i ∈ s, CW.windowEvent (CutM.disc i) := by
      ext J
      simp only [mem_setOf_eq, mem_iUnion, mem_iInter, exists_prop]
      constructor
      · intro h
        have h' : C ⊆ ⋃ i : {i : CutM.Disc // J ∈ CW.windowEvent (CutM.disc i)},
            CutM.inner i.1 := by
          intro z hz
          have := h hz
          simp only [hG, mem_iUnion] at this
          obtain ⟨i, hi, hzi⟩ := this
          exact mem_iUnion.2 ⟨⟨i, hi⟩, hzi⟩
        obtain ⟨t, ht⟩ := hC.elim_finite_subcover
          (fun i : {i : CutM.Disc // J ∈ CW.windowEvent (CutM.disc i)} => CutM.inner i.1)
          (fun _ => Metric.isOpen_ball) h'
        refine ⟨t.image Subtype.val, ?_, ?_⟩
        · refine ht.trans (iUnion₂_subset fun i hi => ?_)
          exact subset_iUnion₂ (s := fun (j : CutM.Disc) (_ : j ∈ t.image Subtype.val) => CutM.inner j)
            i.1 (Finset.mem_image_of_mem _ hi)
        · intro i hi
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hi
          exact j.2
      · rintro ⟨s, hs, hJ⟩ z hz
        obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (hs hz)
        simp only [hG, mem_iUnion]
        exact ⟨i, hJ i hi, hzi⟩
    rw [e]
    exact .iUnion fun s => .iUnion fun _ =>
      s.measurableSet_biInter fun i _ => CW.measurableSet_windowEvent (hdc i)
  have hGw : ∀ J : AnnularCut, J.marked → G J = points J.window := by
    intro J hJ
    apply Subset.antisymm
    · refine iUnion_subset fun i => iUnion_subset fun hi => ?_
      exact Metric.ball_subset_closedBall.trans ((CW.mem_windowEvent hJ (hdc i)).1 hi)
    · intro z hz
      obtain ⟨i, hzi, hiU⟩ := CutM.exists_disc J.window.isOpen hz
      simp only [hG, mem_iUnion]
      exact ⟨i, (CW.mem_windowEvent hJ (hdc i)).2 hiU, hzi⟩
  have hsc : IsCompact (tsupport φ) := φ.hasCompactSupport
  refine ⟨CW.windowEvent (tsupport φ), Z,
    fun J => charGaussian (∫ z, (M (J, z) + c * Real.log ‖z‖) * φ z) (greenCov (G J) φ φ),
    CW.measurableSet_windowEvent hsc, hZm, ?_, hKZ, ?_⟩
  · have h1 : Measurable fun J : AnnularCut => ∫ z, (M (J, z) + c * Real.log ‖z‖) * φ z := by
      have h2 : Measurable fun q : AnnularCut × ℂ => (M q + c * Real.log ‖q.2‖) * φ q.2 :=
        (hM.add ((Real.measurable_log.comp measurable_snd.norm).const_mul c)).mul
          (φ.contDiff.continuous.measurable.comp measurable_snd)
      exact (h2.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
    have h3 : Measurable fun J : AnnularCut => greenCov (G J) φ φ :=
      N21_2Fin.measurable_greenCov_open hGo hGm _ _
    have h4 : Continuous fun q : ℝ × ℝ => charGaussian q.1 q.2 := by
      unfold charGaussian
      fun_prop
    exact h4.measurable.comp (h1.prodMk h3)
  · intro J hJ hJZ
    refine ⟨CW.mem_windowEvent hJ hsc, fun hsub => ?_⟩
    have hMJ : ∀ z ∈ points J.window, M (J, z) = J.physicalMean p z := by
      by_contra h
      exact hJZ (subset_toMeasurable _ _ h)
    have e : (∫ z, (M (J, z) + c * Real.log ‖z‖) * φ z) = levelMean p c φ J := by
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      show (M (J, z) + c * Real.log ‖z‖) * φ z = (J.physicalMean p z + c * Real.log ‖z‖) * φ z
      by_cases hz : z ∈ points J.window
      · rw [hMJ z hz]
      · rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hsub h)), mul_zero, mul_zero]
    show charGaussian _ (greenCov (G J) φ φ) = levelChar p c φ J
    rw [e, hGw J hJ]
    rfl

end IGBlueprint.Root80_5



namespace IGBlueprint.Root80_5

open MeasureTheory

/-- `ExitField` with `ChainCoupling` replaced by nodes 79.1, 80.1 and 80.2, the proved entrance piece and
the piece `CoupledExtension`. -/
theorem exitField_of_extension (p : PairParameters) (hp : p.good) (hEdge : EdgeAngleBorel)
    (h79 : N79_1) (h801 : N80_1) (h802 : N80_2) (hEnt : Entrance) (hCE : CoupledExtension p)
    (hM0 : CutMeasurable p) (hG : LevelGrowth p) (hR : LevelReading p (TailCoupled p))
    (hUniq : ExteriorRayUnique) : ExitField p :=
  exitField_of_levels p hp hEdge (chainCoupling_of p hp h79 h801 h802 hEnt hEdge hCE) hM0 hG hR hUniq

/-- The same with `CutMeasurable` proved from the Borel mean of group L and from `MarkedNull`. -/
theorem exitField_of_mean (p : PairParameters) (hp : p.good) (hEdge : EdgeAngleBorel)
    (h79 : N79_1) (h801 : N80_1) (h802 : N80_2) (hEnt : Entrance) (hCE : CoupledExtension p)
    (hMean : MeanBorel p) (hMN : MarkedNull) (hG : LevelGrowth p)
    (hR : LevelReading p (TailCoupled p)) (hUniq : ExteriorRayUnique) : ExitField p :=
  exitField_of_extension p hp hEdge h79 h801 h802 hEnt hCE (cutMeasurable_of p hMean hMN) hG hR hUniq

end IGBlueprint.Root80_5

#print axioms IGBlueprint.Root80_5.exitField_of_extension
#print axioms IGBlueprint.Root80_5.cutMeasurable_of
#print axioms IGBlueprint.Root80_5.exitField_of_mean
