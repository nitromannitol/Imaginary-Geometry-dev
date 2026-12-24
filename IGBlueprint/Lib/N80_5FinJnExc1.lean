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

/-! # Node 80.5: `ExitField` from the coupled chain, the level cuts and the exterior uniqueness (1 of 8)

Taken over from the other group, `80.5/RootExitCoupled.lean`; names and statements unchanged. Declarations which other
modules of the tree have already are imported in place of repeated. -/

section

set_option autoImplicit false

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

theorem disk_sq_integrable {f : ℂ → ℝ} (hf : f ∈ zeroSpace D) : Integrable fun z => f z ^ 2 := by
  have hc : Continuous fun z => f z ^ 2 := hf.1.continuous.pow 2
  have hs : HasCompactSupport fun z => f z ^ 2 :=
    HasCompactSupport.comp_left (g := fun t : ℝ => t ^ 2) hf.2.1 (by simp)
  exact hc.integrable_of_hasCompactSupport hs

theorem disk_test_integrable (d : Test dWin) : Integrable fun z => d z ^ 2 := by
  have hc : Continuous fun z => (d : ℂ → ℝ) z ^ 2 := d.continuous.pow 2
  have h : HasCompactSupport ((d : ℂ → ℝ)) := d.hasCompactSupport
  have hs : HasCompactSupport fun z => (d : ℂ → ℝ) z ^ 2 :=
    HasCompactSupport.comp_left (g := fun t : ℝ => t ^ 2) h (by simp)
  exact hc.integrable_of_hasCompactSupport hs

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
  have hf2 : Integrable fun z => f z ^ 2 := disk_sq_integrable hfD
  have hd2 : Integrable fun z => d z ^ 2 := disk_test_integrable d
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

set_option autoImplicit false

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

end IGBlueprint.Fill

end

end

end

end
