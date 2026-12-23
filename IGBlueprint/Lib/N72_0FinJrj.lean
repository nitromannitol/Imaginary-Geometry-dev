import IGBlueprint.Lib.N37_3CM
import IGBlueprint.Lib.N28_1FinArc
import IGBlueprint.Lib.N21_1DiskKilled
import IGBlueprint.Lib.N21_1DiskMarginal

/-!
# Node 72.0, JoinStep: Cameron and Martin in the disk

`ac_shiftD`: the law of the field of mean `m + G` in the disk is equivalent to the one of mean `m`, if `G` is smooth on the plane, has compact support and
vanishes on the circle. This is the argument of `Lib/N37_3CM.lean` with the disk in place of the half plane.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace

namespace IGBlueprint.Lib.N72_0Fin.Loj

open IGBlueprint LQGMetric QuantumZipper QuantumZipper.K3 QuantumZipper.CameronMartin MarkovZB MarkovHarm
open IGBlueprint.Lib.N37_3 (exists_deriv_bound equivalent_shift_lim integrable_mul_test_of_loc)

theorem points_dWin' : points dWin = D := isOpen_ball.interior_eq

/-- The lift from the circle: `0` near the circle, `1` inside. -/
def liftD (n : ℕ) (z : ℂ) : ℝ := Real.smoothTransition (((n : ℝ) + 1) * (1 - Complex.normSq z) - 1)

/-- `G` cut off near the circle. -/
def cutD (G : ℂ → ℝ) (n : ℕ) (z : ℂ) : ℝ := G z * liftD n z

theorem contDiff_normSq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun z : ℂ => Complex.normSq z := by
  have e : (fun z : ℂ => Complex.normSq z) = fun z => ‖z‖ ^ 2 := funext fun z => (Complex.sq_norm z).symm
  rw [e]; exact contDiff_norm_sq ℝ

theorem contDiff_arg (n : ℕ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun z : ℂ => ((n : ℝ) + 1) * (1 - Complex.normSq z) - 1 :=
  (contDiff_const.mul (contDiff_const.sub contDiff_normSq)).sub contDiff_const

theorem contDiff_liftD (n : ℕ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (liftD n) := Real.smoothTransition.contDiff.comp (contDiff_arg n)

theorem liftD_zero {n : ℕ} {z : ℂ} (h : ((n : ℝ) + 1) * (1 - Complex.normSq z) - 1 ≤ 0) : liftD n z = 0 := Real.smoothTransition.zero_of_nonpos h

theorem liftD_one {n : ℕ} {z : ℂ} (h : 1 ≤ ((n : ℝ) + 1) * (1 - Complex.normSq z) - 1) : liftD n z = 1 := Real.smoothTransition.one_of_one_le h

theorem abs_liftD_le (n : ℕ) (z : ℂ) : |liftD n z| ≤ 1 := by
  unfold liftD
  rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

theorem mem_D_sq {z : ℂ} : z ∈ D ↔ 0 < 1 - Complex.normSq z := by
  rw [show z ∈ D ↔ ‖z‖ < 1 from mem_ball_zero_iff, ← Complex.sq_norm]
  constructor <;> intro h <;> nlinarith [norm_nonneg z]

theorem mem_zeroSpace_cutD {G : ℂ → ℝ} (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G) (hGc : HasCompactSupport G) (n : ℕ) :
    cutD G n ∈ zeroSpace (points dWin) := by
  refine ⟨hG.mul (contDiff_liftD n), hGc.mul_right, ?_⟩
  rw [points_dWin']
  refine (tsupport_mul_subset_right (f := G) (g := liftD n)).trans ?_
  have hcl : IsClosed {z : ℂ | 0 ≤ ((n : ℝ) + 1) * (1 - Complex.normSq z) - 1} := isClosed_le continuous_const (contDiff_arg n).continuous
  refine (closure_minimal (fun z hz => ?_) hcl).trans fun z hz => ?_
  · by_contra h
    exact hz (liftD_zero (le_of_lt (lt_of_not_ge h)))
  · have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2 : 1 ≤ ((n : ℝ) + 1) * (1 - Complex.normSq z) := by simpa [sub_nonneg] using hz
    rw [mem_D_sq]
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos h1.le (not_lt.1 h)
    linarith

/-- In the disk the approximants eventually agree with `G` near each point. -/
theorem eventually_cutD_eq (G : ℂ → ℝ) {z : ℂ} (hz : z ∈ D) : ∃ N : ℕ, ∀ n, N ≤ n → cutD G n =ᶠ[𝓝 z] G := by
  have hz0 := mem_D_sq.1 hz
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / (1 - Complex.normSq z))
  refine ⟨N, fun n hn => ?_⟩
  have hz' : 2 < ((n : ℝ) + 1) * (1 - Complex.normSq z) := by
    have h1 : 2 / (1 - Complex.normSq z) < (n : ℝ) + 1 := by
      have : (N : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    rwa [div_lt_iff₀ hz0] at h1
  have hopen : IsOpen {w : ℂ | 1 < ((n : ℝ) + 1) * (1 - Complex.normSq w) - 1} := isOpen_lt continuous_const (contDiff_arg n).continuous
  filter_upwards [hopen.mem_nhds (show 1 < ((n : ℝ) + 1) * (1 - Complex.normSq z) - 1 by linarith)] with w hw
  show G w * liftD n w = G w
  rw [liftD_one (le_of_lt hw), mul_one]

theorem near_circle {z : ℂ} (hz : ‖z‖ ≤ 1) : ∃ c ∈ circle, ‖z - c‖ ≤ 1 - ‖z‖ := by
  rcases eq_or_ne z 0 with rfl | h
  · exact ⟨1, by show (1 : ℂ) ∈ sphere 0 1; simp, by simp⟩
  have h0 : 0 < ‖z‖ := norm_pos_iff.2 h
  refine ⟨((‖z‖⁻¹ : ℝ) : ℂ) * z, ?_, ?_⟩
  · show _ ∈ sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']
  · have e : z - ((‖z‖⁻¹ : ℝ) : ℂ) * z = ((1 - ‖z‖⁻¹ : ℝ) : ℂ) * z := by push_cast; ring
    have h1 : 1 - ‖z‖⁻¹ ≤ 0 := sub_nonpos.2 (one_le_inv_iff₀.2 ⟨h0, hz⟩)
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos h1, neg_sub, sub_mul, inv_mul_cancel₀ h0.ne', one_mul]

/-- A uniform bound on the gradients of the approximants. -/
theorem exists_fderiv_cutD_bound {G : ℂ → ℝ} (hG1 : ContDiff ℝ 1 G) (hGc : HasCompactSupport G) (hG0 : ∀ z ∈ circle, G z = 0) :
    ∃ C : ℝ, ∀ n z, ‖fderiv ℝ (cutD G n) z‖ ≤ C := by
  obtain ⟨B, hB⟩ := exists_deriv_bound
  obtain ⟨M, hM⟩ := (hG1.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (hGc.fderiv (𝕜 := ℝ))
  have hLip : LipschitzWith M.toNNReal G := lipschitzWith_of_nnnorm_fderiv_le (hG1.differentiable one_ne_zero) fun x => by
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    exact (hM x).trans (Real.le_coe_toNNReal M)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hGim : ∀ z : ℂ, ‖z‖ ≤ 1 → |G z| ≤ M * (1 - ‖z‖) := by
    intro z hz
    obtain ⟨c, hc, h1⟩ := near_circle hz
    have h := hLip.dist_le_mul z c
    rw [hG0 c hc, Real.dist_eq, sub_zero, dist_eq_norm, Real.coe_toNNReal _ hM0] at h
    exact h.trans (mul_le_mul_of_nonneg_left h1 hM0)
  refine ⟨M * 4 * B + M, fun n z => ?_⟩
  have hd1 : DifferentiableAt ℝ G z := hG1.differentiable one_ne_zero z
  have hd2 : DifferentiableAt ℝ (liftD n) z := (contDiff_liftD n).differentiable (by simp) z
  have e : fderiv ℝ (cutD G n) z = G z • fderiv ℝ (liftD n) z + liftD n z • fderiv ℝ G z := by unfold cutD; exact fderiv_mul hd1 hd2
  have key : |G z| * ‖fderiv ℝ (liftD n) z‖ ≤ M * 4 * B := by
    set u : ℂ → ℝ := fun z => ((n : ℝ) + 1) * (1 - Complex.normSq z) - 1 with hu
    have huc : Continuous u := (contDiff_arg n).continuous
    by_cases h0 : u z < 0
    · have hev : liftD n =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [(isOpen_lt huc continuous_const).mem_nhds h0] with w hw
        exact liftD_zero (le_of_lt hw)
      rw [hev.fderiv_eq, fderiv_const_apply, norm_zero, mul_zero]
      positivity
    by_cases h1 : 1 < u z
    · have hev : liftD n =ᶠ[𝓝 z] fun _ => 1 := by
        filter_upwards [(isOpen_lt continuous_const huc).mem_nhds h1] with w hw
        exact liftD_one (le_of_lt hw)
      rw [hev.fderiv_eq, fderiv_const_apply, norm_zero, mul_zero]
      positivity
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h0' : 0 ≤ ((n : ℝ) + 1) * (1 - ‖z‖ ^ 2) - 1 := by rw [Complex.sq_norm]; exact not_lt.1 h0
    have h1' : ((n : ℝ) + 1) * (1 - ‖z‖ ^ 2) - 1 ≤ 1 := by rw [Complex.sq_norm]; exact not_lt.1 h1
    have hz1 : ‖z‖ ≤ 1 := by
      by_contra! h
      have h2 : 1 - ‖z‖ ^ 2 ≤ 0 := by nlinarith
      have := mul_nonpos_of_nonneg_of_nonpos hpos.le h2
      linarith
    have hder : HasFDerivAt u (((n : ℝ) + 1) • (-(2 • innerSL ℝ z)) : ℂ →L[ℝ] ℝ) z := by
      have h2 : HasFDerivAt (fun z : ℂ => ‖z‖ ^ 2) (2 • innerSL ℝ z) z := (hasStrictFDerivAt_norm_sq z).hasFDerivAt
      have e2 : u = fun z => ((n : ℝ) + 1) * (1 - ‖z‖ ^ 2) - 1 := funext fun z => by rw [hu, Complex.sq_norm]
      rw [e2]
      exact ((h2.const_sub 1).const_mul _).sub_const 1
    have hf : ‖fderiv ℝ (liftD n) z‖ ≤ B * (((n : ℝ) + 1) * 2) := by
      have h3 : HasFDerivAt (liftD n) (deriv Real.smoothTransition (u z) • (((n : ℝ) + 1) • (-(2 • innerSL ℝ z)) : ℂ →L[ℝ] ℝ)) z :=
        (((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero (u z)).hasDerivAt).comp_hasFDerivAt z hder
      rw [h3.fderiv, norm_smul, norm_smul, norm_neg]
      refine mul_le_mul (by exact_mod_cast hB (u z)) ?_ (by positivity) B.2
      rw [Real.norm_eq_abs, abs_of_pos hpos]
      refine mul_le_mul_of_nonneg_left ?_ hpos.le
      refine (norm_nsmul_le).trans ?_
      rw [innerSL_apply_norm]; push_cast; linarith
    calc |G z| * ‖fderiv ℝ (liftD n) z‖ ≤ (M * (1 - ‖z‖)) * (B * (((n : ℝ) + 1) * 2)) := mul_le_mul (hGim z hz1) hf (norm_nonneg _) (mul_nonneg hM0 (by linarith))
      _ = M * B * 2 * (((n : ℝ) + 1) * (1 - ‖z‖)) := by ring
      _ ≤ M * B * 2 * 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h4 : ((n : ℝ) + 1) * (1 - ‖z‖) ≤ ((n : ℝ) + 1) * (1 - ‖z‖ ^ 2) := mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg z]) hpos.le
        linarith
      _ = M * 4 * B := by ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs]; exact key
  · rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (abs_liftD_le n z)).trans (hM z)

/-- **The approximants converge in Dirichlet energy.** -/
theorem exists_tendsto_gradFeat_cutD {G : ℂ → ℝ}
    (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G) (hGc : HasCompactSupport G)
    (hG0 : ∀ z ∈ circle, G z = 0) :
    ∃ v : GradSpace (points dWin),
      Tendsto (fun n => gradFeat (points dWin) (cutD G n)) atTop (𝓝 v) := by
  set A : Set ℂ := points dWin with hD
  have hDm : MeasurableSet A := dWin.isOpen.measurableSet
  have hV := isDNSpace_zeroSpace A
  have hmem : ∀ n, cutD G n ∈ zeroSpace A := mem_zeroSpace_cutD hG hGc
  have hmemsub : ∀ n k, cutD G n - cutD G k ∈ zeroSpace A := fun n k =>
    (zsSub A).sub_mem (hmem n) (hmem k)
  have hsub : ∀ n k, gradFeat A (cutD G n) - gradFeat A (cutD G k) =
      gradFeat A (cutD G n - cutD G k) := by
    intro n k
    rw [sub_eq_add_neg, ← neg_one_smul ℝ (gradFeat A (cutD G k)),
      ← gradFeat_smul hV (-1) (hmem k), ← gradFeat_add hV (hmem n) (hV.smul_mem _ _ (hmem k))]
    congr 1
    funext z
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have hG1 : ContDiff ℝ 1 G := hG.of_le (by exact_mod_cast le_top)
  obtain ⟨C, hC⟩ := exists_fderiv_cutD_bound hG1 hGc hG0
  have hdiff : ∀ n, Differentiable ℝ (cutD G n) := fun n =>
    (hV.smooth _ (hmem n)).differentiable one_ne_zero
  have hfd : ∀ n k z, fderiv ℝ (cutD G n - cutD G k) z =
      fderiv ℝ (cutD G n) z - fderiv ℝ (cutD G k) z := fun n k z =>
    fderiv_sub (hdiff n z) (hdiff k z)
  have hzero : ∀ n z, z ∉ tsupport G → fderiv ℝ (cutD G n) z = 0 := by
    intro n z hz
    by_contra h
    have h1 : z ∈ tsupport (cutD G n) := support_fderiv_subset ℝ h
    exact hz ((tsupport_mul_subset_left (f := G) (g := liftD n)) h1)
  have henergy : Tendsto (fun p : ℕ × ℕ => dirichletEnergyOn A (cutD G p.1 - cutD G p.2))
      atTop (𝓝 0) := by
    unfold dirichletEnergyOn
    have hlim : Tendsto (fun p : ℕ × ℕ => ∫ z in A, ‖fderiv ℝ (cutD G p.1 - cutD G p.2) z‖ ^ 2)
        atTop (𝓝 (∫ z in A, (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        ((tsupport G).indicator fun _ => (2 * C) ^ 2) ?_ ?_ ?_ ?_
      · exact Eventually.of_forall fun p =>
          ((((hV.smooth _ (hmemsub p.1 p.2)).continuous_fderiv one_ne_zero).norm).pow
            2).aestronglyMeasurable
      · refine Eventually.of_forall fun p => Eventually.of_forall fun z => ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hfd]
        by_cases hz : z ∈ tsupport G
        · rw [indicator_of_mem hz]
          have h2 : ‖fderiv ℝ (cutD G p.1) z - fderiv ℝ (cutD G p.2) z‖ ≤ 2 * C := by
            refine (norm_sub_le _ _).trans ?_
            linarith [hC p.1 z, hC p.2 z]
          exact pow_le_pow_left₀ (norm_nonneg _) h2 2
        · rw [indicator_of_notMem hz, hzero _ _ hz, hzero _ _ hz, sub_zero, norm_zero]
          norm_num
      · exact ((integrableOn_const hGc.isCompact.measure_lt_top.ne).integrable_indicator
          (isClosed_tsupport G).measurableSet).restrict
      · refine ae_restrict_of_forall_mem hDm fun z hz => ?_
        obtain ⟨N, hN⟩ := eventually_cutD_eq G (z := z) (points_dWin' ▸ hz)
        refine tendsto_const_nhds.congr' ?_
        rw [EventuallyEq, eventually_atTop]
        refine ⟨(N, N), fun p hp => ?_⟩
        rw [hfd, (hN p.1 hp.1).fderiv_eq, (hN p.2 hp.2).fderiv_eq, sub_self, norm_zero]
        norm_num
    simpa using hlim.const_mul (2 * Real.pi)⁻¹
  have hcauchy : CauchySeq fun n => gradFeat A (cutD G n) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    have h3 := (Real.continuous_sqrt.tendsto 0).comp henergy
    simp only [Real.sqrt_zero] at h3
    refine h3.congr fun p => ?_
    simp only [Function.comp_apply]
    rw [← norm_gradFeat_sq (hV.smooth _ (hmemsub p.1 p.2)) (hV.energy _ (hmemsub p.1 p.2)),
      ← hsub, Real.sqrt_sq (norm_nonneg _), dist_eq_norm]
  exact cauchySeq_tendsto_of_complete hcauchy

/-- **The approximants converge as distributions on `𝔻`.** -/
theorem tendsto_integral_cutD {G : ℂ → ℝ} (hG : Continuous G) (φ : Test dWin) :
    Tendsto (fun n => ∫ z, cutD G n z * φ z) atTop (𝓝 (∫ z, G z * φ z)) := by
  have hφc : HasCompactSupport (φ : ℂ → ℝ) := φ.hasCompactSupport
  refine tendsto_integral_of_dominated_convergence (fun z => ‖G z * φ z‖) (fun n => ?_)
    ((hG.mul φ.continuous).integrable_of_hasCompactSupport hφc.mul_left).norm
    (fun n => Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
  · exact ((hG.mul (contDiff_liftD n).continuous).mul φ.continuous).aestronglyMeasurable
  · rw [cutD, norm_mul, norm_mul, norm_mul, Real.norm_eq_abs (liftD n z)]
    gcongr
    exact mul_le_of_le_one_right (norm_nonneg _) (abs_liftD_le n z)
  · by_cases hz : z ∈ D
    · obtain ⟨N, hN⟩ := eventually_cutD_eq G hz
      refine tendsto_const_nhds.congr' ?_
      rw [EventuallyEq, eventually_atTop]
      exact ⟨N, fun n hn => by rw [(hN n hn).eq_of_nhds]⟩
    · have hφz : φ z = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hz (points_dWin' ▸ φ.tsupport_subset h))
      simp [hφz]

/-- **Cameron and Martin in the disk.** -/
theorem ac_shiftD {m G : ℂ → ℝ} (hm : LocallyIntegrableOn m (points dWin)) (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G) (hGc : HasCompactSupport G)
    (hG0 : ∀ z ∈ circle, G z = 0) : gffLaw dWin (m + G) ≪ gffLaw dWin m := by
  have hadm := N21_1Pair.diskWin_admissible
  have hne : (points dWin).Nonempty := points_dWin' ▸ ⟨0, mem_ball_self one_pos⟩
  have hGl : LocallyIntegrableOn G (points dWin) := hG.continuous.locallyIntegrable.locallyIntegrableOn _
  have hreg : regular dWin (m + G) = regular dWin m + regular dWin G :=
    N25_2.fld_ext fun φ => by
      rw [N25_2.regular_apply (hm.add hGl), add_apply, N25_2.regular_apply hm, N25_2.regular_apply hGl, ← integral_add]
      · congr 1; funext z; simp only [Pi.add_apply]; ring
      · exact integrable_mul_test_of_loc hm φ
      · exact integrable_mul_test_of_loc hGl φ
  have : IsProbabilityMeasure (gffLaw dWin fun _ => (0 : ℝ)) := N25_2.isProbabilityMeasure_gffLaw hadm locallyIntegrableOn_zero
  obtain ⟨v, hv⟩ := exists_tendsto_gradFeat_cutD hG hGc hG0
  have hcm := equivalent_shift_lim hadm hne (N25_2.isZeroBoundaryGFF_gffLaw_zero hadm) hGl (fun n => ⟨cutD G n, mem_zeroSpace_cutD hG hGc n⟩) v hv
    (tendsto_integral_cutD hG.continuous)
  rw [Measure.map_id] at hcm
  rw [N21_1Pair.diskGffLaw_eq_map_add (hm.add hGl), N21_1Pair.diskGffLaw_eq_map_add hm, hreg]
  have e : (fun T : Fld dWin => T + (regular dWin m + regular dWin G)) = (fun T => T + regular dWin m) ∘ (fun T => T + regular dWin G) := by
    funext T
    simp only [Function.comp_apply]
    abel
  rw [e, ← Measure.map_map (N25_2.measurable_add_fld _) (N25_2.measurable_add_fld _)]
  exact hcm.1.map (N25_2.measurable_add_fld _)

end IGBlueprint.Lib.N72_0Fin.Loj
