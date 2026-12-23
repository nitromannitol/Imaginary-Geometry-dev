import IGBlueprint.Lib.N4_1CorrH
import IGBlueprint.Lib.N4_1CorrA
import IGBlueprint.Lib.N21_1DiskKilled

/-! Cameron-Martin in a window of the unit disk, for a shift which vanishes linearly on the circle
and is cut off inside the window. This is the disk twin of `N4_1.equivalent_shift_half`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace

namespace IGBlueprint.Lib.N79_2

open IGBlueprint LQGMetric QuantumZipper QuantumZipper.K3 QuantumZipper.CameronMartin
  IGBlueprint.Lib.N25_2 IGBlueprint.Lib.N4_1

variable {W : Window}

/-- the defining function of the disk -/
def rho (z : ℂ) : ℝ := 1 - ‖z‖ ^ 2

def liftD (n : ℕ) (z : ℂ) : ℝ := Real.smoothTransition (((n : ℝ) + 1) * rho z - 1)

def cutD (G : ℂ → ℝ) (n : ℕ) (z : ℂ) : ℝ := G z * liftD n z

structure DiskCut (W : Window) (G : ℂ → ℝ) : Prop where
  smooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G (ball 0 1)
  bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ ball (0 : ℂ) 1, |G z| ≤ M * rho z ∧ ‖fderiv ℝ G z‖ ≤ M
  supp : ∃ K : Set ℂ, IsCompact K ∧ K ∩ ball 0 1 ⊆ points W ∧ ∀ z ∈ ball (0 : ℂ) 1, G z ≠ 0 → z ∈ K

theorem continuous_rho : Continuous rho := by unfold rho; fun_prop

theorem contDiff_rho : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) rho := by
  unfold rho
  exact contDiff_const.sub (contDiff_norm_sq ℝ)

theorem contDiff_liftD (n : ℕ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (liftD n) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_rho).sub contDiff_const)

theorem liftD_eq_zero {n : ℕ} {z : ℂ} (h : ((n : ℝ) + 1) * rho z - 1 ≤ 0) : liftD n z = 0 :=
  Real.smoothTransition.zero_of_nonpos h

theorem liftD_eq_one {n : ℕ} {z : ℂ} (h : 1 ≤ ((n : ℝ) + 1) * rho z - 1) : liftD n z = 1 :=
  Real.smoothTransition.one_of_one_le h

theorem abs_liftD_le (n : ℕ) (z : ℂ) : |liftD n z| ≤ 1 := by
  rw [liftD, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

theorem mem_ball_of_rho_pos {z : ℂ} (h : 0 < rho z) : z ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff]
  unfold rho at h
  nlinarith [norm_nonneg z]

theorem rho_pos_of_mem {z : ℂ} (h : z ∈ ball (0 : ℂ) 1) : 0 < rho z := by
  rw [mem_ball_zero_iff] at h
  unfold rho
  nlinarith [norm_nonneg z]

theorem eventually_cutD_zero (G : ℂ → ℝ) {n : ℕ} {z : ℂ} (hz : ((n : ℝ) + 1) * rho z - 1 < 0) :
    cutD G n =ᶠ[𝓝 z] fun _ => 0 := by
  have ho : IsOpen {w : ℂ | ((n : ℝ) + 1) * rho w - 1 < 0} :=
    isOpen_lt ((continuous_const.mul continuous_rho).sub continuous_const) continuous_const
  filter_upwards [ho.mem_nhds hz] with w hw
  simp only [cutD, liftD_eq_zero (le_of_lt hw), mul_zero]

theorem mem_ball_of_not {n : ℕ} {z : ℂ} (hz : ¬ ((n : ℝ) + 1) * rho z - 1 < 0) :
    z ∈ ball (0 : ℂ) 1 := by
  have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine mem_ball_of_rho_pos ?_
  by_contra h
  have : ((n : ℝ) + 1) * rho z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1.le (not_lt.1 h)
  exact hz (by linarith)

theorem contDiff_cutD {G : ℂ → ℝ} (hG : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G (ball 0 1))
    (n : ℕ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cutD G n) := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : ((n : ℝ) + 1) * rho z - 1 < 0
  · exact contDiffAt_const.congr_of_eventuallyEq (eventually_cutD_zero G hz)
  · exact (hG.contDiffAt (isOpen_ball.mem_nhds (mem_ball_of_not hz))).mul
      (contDiff_liftD n).contDiffAt

def cutSetD (K : Set ℂ) (n : ℕ) : Set ℂ := K ∩ {z | 1 ≤ ((n : ℝ) + 1) * rho z}

theorem isClosed_level (n : ℕ) : IsClosed {z : ℂ | 1 ≤ ((n : ℝ) + 1) * rho z} :=
  isClosed_le continuous_const (continuous_const.mul continuous_rho)

theorem tsupport_cutD_subset {G : ℂ → ℝ} {K : Set ℂ} (hK : IsCompact K)
    (hGK : ∀ z ∈ ball (0 : ℂ) 1, G z ≠ 0 → z ∈ K) (n : ℕ) : tsupport (cutD G n) ⊆ cutSetD K n := by
  refine closure_minimal (fun z hz => ?_) (hK.isClosed.inter (isClosed_level n))
  have hz' : G z * liftD n z ≠ 0 := hz
  have hl : liftD n z ≠ 0 := right_ne_zero_of_mul hz'
  have h1 : ¬ ((n : ℝ) + 1) * rho z - 1 ≤ 0 := fun h => hl (liftD_eq_zero h)
  have h2 : ¬ ((n : ℝ) + 1) * rho z - 1 < 0 := fun h => h1 h.le
  exact ⟨hGK z (mem_ball_of_not h2) (left_ne_zero_of_mul hz'), by
    show 1 ≤ ((n : ℝ) + 1) * rho z; linarith [not_le.1 h1]⟩

theorem cutSetD_subset {K : Set ℂ} (hKW : K ∩ ball 0 1 ⊆ points W) (n : ℕ) :
    cutSetD K n ⊆ points W := by
  intro z hz
  refine hKW ⟨hz.1, ?_⟩
  have h2 : ¬ ((n : ℝ) + 1) * rho z - 1 < 0 := by
    have := hz.2
    simp only [Set.mem_ofPred_eq] at this
    linarith
  exact mem_ball_of_not h2

theorem mem_zeroSpace_cutD {G : ℂ → ℝ} (hG : DiskCut W G) (n : ℕ) :
    cutD G n ∈ zeroSpace (points W) := by
  obtain ⟨K, hK, hKW, hGK⟩ := hG.supp
  have hsub := tsupport_cutD_subset hK hGK n
  refine ⟨contDiff_cutD hG.smooth n, ?_, hsub.trans (cutSetD_subset hKW n)⟩
  exact (hK.inter_right (isClosed_level n)).of_isClosed_subset (isClosed_tsupport _) hsub

theorem norm_fderiv_liftD_le {B : NNReal} (hB : ∀ x, ‖deriv Real.smoothTransition x‖₊ ≤ B)
    (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖fderiv ℝ (liftD n) z‖ ≤ (B : ℝ) * (2 * ((n : ℝ) + 1)) := by
  obtain ⟨T, h1, hi⟩ : ∃ T : ℂ →L[ℝ] ℝ, HasFDerivAt (fun w : ℂ => ‖w‖ ^ 2) T z ∧ ‖T‖ ≤ 2 := by
    refine ⟨_, (hasStrictFDerivAt_norm_sq z).hasFDerivAt, ?_⟩
    refine (norm_nsmul_le).trans ?_
    rw [innerSL_apply_norm]
    push_cast
    linarith
  have h2 : HasFDerivAt (fun w : ℂ => ((n : ℝ) + 1) * rho w - 1)
      (((n : ℝ) + 1) • (-T)) z :=
    ((h1.const_sub 1).const_mul ((n : ℝ) + 1)).sub_const 1
  have h3 : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition (((n : ℝ) + 1) * rho z - 1)) (((n : ℝ) + 1) * rho z - 1) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  have h4 : HasFDerivAt (liftD n) (deriv Real.smoothTransition (((n : ℝ) + 1) * rho z - 1) •
      (((n : ℝ) + 1) • (-T))) z := h3.comp_hasFDerivAt z h2
  rw [h4.fderiv, norm_smul, norm_smul, norm_neg]
  have hd : ‖deriv Real.smoothTransition (((n : ℝ) + 1) * rho z - 1)‖ ≤ (B : ℝ) := by
    exact_mod_cast hB _
  have hn : ‖((n : ℝ) + 1)‖ = (n : ℝ) + 1 := by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [hn]
  refine mul_le_mul hd ?_ (by positivity) B.coe_nonneg
  calc ((n : ℝ) + 1) * ‖T‖ ≤ ((n : ℝ) + 1) * 2 :=
        mul_le_mul_of_nonneg_left hi (by positivity)
    _ = 2 * ((n : ℝ) + 1) := by ring

theorem norm_fderiv_cutD_le {G : ℂ → ℝ} (hG : DiskCut W G) {B : NNReal}
    (hB : ∀ x, ‖deriv Real.smoothTransition x‖₊ ≤ B) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ z ∈ ball (0 : ℂ) 1, |G z| ≤ M * rho z ∧ ‖fderiv ℝ G z‖ ≤ M) (n : ℕ) (z : ℂ) :
    ‖fderiv ℝ (cutD G n) z‖ ≤ M * 4 * B + M := by
  by_cases h0 : ((n : ℝ) + 1) * rho z - 1 < 0
  · rw [(eventually_cutD_zero G h0).fderiv_eq, fderiv_const_apply, norm_zero]
    positivity
  have hzD := mem_ball_of_not h0
  have hd1 : DifferentiableAt ℝ G z :=
    (hG.smooth.contDiffAt (isOpen_ball.mem_nhds hzD)).differentiableAt (by simp)
  have hd2 : DifferentiableAt ℝ (liftD n) z := (contDiff_liftD n).differentiable (by simp) z
  have e : fderiv ℝ (cutD G n) z = G z • fderiv ℝ (liftD n) z + liftD n z • fderiv ℝ G z := by
    unfold cutD
    exact fderiv_mul hd1 hd2
  obtain ⟨hGz, hdG⟩ := hM z hzD
  have key : |G z| * ‖fderiv ℝ (liftD n) z‖ ≤ M * 4 * B := by
    by_cases h1 : 1 < ((n : ℝ) + 1) * rho z - 1
    · have hev : liftD n =ᶠ[𝓝 z] fun _ => 1 := by
        have ho : IsOpen {w : ℂ | 1 < ((n : ℝ) + 1) * rho w - 1} :=
          isOpen_lt continuous_const ((continuous_const.mul continuous_rho).sub continuous_const)
        filter_upwards [ho.mem_nhds h1] with w hw
        exact liftD_eq_one (le_of_lt hw)
      rw [hev.fderiv_eq, fderiv_const_apply, norm_zero, mul_zero]
      positivity
    have hr0 : 0 ≤ rho z := (rho_pos_of_mem hzD).le
    have hle : ((n : ℝ) + 1) * rho z ≤ 2 := by linarith [not_lt.1 h1]
    have hf := norm_fderiv_liftD_le hB n (mem_ball_zero_iff.1 hzD).le
    calc |G z| * ‖fderiv ℝ (liftD n) z‖ ≤ (M * rho z) * ((B : ℝ) * (2 * ((n : ℝ) + 1))) :=
          mul_le_mul hGz hf (norm_nonneg _) (by positivity)
      _ = M * (B : ℝ) * 2 * (((n : ℝ) + 1) * rho z) := by ring
      _ ≤ M * (B : ℝ) * 2 * 2 := by
          have : (0 : ℝ) ≤ M * (B : ℝ) * 2 := by positivity
          exact mul_le_mul_of_nonneg_left hle this
      _ = M * 4 * B := by ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs]; exact key
  · rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (abs_liftD_le n z)).trans hdG

theorem exists_fderiv_cutD {G : ℂ → ℝ} (hG : DiskCut W G) :
    ∃ C : ℝ, ∀ n z, ‖fderiv ℝ (cutD G n) z‖ ≤ C := by
  obtain ⟨B, hB⟩ := exists_deriv_bound_st
  obtain ⟨M, hM0, hM⟩ := hG.bound
  exact ⟨M * 4 * B + M, fun n z => norm_fderiv_cutD_le hG hB hM0 hM n z⟩

theorem eventually_cutD_eq (G : ℂ → ℝ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ∃ N : ℕ, ∀ n, N ≤ n → cutD G n =ᶠ[𝓝 z] G := by
  have hr := rho_pos_of_mem hz
  obtain ⟨N, hN⟩ := exists_nat_gt (4 / rho z)
  refine ⟨N, fun n hn => ?_⟩
  have ho : IsOpen {w : ℂ | rho z / 2 < rho w} := isOpen_lt continuous_const continuous_rho
  filter_upwards [ho.mem_nhds (show rho z / 2 < rho z by linarith)] with w hw
  have h1 : 4 / rho z < (n : ℝ) + 1 := by
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h2 : 4 < ((n : ℝ) + 1) * rho z := (div_lt_iff₀ hr).1 h1
  have h3 : ((n : ℝ) + 1) * (rho z / 2) ≤ ((n : ℝ) + 1) * rho w :=
    mul_le_mul_of_nonneg_left (le_of_lt hw) (by positivity)
  rw [cutD, liftD_eq_one (by nlinarith), mul_one]

theorem exists_tendsto_gradFeat_cutD {G : ℂ → ℝ} (hG : DiskCut W G)
    (hWD : points W ⊆ ball 0 1) :
    ∃ v : GradSpace (points W),
      Tendsto (fun n => gradFeat (points W) (cutD G n)) atTop (𝓝 v) := by
  set D : Set ℂ := points W with hD
  obtain ⟨K, hK, hKW, hGK⟩ := hG.supp
  have hDm : MeasurableSet D := W.isOpen.measurableSet
  have hV := isDNSpace_zeroSpace D
  have hmem : ∀ n, cutD G n ∈ zeroSpace D := mem_zeroSpace_cutD hG
  have hmemsub : ∀ n k, cutD G n - cutD G k ∈ zeroSpace D := fun n k =>
    by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ (cutD G k)]
    exact hV.add_mem _ (hmem n) _ (hV.smul_mem _ _ (hmem k))
  have hsub : ∀ n k, gradFeat D (cutD G n) - gradFeat D (cutD G k) =
      gradFeat D (cutD G n - cutD G k) := by
    intro n k
    rw [sub_eq_add_neg, ← neg_one_smul ℝ (gradFeat D (cutD G k)),
      ← gradFeat_smul hV (-1) (hmem k), ← gradFeat_add hV (hmem n) (hV.smul_mem _ _ (hmem k))]
    congr 1
    funext z
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  obtain ⟨C, hC⟩ := exists_fderiv_cutD hG
  have hdiff : ∀ n, Differentiable ℝ (cutD G n) := fun n =>
    (hV.smooth _ (hmem n)).differentiable one_ne_zero
  have hfd : ∀ n k z, fderiv ℝ (cutD G n - cutD G k) z =
      fderiv ℝ (cutD G n) z - fderiv ℝ (cutD G k) z := fun n k z =>
    fderiv_sub (hdiff n z) (hdiff k z)
  have hzero : ∀ n z, z ∉ K → fderiv ℝ (cutD G n) z = 0 := by
    intro n z hz
    by_contra h
    exact hz (tsupport_cutD_subset hK hGK n (support_fderiv_subset ℝ h)).1
  have henergy : Tendsto (fun p : ℕ × ℕ => dirichletEnergyOn D (cutD G p.1 - cutD G p.2))
      atTop (𝓝 0) := by
    unfold dirichletEnergyOn
    have hlim : Tendsto (fun p : ℕ × ℕ => ∫ z in D, ‖fderiv ℝ (cutD G p.1 - cutD G p.2) z‖ ^ 2)
        atTop (𝓝 (∫ z in D, (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (K.indicator fun _ => (2 * C) ^ 2) ?_ ?_ ?_ ?_
      · exact Eventually.of_forall fun p =>
          ((((hV.smooth _ (hmemsub p.1 p.2)).continuous_fderiv one_ne_zero).norm).pow
            2).aestronglyMeasurable
      · refine Eventually.of_forall fun p => Eventually.of_forall fun z => ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hfd]
        by_cases hz : z ∈ K
        · rw [indicator_of_mem hz]
          have h2 : ‖fderiv ℝ (cutD G p.1) z - fderiv ℝ (cutD G p.2) z‖ ≤ 2 * C := by
            refine (norm_sub_le _ _).trans ?_
            linarith [hC p.1 z, hC p.2 z]
          exact pow_le_pow_left₀ (norm_nonneg _) h2 2
        · rw [indicator_of_notMem hz, hzero _ _ hz, hzero _ _ hz, sub_zero, norm_zero]
          norm_num
      · exact ((integrableOn_const hK.measure_lt_top.ne).integrable_indicator
          hK.isClosed.measurableSet).restrict
      · refine ae_restrict_of_forall_mem hDm fun z hz => ?_
        obtain ⟨N, hN⟩ := eventually_cutD_eq G (z := z) (hWD hz)
        refine tendsto_const_nhds.congr' ?_
        rw [EventuallyEq, eventually_atTop]
        refine ⟨(N, N), fun p hp => ?_⟩
        rw [hfd, (hN p.1 hp.1).fderiv_eq, (hN p.2 hp.2).fderiv_eq, sub_self, norm_zero]
        norm_num
    simpa using hlim.const_mul (2 * Real.pi)⁻¹
  have hcauchy : CauchySeq fun n => gradFeat D (cutD G n) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    have h3 := (Real.continuous_sqrt.tendsto 0).comp henergy
    simp only [Real.sqrt_zero] at h3
    refine h3.congr fun p => ?_
    simp only [Function.comp_apply]
    rw [← norm_gradFeat_sq (hV.smooth _ (hmemsub p.1 p.2)) (hV.energy _ (hmemsub p.1 p.2)),
      ← hsub, Real.sqrt_sq (norm_nonneg _), dist_eq_norm]
  exact cauchySeq_tendsto_of_complete hcauchy

theorem locallyIntegrableOn_diskCut {G : ℂ → ℝ} (hG : DiskCut W G) (hWD : points W ⊆ ball 0 1) :
    LocallyIntegrableOn G (points W) :=
  (hG.smooth.continuousOn.mono hWD).locallyIntegrableOn W.isOpen.measurableSet

theorem tendsto_integral_cutD {G : ℂ → ℝ} (hG : DiskCut W G) (hWD : points W ⊆ ball 0 1)
    (φ : Test W) :
    Tendsto (fun n => ∫ z, cutD G n z * φ z) atTop (𝓝 (∫ z, G z * φ z)) := by
  refine tendsto_integral_of_dominated_convergence (fun z => ‖G z * φ z‖) (fun n => ?_)
    (integrable_mul_test_locW (locallyIntegrableOn_diskCut hG hWD) φ).norm
    (fun n => Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
  · exact ((contDiff_cutD hG.smooth n).continuous.mul φ.continuous).aestronglyMeasurable
  · rw [cutD, norm_mul, norm_mul, norm_mul, Real.norm_eq_abs (liftD n z)]
    gcongr
    exact mul_le_of_le_one_right (norm_nonneg _) (abs_liftD_le n z)
  · by_cases hz : z ∈ points W
    · obtain ⟨N, hN⟩ := eventually_cutD_eq G (hWD hz)
      refine tendsto_const_nhds.congr' ?_
      rw [EventuallyEq, eventually_atTop]
      exact ⟨N, fun n hn => by rw [(hN n hn).eq_of_nhds]⟩
    · have hφz : φ z = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hz (φ.tsupport_subset h))
      simp [hφz]

theorem zbAdmissible_of_subset_disk (hWD : points W ⊆ ball 0 1) : ZBAdmissible W :=
  zbAdmissible_of_isBounded (isBounded_ball.subset hWD)

/-- **Cameron-Martin in a window of the disk.** -/
theorem equivalent_shift_disk (hWD : points W ⊆ ball 0 1) (hne : (points W).Nonempty)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → Fld W} (hh : IsZeroBoundaryGFF W h P) {G : ℂ → ℝ}
    (hG : DiskCut W G) :
    Equivalent ((P.map h).map (· + regular W G)) (P.map h) := by
  obtain ⟨v, hv⟩ := exists_tendsto_gradFeat_cutD hG hWD
  exact equivalent_shift_limW (zbAdmissible_of_subset_disk hWD) hne hh
    (locallyIntegrableOn_diskCut hG hWD)
    (fun n => ⟨cutD G n, mem_zeroSpace_cutD hG n⟩) v hv
    (tendsto_integral_cutD hG hWD)

#print axioms equivalent_shift_disk

end IGBlueprint.Lib.N79_2
