import IGBlueprint.Lib.N26_1FinPlate
import IGBlueprint.Lib.N26_1FinIndex
import IGBlueprint.Lib.N26_1FinRecover

/-! # Node 24.3: Green's identity for functions which vanish at the boundary

Let `w` be smooth on an open set `A`, and suppose that `{ε ≤ |w|}` has compact closure in `A` for
every `ε > 0` and that `-Δw/2π` is a test. Then `w` is the Green potential of `-Δw/2π` on `A`
(`green_vanish`). The proof cuts the values of `w` below `ε` with a smooth contraction and uses
the uniform energy bound for the results. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal Real
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm

namespace IGBlueprint.Lib.N24_3Fin
open IGBlueprint IGBlueprint.Lib.N26_1Fin IGBlueprint.Lib.N30_2AmbientCov

local notation "sm" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-! ### The value cut -/

def cutD (x : ℝ) : ℝ := Real.smoothTransition (x^2-1)
def cutV (s : ℝ) : ℝ := ∫ x in (0:ℝ)..s, cutD x

theorem cutD_smooth : ContDiff ℝ sm cutD := Real.smoothTransition.contDiff.comp ((contDiff_id.pow 2).sub contDiff_const)
theorem cutD_mem (x : ℝ) : 0 ≤ cutD x ∧ cutD x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
theorem cutV_deriv (s : ℝ) : HasDerivAt cutV (cutD s) s :=
  intervalIntegral.integral_hasDerivAt_right (cutD_smooth.continuous.intervalIntegrable _ _)
    cutD_smooth.continuous.stronglyMeasurable.stronglyMeasurableAtFilter cutD_smooth.continuous.continuousAt
theorem cutV_smooth : ContDiff ℝ sm cutV := by
  rw [contDiff_infty_iff_deriv]
  exact ⟨fun s => (cutV_deriv s).differentiableAt,by rw [funext fun s => (cutV_deriv s).deriv]; exact cutD_smooth⟩

theorem cutV_zero {s : ℝ} (h : |s| ≤ 1) : cutV s = 0 := by
  refine (intervalIntegral.integral_congr (g := fun _ => 0) fun x hx => ?_).trans (by simp)
  have h1 : |x| ≤ 1 := by
    have h2 : |x| ≤ |s| := by
      rcases le_total 0 s with h3 | h3
      · rw [uIcc_of_le h3] at hx; rw [abs_of_nonneg hx.1,abs_of_nonneg h3]; exact hx.2
      · rw [uIcc_of_ge h3] at hx; rw [abs_of_nonpos hx.2,abs_of_nonpos h3]; exact neg_le_neg hx.1
    exact h2.trans h
  exact Real.smoothTransition.zero_of_nonpos (by have := (sq_le_one_iff_abs_le_one x).2 h1; linarith)

theorem cutD_one {x : ℝ} (h : 2 ≤ |x|) : cutD x = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith [sq_abs x,abs_nonneg x])

theorem cutV_le (s : ℝ) : |cutV s| ≤ |s| := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s) (f := cutD) (C := 1)
    (fun x _ => by rw [Real.norm_eq_abs,abs_of_nonneg (cutD_mem x).1]; exact (cutD_mem x).2)
  show |∫ x in (0:ℝ)..s, cutD x| ≤ |s|
  simpa using h

theorem cutV_near (s : ℝ) : |cutV s - s| ≤ 2 := by
  have h1 : ∀ t : ℝ, 0 ≤ t → t - 2 ≤ cutV t ∧ cutV t ≤ t := fun t ht => by
    refine ⟨?_,(le_abs_self _).trans ((cutV_le t).trans (abs_of_nonneg ht).le)⟩
    have h0 : ∀ a b : ℝ, IntervalIntegrable cutD volume a b := fun a b => cutD_smooth.continuous.intervalIntegrable a b
    rcases le_total t 2 with h2 | h2
    · have : 0 ≤ cutV t := intervalIntegral.integral_nonneg ht fun x _ => (cutD_mem x).1
      linarith
    · have h3 : cutV t = (∫ x in (0:ℝ)..2, cutD x) + ∫ x in (2:ℝ)..t, cutD x :=
        (intervalIntegral.integral_add_adjacent_intervals (h0 _ _) (h0 _ _)).symm
      have h4 : ∫ x in (2:ℝ)..t, cutD x = t-2 := by
        rw [intervalIntegral.integral_congr (g := fun _ => 1) fun x hx => cutD_one (by
          rw [uIcc_of_le h2] at hx; exact hx.1.trans (le_abs_self x))]
        simp
      have h5 : 0 ≤ ∫ x in (0:ℝ)..2, cutD x := intervalIntegral.integral_nonneg (by norm_num) fun x _ => (cutD_mem x).1
      linarith
  have h2 : ∀ t : ℝ, cutV (-t) = -cutV t := fun t => by
    have h3 := intervalIntegral.integral_comp_neg (a := 0) (b := t) cutD
    have h4 : (fun x => cutD (-x)) = cutD := funext fun x => by simp [cutD]
    rw [h4,neg_zero] at h3
    show (∫ x in (0:ℝ)..(-t), cutD x) = -∫ x in (0:ℝ)..t, cutD x
    rw [intervalIntegral.integral_symm,← h3]
  rw [abs_le]
  rcases le_total 0 s with h3 | h3
  · have := h1 s h3; constructor <;> linarith
  · have h4 := h1 (-s) (by linarith)
    rw [h2] at h4
    constructor <;> linarith

/-! ### Extension by zero -/

variable {U A : Window}

theorem zs_of_mul {θ w : ℂ → ℝ} (hθ : θ ∈ zeroSpace (A : Set ℂ)) (hw : ∀ z ∈ A, ContDiffAt ℝ sm w z) :
    (fun z => θ z*w z) ∈ zeroSpace (A : Set ℂ) := by
  have hs : tsupport (fun z => θ z*w z) ⊆ tsupport θ :=
    closure_mono fun z hz => fun h => hz (by show θ z*w z = 0; rw [h,zero_mul])
  refine ⟨contDiff_iff_contDiffAt.2 fun z => ?_,hθ.2.1.mono' (subset_tsupport _ |>.trans hs),hs.trans hθ.2.2⟩
  by_cases hz : z ∈ tsupport θ
  · exact hθ.1.contDiffAt.mul (hw z (hθ.2.2 hz))
  · refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with x hx
    show θ x*w x = 0
    rw [hx]; exact zero_mul _

/-- Integration by parts against a function which is only smooth on the open set. -/
theorem ibp (hU : ZBAdmissible U) (hAU : A ≤ U) {w : ℂ → ℝ} (hw : ∀ z ∈ A, ContDiffAt ℝ sm w z) {S : ℂ → ℝ}
    (hS : ∀ z ∈ A, S z = negLap w z) {f : ℂ → ℝ} (hf : f ∈ zeroSpace (A : Set ℂ)) :
    ∫ z, w z*negLap f z = ∫ z, f z*S z := by
  obtain ⟨θ,hθ⟩ := N26_1Fin.exists_plateau (U := A) hf.2.1 hf.2.2
  obtain ⟨V,hV,hKV,hV1⟩ := hθ.2.2.2
  have hθz := zs_plateau hθ
  have hp := zs_of_mul hθz hw
  have h1 := greenCov_lap hU hAU hp (cmTestOn (⟨f,zs_mono hAU hf⟩ : zsSub (U : Set ℂ)))
  have h2 := greenCov_lap hU hAU hf (cmTestOn (⟨_,zs_mono hAU hp⟩ : zsSub (U : Set ℂ)))
  rw [← coe_cmTestOn (⟨_,zs_mono hAU hp⟩ : zsSub (U : Set ℂ)),greenCov_comm hU hAU] at h1
  rw [← coe_cmTestOn (⟨f,zs_mono hAU hf⟩ : zsSub (U : Set ℂ)),h1] at h2
  rw [coe_cmTestOn,coe_cmTestOn] at h2
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun z => ?_)) (h2.trans
    (integral_congr_ae (Eventually.of_forall fun z => ?_)))
  · show w z*negLap f z = θ z*w z*negLap f z
    by_cases hz : z ∈ tsupport f
    · rw [show θ z = 1 from hV1 (hKV hz),one_mul]
    · have h3 : negLap f z = 0 := by
        rw [N22_1Fin.negLap_congr (notMem_tsupport_iff_eventuallyEq.1 hz)]
        exact negLap_harmonic (InnerProductSpace.harmonicOnNhd_const (0:ℝ) z (mem_univ z))
      rw [h3,mul_zero,mul_zero]
  · show f z*negLap (fun z => θ z*w z) z = f z*S z
    by_cases hz : z ∈ tsupport f
    · rw [hS z (hf.2.2 hz)]
      congr 1
      refine N22_1Fin.negLap_congr ?_
      filter_upwards [hV.mem_nhds (hKV hz)] with x hx
      rw [show θ x = 1 from hV1 hx,one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hz,zero_mul,zero_mul]

/-- A pointwise comparison of gradients bounds the energy. -/
theorem energy_cmp {a b : ℂ → ℝ} (ha : a ∈ zeroSpace (A : Set ℂ)) (hb : b ∈ zeroSpace (A : Set ℂ))
    (h : ∀ z, ‖(2:ℝ) • fderiv ℝ a z - fderiv ℝ b z‖ ≤ ‖fderiv ℝ b z‖) :
    ‖gradFeat (A : Set ℂ) a‖^2 ≤ ⟪gradFeat (A : Set ℂ) a, gradFeat (A : Set ℂ) b⟫ := by
  set a' : zsSub (A : Set ℂ) := ⟨a,ha⟩
  set b' : zsSub (A : Set ℂ) := ⟨b,hb⟩
  set d : zsSub (A : Set ℂ) := (2:ℝ) • a' - b'
  have h1 : gradFeat (A : Set ℂ) d.1 = (2:ℝ) • gradFeat (A : Set ℂ) a - gradFeat (A : Set ℂ) b := by
    have h2 : gradLin A d = (2:ℝ) • gradLin A a' - gradLin A b' := by rw [map_sub,map_smul]
    exact congrArg Subtype.val h2
  have h3 : ‖gradFeat (A : Set ℂ) d.1‖^2 ≤ ‖gradFeat (A : Set ℂ) b‖^2 := by
    rw [← energy_eq_norm d.2,← energy_eq_norm hb]
    refine mul_le_mul_of_nonneg_left (setIntegral_mono (InteractingSLE.Sobolev.integrableOn_sq_fderiv d.2)
      (InteractingSLE.Sobolev.integrableOn_sq_fderiv hb) fun z => ?_) (by positivity)
    have h4 : fderiv ℝ d.1 z = (2:ℝ) • fderiv ℝ a z - fderiv ℝ b z := by
      have e1 : HasFDerivAt a (fderiv ℝ a z) z := (ha.1.differentiable (by simp) z).hasFDerivAt
      have e2 : HasFDerivAt b (fderiv ℝ b z) z := (hb.1.differentiable (by simp) z).hasFDerivAt
      exact ((e1.const_smul (2:ℝ)).sub e2).fderiv
    show ‖fderiv ℝ d.1 z‖^2 ≤ ‖fderiv ℝ b z‖^2
    rw [h4]
    exact pow_le_pow_left₀ (norm_nonneg _) (h z) 2
  rw [h1,norm_sub_sq_real,norm_smul,real_inner_smul_left] at h3
  norm_num at h3
  nlinarith

/-! ### The potential of a vanishing function -/

def cutW (A : Window) (w : ℂ → ℝ) (ε : ℝ) : ℂ → ℝ := (A : Set ℂ).indicator fun z => ε*cutV (w z/ε)

variable {w : ℂ → ℝ} (hw : ∀ z ∈ A, ContDiffAt ℝ sm w z)
  (hc : ∀ ε > 0, ∃ Q, IsCompact Q ∧ Q ⊆ (A : Set ℂ) ∧ ∀ z ∈ A, ε ≤ |w z| → z ∈ Q)

theorem cutW_zero {ε : ℝ} (hε : 0 < ε) {z : ℂ} (hz : z ∈ A → |w z| < ε) : cutW A w ε z = 0 := by
  by_cases h : z ∈ (A : Set ℂ)
  · rw [cutW,indicator_of_mem h,cutV_zero,mul_zero]
    rw [abs_div,abs_of_pos hε]
    exact (div_le_one hε).2 (hz h).le
  · exact indicator_of_notMem h _

theorem cutW_near {ε : ℝ} (hε : 0 < ε) {z : ℂ} (hz : z ∈ A) : |cutW A w ε z - w z| ≤ 2*ε := by
  rw [cutW,indicator_of_mem (show z ∈ (A : Set ℂ) from hz)]
  have h1 := mul_le_mul_of_nonneg_left (cutV_near (w z/ε)) hε.le
  rw [← abs_of_pos hε,← abs_mul,abs_of_pos hε,mul_sub,mul_div_cancel₀ _ hε.ne'] at h1
  linarith

theorem cutW_le {ε : ℝ} (hε : 0 < ε) {z : ℂ} (hz : z ∈ A) : |cutW A w ε z| ≤ |w z| := by
  rw [cutW,indicator_of_mem (show z ∈ (A : Set ℂ) from hz),abs_mul]
  have h1 := mul_le_mul_of_nonneg_left (cutV_le (w z/ε)) (abs_nonneg ε)
  rwa [← abs_mul ε (w z/ε),mul_div_cancel₀ _ hε.ne'] at h1

include hw in
theorem cutW_zs {ε : ℝ} (hε : 0 < ε) {Q : Set ℂ} (hQ : IsCompact Q) (hQA : Q ⊆ (A : Set ℂ))
    (hQw : ∀ z ∈ A, ε ≤ |w z| → z ∈ Q) : cutW A w ε ∈ zeroSpace (A : Set ℂ) ∧ tsupport (cutW A w ε) ⊆ Q := by
  have hoff : ∀ z ∉ Q, cutW A w ε z = 0 := fun z hz => cutW_zero hε fun hA => not_le.1 fun h => hz (hQw z hA h)
  have hs : tsupport (cutW A w ε) ⊆ Q := closure_minimal (fun z hz => by_contra fun h => hz (hoff z h)) hQ.isClosed
  refine ⟨⟨contDiff_iff_contDiffAt.2 fun z => ?_,HasCompactSupport.intro hQ hoff,hs.trans hQA⟩,hs⟩
  by_cases hz : z ∈ (A : Set ℂ)
  · have h1 : ContDiffAt ℝ sm (fun z => ε*cutV (w z/ε)) z :=
      contDiffAt_const.mul (cutV_smooth.contDiffAt.comp z ((hw z hz).div_const ε))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [A.isOpen.mem_nhds hz] with x hx
    exact indicator_of_mem hx _
  · refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hQ.isClosed.isOpen_compl.mem_nhds (fun h => hz (hQA h))] with x hx
    exact hoff x hx

include hw hc in
/-- The energies of the cut functions are bounded. -/
theorem cutW_energy (hU : ZBAdmissible U) (hAU : A ≤ U) {S : Test U} (hS : ∀ z ∈ A, S z = negLap w z) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ε > 0, ‖gradFeat (A : Set ℂ) (cutW A w ε)‖^2 ≤ M := by
  obtain ⟨Q₁,hQ₁,hQ₁A,hQ₁w⟩ := hc 1 one_pos
  obtain ⟨B,hB⟩ := hQ₁.exists_bound_of_continuousOn (f := w) fun z hz => (hw z (hQ₁A hz)).continuousAt.continuousWithinAt
  have hB' : ∀ z ∈ A, |w z| ≤ max B 1 := fun z hz => by
    rcases le_total 1 |w z| with h | h
    · exact (hB z (hQ₁w z hz h)).trans (le_max_left _ _)
    · exact h.trans (le_max_right _ _)
  have hSi : Integrable (fun z => max B 1*|S z|) :=
    ((S.continuous.abs).integrable_of_hasCompactSupport S.hasCompactSupport.abs).const_mul _
  have hm : 0 ≤ max B 1 := zero_le_one.trans (le_max_right _ _)
  refine ⟨∫ z, max B 1*|S z|,integral_nonneg fun z => by positivity,fun ε hε => ?_⟩
  obtain ⟨Q,hQ,hQA,hQw⟩ := hc ε hε
  obtain ⟨ha,has⟩ := cutW_zs hw hε hQ hQA hQw
  obtain ⟨θ,hθ⟩ := N26_1Fin.exists_plateau (U := A) hQ hQA
  obtain ⟨V,hV,hKV,hV1⟩ := hθ.2.2.2
  have hp := zs_of_mul (zs_plateau hθ) hw
  have h1 := energy_cmp ha hp (fun z => ?_)
  · have h2 := inner_aR hU hAU (cmTestOn (⟨_,zs_mono hAU hp⟩ : zsSub (U : Set ℂ))) ha
    rw [ambientRiesz_lap hU hAU ⟨_,hp⟩,real_inner_comm] at h2
    rw [h2] at h1
    refine h1.trans (integral_mono (integrable_mul _ ha.1.continuous) hSi fun z => ?_)
    show cutW A w ε z*cmTestOn _ z ≤ _
    rw [coe_cmTestOn]
    by_cases hz : z ∈ Q
    · have h3 : negLap (fun z => θ z*w z) z = S z := by
        rw [hS z (hQA hz)]
        refine N22_1Fin.negLap_congr ?_
        filter_upwards [hV.mem_nhds (hKV hz)] with x hx
        rw [show θ x = 1 from hV1 hx,one_mul]
      show cutW A w ε z*negLap (fun z => θ z*w z) z ≤ _
      rw [h3]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right ((cutW_le hε (hQA hz)).trans (hB' z (hQA hz))) (abs_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hz (has h)),zero_mul]; positivity
  · by_cases hz : z ∈ Q
    · have hzA := hQA hz
      have hwd : HasFDerivAt w (fderiv ℝ w z) z := ((hw z hzA).differentiableAt (by simp)).hasFDerivAt
      have e1 : fderiv ℝ (fun z => θ z*w z) z = fderiv ℝ w z := by
        refine Filter.EventuallyEq.fderiv_eq ?_
        filter_upwards [hV.mem_nhds (hKV hz)] with x hx
        rw [show θ x = 1 from hV1 hx,one_mul]
      have e2 : fderiv ℝ (cutW A w ε) z = cutD (w z/ε) • fderiv ℝ w z := by
        have h3 : cutW A w ε =ᶠ[𝓝 z] fun z => ε*cutV (w z/ε) := by
          filter_upwards [A.isOpen.mem_nhds hzA] with x hx
          exact indicator_of_mem hx _
        have h4 : HasDerivAt (fun t : ℝ => ε*cutV (t/ε)) (cutD (w z/ε)) (w z) := by
          have h5 := ((cutV_deriv (w z/ε)).comp (w z) ((hasDerivAt_id (w z)).div_const ε)).const_mul ε
          refine h5.congr_deriv ?_
          field_simp
        rw [h3.fderiv_eq]
        exact (h4.comp_hasFDerivAt z hwd).fderiv
      rw [e1,e2,smul_smul]
      have h6 : (2*cutD (w z/ε)) • fderiv ℝ w z - fderiv ℝ w z = (2*cutD (w z/ε)-1) • fderiv ℝ w z := by
        rw [sub_smul,one_smul]
      rw [h6,norm_smul]
      have h7 := cutD_mem (w z/ε)
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      rw [Real.norm_eq_abs,abs_le]; constructor <;> linarith
    · have e2 : fderiv ℝ (cutW A w ε) z = 0 := by
        have h3 := notMem_tsupport_iff_eventuallyEq.1 (fun h => hz (has h))
        rw [h3.fderiv_eq]
        exact fderiv_const_apply (0:ℝ)
      rw [e2,smul_zero,zero_sub,norm_neg]

include hw hc in
/-- **Green's identity for a function which vanishes at the boundary.** -/
theorem green_vanish (hU : ZBAdmissible U) (hAU : A ≤ U) {S : Test U} (hS : ∀ z ∈ A, S z = negLap w z)
    (φ : Test U) (hφ : tsupport (φ : ℂ → ℝ) ⊆ A) :
    greenCov (points A) S φ = ∫ z, w z*φ z := by
  obtain ⟨M,hM0,hM⟩ := cutW_energy hw hc hU hAU hS
  set ε : ℕ → ℝ := fun n => 1/((n:ℝ)+1)
  have hε : ∀ n, 0 < ε n := fun n => by positivity
  have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hzs : ∀ n, cutW A w (ε n) ∈ zeroSpace (A : Set ℂ) := fun n => by
    obtain ⟨Q,hQ,hQA,hQw⟩ := hc _ (hε n)
    exact (cutW_zs hw (hε n) hQ hQA hQw).1
  -- pairings converge
  have key : ∀ ψ : Test U, tsupport (ψ : ℂ → ℝ) ⊆ A →
      Tendsto (fun n => ∫ z, cutW A w (ε n) z*ψ z) atTop (𝓝 (∫ z, w z*ψ z)) := by
    intro ψ hψ
    have hψi : Integrable (fun z => |ψ z|) := (ψ.continuous.abs).integrable_of_hasCompactSupport ψ.hasCompactSupport.abs
    have hwi : Integrable (fun z => w z*ψ z) := integrable_mul_test ψ fun z hz => (hw z (hψ hz)).continuousAt
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h1 : Tendsto (fun n => ∫ z, 2*ε n*|ψ z|) atTop (𝓝 0) := by
      have h2 := (hε0.const_mul 2).mul_const (∫ z, |ψ z|)
      rw [mul_zero,zero_mul] at h2
      exact h2.congr fun n => (integral_const_mul _ _).symm
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h1
    rw [← integral_sub (integrable_mul ψ (hzs n).1.continuous) hwi]
    refine norm_integral_le_of_norm_le (hψi.const_mul _) (Eventually.of_forall fun z => ?_)
    rw [← sub_mul,norm_mul]
    by_cases hz : z ∈ (A : Set ℂ)
    · exact mul_le_mul_of_nonneg_right (cutW_near (hε n) hz) (norm_nonneg _)
    · have : ψ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (hψ h)
      rw [this]; simp
  -- the energy limit
  have hin : Tendsto (fun n => ⟪gradFeat (A : Set ℂ) (cutW A w (ε n)) - ambientRiesz A S, ambientRiesz A φ⟫) atTop (𝓝 0) := by
    have hv : ambientRiesz A φ ∈ closure (Submodule.span ℝ
        (gradFeat (A : Set ℂ) '' zeroSpace (A : Set ℂ)) : Set (GradSpace _)) := by
      rw [← Submodule.topologicalClosure_coe]
      exact ambientRiesz_mem _ _
    set N := Real.sqrt M + ‖ambientRiesz A S‖ + 1
    have hN : 0 < N := by positivity
    have hnb : ∀ n, ‖gradFeat (A : Set ℂ) (cutW A w (ε n)) - ambientRiesz A S‖ ≤ N := fun n => by
      have h1 := Real.le_sqrt_of_sq_le (hM _ (hε n))
      have h2 := norm_sub_le (gradFeat (A : Set ℂ) (cutW A w (ε n))) (ambientRiesz A S)
      simp only [N]; linarith
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨x,hx,hxd⟩ := Metric.mem_closure_iff.1 hv (δ/(2*N)) (by positivity)
    obtain ⟨f,hf,rfl⟩ := mem_image_of_mem_span (isDNSpace_zeroSpace _) hx
    have h1 : Tendsto (fun n => ⟪gradFeat (A : Set ℂ) (cutW A w (ε n)) - ambientRiesz A S, gradFeat (A : Set ℂ) f⟫)
        atTop (𝓝 0) := by
      have hts : tsupport (negLap f) ⊆ tsupport f := by
        refine closure_minimal (fun z hz => by_contra fun h => hz ?_) (isClosed_tsupport f)
        rw [N22_1Fin.negLap_congr (notMem_tsupport_iff_eventuallyEq.1 h)]
        exact negLap_harmonic (InnerProductSpace.harmonicOnNhd_const (0:ℝ) z (mem_univ z))
      have h2 := key (cmTestOn (⟨f,zs_mono hAU hf⟩ : zsSub (U : Set ℂ))) (by
        rw [coe_cmTestOn]; exact hts.trans hf.2.2)
      rw [show (∫ z, w z*cmTestOn (⟨f,zs_mono hAU hf⟩ : zsSub (U : Set ℂ)) z) = ∫ z, f z*S z by
        rw [coe_cmTestOn]; exact ibp hU hAU hw hS hf] at h2
      have h3 := h2.sub_const (∫ z, f z*S z)
      rw [sub_self] at h3
      refine h3.congr fun n => ?_
      rw [inner_sub_left,inner_aR hU hAU S hf]
      have h4 := inner_aR hU hAU (cmTestOn (⟨f,zs_mono hAU hf⟩ : zsSub (U : Set ℂ))) (hzs n)
      rw [ambientRiesz_lap hU hAU ⟨f,hf⟩,real_inner_comm] at h4
      rw [← h4]
    obtain ⟨n₀,hn₀⟩ := (Metric.tendsto_atTop.1 h1) (δ/2) (half_pos hδ)
    refine ⟨n₀,fun n hn => ?_⟩
    have h2 := hn₀ n hn
    rw [dist_zero_right] at h2 ⊢
    rw [dist_eq_norm] at hxd
    set v := gradFeat (A : Set ℂ) (cutW A w (ε n)) - ambientRiesz A S
    have h3 : ⟪v, ambientRiesz A φ⟫ = ⟪v, gradFeat (A : Set ℂ) f⟫ + ⟪v, ambientRiesz A φ - gradFeat (A : Set ℂ) f⟫ := by
      rw [← inner_add_right,add_sub_cancel]
    rw [h3]
    have h4 : ‖⟪v, ambientRiesz A φ - gradFeat (A : Set ℂ) f⟫‖ ≤ δ/2 := by
      refine (norm_inner_le_norm (𝕜 := ℝ) _ _).trans ?_
      calc _ ≤ N*(δ/(2*N)) := mul_le_mul (hnb n) hxd.le (norm_nonneg _) hN.le
        _ = δ/2 := by field_simp
    exact (norm_add_le _ _).trans_lt (by linarith)
  have h1 : ∀ n, ⟪gradFeat (A : Set ℂ) (cutW A w (ε n)) - ambientRiesz A S, ambientRiesz A φ⟫ =
      (∫ z, cutW A w (ε n) z*φ z) - greenCov (points A) S φ := fun n => by
    rw [inner_sub_left,greenCov_eq hU hAU,real_inner_comm,inner_aR hU hAU φ (hzs n)]
  have h2 := (key φ hφ).sub_const (greenCov (points A) S φ)
  have h3 := tendsto_nhds_unique (h2.congr fun n => (h1 n).symm) hin
  linarith

end IGBlueprint.Lib.N24_3Fin
