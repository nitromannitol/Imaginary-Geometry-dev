import IGBlueprint.Lib.PrintedP8dLiftBump
import IGBlueprint.Lib.PrintedP5P8dGreen
import IGBlueprint.Lib.PrintedP5LineDefs

/-!
# The zero boundary variance of a density spread over many scales

In the complement of a compact connected set which meets all circles seen by the density, the variance of the pairing with
the density of `PrintedP8dLiftBump` is at most `4 π² ∫ h²`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric QuantumZipper QuantumZipper.K3 LQGMetric
open scoped Real ENNReal RealInnerProductSpace

namespace IGBlueprint.PrintedIV.LiftVar

/-- The vector of the gradient space which represents the pairing with `ρ`. -/
def riesz (U : Set ℂ) (ρ : ℂ → ℝ) : GradSpace U :=
  rieszVec U (zeroSpace U) ((testMeasPos ρ).restrict U) -
    rieszVec U (zeroSpace U) ((testMeasNeg ρ).restrict U)

/-- The two parts of `ρ` are integrable and have finite energy in `U`. -/
structure Good (U : Set ℂ) (ρ : ℂ → ℝ) : Prop where
  cont : Continuous ρ
  comp : HasCompactSupport ρ
  pos : dualNormSq U (zeroSpace U) (testMeasPos ρ) < ⊤
  neg : dualNormSq U (zeroSpace U) (testMeasNeg ρ) < ⊤

lemma finite_pos {ρ : ℂ → ℝ} (hc : Continuous ρ) (hs : HasCompactSupport ρ) :
    IsFiniteMeasure (testMeasPos ρ) :=
  isFiniteMeasure_withDensity_ofReal (hc.integrable_of_hasCompactSupport hs).2

lemma finite_neg {ρ : ℂ → ℝ} (hc : Continuous ρ) (hs : HasCompactSupport ρ) :
    IsFiniteMeasure (testMeasNeg ρ) :=
  isFiniteMeasure_withDensity_ofReal (hc.integrable_of_hasCompactSupport hs).neg.2

lemma adm_of {U : Set ℂ} (hU : IsOpen U) {ρ : ℂ → ℝ} (hs : HasCompactSupport ρ) {μ : Measure ℂ} [IsFiniteMeasure μ]
    (h0 : μ (tsupport ρ)ᶜ = 0) (hfin : dualNormSq U (zeroSpace U) μ < ⊤) :
    IsAdmissibleDual U (zeroSpace U) (μ.restrict U) := by
  refine ⟨inferInstance, ⟨tsupport ρ ∩ closure U, hs.inter_right isClosed_closure, inter_subset_right, ?_⟩, ?_⟩
  · rw [Measure.restrict_apply' hU.measurableSet]
    refine measure_mono_null (fun x hx => ?_) h0
    exact fun hxK => hx.1 ⟨hxK, subset_closure hx.2⟩
  · rw [← dualNormSq_zeroSpace_restrict hU]
    exact hfin

lemma withDensity_null_off {ρ g : ℂ → ℝ} (h : ∀ z, ρ z = 0 → g z = 0) :
    (volume.withDensity fun z => ENNReal.ofReal (g z)) (tsupport ρ)ᶜ = 0 := by
  have hm : MeasurableSet (tsupport ρ)ᶜ := (isClosed_tsupport ρ).isOpen_compl.measurableSet
  rw [withDensity_apply _ hm, setLIntegral_eq_zero hm]
  intro z hz
  show ENNReal.ofReal (g z) = 0
  rw [h z (image_eq_zero_of_notMem_tsupport hz), ENNReal.ofReal_zero]

lemma Good.adm {U : Set ℂ} (hU : IsOpen U) {ρ : ℂ → ℝ} (h : Good U ρ) :
    IsAdmissibleDual U (zeroSpace U) ((testMeasPos ρ).restrict U) ∧
      IsAdmissibleDual U (zeroSpace U) ((testMeasNeg ρ).restrict U) := by
  have := finite_pos h.cont h.comp
  have := finite_neg h.cont h.comp
  exact ⟨adm_of hU h.comp (withDensity_null_off fun _ hz => hz) h.pos,
    adm_of hU h.comp (withDensity_null_off (g := fun z => -ρ z) fun z hz => by simp [hz]) h.neg⟩

/-- The covariance is the Gram form of these vectors. -/
lemma cov_eq {U : Set ℂ} (hU : IsOpen U) {ρ σ : ℂ → ℝ} (hρ : Good U ρ) (hσ : Good U σ) :
    zeroGFFTestCov U ρ σ = ⟪riesz U ρ, riesz U σ⟫ := by
  have := finite_pos hρ.cont hρ.comp
  have := finite_neg hρ.cont hρ.comp
  have := finite_pos hσ.cont hσ.comp
  have := finite_neg hσ.cont hσ.comp
  have hV := isDNSpace_zeroSpace U
  obtain ⟨hp, hn⟩ := hρ.adm hU
  obtain ⟨hpp, hpn⟩ := hσ.adm hU
  unfold zeroGFFTestCov riesz
  rw [dualCov_zeroSpace_restrict hU (μ := testMeasPos ρ) (ν := testMeasPos σ),
    dualCov_zeroSpace_restrict hU (μ := testMeasPos ρ) (ν := testMeasNeg σ),
    dualCov_zeroSpace_restrict hU (μ := testMeasNeg ρ) (ν := testMeasPos σ),
    dualCov_zeroSpace_restrict hU (μ := testMeasNeg ρ) (ν := testMeasNeg σ),
    dualCov_eq_inner_rieszVec hV hp hpp, dualCov_eq_inner_rieszVec hV hp hpn,
    dualCov_eq_inner_rieszVec hV hn hpp, dualCov_eq_inner_rieszVec hV hn hpn]
  simp only [inner_sub_left, inner_sub_right]
  ring

lemma zero_off {U : Set ℂ} {f : ℂ → ℝ} (hf : f ∈ zeroSpace U) : ∀ z, z ∉ U → f z = 0 := fun _ hz =>
  image_eq_zero_of_notMem_tsupport fun h => hz (hf.2.2 h)

/-- The integral of a test function against the two parts of `ρ`. -/
lemma integral_parts {U : Set ℂ} (hU : IsOpen U) {ρ f : ℂ → ℝ} (hc : Continuous ρ) (hs : HasCompactSupport ρ)
    (hf : f ∈ zeroSpace U) :
    (∫ x, f x ∂(testMeasPos ρ).restrict U) - (∫ x, f x ∂(testMeasNeg ρ).restrict U) = ∫ x, f x * ρ x := by
  have _ := hU
  have hfc : Continuous f := hf.1.continuous
  have key : ∀ g : ℂ → ℝ, Continuous g → (∫ x, f x ∂(volume.withDensity fun z => ENNReal.ofReal (g z)).restrict U)
      = ∫ x, max (g x) 0 * f x := by
    intro g hg
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (zero_off hf)]
    rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal', smul_eq_mul]
  have i : ∀ g : ℂ → ℝ, Continuous g → Integrable fun x => max (g x) 0 * f x := by
    intro g hg
    exact ((hg.max continuous_const).mul hfc).integrable_of_hasCompactSupport hf.2.1.mul_left
  unfold testMeasPos testMeasNeg
  rw [key ρ hc, key (fun z => -ρ z) hc.neg, ← integral_sub (i ρ hc) (i (fun z => -ρ z) hc.neg)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have e : max (ρ x) 0 - max (-ρ x) 0 = ρ x := by
    rcases le_total 0 (ρ x) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  dsimp only
  rw [← sub_mul, e, mul_comm]

lemma pairing {U : Set ℂ} (hU : IsOpen U) {ρ : ℂ → ℝ} (h : Good U ρ)
    (hpos : ∃ g ∈ zeroSpace U, 0 < dirichletEnergyOn U g) {f : ℂ → ℝ} (hf : f ∈ zeroSpace U) :
    ⟪riesz U ρ, gradFeat U f⟫ = ∫ x, f x * ρ x := by
  have hV := isDNSpace_zeroSpace U
  obtain ⟨hp, hn⟩ := h.adm hU
  rw [riesz, inner_sub_left, pair_rieszVec hV hp hpos f hf, pair_rieszVec hV hn hpos f hf,
    integral_parts hU h.cont h.comp hf]

lemma riesz_mem (U : Set ℂ) (ρ : ℂ → ℝ) : riesz U ρ ∈ gradClosure U (zeroSpace U) :=
  sub_mem rieszVec_mem rieszVec_mem

/-- A vector of the closure is controlled by its products with the gradients of test functions. -/
lemma sq_le_of_mem {U : Set ℂ} {v : GradSpace U} (hv : v ∈ gradClosure U (zeroSpace U)) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ f ∈ zeroSpace U, |⟪v, gradFeat U f⟫| ≤ C * ‖gradFeat U f‖) : ‖v‖ ≤ C := by
  have hV := isDNSpace_zeroSpace U
  have hspan : ∀ w ∈ Submodule.span ℝ (gradFeat U '' zeroSpace U), ∃ f ∈ zeroSpace U, w = gradFeat U f := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨f, hf, rfl⟩ := hx
      exact ⟨f, hf, rfl⟩
    | zero => exact ⟨0, hV.zero_mem, (gradFeat_zero hV).symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨f, hf, rfl⟩ := hx
      obtain ⟨g, hg, rfl⟩ := hy
      exact ⟨f + g, hV.add_mem f hf g hg, (gradFeat_add hV hf hg).symm⟩
    | smul a x _ hx =>
      obtain ⟨f, hf, rfl⟩ := hx
      exact ⟨a • f, hV.smul_mem a f hf, (gradFeat_smul hV a hf).symm⟩
  have hcl : IsClosed {w : GradSpace U | |⟪v, w⟫| ≤ C * ‖w‖} :=
    isClosed_le (continuous_const.inner continuous_id).abs (continuous_const.mul continuous_norm)
  have hsub : (gradClosure U (zeroSpace U) : Set (GradSpace U)) ⊆ {w | |⟪v, w⟫| ≤ C * ‖w‖} := by
    unfold gradClosure
    rw [Submodule.topologicalClosure_coe]
    refine closure_minimal (fun w hw => ?_) hcl
    obtain ⟨f, hf, rfl⟩ := hspan w hw
    exact h f hf
  have h1 : |⟪v, v⟫| ≤ C * ‖v‖ := hsub hv
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), sq] at h1
  rcases (norm_nonneg v).eq_or_lt with h0 | h0
  · rw [← h0]; exact hC
  · exact le_of_mul_le_mul_right h1 h0

/-- Two vectors of the closure with the same products are equal. -/
lemma eq_of_mem {U : Set ℂ} {v w : GradSpace U} (hv : v ∈ gradClosure U (zeroSpace U))
    (hw : w ∈ gradClosure U (zeroSpace U))
    (h : ∀ f ∈ zeroSpace U, ⟪v, gradFeat U f⟫ = ⟪w, gradFeat U f⟫) : v = w := by
  have h0 : ‖v - w‖ ≤ 0 := by
    refine sq_le_of_mem (sub_mem hv hw) le_rfl fun f hf => ?_
    rw [inner_sub_left, h f hf, sub_self, abs_zero, zero_mul]
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)

/-- The vector of `φ - m χ`. -/
lemma riesz_sub_smul {U : Set ℂ} (hU : IsOpen U) {φ χ ψ : ℂ → ℝ} {m : ℝ} (hφ : Good U φ) (hχ : Good U χ)
    (hψ : Good U ψ) (e : ∀ z, ψ z = φ z - m * χ z)
    (hpos : ∃ g ∈ zeroSpace U, 0 < dirichletEnergyOn U g) :
    riesz U ψ = riesz U φ - m • riesz U χ := by
  refine eq_of_mem (riesz_mem _ _) (sub_mem (riesz_mem _ _) (Submodule.smul_mem _ _ (riesz_mem _ _)))
    fun f hf => ?_
  rw [inner_sub_left, real_inner_smul_left, pairing hU hψ hpos hf, pairing hU hφ hpos hf,
    pairing hU hχ hpos hf]
  have i : ∀ g : ℂ → ℝ, Good U g → Integrable fun x => f x * g x := fun g hg =>
    (hf.1.continuous.mul hg.cont).integrable_of_hasCompactSupport hg.comp.mul_left
  rw [← integral_const_mul, ← integral_sub (i φ hφ) ((i χ hχ).const_mul m)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show f x * ψ x = f x * φ x - m * (f x * χ x)
  rw [e]; ring

lemma norm_sq_gradFeat {U : Set ℂ} {f : ℂ → ℝ} (hf : f ∈ zeroSpace U) :
    ∫ z, ‖fderiv ℝ f z‖ ^ 2 = 2 * π * ‖gradFeat U f‖ ^ 2 := by
  have hV := isDNSpace_zeroSpace U
  have hπ := Real.pi_pos
  rw [norm_gradFeat_sq (hV.smooth f hf) (hV.energy f hf), dirichletEnergyOn,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · field_simp
  · intro z hz
    have : fderiv ℝ f z = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hz (hf.2.2 (tsupport_fderiv_subset ℝ h))
    rw [this, norm_zero]; ring

/-- A connected set with a point inside and a point outside of an annulus meets all its circles. -/
lemma meets_circle {K : Set ℂ} (hK : IsPreconnected K) {z0 : ℂ} {a b r : ℝ} (ha : (K ∩ closedBall z0 a).Nonempty)
    (hb : (K ∩ (ball z0 b)ᶜ).Nonempty) (hr : r ∈ Ioo a b) : ∃ θ, LiftBump.circ z0 r θ ∈ K := by
  obtain ⟨x, hxK, hx⟩ := ha
  obtain ⟨y, hyK, hy⟩ := hb
  rw [mem_closedBall, dist_eq_norm] at hx
  rw [mem_compl_iff, mem_ball, dist_eq_norm, not_lt] at hy
  have hc : ContinuousOn (fun w : ℂ => ‖w - z0‖) K := by fun_prop
  obtain ⟨w, hwK, hw⟩ := hK.intermediate_value hxK hyK hc ⟨hx.trans hr.1.le, hr.2.le.trans hy⟩
  refine ⟨(w - z0).arg, ?_⟩
  have e : LiftBump.circ z0 r (w - z0).arg = w := by
    have h1 := Complex.norm_mul_exp_arg_mul_I (w - z0)
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at h1
    dsimp only at hw
    rw [hw] at h1
    rw [LiftBump.circ, h1]
    ring
  rwa [e]

variable {z0 : ℂ} {h : ℝ → ℝ} {s1 s2 : ℝ}

/-- The pairing of the density with a test function of the complement. -/
lemma abs_integral_ann_le (hh : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h) (hs : Function.support h ⊆ Ioo s1 s2)
    (hnn : ∀ t, 0 ≤ h t) {K : Set ℂ} (hK : IsPreconnected K) (ha : (K ∩ closedBall z0 (Real.exp s1)).Nonempty)
    (hb : (K ∩ (ball z0 (Real.exp s2))ᶜ).Nonempty) {f : ℂ → ℝ} (hf : f ∈ zeroSpace Kᶜ) :
    (∫ z, f z * LiftBump.ann z0 h z) ^ 2 ≤ 4 * π ^ 2 * (∫ t, h t ^ 2) * ‖gradFeat Kᶜ f‖ ^ 2 := by
  have hzero : ∀ r ∈ Ioo (Real.exp s1) (Real.exp s2), ∃ θ, f (LiftBump.circ z0 r θ) = 0 := by
    intro r hr
    obtain ⟨θ, hθ⟩ := meets_circle hK ha hb hr
    exact ⟨θ, zero_off hf _ fun h => h hθ⟩
  refine (LiftBump.sq_pairing_le z0 hh hs hnn (hf.1.of_le one_le_smooth) hf.2.1 hzero).trans_eq ?_
  rw [norm_sq_gradFeat hf]
  ring

lemma ann_nonneg (hnn : ∀ t, 0 ≤ h t) (z : ℂ) : 0 ≤ LiftBump.ann z0 h z :=
  div_nonneg (hnn _) (by positivity)

/-- The density has finite energy in the complement. -/
lemma good_ann (hh : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h) (hs : Function.support h ⊆ Ioo s1 s2)
    (hnn : ∀ t, 0 ≤ h t) {K : Set ℂ} (hK : IsPreconnected K) (ha : (K ∩ closedBall z0 (Real.exp s1)).Nonempty)
    (hb : (K ∩ (ball z0 (Real.exp s2))ᶜ).Nonempty) (hKc : IsClosed K) : Good Kᶜ (LiftBump.ann z0 h) := by
  have hπ := Real.pi_pos
  have hc : Continuous (LiftBump.ann z0 h) := (LiftBump.ann_contDiff hh hs).continuous
  have hcs := LiftBump.ann_hasCompactSupport (z0 := z0) hs
  have hA : 0 ≤ 4 * π ^ 2 * ∫ t, h t ^ 2 := mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
  refine ⟨hc, hcs, ?_, ?_⟩
  · have := finite_pos hc hcs
    refine lt_of_le_of_lt (iSup₂_le fun f hf => ?_) (ENNReal.ofReal_lt_top (r := 4 * π ^ 2 * ∫ t, h t ^ 2))
    obtain ⟨hfV, hfpos⟩ := hf
    refine ENNReal.ofReal_le_ofReal ?_
    have e : ∫ x, f x ∂testMeasPos (LiftBump.ann z0 h) = ∫ x, f x * LiftBump.ann z0 h x := by
      unfold testMeasPos
      rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [ENNReal.toReal_ofReal (ann_nonneg hnn x), smul_eq_mul, mul_comm]
    rw [e, div_le_iff₀ hfpos]
    have hV := isDNSpace_zeroSpace Kᶜ
    rw [← norm_gradFeat_sq (hV.smooth f hfV) (hV.energy f hfV)]
    exact abs_integral_ann_le hh hs hnn hK ha hb hfV
  · have e : testMeasNeg (LiftBump.ann z0 h) = 0 := by
      unfold testMeasNeg
      have : (fun z => ENNReal.ofReal (-LiftBump.ann z0 h z)) = 0 := by
        funext z
        exact ENNReal.ofReal_of_nonpos (neg_nonpos.2 (ann_nonneg hnn z))
      rw [this, withDensity_zero]
    rw [e]
    refine lt_of_le_of_lt (iSup₂_le fun f _ => ?_) (ENNReal.zero_lt_top)
    rw [integral_zero_measure]
    simp

/-- **The variance of the density.** -/
lemma norm_sq_riesz_ann (hh : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h) (hs : Function.support h ⊆ Ioo s1 s2)
    (hnn : ∀ t, 0 ≤ h t) {K : Set ℂ} (hK : IsPreconnected K) (ha : (K ∩ closedBall z0 (Real.exp s1)).Nonempty)
    (hb : (K ∩ (ball z0 (Real.exp s2))ᶜ).Nonempty) (hKc : IsClosed K)
    (hpos : ∃ g ∈ zeroSpace Kᶜ, 0 < dirichletEnergyOn Kᶜ g) :
    ‖riesz Kᶜ (LiftBump.ann z0 h)‖ ^ 2 ≤ 4 * π ^ 2 * ∫ t, h t ^ 2 := by
  have hA : 0 ≤ 4 * π ^ 2 * ∫ t, h t ^ 2 := mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
  have h1 : ‖riesz Kᶜ (LiftBump.ann z0 h)‖ ≤ Real.sqrt (4 * π ^ 2 * ∫ t, h t ^ 2) := by
    refine sq_le_of_mem (riesz_mem _ _) (Real.sqrt_nonneg _) fun f hf => ?_
    rw [pairing hKc.isOpen_compl (good_ann hh hs hnn hK ha hb hKc) hpos hf]
    refine abs_le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    rw [mul_pow, Real.sq_sqrt hA]
    exact abs_integral_ann_le hh hs hnn hK ha hb hf
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rwa [Real.sq_sqrt hA] at h2

/-- An open set with a point has a test function of positive energy. -/
lemma exists_pos_energy {U : Set ℂ} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ g ∈ zeroSpace U, 0 < dirichletEnergyOn U g := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x hx
  let b : ContDiffBump x := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hbs : tsupport b ⊆ U := by
    rw [b.tsupport_eq]
    exact (closedBall_subset_ball (show b.rOut < ε by show ε / 2 < ε; linarith)).trans hεU
  have hbm : (b : ℂ → ℝ) ∈ zeroSpace U := ⟨b.contDiff, b.hasCompactSupport, hbs⟩
  refine ⟨b, hbm, ?_⟩
  have hV := isDNSpace_zeroSpace U
  have hπ := Real.pi_pos
  have h0 : 0 ≤ dirichletEnergyOn U b := by
    unfold dirichletEnergyOn
    exact mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
  refine h0.lt_of_ne fun e => ?_
  have h1 : ∫ z, ‖fderiv ℝ (b : ℂ → ℝ) z‖ ^ 2 = 0 := by
    rw [norm_sq_gradFeat hbm, norm_gradFeat_sq (hV.smooth _ hbm) (hV.energy _ hbm), ← e, mul_zero]
  have hcont : Continuous fun z => ‖fderiv ℝ (b : ℂ → ℝ) z‖ ^ 2 :=
    ((b.contDiff (n := 1)).continuous_fderiv one_ne_zero).norm.pow 2
  have hint : Integrable fun z => ‖fderiv ℝ (b : ℂ → ℝ) z‖ ^ 2 :=
    hcont.integrable_of_hasCompactSupport
      ((b.hasCompactSupport.fderiv (𝕜 := ℝ)).comp_left (g := fun L => ‖L‖ ^ 2) (by simp))
  have h2 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hint).1 h1
  have h3 : (fun z => ‖fderiv ℝ (b : ℂ → ℝ) z‖ ^ 2) = 0 := hcont.ae_eq_iff_eq volume continuous_zero |>.1 h2
  have h4 : ∀ z, fderiv ℝ (b : ℂ → ℝ) z = 0 := fun z => by
    have := congrFun h3 z
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  have h5 : (b : ℂ → ℝ) x = b (x + (ε : ℂ)) :=
    is_const_of_fderiv_eq_zero ((b.contDiff (n := 1)).differentiable one_ne_zero) h4 _ _
  rw [b.one_of_mem_closedBall (mem_closedBall_self (by positivity)),
    b.zero_of_le_dist (by
      rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_of_nonneg hε.le]
      show ε / 2 ≤ ε
      linarith)] at h5
  exact one_ne_zero h5

/-- Every test function of the plane has finite energy in the complement of a set with two points. -/
lemma good_test {K : Set ℂ} (hKc : IsClosed K) (hK : IsConnected K) (hKn : K.Nontrivial) (φ : Test (⊤ : Window)) :
    Good Kᶜ φ := by
  have h := dualNormSq_test_lt_top (D := (⊤ : Window)) (W := ⟨Kᶜ, hKc.isOpen_compl⟩) (Or.inr rfl)
    (fun _ _ => trivial) (fun _ => ⟨K, hKc, hK, hKn, disjoint_compl_left⟩) φ
  exact ⟨φ.contDiff.continuous, φ.hasCompactSupport, h.1, h.2⟩

end IGBlueprint.PrintedIV.LiftVar
