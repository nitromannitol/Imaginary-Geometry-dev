import IGBlueprint.Lib.PrintedP4WallTools

/-!
# The step at the walls, without potential theory

`θ n` are test functions of an open set `Ω` of the upper half-plane whose gradients converge in
energy to the projection of the gradient of `f` onto the energy space of `Ω`, and `F` is the harmonic
function on `Ω` which is the weak limit of `f - θ n`.  If `θ n` is chosen so that `f - θ n` stays
bounded, then `F` is bounded, and `F` tends to `f` at every boundary point about which each small
circle meets the complement of `Ω`.  The proof uses a Poincaré inequality on discs for the part of
`f - θ n` above a level, which is almost subharmonic.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Real
open scoped ContDiff ENNReal InnerProductSpace

namespace IGBlueprint.Lib.WallTools

/-- The data of the step at the walls. -/
structure WallData (Ω : Set ℂ) (f F : ℂ → ℝ) (θ : ℕ → ℂ → ℝ) (C : ℝ) : Prop where
  open_dom : IsOpen Ω
  upper : ∀ z ∈ Ω, 0 < z.im
  f_smooth : ContDiff ℝ ∞ f
  theta_smooth : ∀ n, ContDiff ℝ ∞ (θ n)
  theta_compact : ∀ n, HasCompactSupport (θ n)
  theta_sub : ∀ n, tsupport (θ n) ⊆ Ω
  bound : ∀ n z, |f z - θ n z| ≤ C
  cauchy : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ m ≥ N, ∫ z, sqGrad (fun z => θ n z - θ m z) z ≤ ε
  orth : ∀ η : ℕ → ℂ → ℝ, (∀ n, ContDiff ℝ ∞ (η n)) → (∀ n, HasCompactSupport (η n)) →
    (∀ n, tsupport (η n) ⊆ Ω) → (∃ B, ∀ᶠ n in atTop, ∫ z, sqGrad (η n) z ≤ B) →
    Tendsto (fun n => ∫ z, (dd 1 (fun z => f z - θ n z) z * dd 1 (η n) z
      + dd Complex.I (fun z => f z - θ n z) z * dd Complex.I (η n) z)) atTop (𝓝 0)
  harm : InnerProductSpace.HarmonicOnNhd F Ω
  pair : ∀ j : ℂ → ℝ, ContDiff ℝ ∞ j → HasCompactSupport j → tsupport j ⊆ Ω →
    Tendsto (fun n => ∫ z, (f z - θ n z) * j z) atTop (𝓝 (∫ z, F z * j z))

lemma dd_neg (v : ℂ) (u : ℂ → ℝ) (z : ℂ) : dd v (fun z => -u z) z = -dd v u z := by
  simp only [dd]
  rw [show (fun z => -u z) = -u from rfl, fderiv_neg]
  rfl

namespace WallData

variable {Ω : Set ℂ} {f F : ℂ → ℝ} {θ : ℕ → ℂ → ℝ} {C : ℝ}

lemma neg (h : WallData Ω f F θ C) :
    WallData Ω (fun z => -f z) (fun z => -F z) (fun n z => -θ n z) C where
  open_dom := h.open_dom
  upper := h.upper
  f_smooth := h.f_smooth.neg
  theta_smooth n := (h.theta_smooth n).neg
  theta_compact n := (h.theta_compact n).neg
  theta_sub n := by
    rw [show (fun z => -θ n z) = -θ n from rfl, tsupport_neg]
    exact h.theta_sub n
  bound n z := by
    rw [show -f z - -θ n z = -(f z - θ n z) by ring, abs_neg]
    exact h.bound n z
  cauchy ε hε := by
    obtain ⟨N, hN⟩ := h.cauchy ε hε
    refine ⟨N, fun n hn m hm => le_of_eq_of_le (integral_congr_ae (Eventually.of_forall fun z => ?_))
      (hN n hn m hm)⟩
    have e : (fun z => -θ n z - -θ m z) = fun z => -(θ n z - θ m z) := funext fun w => by ring
    simp only [sqGrad]
    rw [e, dd_neg, dd_neg, neg_sq, neg_sq]
  orth η hη hc hs hB := by
    have := (h.orth η hη hc hs hB).neg
    rw [neg_zero] at this
    refine this.congr fun n => ?_
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    have e : (fun z => -f z - -θ n z) = fun z => -(f z - θ n z) := funext fun w => by ring
    simp only
    rw [e, dd_neg, dd_neg]
    ring
  harm := h.harm.neg
  pair j hj hjc hjs := by
    have := (h.pair j hj hjc hjs).neg
    rw [← integral_neg] at this
    refine (this.congr fun n => ?_).trans (le_of_eq (congrArg 𝓝 (integral_congr_ae
      (Eventually.of_forall fun z => by ring))))
    rw [← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun z => by ring)

lemma theta_eq_zero (h : WallData Ω f F θ C) (n : ℕ) {z : ℂ} (hz : z ∉ Ω) : θ n z = 0 :=
  image_eq_zero_of_notMem_tsupport fun hs => hz (h.theta_sub n hs)

lemma smooth_sub (h : WallData Ω f F θ C) (n : ℕ) : ContDiff ℝ ∞ fun z => f z - θ n z :=
  h.f_smooth.sub (h.theta_smooth n)

/-- The differences of the `θ n` are small in `L²` on every disc about the origin. -/
lemma sq_le (h : WallData Ω f F θ C) (n m : ℕ) (R : ℝ) :
    ∫ z in ball 0 R, (θ n z - θ m z) ^ 2
      ≤ 4 * π ^ 2 * R ^ 2 * ∫ z, sqGrad (fun z => θ n z - θ m z) z := by
  have hs : ContDiff ℝ ∞ fun z => θ n z - θ m z := (h.theta_smooth n).sub (h.theta_smooth m)
  have hs1 : ContDiff ℝ 1 fun z => θ n z - θ m z := hs.of_le (by simp)
  have hcs : HasCompactSupport fun z => θ n z - θ m z := (h.theta_compact n).sub (h.theta_compact m)
  have hint : Integrable (sqGrad fun z => θ n z - θ m z) := by
    refine (continuous_sqGrad hs1).integrable_of_hasCompactSupport ?_
    have h1 : ∀ v : ℂ, HasCompactSupport (dd v fun z => θ n z - θ m z) := fun v =>
      hcs.fderiv_apply (𝕜 := ℝ) v
    have e : (sqGrad fun z => θ n z - θ m z) = fun z =>
        dd 1 (fun z => θ n z - θ m z) z * dd 1 (fun z => θ n z - θ m z) z
          + dd Complex.I (fun z => θ n z - θ m z) z * dd Complex.I (fun z => θ n z - θ m z) z := by
      funext z; simp only [sqGrad, sq]
    rw [e]
    exact ((h1 1).mul_left).add ((h1 Complex.I).mul_left)
  refine (disk_poincare hs1 0 (r := R) fun ρ hρ _ => ?_).trans
    (mul_le_mul_of_nonneg_left (setIntegral_le_integral hint
      (Eventually.of_forall fun z => add_nonneg (sq_nonneg _) (sq_nonneg _))) (by positivity))
  refine ⟨(ρ : ℂ), by simp [abs_of_pos hρ], ?_⟩
  have h0 : (ρ : ℂ) ∉ Ω := fun hm => by simpa using h.upper _ hm
  rw [h.theta_eq_zero n h0, h.theta_eq_zero m h0, sub_zero]

lemma memLp_sub (h : WallData Ω f F θ C) (n : ℕ) (R : ℝ) :
    MemLp (fun z => f z - θ n z) 2 (volume.restrict (ball (0 : ℂ) R)) := by
  haveI : IsFiniteMeasure (volume.restrict (ball (0 : ℂ) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  exact MemLp.of_bound (h.smooth_sub n).continuous.aestronglyMeasurable C
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact h.bound n z)

/-- `f - θ n` converges to `F` in `L²` on the part of a disc inside `Ω`, and `F` is bounded. -/
lemma limit (h : WallData Ω f F θ C) (R : ℝ) :
    (∀ᵐ z, z ∈ Ω ∩ ball 0 R → |F z| ≤ C) ∧
    ∀ K : Set ℂ, MeasurableSet K → K ⊆ Ω ∩ ball 0 R →
      Tendsto (fun n => ∫ z in K, ((f z - θ n z) - F z) ^ 2) atTop (𝓝 0) := by
  set μ := volume.restrict (ball (0 : ℂ) R) with hμ
  haveI : IsFiniteMeasure μ := ⟨by rw [hμ, Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  set G : ℕ → Lp ℝ 2 μ := fun n => (h.memLp_sub n R).toLp _ with hG
  have hnorm : ∀ n m, ‖G n - G m‖ ^ 2 = ∫ z in ball 0 R, (θ n z - θ m z) ^ 2 := by
    intro n m
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← hμ]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (G n) (G m), (h.memLp_sub n R).coeFn_toLp,
      (h.memLp_sub m R).coeFn_toLp] with z h1 h2 h3
    have e : (G n - G m : Lp ℝ 2 μ) z = θ m z - θ n z := by
      rw [h1, Pi.sub_apply, hG]
      simp only
      rw [h2, h3]; ring
    rw [e, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    ring
  have hcau : CauchySeq G := by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    set A := 4 * π ^ 2 * R ^ 2 with hA
    have hA0 : 0 ≤ A := by positivity
    obtain ⟨N, hN⟩ := h.cauchy (ε ^ 2 / 2 / (A + 1)) (by positivity)
    refine ⟨N, fun n hn m hm => ?_⟩
    rw [dist_eq_norm]
    have h1 : ‖G n - G m‖ ^ 2 < ε ^ 2 := by
      rw [hnorm]
      calc _ ≤ A * ∫ z, sqGrad (fun z => θ n z - θ m z) z := h.sq_le n m R
        _ ≤ A * (ε ^ 2 / 2 / (A + 1)) := mul_le_mul_of_nonneg_left (hN n hn m hm) hA0
        _ ≤ (A + 1) * (ε ^ 2 / 2 / (A + 1)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ε ^ 2 / 2 := by field_simp
        _ < ε ^ 2 := by linarith [pow_pos hε 2]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le h1
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hcau
  have hgm : MemLp g 2 μ := Lp.memLp g
  have hsq : Tendsto (fun n => ∫ z, ((f z - θ n z) - g z) ^ 2 ∂μ) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ‖G n - g‖ ^ 2) atTop (𝓝 0) := by
      have := (tendsto_iff_norm_sub_tendsto_zero.1 hg).pow 2
      rwa [zero_pow two_ne_zero] at this
    refine h1.congr fun n => ?_
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (G n) g, (h.memLp_sub n R).coeFn_toLp] with z h1 h2
    have e : (G n - g : Lp ℝ 2 μ) z = (f z - θ n z) - g z := by
      rw [h1, Pi.sub_apply, hG]
      simp only
      rw [h2]
    rw [e, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  -- the limit is `F`
  have hFc : ContinuousOn F Ω := fun z hz => ((h.harm z hz).1.continuousAt).continuousWithinAt
  have hpair : ∀ j : ℂ → ℝ, ContDiff ℝ ∞ j → HasCompactSupport j → tsupport j ⊆ Ω ∩ ball 0 R →
      ∫ z, F z * j z = ∫ z, g z * j z ∂μ := by
    intro j hj hjc hjs
    have hjm : MemLp j 2 μ := (hj.continuous.memLp_of_hasCompactSupport hjc).restrict _
    have h1 : Tendsto (fun n => ⟪G n, hjm.toLp j⟫_ℝ) atTop (𝓝 ⟪g, hjm.toLp j⟫_ℝ) :=
      hg.inner tendsto_const_nhds
    have e1 : ∀ a : Lp ℝ 2 μ, ⟪a, hjm.toLp j⟫_ℝ = ∫ z, a z * j z ∂μ := fun a => by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hjm.coeFn_toLp] with z hz
      rw [hz, RCLike.inner_apply, conj_trivial, mul_comm]
    have e2 : ∀ n, ⟪G n, hjm.toLp j⟫_ℝ = ∫ z, (f z - θ n z) * j z := fun n => by
      rw [e1]
      refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball (0 : ℂ) R)
        fun z hz => by
          rw [image_eq_zero_of_notMem_tsupport (fun hs => hz (hjs hs).2), mul_zero])
      refine integral_congr_ae ?_
      filter_upwards [(h.memLp_sub n R).coeFn_toLp] with z hz
      rw [hG]
      simp only
      rw [hz]
    have h2 := h.pair j hj hjc (hjs.trans inter_subset_left)
    rw [e1] at h1
    exact tendsto_nhds_unique h2 (h1.congr e2)
  have hO : IsOpen (Ω ∩ ball (0 : ℂ) R) := h.open_dom.inter isOpen_ball
  have hFg : ∀ᵐ z, z ∈ Ω ∩ ball 0 R → F z - g z = 0 := by
    have hgi : IntegrableOn g (ball (0 : ℂ) R) := hgm.integrable one_le_two
    have hFl : LocallyIntegrableOn F (Ω ∩ ball 0 R) :=
      (hFc.mono inter_subset_left).locallyIntegrableOn hO.measurableSet
    have hgl : LocallyIntegrableOn g (Ω ∩ ball 0 R) :=
      (hgi.mono_set inter_subset_right).locallyIntegrableOn
    refine hO.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hFl.sub hgl) fun j hj hjc hjs => ?_
    have hjm : MemLp j 2 μ := (hj.continuous.memLp_of_hasCompactSupport hjc).restrict _
    have i1 : Integrable (fun z => j z * F z) := by
      have : IntegrableOn (fun z => j z * F z) (tsupport j) :=
        ((hFc.mono (hjs.trans inter_subset_left)).integrableOn_compact hjc).continuousOn_mul
          hj.continuous.continuousOn hjc
      exact (integrableOn_iff_integrable_of_support_subset fun z hz =>
        subset_tsupport _ (left_ne_zero_of_mul (Function.mem_support.1 hz))).1 this
    have i2 : Integrable (fun z => j z * g z) μ := hjm.integrable_mul hgm
    have e : (∫ z, j z * g z ∂μ) = ∫ z, j z * g z := by
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
        rw [image_eq_zero_of_notMem_tsupport (fun hs => hz (hjs hs).2), zero_mul]
    have i3 : Integrable (fun z => j z * g z) := by
      have : IntegrableOn (fun z => j z * g z) (ball (0 : ℂ) R) := i2
      exact (integrableOn_iff_integrable_of_support_subset (s := ball (0 : ℂ) R) fun z hz =>
        (hjs (subset_tsupport _ (left_ne_zero_of_mul (Function.mem_support.1 hz)))).2).1 this
    simp only [Pi.sub_apply, smul_eq_mul, mul_sub]
    rw [integral_sub i1 i3, sub_eq_zero, ← e]
    have := hpair j hj hjc hjs
    simp only [mul_comm] at this ⊢
    exact this
  have hgb : ∀ᵐ z ∂μ, |g z| ≤ C := by
    have h1 : TendstoInMeasure μ (fun n z => f z - θ n z) atTop g := by
      refine tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
        (fun n => (h.smooth_sub n).continuous.aestronglyMeasurable) hgm.1 ?_
      have h2 : Tendsto (fun n => eLpNorm (⇑(G n) - ⇑g) 2 μ) atTop (𝓝 0) :=
        (Lp.tendsto_Lp_iff_tendsto_eLpNorm' G g).1 hg
      refine h2.congr fun n => eLpNorm_congr_ae ?_
      filter_upwards [(h.memLp_sub n R).coeFn_toLp] with z hz
      simp only [Pi.sub_apply, hG]
      rw [hz]
    obtain ⟨ns, -, hns⟩ := h1.exists_seq_tendsto_ae
    filter_upwards [hns] with z hz
    exact le_of_tendsto' hz.abs fun k => h.bound _ z
  have hFg' : ∀ᵐ z ∂μ, z ∈ Ω → F z = g z := by
    refine (ae_restrict_iff' measurableSet_ball).2 ?_
    filter_upwards [hFg] with z hz h1 h2
    exact sub_eq_zero.1 (hz ⟨h2, h1⟩)
  constructor
  · have h1 : ∀ᵐ z ∂μ, z ∈ Ω → |F z| ≤ C := by
      filter_upwards [hgb, hFg'] with z h1 h2 h3
      rwa [h2 h3]
    filter_upwards [(ae_restrict_iff' measurableSet_ball).1 h1] with z hz h2
    exact hz h2.2 h2.1
  · intro K hK hKs
    have hle : volume.restrict K ≤ μ := Measure.restrict_mono (hKs.trans inter_subset_right) le_rfl
    have hae : ∀ n, (fun z => ((f z - θ n z) - g z) ^ 2) =ᵐ[volume.restrict K]
        fun z => ((f z - θ n z) - F z) ^ 2 := fun n => by
      have h1 : ∀ᵐ z ∂volume.restrict K, z ∈ Ω → F z = g z :=
        (Measure.absolutelyContinuous_of_le hle).ae_le hFg'
      filter_upwards [h1, ae_restrict_mem hK] with z h2 h3
      rw [h2 (hKs h3).1]
    have hint : ∀ n, Integrable (fun z => ((f z - θ n z) - g z) ^ 2) μ := fun n =>
      ((h.memLp_sub n R).sub hgm).integrable_sq
    refine squeeze_zero (fun n => integral_nonneg fun z => sq_nonneg _) (fun n => ?_) hsq
    rw [← integral_congr_ae (hae n)]
    exact integral_mono_measure hle (Eventually.of_forall fun z => sq_nonneg _) (hint n)

/-- **Boundedness.** -/
lemma bounded (h : WallData Ω f F θ C) : ∀ z ∈ Ω, |F z| ≤ C := by
  intro z hz
  by_contra hcon
  rw [not_le] at hcon
  have hFc : ContinuousAt F z := (h.harm z hz).1.continuousAt
  have h1 : ∀ᶠ w in 𝓝 z, w ∈ Ω ∩ ball 0 (‖z‖ + 1) ∧ C < |F w| := by
    refine Filter.Eventually.and ?_ (hFc.abs.eventually_const_lt hcon)
    exact (h.open_dom.inter isOpen_ball).mem_nhds ⟨hz, by simp⟩
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 h1
  have h2 := (h.limit (‖z‖ + 1)).1
  have h3 : volume (ball z δ) = 0 := by
    refine measure_mono_null (fun w hw => ?_) (ae_iff.1 h2)
    intro hc
    exact absurd (hc (hb w hw).1) (not_le.2 (hb w hw).2)
  exact (measure_ball_pos volume z hδ).ne' h3

/-- The energy of `f - θ n` on small discs is small, uniformly in large `n`. -/
lemma energy_small (h : WallData Ω f F θ C) (z0 : ℂ) {η : ℝ} (hη : 0 < η) {r1 : ℝ} (hr1 : 0 < r1) :
    ∃ r, 0 < r ∧ r ≤ r1 ∧ ∀ᶠ n in atTop, ∫ z in ball z0 r, sqGrad (fun z => f z - θ n z) z ≤ η := by
  obtain ⟨N, hN⟩ := h.cauchy (η / 4) (by positivity)
  have hFN : ContDiff ℝ 1 fun z => f z - θ N z := (h.smooth_sub N).of_le (by simp)
  obtain ⟨M, hM⟩ := (isCompact_closedBall z0 1).exists_bound_of_continuousOn
    (continuous_sqGrad hFN).continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM z0 (mem_closedBall_self zero_le_one))
  set r := min (min r1 1) (min 1 (η / (4 * (M * π + 1)))) with hr
  have hr0 : 0 < r := lt_min (lt_min hr1 one_pos) (lt_min one_pos (by positivity))
  have hrr1 : r ≤ r1 := (min_le_left _ _).trans (min_le_left _ _)
  have hr11 : r ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hrη : r ≤ η / (4 * (M * π + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hint : ∀ u : ℂ → ℝ, ContDiff ℝ 1 u → IntegrableOn (sqGrad u) (ball z0 r) := fun u hu =>
    ((continuous_sqGrad hu).continuousOn.integrableOn_compact
      (isCompact_closedBall z0 r)).mono_set ball_subset_closedBall
  have hbase : ∫ z in ball z0 r, sqGrad (fun z => f z - θ N z) z ≤ η / 4 := by
    have h1 : ‖∫ z in ball z0 r, sqGrad (fun z => f z - θ N z) z‖ ≤ M * volume.real (ball z0 r) :=
      norm_setIntegral_le_of_norm_le_const measure_ball_lt_top fun z hz =>
        hM z (closedBall_subset_closedBall hr11 (ball_subset_closedBall hz))
    have h2 : volume.real (ball z0 r) = r ^ 2 * π := by
      rw [measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal hr0.le, ENNReal.coe_toReal, NNReal.coe_real_pi]
    rw [h2] at h1
    refine (le_abs_self _).trans (h1.trans ?_)
    have h3 : r ^ 2 ≤ r := by nlinarith
    have h4 : (M * π + 1) * r ≤ η / 4 := by
      have := mul_le_mul_of_nonneg_left hrη (by positivity : (0 : ℝ) ≤ M * π + 1)
      refine this.trans (le_of_eq ?_)
      field_simp
    calc M * (r ^ 2 * π) = (M * π) * r ^ 2 := by ring
      _ ≤ (M * π + 1) * r := mul_le_mul (by linarith) h3 (sq_nonneg _) (by positivity)
      _ ≤ η / 4 := h4
  refine ⟨r, hr0, hrr1, eventually_atTop.2 ⟨N, fun n hn => ?_⟩⟩
  have hd : ContDiff ℝ 1 fun z => θ N z - θ n z :=
    ((h.theta_smooth N).sub (h.theta_smooth n)).of_le (by simp)
  have hFn : ContDiff ℝ 1 fun z => f z - θ n z := (h.smooth_sub n).of_le (by simp)
  have hdi : Integrable (sqGrad fun z => θ N z - θ n z) := by
    refine (continuous_sqGrad hd).integrable_of_hasCompactSupport ?_
    have hcs : HasCompactSupport fun z => θ N z - θ n z := (h.theta_compact N).sub (h.theta_compact n)
    have e : (sqGrad fun z => θ N z - θ n z) = fun z =>
        dd 1 (fun z => θ N z - θ n z) z * dd 1 (fun z => θ N z - θ n z) z
          + dd Complex.I (fun z => θ N z - θ n z) z * dd Complex.I (fun z => θ N z - θ n z) z := by
      funext z; simp only [sqGrad, sq]
    rw [e]
    exact ((hcs.fderiv_apply (𝕜 := ℝ) 1).mul_left).add
      ((hcs.fderiv_apply (𝕜 := ℝ) Complex.I).mul_left)
  have hle : ∀ z, sqGrad (fun z => f z - θ n z) z
      ≤ 2 * sqGrad (fun z => f z - θ N z) z + 2 * sqGrad (fun z => θ N z - θ n z) z := fun z => by
    have e : (fun z => f z - θ n z) = fun z => (f z - θ N z) + (θ N z - θ n z) :=
      funext fun w => by ring
    have e2 : ∀ v : ℂ, dd v (fun z => f z - θ n z) z
        = dd v (fun z => f z - θ N z) z + dd v (fun z => θ N z - θ n z) z := fun v => by
      simp only [dd]
      rw [e, fderiv_fun_add (hFN.differentiable one_ne_zero z) (hd.differentiable one_ne_zero z)]
      rfl
    simp only [sqGrad]
    rw [e2 1, e2 Complex.I]
    nlinarith [sq_nonneg (dd 1 (fun z => f z - θ N z) z - dd 1 (fun z => θ N z - θ n z) z),
      sq_nonneg (dd Complex.I (fun z => f z - θ N z) z - dd Complex.I (fun z => θ N z - θ n z) z)]
  have h1 := setIntegral_mono_on (hint _ hFn)
    (((hint _ hFN).const_mul 2).add ((hint _ hd).const_mul 2)) measurableSet_ball fun z _ => hle z
  simp only [Pi.add_apply] at h1
  rw [integral_add ((hint _ hFN).const_mul 2) ((hint _ hd).const_mul 2), integral_const_mul,
    integral_const_mul] at h1
  have h2 : ∫ z in ball z0 r, sqGrad (fun z => θ N z - θ n z) z ≤ η / 4 :=
    (setIntegral_le_integral hdi
      (Eventually.of_forall fun z => add_nonneg (sq_nonneg _) (sq_nonneg _))).trans
      (hN N le_rfl n hn)
  linarith

end WallData

/-- **The part above a level is almost subharmonic.** -/
lemma liminf_laplacian {Ω : Set ℂ} {f F : ℂ → ℝ} {θ : ℕ → ℂ → ℝ} {C : ℝ} (h : WallData Ω f F θ C)
    {β β' β'' : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) (hβ' : ContDiff ℝ ∞ β')
    (hd : ∀ t, HasDerivAt β (β' t) t) (hd' : ∀ t, HasDerivAt β' (β'' t) t)
    (h'0 : ∀ t ≤ 0, β' t = 0) (h'1 : ∀ t, 0 ≤ β' t ∧ β' t ≤ 1) {M : ℝ}
    (h'' : ∀ t, 0 ≤ β'' t ∧ β'' t ≤ M) {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hφ0 : ∀ z, 0 ≤ φ z) {l : ℝ} (hlow : ∀ z ∈ tsupport φ, f z < l)
    {B : ℝ} (hB : ∀ᶠ n in atTop, ∫ z in tsupport φ, sqGrad (fun z => f z - θ n z) z ≤ B)
    {e : ℝ} (he : 0 < e) :
    ∀ᶠ n in atTop, -e ≤ ∫ z, β (f z - θ n z - l) * (dd 1 (dd 1 φ) z + dd Complex.I (dd Complex.I φ) z) := by
  set ψ : ℕ → ℂ → ℝ := fun n z => β' (f z - θ n z - l) * φ z with hψ
  have hFs : ∀ n, ContDiff ℝ ∞ fun z => f z - θ n z - l := fun n =>
    (h.smooth_sub n).sub contDiff_const
  have hψs : ∀ n, ContDiff ℝ ∞ (ψ n) := fun n => (hβ'.comp (hFs n)).mul hφ
  have hψc : ∀ n, HasCompactSupport (ψ n) := fun n => hφc.mul_left
  have hψsub : ∀ n, tsupport (ψ n) ⊆ Ω := fun n => by
    refine fun z hz => h.theta_sub n ?_
    by_contra hcon
    refine (notMem_tsupport_iff_eventuallyEq.2 ?_) hz
    have h1 := notMem_tsupport_iff_eventuallyEq.1 hcon
    by_cases hzφ : z ∈ tsupport φ
    · have h2 : ∀ᶠ w in 𝓝 z, f w < l :=
        h.f_smooth.continuous.continuousAt.eventually_lt_const (hlow z hzφ)
      filter_upwards [h1, h2] with w hw1 hw2
      simp only [hψ, Pi.zero_apply]
      rw [h'0 _ (by rw [hw1, Pi.zero_apply]; linarith), zero_mul]
    · filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hzφ] with w hw
      simp only [hψ, Pi.zero_apply]
      rw [hw, Pi.zero_apply, mul_zero]
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hF1 : ∀ n, ContDiff ℝ 1 fun z => f z - θ n z - l := fun n => (hFs n).of_le (by simp)
  have hdF : ∀ n (v z : ℂ), dd v (fun z => f z - θ n z - l) z = dd v (fun z => f z - θ n z) z :=
    fun n v z => by simp only [dd]; rw [fderiv_sub_const]
  have hdβ : ∀ n (v z : ℂ), dd v (fun z => β (f z - θ n z - l)) z
      = β' (f z - θ n z - l) * dd v (fun z => f z - θ n z) z := fun n v z => by
    have := (hd _).comp_hasFDerivAt z ((hF1 n).differentiable one_ne_zero z).hasFDerivAt
    rw [← hdF n v z]
    simp only [dd]
    rw [show (fun z => β (f z - θ n z - l)) = β ∘ fun z => f z - θ n z - l from rfl, this.fderiv]
    rfl
  have hdψ : ∀ n (v z : ℂ), dd v (ψ n) z = β'' (f z - θ n z - l) * dd v (fun z => f z - θ n z) z * φ z
      + β' (f z - θ n z - l) * dd v φ z := fun n v z => by
    have h1 := (hd' _).comp_hasFDerivAt z ((hF1 n).differentiable one_ne_zero z).hasFDerivAt
    have h2 := h1.mul (hφ1.differentiable one_ne_zero z).hasFDerivAt
    rw [← hdF n v z]
    simp only [dd]
    rw [show ψ n = (β' ∘ fun z => f z - θ n z - l) * φ from rfl, h2.fderiv]
    simp only [add_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul,
      Function.comp_apply]
    ring
  -- integrability of anything continuous supported in the support of `φ`
  have hcs : ∀ u : ℂ → ℝ, Continuous u → (∀ z ∉ tsupport φ, u z = 0) → Integrable u := by
    intro u hu h0
    exact hu.integrable_of_hasCompactSupport (HasCompactSupport.intro hφc h0)
  have hdφ0 : ∀ (v : ℂ) z, z ∉ tsupport φ → dd v φ z = 0 := fun v z hz => by
    simp only [dd]
    rw [fderiv_of_notMem_tsupport ℝ hz, zero_apply]
  have hφ00 : ∀ z, z ∉ tsupport φ → φ z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport hz
  have hcd : ∀ (v : ℂ), ContDiff ℝ ∞ (dd v φ) := fun v =>
    (hφ.fderiv_right (by simp)).clm_apply contDiff_const
  have hcF : ∀ n v, Continuous (dd v fun z => f z - θ n z) := fun n v =>
    continuous_dd ((h.smooth_sub n).of_le (by simp)) v
  have hcb : ∀ n, Continuous fun z => β (f z - θ n z - l) := fun n =>
    hβ.continuous.comp (hFs n).continuous
  have hcb' : ∀ n, Continuous fun z => β' (f z - θ n z - l) := fun n =>
    hβ'.continuous.comp (hFs n).continuous
  have hcb'' : ∀ n, Continuous fun z => β'' (f z - θ n z - l) := fun n => by
    have e2 : β'' = deriv β' := funext fun t => (hd' t).deriv.symm
    rw [e2]
    exact (hβ'.continuous_deriv (by simp)).comp (hFs n).continuous
  -- the energy of `ψ n` is eventually bounded
  obtain ⟨Mφ, hMφ⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  have hsqφ : Integrable (sqGrad φ) := hcs _ (continuous_sqGrad hφ1) fun z hz => by
    simp only [sqGrad, hdφ0 _ z hz]; ring
  have hK : IsCompact (tsupport φ) := hφc
  have hFi : ∀ n, IntegrableOn (sqGrad fun z => f z - θ n z) (tsupport φ) := fun n =>
    (continuous_sqGrad ((h.smooth_sub n).of_le (by simp))).continuousOn.integrableOn_compact hK
  have hψB : ∃ B', ∀ᶠ n in atTop, ∫ z, sqGrad (ψ n) z ≤ B' := by
    refine ⟨2 * (M * Mφ) ^ 2 * B + 2 * ∫ z, sqGrad φ z, hB.mono fun n hn => ?_⟩
    have hi1 : Integrable ((tsupport φ).indicator (sqGrad fun z => f z - θ n z)) :=
      (integrable_indicator_iff (isClosed_tsupport φ).measurableSet).2 (hFi n)
    have hpt : ∀ z, sqGrad (ψ n) z ≤ 2 * (M * Mφ) ^ 2
        * (tsupport φ).indicator (sqGrad fun z => f z - θ n z) z + 2 * sqGrad φ z := by
      intro z
      have key : ∀ v : ℂ, dd v (ψ n) z ^ 2 ≤ 2 * (M * Mφ) ^ 2
          * (tsupport φ).indicator (fun z => dd v (fun z => f z - θ n z) z ^ 2) z
          + 2 * dd v φ z ^ 2 := by
        intro v
        rw [hdψ]
        have hb' := h'1 (f z - θ n z - l)
        have hbb : (β' (f z - θ n z - l) * dd v φ z) ^ 2 ≤ dd v φ z ^ 2 := by
          rw [mul_pow]
          exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hb'.1 hb'.2)
        have haa : (β'' (f z - θ n z - l) * dd v (fun z => f z - θ n z) z * φ z) ^ 2
            ≤ (M * Mφ) ^ 2 * (tsupport φ).indicator
              (fun z => dd v (fun z => f z - θ n z) z ^ 2) z := by
          by_cases hz : z ∈ tsupport φ
          · rw [indicator_of_mem hz]
            have h1 := h'' (f z - θ n z - l)
            have h2 : φ z ≤ Mφ := (le_abs_self _).trans (hMφ z)
            have h3 : β'' (f z - θ n z - l) * φ z ≤ M * Mφ :=
              mul_le_mul h1.2 h2 (hφ0 z) (h1.1.trans h1.2)
            have h4 := pow_le_pow_left₀ (mul_nonneg h1.1 (hφ0 z)) h3 2
            calc (β'' (f z - θ n z - l) * dd v (fun z => f z - θ n z) z * φ z) ^ 2
                = (β'' (f z - θ n z - l) * φ z) ^ 2 * dd v (fun z => f z - θ n z) z ^ 2 := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
          · rw [indicator_of_notMem hz, hφ00 z hz]; simp
        nlinarith [sq_nonneg (β'' (f z - θ n z - l) * dd v (fun z => f z - θ n z) z * φ z
          - β' (f z - θ n z - l) * dd v φ z)]
      have e3 : (tsupport φ).indicator (sqGrad fun z => f z - θ n z) z
          = (tsupport φ).indicator (fun z => dd 1 (fun z => f z - θ n z) z ^ 2) z
          + (tsupport φ).indicator (fun z => dd Complex.I (fun z => f z - θ n z) z ^ 2) z := by
        by_cases hz : z ∈ tsupport φ
        · simp only [indicator_of_mem hz]
        · simp only [indicator_of_notMem hz, add_zero]
      rw [e3]
      unfold sqGrad
      linarith [key 1, key Complex.I]
    have hψi : Integrable (sqGrad (ψ n)) := by
      refine hcs _ (continuous_sqGrad ((hψs n).of_le (by simp))) fun z hz => ?_
      simp only [sqGrad, hdψ, hφ00 z hz, hdφ0 _ z hz]; ring
    refine (integral_mono hψi ((hi1.const_mul _).add (hsqφ.const_mul 2)) hpt).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add (hi1.const_mul _) (hsqφ.const_mul 2), integral_const_mul, integral_const_mul,
      integral_indicator (isClosed_tsupport φ).measurableSet]
    exact add_le_add (mul_le_mul_of_nonneg_left hn (by positivity)) le_rfl
  have horth := h.orth ψ hψs hψc hψsub hψB
  filter_upwards [horth.eventually_le_const he] with n hn
  -- integration by parts
  have ibp : ∀ v : ℂ, ∫ z, β (f z - θ n z - l) * dd v (dd v φ) z
      = -∫ z, β' (f z - θ n z - l) * dd v (fun z => f z - θ n z) z * dd v φ z := by
    intro v
    have hdd0 : ∀ z ∉ tsupport φ, dd v (dd v φ) z = 0 := fun z hz => by
      have h1 : dd v φ =ᶠ[𝓝 z] 0 := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hz] with w hw
        exact hdφ0 v w hw
      simp only [dd] at h1 ⊢
      rw [h1.fderiv_eq]
      simp
    have hcdd : Continuous (dd v (dd v φ)) := continuous_dd ((hcd v).of_le (by simp)) v
    have h1 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := v)
      (f := fun z => β (f z - θ n z - l)) (g := dd v φ)
      (hcs _ ((continuous_dd ((hβ.comp (hFs n)).of_le (by simp)) v).mul (hcd v).continuous)
        fun z hz => by rw [hdφ0 v z hz, mul_zero])
      (hcs _ ((hcb n).mul hcdd) fun z hz => by
        have := hdd0 z hz
        simp only [dd] at this ⊢
        rw [this, mul_zero])
      (hcs _ ((hcb n).mul (hcd v).continuous) fun z hz => by rw [hdφ0 v z hz, mul_zero])
      (fun z _ => ((hβ.comp (hFs n)).differentiable (by simp)) z)
      (fun z _ => (hcd v).differentiable (by simp) z)
    rw [show (∫ z, β (f z - θ n z - l) * dd v (dd v φ) z)
        = ∫ z, β (f z - θ n z - l) * fderiv ℝ (dd v φ) z v from rfl, h1]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    have := hdβ n v z
    simp only [dd] at this ⊢
    rw [this]
  have hi : ∀ v : ℂ, Integrable fun z => β (f z - θ n z - l) * dd v (dd v φ) z := fun v => by
    refine hcs _ ((hcb n).mul (continuous_dd ((hcd v).of_le (by simp)) v)) fun z hz => ?_
    have h1 : dd v φ =ᶠ[𝓝 z] 0 := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hz] with w hw
      exact hdφ0 v w hw
    have h2 : dd v (dd v φ) z = 0 := by
      simp only [dd] at h1 ⊢
      rw [h1.fderiv_eq]
      simp
    rw [h2, mul_zero]
  have hi' : ∀ v : ℂ, Integrable fun z =>
      β' (f z - θ n z - l) * dd v (fun z => f z - θ n z) z * dd v φ z := fun v =>
    hcs _ (((hcb' n).mul (hcF n v)).mul (hcd v).continuous) fun z hz => by
      rw [hdφ0 v z hz, mul_zero]
  have hiψ : ∀ v : ℂ, Integrable fun z => dd v (fun z => f z - θ n z) z * dd v (ψ n) z := fun v =>
    hcs _ ((hcF n v).mul (continuous_dd ((hψs n).of_le (by simp)) v)) fun z hz => by
      rw [hdψ, hφ00 z hz, hdφ0 v z hz]; ring
  have hsum : (∫ z, β (f z - θ n z - l) * (dd 1 (dd 1 φ) z + dd Complex.I (dd Complex.I φ) z))
      = -∫ z, (β' (f z - θ n z - l) * dd 1 (fun z => f z - θ n z) z * dd 1 φ z
        + β' (f z - θ n z - l) * dd Complex.I (fun z => f z - θ n z) z * dd Complex.I φ z) := by
    simp only [mul_add]
    rw [integral_add (hi 1) (hi Complex.I), ibp, ibp, integral_add (hi' 1) (hi' Complex.I)]
    ring
  have hle : (∫ z, (β' (f z - θ n z - l) * dd 1 (fun z => f z - θ n z) z * dd 1 φ z
        + β' (f z - θ n z - l) * dd Complex.I (fun z => f z - θ n z) z * dd Complex.I φ z))
      ≤ ∫ z, (dd 1 (fun z => f z - θ n z) z * dd 1 (ψ n) z
        + dd Complex.I (fun z => f z - θ n z) z * dd Complex.I (ψ n) z) := by
    refine integral_mono ((hi' 1).add (hi' Complex.I)) ((hiψ 1).add (hiψ Complex.I)) fun z => ?_
    simp only
    have key : ∀ v : ℂ, β' (f z - θ n z - l) * dd v (fun z => f z - θ n z) z * dd v φ z
        ≤ dd v (fun z => f z - θ n z) z * dd v (ψ n) z := fun v => by
      rw [hdψ]
      have := mul_nonneg (mul_nonneg (h'' (f z - θ n z - l)).1 (hφ0 z))
        (sq_nonneg (dd v (fun z => f z - θ n z) z))
      nlinarith
    exact add_le_add (key 1) (key Complex.I)
  rw [hsum]
  exact neg_le_neg (hle.trans hn)

/-! ### The boundary values -/

lemma rden_props (w : ℂ) {σ : ℝ} (hσ : 0 < σ) :
    Continuous (fun z => rden σ (‖z - w‖ ^ 2)) ∧ (∀ z, 0 ≤ rden σ (‖z - w‖ ^ 2)) ∧
      ∀ z, σ ≤ ‖z - w‖ → rden σ (‖z - w‖ ^ 2) = 0 := by
  have hc : Continuous fun z => rden σ (‖z - w‖ ^ 2) := by
    unfold rden
    exact (continuous_bden.comp (((continuous_id.sub continuous_const).norm.pow 2).div_const _)).div_const _
  refine ⟨hc, fun z => div_nonneg (bden_nonneg _) (sq_nonneg _), fun z hz => ?_⟩
  have h1 : 3 / 4 ≤ ‖z - w‖ ^ 2 / σ ^ 2 := by
    rw [le_div_iff₀ (pow_pos hσ 2)]
    have := pow_le_pow_left₀ hσ.le hz 2
    nlinarith [sq_nonneg σ]
  simp only [rden, bden_eq_zero (Or.inr h1), zero_div]

/-- The mass of the radial density does not depend on the radius. -/
lemma rden_mass : ∃ c0 > 0, ∀ (w : ℂ) (σ : ℝ), 0 < σ → ∫ z, rden σ (‖z - w‖ ^ 2) = c0 := by
  have hc : Continuous fun y : ℂ => bden (‖y‖ ^ 2) := continuous_bden.comp (continuous_norm.pow 2)
  have hcs : HasCompactSupport fun y : ℂ => bden (‖y‖ ^ 2) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 1) fun y hy => ?_
    rw [mem_closedBall_zero_iff, not_le] at hy
    exact bden_eq_zero (Or.inr (by nlinarith))
  refine ⟨∫ y : ℂ, bden (‖y‖ ^ 2), ?_, fun w σ hσ => ?_⟩
  · refine hc.integral_pos_of_hasCompactSupport_nonneg_nonzero hcs (fun y => bden_nonneg _)
      (x := ((Real.sqrt (1 / 2) : ℝ) : ℂ)) ?_
    have h1 : ‖((Real.sqrt (1 / 2) : ℝ) : ℂ)‖ ^ 2 = 1 / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num)]
    rw [h1]
    have h2 : (1 / 2 : ℝ) ∈ Function.support bden := by
      rw [support_bden]; exact mem_ball_self (by norm_num)
    exact h2
  · have h1 : ∫ z, rden σ (‖z - w‖ ^ 2) = ∫ z : ℂ, rden σ (‖z‖ ^ 2) :=
      integral_sub_right_eq_self (μ := volume) (fun z : ℂ => rden σ (‖z‖ ^ 2)) w
    have h2 : ∀ z : ℂ, rden σ (‖z‖ ^ 2) = (σ ^ 2)⁻¹ * bden (‖σ⁻¹ • z‖ ^ 2) := fun z => by
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hσ, mul_pow, inv_pow, rden,
        div_eq_inv_mul, inv_mul_eq_div (σ ^ 2) (‖z‖ ^ 2)]
    rw [h1, integral_congr_ae (Eventually.of_forall h2), integral_const_mul,
      Measure.integral_comp_inv_smul volume (fun y : ℂ => bden (‖y‖ ^ 2)) σ,
      Complex.finrank_real_complex, abs_of_pos (pow_pos hσ 2), smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (pow_pos hσ 2).ne', one_mul]

lemma integral_le_sqrt {K : Set ℂ} (hK : volume K ≠ ⊤) {u : ℂ → ℝ}
    (hu : MemLp u 2 (volume.restrict K)) :
    (∫ z in K, u z) ^ 2 ≤ volume.real K * ∫ z in K, u z ^ 2 := by
  haveI : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.lt_top⟩
  have h1 : MemLp (fun _ : ℂ => (1 : ℝ)) 2 (volume.restrict K) := memLp_const 1
  have h2 := real_inner_mul_inner_self_le (h1.toLp _) (hu.toLp u)
  have e : ∀ {a b : ℂ → ℝ} (ha : MemLp a 2 (volume.restrict K)) (hb : MemLp b 2 (volume.restrict K)),
      ⟪ha.toLp a, hb.toLp b⟫_ℝ = ∫ z in K, a z * b z := fun ha hb => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with z h3 h4
    rw [h3, h4, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [e h1 hu, e h1 h1, e hu hu] at h2
  simp only [one_mul] at h2
  rw [setIntegral_const, smul_eq_mul, mul_one] at h2
  simpa only [← sq] using h2

namespace WallData

variable {Ω : Set ℂ} {f F : ℂ → ℝ} {θ : ℕ → ℂ → ℝ} {C : ℝ}

/-- One side of the boundary values. -/
lemma upper_bound (h : WallData Ω f F θ C) {z0 : ℂ} {r0 : ℝ} (hr0 : 0 < r0)
    (hcircle : ∀ ρ, 0 < ρ → ρ < r0 → ∃ z ∈ sphere z0 ρ, z ∉ Ω) {e : ℝ} (he : 0 < e) :
    ∀ᶠ w in 𝓝[Ω] z0, F w ≤ f z0 + e := by
  set ε := e / 4 with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨β, β', β'', hβ, hβ', hd, hd', hβ0, h'0, hβnn, hβlow, h'1, M, h''⟩ := exists_beta hε0
  obtain ⟨Mb, hMb⟩ := exists_bden_le
  have hMb0 : 0 ≤ Mb := (bden_nonneg 0).trans (hMb 0)
  obtain ⟨c0, hc0, hmass⟩ := rden_mass
  -- a small energy
  set A := Mb * √π * (4 * π) with hA
  have hA0 : 0 ≤ A := by positivity
  set q := c0 * ε / (A + 1) / 2 with hq
  have hq0 : 0 < q := by positivity
  obtain ⟨r1, hr1, hf⟩ : ∃ r1 > 0, ∀ z ∈ ball z0 r1, |f z - f z0| < ε := by
    have h1 := Metric.continuousAt_iff.1 (h.f_smooth.continuous.continuousAt (x := z0)) ε hε0
    obtain ⟨r1, hr1, h2⟩ := h1
    exact ⟨r1, hr1, fun z hz => by rw [← Real.dist_eq]; exact h2 hz⟩
  obtain ⟨r, hr, hrr, henergy⟩ := h.energy_small z0 (pow_pos hq0 2) (lt_min hr0 hr1)
  have hrr0 : r ≤ r0 := hrr.trans (min_le_left _ _)
  have hrr1 : r ≤ r1 := hrr.trans (min_le_right _ _)
  set l := f z0 + ε with hl
  set u : ℕ → ℂ → ℝ := fun n z => β (f z - θ n z - l) with hu
  have hus : ∀ n, ContDiff ℝ ∞ (u n) := fun n => hβ.comp ((h.smooth_sub n).sub contDiff_const)
  -- the part above the level is small on the disc
  have hu2 : ∀ᶠ n in atTop, ∫ z in ball z0 r, u n z ^ 2 ≤ 4 * π ^ 2 * r ^ 2 * q ^ 2 := by
    refine henergy.mono fun n hn => ?_
    have h1 := disk_poincare ((hus n).of_le (by simp)) z0 (r := r) fun ρ hρ hρr => by
      obtain ⟨z, hz, hzΩ⟩ := hcircle ρ hρ (hρr.trans_le hrr0)
      refine ⟨z, hz, hβ0 _ ?_⟩
      have h2 : z ∈ ball z0 r1 := by
        rw [mem_ball, mem_sphere.1 hz]; exact hρr.trans_le hrr1
      have h3 := (abs_lt.1 (hf z h2)).2
      rw [h.theta_eq_zero n hzΩ, sub_zero, hl]; linarith
    refine h1.trans (mul_le_mul_of_nonneg_left (le_trans ?_ hn) (by positivity))
    have hFn : ContDiff ℝ 1 fun z => f z - θ n z - l :=
      ((h.smooth_sub n).sub contDiff_const).of_le (by simp)
    have hint : ∀ v : ℂ → ℝ, ContDiff ℝ 1 v → IntegrableOn (sqGrad v) (ball z0 r) := fun v hv =>
      ((continuous_sqGrad hv).continuousOn.integrableOn_compact
        (isCompact_closedBall z0 r)).mono_set ball_subset_closedBall
    refine setIntegral_mono_on (hint _ ((hus n).of_le (by simp)))
      (hint _ ((h.smooth_sub n).of_le (by simp))) measurableSet_ball fun z _ => ?_
    have h2 : ∀ x : ℂ, dd x (u n) z = β' (f z - θ n z - l) * dd x (fun z => f z - θ n z) z := by
      intro x
      have := (hd _).comp_hasFDerivAt z (hFn.differentiable one_ne_zero z).hasFDerivAt
      simp only [dd, hu]
      rw [show (fun z => β (f z - θ n z - l)) = β ∘ fun z => f z - θ n z - l from rfl, this.fderiv,
        fderiv_sub_const]
      rfl
    have h3 := h'1 (f z - θ n z - l)
    have h4 : β' (f z - θ n z - l) ^ 2 ≤ 1 := pow_le_one₀ h3.1 h3.2
    simp only [sqGrad]
    rw [h2, h2, mul_pow, mul_pow, ← mul_add]
    exact mul_le_of_le_one_left (add_nonneg (sq_nonneg _) (sq_nonneg _)) h4
  -- the value at a point near `z0`
  refine eventually_nhdsWithin_iff.2 (Metric.eventually_nhds_iff_ball.2 ⟨r / 4, by positivity,
    fun w hw hwΩ => ?_⟩)
  by_contra hcon
  rw [not_le] at hcon
  set s := r / 2 with hs
  have hs0 : 0 < s := by positivity
  have hwz : dist w z0 < r / 4 := hw
  have hsub : closedBall w s ⊆ ball z0 r := fun z hz => by
    have h1 := dist_triangle z w z0
    rw [mem_closedBall] at hz
    rw [mem_ball]
    rw [hs] at hz
    linarith
  set G : ℂ → ℝ := fun z => β (F z - l) with hG
  have hFc : ContinuousAt F w := (h.harm w hwΩ).1.continuousAt
  have hGw : 2 * ε ≤ G w := by
    have := hβlow (F w - l)
    have h1 : e = 4 * ε := by rw [hε]; ring
    simp only [hG]
    rw [hl] at this ⊢
    linarith
  -- a small disc about `w` on which the limit is large
  obtain ⟨δ, hδ, hδs, hδΩ, hδG⟩ : ∃ δ > 0, δ ≤ s ∧ closedBall w δ ⊆ Ω ∧
      ∀ z ∈ closedBall w δ, ε ≤ G z := by
    have hGc : ContinuousAt G w := hβ.continuous.continuousAt.comp (hFc.sub continuousAt_const)
    have h1 : ∀ᶠ z in 𝓝 w, z ∈ Ω ∧ ε < G z :=
      Filter.Eventually.and (h.open_dom.mem_nhds hwΩ)
        (hGc.eventually_const_lt (lt_of_lt_of_le (by linarith) hGw))
    obtain ⟨δ0, hδ0, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
    refine ⟨min (δ0 / 2) s, lt_min (half_pos hδ0) hs0, min_le_right _ _, fun z hz => ?_,
      fun z hz => ?_⟩
    all_goals
      have h3 : z ∈ ball w δ0 := by
        rw [mem_closedBall] at hz
        rw [mem_ball]
        exact lt_of_le_of_lt (hz.trans (min_le_left _ _)) (half_lt_self hδ0)
    · exact (h2 z h3).1
    · exact (h2 z h3).2.le
  obtain ⟨φ, hφ, hφ0, hφs, hφΔ⟩ := exists_radial hδ hδs w
  have hφsupp : tsupport φ ⊆ closedBall w s := by
    refine closure_minimal (fun z hz => ?_) isClosed_closedBall
    by_contra hc
    rw [mem_closedBall, not_le, dist_eq_norm] at hc
    exact hz (hφs z hc.le)
  have hφc : HasCompactSupport φ :=
    (isCompact_closedBall w s).of_isClosed_subset (isClosed_tsupport _) hφsupp
  obtain ⟨hks, hks0, hksv⟩ := rden_props w hs0
  obtain ⟨hkd, hkd0, hkdv⟩ := rden_props w hδ
  have hkcs : ∀ σ, 0 < σ → HasCompactSupport fun z => rden σ (‖z - w‖ ^ 2) := fun σ hσ =>
    HasCompactSupport.intro (isCompact_closedBall w σ) fun z hz => by
      rw [mem_closedBall, not_le, dist_eq_norm] at hz
      exact (rden_props w hσ).2.2 z hz.le
  -- `∫ u_n` against the two densities
  have hiu : ∀ n σ, 0 < σ → Integrable fun z => u n z * rden σ (‖z - w‖ ^ 2) := fun n σ hσ =>
    ((hus n).continuous.mul (rden_props w hσ).1).integrable_of_hasCompactSupport (hkcs σ hσ).mul_left
  have hsmooth : ∀ᶠ n in atTop, ∫ z, u n z * rden δ (‖z - w‖ ^ 2)
      ≤ (∫ z, u n z * rden s (‖z - w‖ ^ 2)) + c0 * ε / 4 := by
    have hB : ∀ᶠ n in atTop, ∫ z in tsupport φ, sqGrad (fun z => f z - θ n z) z ≤ q ^ 2 := by
      refine henergy.mono fun n hn => le_trans (setIntegral_mono_set
        (((continuous_sqGrad ((h.smooth_sub n).of_le (by simp))).continuousOn.integrableOn_compact
          (isCompact_closedBall z0 r)).mono_set ball_subset_closedBall)
        (Eventually.of_forall fun z => add_nonneg (sq_nonneg _) (sq_nonneg _))
        (HasSubset.Subset.eventuallyLE (hφsupp.trans hsub))) hn
    have hlow : ∀ z ∈ tsupport φ, f z < l := fun z hz => by
      have h1 : z ∈ ball z0 r1 := ball_subset_ball hrr1 (hsub (hφsupp hz))
      have h2 := (abs_lt.1 (hf z h1)).2
      rw [hl]; linarith
    refine (liminf_laplacian h hβ hβ' hd hd' h'0 h'1 h'' hφ hφc hφ0 hlow hB
      (e := c0 * ε / 4) (by positivity)).mono fun n hn => ?_
    have e1 : (∫ z, β (f z - θ n z - l) * (dd 1 (dd 1 φ) z + dd Complex.I (dd Complex.I φ) z))
        = (∫ z, u n z * rden s (‖z - w‖ ^ 2)) - ∫ z, u n z * rden δ (‖z - w‖ ^ 2) := by
      rw [← integral_sub (hiu n s hs0) (hiu n δ hδ)]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [hu]
      rw [hφΔ]; ring
    rw [e1] at hn
    linarith
  -- the large density
  have hbig : ∀ᶠ n in atTop, ∫ z, u n z * rden s (‖z - w‖ ^ 2) ≤ c0 * ε / 2 := by
    refine hu2.mono fun n hn => ?_
    have huK : MemLp (u n) 2 (volume.restrict (closedBall w s)) := by
      haveI : IsFiniteMeasure (volume.restrict (closedBall w s)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
      obtain ⟨Bu, hBu⟩ := (isCompact_closedBall w s).exists_bound_of_continuousOn
        (hus n).continuous.continuousOn
      exact MemLp.of_bound (hus n).continuous.aestronglyMeasurable Bu
        ((ae_restrict_mem measurableSet_closedBall).mono hBu)
    have h1 : ∫ z, u n z * rden s (‖z - w‖ ^ 2) ≤ Mb / s ^ 2 * ∫ z in closedBall w s, u n z := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall w s) fun z hz => by
        rw [mem_closedBall, not_le, dist_eq_norm] at hz
        rw [hksv z hz.le, mul_zero], ← integral_const_mul]
      refine setIntegral_mono_on (hiu n s hs0).integrableOn
        (((hus n).continuous.continuousOn.integrableOn_compact (isCompact_closedBall w s)).const_mul _)
        measurableSet_closedBall fun z _ => ?_
      rw [mul_comm (Mb / s ^ 2)]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hMb _) (sq_nonneg _)) (hβnn _)
    have h2 := integral_le_sqrt measure_closedBall_lt_top.ne huK
    have h3 : volume.real (closedBall w s) = s ^ 2 * π := by
      rw [measureReal_def, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal hs0.le, ENNReal.coe_toReal, NNReal.coe_real_pi]
    have h4 : ∫ z in closedBall w s, u n z ^ 2 ≤ 4 * π ^ 2 * r ^ 2 * q ^ 2 := by
      refine le_trans (setIntegral_mono_set ?_ (Eventually.of_forall fun z => sq_nonneg _)
        (HasSubset.Subset.eventuallyLE hsub)) hn
      exact (((hus n).continuous.pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall z0 r)).mono_set ball_subset_closedBall
    have h5 : ∫ z in closedBall w s, u n z ≤ s * √π * (2 * π * r * q) := by
      have h6 : (∫ z in closedBall w s, u n z) ^ 2 ≤ (s * √π * (2 * π * r * q)) ^ 2 := by
        refine h2.trans ?_
        rw [h3]
        calc s ^ 2 * π * ∫ z in closedBall w s, u n z ^ 2
            ≤ s ^ 2 * π * (4 * π ^ 2 * r ^ 2 * q ^ 2) :=
              mul_le_mul_of_nonneg_left h4 (by positivity)
          _ = (s * √π * (2 * π * r * q)) ^ 2 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt pi_pos.le]; ring
      exact (abs_le_of_sq_le_sq' h6 (by positivity)).2
    have h7 : Mb / s ^ 2 * (s * √π * (2 * π * r * q)) = A * q := by
      have : r = 2 * s := by rw [hs]; ring
      rw [this, hA]; field_simp; ring
    have h8 : A * q ≤ c0 * ε / 2 := by
      have h9 : (A + 1) * q = c0 * ε / 2 := by rw [hq]; field_simp
      rw [← h9]
      exact mul_le_mul_of_nonneg_right (by linarith) hq0.le
    calc ∫ z, u n z * rden s (‖z - w‖ ^ 2) ≤ Mb / s ^ 2 * ∫ z in closedBall w s, u n z := h1
      _ ≤ Mb / s ^ 2 * (s * √π * (2 * π * r * q)) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = A * q := h7
      _ ≤ _ := h8
  -- the small density
  have hlim : Tendsto (fun n => ∫ z, u n z * rden δ (‖z - w‖ ^ 2)) atTop
      (𝓝 (∫ z, G z * rden δ (‖z - w‖ ^ 2))) := by
    set K := closedBall w δ with hK
    have hKR : K ⊆ Ω ∩ ball 0 (‖w‖ + δ + 1) := fun z hz => by
      refine ⟨hδΩ hz, ?_⟩
      rw [hK, mem_closedBall, dist_eq_norm] at hz
      have := norm_le_norm_add_norm_sub' z w
      rw [mem_ball_zero_iff]; linarith
    have hL2 := (h.limit (‖w‖ + δ + 1)).2 K measurableSet_closedBall hKR
    have hFK : ContinuousOn F K := fun z hz => ((h.harm z (hδΩ hz)).1.continuousAt).continuousWithinAt
    have hsuppK : ∀ z ∉ K, rden δ (‖z - w‖ ^ 2) = 0 := fun z hz => by
      rw [hK, mem_closedBall, not_le, dist_eq_norm] at hz
      exact hkdv z hz.le
    have eK : ∀ v : ℂ → ℝ, ∫ z, v z * rden δ (‖z - w‖ ^ 2) = ∫ z in K, v z * rden δ (‖z - w‖ ^ 2) :=
      fun v => (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
        rw [hsuppK z hz, mul_zero]).symm
    haveI : IsFiniteMeasure (volume.restrict K) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
    have hGK : ContinuousOn G K := hβ.continuous.comp_continuousOn (hFK.sub continuousOn_const)
    have hdiff : ∀ n, MemLp (fun z => |(f z - θ n z) - F z|) 2 (volume.restrict K) := fun n => by
      have hc : ContinuousOn (fun z => |(f z - θ n z) - F z|) K :=
        ((h.smooth_sub n).continuous.continuousOn.sub hFK).abs
      obtain ⟨Bd, hBd⟩ := (isCompact_closedBall w δ).exists_bound_of_continuousOn hc
      exact MemLp.of_bound (hc.aestronglyMeasurable measurableSet_closedBall) Bd
        ((ae_restrict_mem measurableSet_closedBall).mono hBd)
    have hL1 : Tendsto (fun n => ∫ z in K, |(f z - θ n z) - F z|) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => √(volume.real K * ∫ z in K, ((f z - θ n z) - F z) ^ 2)) atTop
          (𝓝 0) := by
        have := (hL2.const_mul (volume.real K)).sqrt
        rwa [mul_zero, Real.sqrt_zero] at this
      refine squeeze_zero (fun n => integral_nonneg fun z => abs_nonneg _) (fun n => ?_) h1
      have h2 := integral_le_sqrt measure_closedBall_lt_top.ne (hdiff n)
      simp only [sq_abs] at h2
      exact Real.le_sqrt_of_sq_le h2
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h3 : Tendsto (fun n => Mb / δ ^ 2 * ∫ z in K, |(f z - θ n z) - F z|) atTop (𝓝 0) := by
      have := hL1.const_mul (Mb / δ ^ 2)
      rwa [mul_zero] at this
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h3
    have hi2 : IntegrableOn (fun z => G z * rden δ (‖z - w‖ ^ 2)) K :=
      (hGK.mul hkd.continuousOn).integrableOn_compact (isCompact_closedBall w δ)
    rw [eK (u n), eK G, ← integral_sub (hiu n δ hδ).integrableOn hi2, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (((hdiff n).integrable one_le_two).const_mul _)
      (Eventually.of_forall fun z => ?_)
    rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hkd0 z),
      mul_comm (Mb / δ ^ 2)]
    refine mul_le_mul ?_ (div_le_div_of_nonneg_right (hMb _) (sq_nonneg _)) (hkd0 z) (abs_nonneg _)
    have hlip : LipschitzWith 1 β := by
      refine lipschitzWith_of_nnnorm_deriv_le (hβ.differentiable (by simp)) fun t => ?_
      rw [(hd t).deriv, ← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs, NNReal.coe_one,
        abs_of_nonneg (h'1 t).1]
      exact (h'1 t).2
    have := hlip.dist_le_mul (f z - θ n z - l) (F z - l)
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul,
      show f z - θ n z - l - (F z - l) = f z - θ n z - F z by ring] at this
    exact this
  have hlow : c0 * ε ≤ ∫ z, G z * rden δ (‖z - w‖ ^ 2) := by
    have hFK : ContinuousOn F (closedBall w δ) := fun z hz =>
      ((h.harm z (hδΩ hz)).1.continuousAt).continuousWithinAt
    have hGK : ContinuousOn G (closedBall w δ) :=
      hβ.continuous.comp_continuousOn (hFK.sub continuousOn_const)
    have eK : ∀ v : ℂ → ℝ, ∫ z, v z * rden δ (‖z - w‖ ^ 2)
        = ∫ z in closedBall w δ, v z * rden δ (‖z - w‖ ^ 2) := fun v =>
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
        rw [mem_closedBall, not_le, dist_eq_norm] at hz
        rw [hkdv z hz.le, mul_zero]).symm
    have h1 : c0 * ε = ∫ z, ε * rden δ (‖z - w‖ ^ 2) := by
      rw [integral_const_mul, hmass w δ hδ, mul_comm]
    rw [h1, eK (fun _ => ε), eK G]
    exact setIntegral_mono_on
      ((continuousOn_const.mul hkd.continuousOn).integrableOn_compact (isCompact_closedBall w δ))
      ((hGK.mul hkd.continuousOn).integrableOn_compact (isCompact_closedBall w δ))
      measurableSet_closedBall fun z hz => mul_le_mul_of_nonneg_right (hδG z hz) (hkd0 z)
  have hfinal : ∫ z, G z * rden δ (‖z - w‖ ^ 2) ≤ c0 * ε / 2 + c0 * ε / 4 := by
    refine le_of_tendsto hlim ?_
    filter_upwards [hsmooth, hbig] with n h1 h2
    linarith
  have := mul_pos hc0 hε0
  linarith

/-- **Boundary values** at a point about which every small circle leaves `Ω`. -/
lemma boundary (h : WallData Ω f F θ C) {z0 : ℂ} {r0 : ℝ} (hr0 : 0 < r0)
    (hcircle : ∀ ρ, 0 < ρ → ρ < r0 → ∃ z ∈ sphere z0 ρ, z ∉ Ω) :
    Tendsto F (𝓝[Ω] z0) (𝓝 (f z0)) := by
  rw [Metric.tendsto_nhds]
  intro e he
  filter_upwards [h.upper_bound hr0 hcircle (half_pos he),
    h.neg.upper_bound hr0 hcircle (half_pos he)] with w h1 h2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end WallData

end IGBlueprint.Lib.WallTools
