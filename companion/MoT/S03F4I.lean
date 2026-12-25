import MoT.S03F4H
import MoT.S03F4F

/-!
# F4, part I: the classes of regular functions; Lipschitz functions as limits of test functions
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03F4

open MoT.S03F1 MoT.S03F2

variable {D V : Window}

/-- Lipschitz functions with compact support in `D`. -/
def lipDir (D : Window) : Set (ℂ → ℝ) :=
  {v | (∃ L, LipschitzWith L v) ∧ HasCompactSupport v ∧ tsupport v ⊆ points D}

theorem gradient_sub_ae {v w : ℂ → ℝ} {L M : ℝ≥0} (hv : LipschitzWith L v) (hw : LipschitzWith M w) :
    ∀ᵐ z, gradient (fun z => v z - w z) z = gradient v z - gradient w z := by
  filter_upwards [hv.ae_differentiableAt, hw.ae_differentiableAt] with z h1 h2
  unfold gradient
  rw [fderiv_fun_sub h1 h2, map_sub]

theorem gradient_zero_off {v : ℂ → ℝ} {z : ℂ} (hz : z ∉ tsupport v) : gradient v z = 0 := by
  unfold gradient
  rw [show fderiv ℝ v z = 0 from by
    by_contra h
    exact hz (support_fderiv_subset ℝ h), map_zero]

theorem memLp_gradient {v : ℂ → ℝ} {L : ℝ≥0} (hv : LipschitzWith L v) (hc : HasCompactSupport v)
    (s : Set ℂ) : MemLp (gradient v) 2 (volume.restrict s) := by
  have h1 : MemLp ((tsupport v).indicator fun _ : ℂ => (L : ℝ)) 2 volume :=
    memLp_indicator_const 2 (isClosed_tsupport v).measurableSet _
      (Or.inr hc.isCompact.measure_lt_top.ne)
  refine MemLp.mono (h1.restrict s) (measurable_gradient v).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ tsupport v
  · rw [indicator_of_mem hz, norm_gradient, Real.norm_of_nonneg L.coe_nonneg]
    exact norm_fderiv_le_of_lipschitz ℝ hv
  · rw [gradient_zero_off hz, norm_zero]; positivity

theorem nice_lip (D V : Window) : Nice (lipDir D) V where
  sub := by
    rintro v ⟨⟨L, hL⟩, hc, hs⟩ w ⟨⟨M, hM⟩, hc', hs'⟩
    refine ⟨⟨L + M, hL.sub hM⟩, hc.sub hc', (tsupport_sub v w).trans (union_subset hs hs')⟩
  cont := fun v hv => hv.1.choose_spec.continuous.continuousOn
  grad := fun v hv => memLp_gradient hv.1.choose_spec hv.2.1 _
  gsub := fun v hv w hw => ae_restrict_of_ae (gradient_sub_ae hv.1.choose_spec hw.1.choose_spec)

theorem zero_sub_lip : QuantumZipper.zeroSpace (D : Set ℂ) ⊆ lipDir D := by
  rintro f ⟨h1, h2, h3⟩
  exact ⟨(h1.of_le (by simp)).lipschitzWith_of_hasCompactSupport h2 one_ne_zero, h2, h3⟩

theorem nice_mono {W W' : Set (ℂ → ℝ)} (hW : Nice W V) (hs : W' ⊆ W)
    (hsub : ∀ v ∈ W', ∀ w ∈ W', (fun z => v z - w z) ∈ W') : Nice W' V :=
  ⟨hsub, fun v hv => hW.cont v (hs hv), fun v hv => hW.grad v (hs hv),
    fun v hv w hw => hW.gsub v (hs hv) w (hs hw)⟩

theorem zero_sub {f g : ℂ → ℝ} (hf : f ∈ QuantumZipper.zeroSpace (D : Set ℂ))
    (hg : g ∈ QuantumZipper.zeroSpace (D : Set ℂ)) :
    (fun z => f z - g z) ∈ QuantumZipper.zeroSpace (D : Set ℂ) :=
  ⟨hf.1.sub hg.1, hf.2.1.sub hg.2.1, (tsupport_sub f g).trans (union_subset hf.2.2 hg.2.2)⟩

theorem nice_zero (D V : Window) : Nice (QuantumZipper.zeroSpace (D : Set ℂ)) V :=
  nice_mono (nice_lip D V) zero_sub_lip fun _ hf _ hg => zero_sub hf hg

theorem nice_even (D V : Window) : Nice (evenSpace D) V :=
  nice_mono (nice_lip D V) (fun _ hf => zero_sub_lip hf.1) fun f hf g hg =>
    ⟨zero_sub hf.1 hg.1, fun z => by
      show f (star z) - g (star z) = f z - g z
      rw [hf.2, hg.2]⟩

/-- Pointwise convergence of functions with a common Lipschitz constant and a common bounded support,
and of their gradients, is convergence in energy. -/
theorem finE_of_lim {W : Set (ℂ → ℝ)} {v : ℂ → ℝ} {L : ℝ≥0} (hL : LipschitzWith L v)
    (hc : HasCompactSupport v) {f : ℕ → ℂ → ℝ} (hf : ∀ n, f n ∈ W) (hfL : ∀ n, LipschitzWith L (f n))
    {R : ℝ} (hR : ∀ n z, R < ‖z‖ → f n z = 0) (hl : ∀ z, Tendsto (fun n => f n z) atTop (𝓝 (v z)))
    (hg : ∀ᵐ z, Tendsto (fun n => gradient (f n) z) atTop (𝓝 (gradient v z))) :
    FinE W V v (gradient v) := by
  have hv0 : ∀ z, R < ‖z‖ → v z = 0 := fun z hz =>
    tendsto_nhds_unique (hl z) (by simp only [hR _ z hz]; exact tendsto_const_nhds)
  have hgoff : ∀ {g : ℂ → ℝ}, (∀ z, R < ‖z‖ → g z = 0) → ∀ z, R < ‖z‖ → gradient g z = 0 := by
    intro g hg z hz
    refine gradient_zero_off fun h => ?_
    have h1 : tsupport g ⊆ Metric.closedBall 0 R := closure_minimal (fun w hw => by
      rw [mem_closedBall_zero_iff]
      by_contra hc
      exact hw (hg w (not_le.1 hc))) Metric.isClosed_closedBall
    exact absurd (mem_closedBall_zero_iff.1 (h1 h)) (not_le.2 hz)
  have hbd : ∀ {g : ℂ → ℝ}, LipschitzWith L g → ∀ z, ‖gradient g z‖ ≤ L := fun h z => by
    rw [norm_gradient]; exact norm_fderiv_le_of_lipschitz ℝ h
  refine ⟨hL.continuous.locallyIntegrable.locallyIntegrableOn _, memLp_gradient hL hc _, f, hf, ?_,
    fun φ => ?_⟩
  · have h1 : Tendsto (fun n => eLpNorm (fun z => gradient (f n) z - gradient v z) 2 volume)
        atTop (𝓝 0) := by
      have h2 : Tendsto (fun n => ∫⁻ z, ENNReal.ofReal (‖gradient (f n) z - gradient v z‖ ^ 2))
          atTop (𝓝 (∫⁻ _ : ℂ, 0)) := by
        refine tendsto_lintegral_of_dominated_convergence
          ((Metric.closedBall (0 : ℂ) R).indicator fun _ => ENNReal.ofReal ((2 * L) ^ 2))
          (fun n => ((measurable_gradient _).sub (measurable_gradient _)).norm.pow_const 2
            |>.ennreal_ofReal) (fun n => Eventually.of_forall fun z => ?_) ?_ ?_
        · by_cases hz : R < ‖z‖
          · show ENNReal.ofReal (‖gradient (f n) z - gradient v z‖ ^ 2) ≤ _
            rw [hgoff (hR n) z hz, hgoff hv0 z hz]; simp
          · rw [indicator_of_mem (mem_closedBall_zero_iff.2 (not_lt.1 hz))]
            refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
            linarith [norm_sub_le (gradient (f n) z) (gradient v z), hbd (hfL n) z, hbd hL z]
        · rw [lintegral_indicator Metric.isClosed_closedBall.measurableSet, lintegral_const,
            Measure.restrict_apply_univ]
          exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne
        · filter_upwards [hg] with z hz
          have h3 := (((hz.sub_const (gradient v z)).norm).pow 2)
          rw [sub_self, norm_zero, zero_pow two_ne_zero] at h3
          simpa using ENNReal.tendsto_ofReal h3
      rw [lintegral_zero] at h2
      have h3 := (ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto 0 |>.comp h2
      rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h3
      refine h3.congr fun n => ?_
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
      simp only [Function.comp, ENNReal.toReal_ofNat]
      congr 1
      refine lintegral_congr fun z => ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => bot_le)
      fun n => eLpNorm_mono_measure _ Measure.restrict_le_self
  · obtain ⟨B, hB⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
    obtain ⟨z₀, hz₀⟩ : ∃ z₀ : ℂ, R < ‖z₀‖ := by
      refine ⟨((|R| + 1 : ℝ) : ℂ), ?_⟩
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith [le_abs_self R]
    have hb : ∀ n z, |f n z| ≤ L * (‖z‖ + ‖z₀‖) := by
      intro n z
      have h1 := (hfL n).dist_le_mul z z₀
      rw [hR n z₀ hz₀, Real.dist_eq, sub_zero] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
      rw [dist_eq_norm]; exact norm_sub_le _ _
    refine tendsto_integral_of_dominated_convergence (fun z => L * (‖z‖ + ‖z₀‖) * |φ z|)
      (fun n => ((hfL n).continuous.mul φ.continuous).aestronglyMeasurable) ?_
      (fun n => Eventually.of_forall fun z => ?_)
      (Eventually.of_forall fun z => (hl z).mul_const _)
    · refine Continuous.integrable_of_hasCompactSupport (by
        have := φ.continuous
        fun_prop) (HasCompactSupport.mul_left (φ.hasCompactSupport.comp_left (g := fun x : ℝ => |x|) abs_zero))
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hb n z) (abs_nonneg _)

theorem lip_finE {v : ℂ → ℝ} (hv : v ∈ lipDir D) :
    FinE (QuantumZipper.zeroSpace (D : Set ℂ)) V v (gradient v) := by
  obtain ⟨⟨L, hL⟩, hc, hs⟩ := hv
  obtain ⟨f, h1, h2, ⟨R, h3⟩, h4, h5⟩ := exists_moll hL hc hs
  exact finE_of_lim hL hc h1 h2 h3 h4 h5

/-! ## The fold -/

/-- `x + iy ↦ x + i|y|`. -/
def fold (z : ℂ) : ℂ := ⟨z.re, |z.im|⟩

theorem fold_star (z : ℂ) : fold (star z) = fold z := by
  simp [fold]

theorem fold_eq {z : ℂ} (hz : 0 ≤ z.im) : fold z = z := by
  simp [fold, abs_of_nonneg hz]

theorem fold_lip : LipschitzWith 1 fold := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul, Complex.dist_eq_re_im, Complex.dist_eq_re_im]
  refine Real.sqrt_le_sqrt (add_le_add le_rfl ?_)
  exact sq_le_sq.2 (abs_abs_sub_abs_le_abs_sub _ _)

theorem fold_or (z : ℂ) : fold z = z ∨ fold z = star z := by
  rcases le_total 0 z.im with h | h
  · exact Or.inl (fold_eq h)
  · right; apply Complex.ext <;> simp [fold, abs_of_nonpos h]

theorem norm_fold (z : ℂ) : ‖fold z‖ = ‖z‖ := by
  rcases fold_or z with h | h <;> rw [h]
  exact norm_star z

theorem fold_lipDir (hs : MapsTo star (points D) (points D)) {v : ℂ → ℝ} (hv : v ∈ lipDir D) :
    (fun z => v (fold z)) ∈ lipDir D := by
  obtain ⟨⟨L, hL⟩, hc, hsu⟩ := hv
  have h1 : tsupport (fun z => v (fold z)) ⊆ fold ⁻¹' tsupport v :=
    closure_minimal (fun z hz => subset_tsupport v hz)
      ((isClosed_tsupport v).preimage fold_lip.continuous)
  refine ⟨⟨L * 1, hL.comp fold_lip⟩, ?_, fun z hz => ?_⟩
  · obtain ⟨R, hR⟩ := hc.isCompact.isBounded.exists_norm_le
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) R)
      fun z hz => ?_
    rw [mem_closedBall_zero_iff, ← norm_fold]
    exact hR _ (h1 (subset_tsupport _ hz))
  · have h2 := hsu (h1 hz)
    rcases fold_or z with h | h <;> rw [h] at h2
    · exact h2
    · simpa using hs h2

theorem gradient_congr_on {V : Window} {f g : ℂ → ℝ} (h : ∀ z ∈ points V, f z = g z) :
    ∀ z ∈ points V, gradient f z = gradient g z := by
  intro z hz
  unfold gradient
  congr 1
  exact Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_of_mem (V.isOpen.mem_nhds hz) h)

theorem FinE.congr {W : Set (ℂ → ℝ)} {u v : ℂ → ℝ} {G G' : ℂ → ℂ} (h : FinE W V u G)
    (hu : ∀ z ∈ points V, u z = v z) (hG : G =ᵐ[volume.restrict (points V)] G') : FinE W V v G' := by
  obtain ⟨h1, h2, f, h3, h4, h5⟩ := h
  refine ⟨h1.congr (Filter.eventually_of_mem (self_mem_ae_restrict (measurableSet_points V)) hu),
    h2.ae_eq hG, f, h3, h4.congr fun n => eLpNorm_congr_ae ?_, fun φ => ?_⟩
  · filter_upwards [hG] with z hz; rw [hz]
  · have e : ∫ z, u z * φ z = ∫ z, v z * φ z := by
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      by_cases hz : z ∈ points V
      · simp only [hu z hz]
      · simp only [image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h), mul_zero]
    rw [← e]; exact h5 φ

/-- On the upper half every Lipschitz function is a limit of even test functions. -/
theorem lip_finE_half (hs : MapsTo star (points D) (points D))
    (hV : points V = points D ∩ {z | 0 < z.im}) {v : ℂ → ℝ} (hv : v ∈ lipDir D) :
    FinE (evenSpace D) V v (gradient v) := by
  obtain ⟨⟨L, hL⟩, hc, hsu⟩ := fold_lipDir hs hv
  obtain ⟨f, h1, h2, ⟨R, h3⟩, h4, h5⟩ := exists_moll_even hs hL hc hsu fun z => by rw [fold_star]
  have h6 : ∀ z ∈ points V, v (fold z) = v z := fun z hz => by
    rw [hV] at hz; rw [fold_eq (le_of_lt hz.2)]
  exact (finE_of_lim (W := evenSpace D) hL hc h1 h2 h3 h4 h5).congr h6
    (Filter.eventually_of_mem (self_mem_ae_restrict (measurableSet_points V)) (gradient_congr_on h6))

/-! ## `(h, u)_∇` for all functions of finite energy -/

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {SD : Submodule ℝ (Test D)} {C : LinearMap.BilinForm ℝ (Test D)}

theorem dir_lip_whole (B : Base D SD C) {h : Ω → Fld D} (H : CG SD P h)
    (hq : ∀ φ ∈ SD, ∫ ω, h ω φ ^ 2 ∂P = C φ φ) {u : ℂ → ℝ} {G : ℂ → ℂ} (hu : FinE (lipDir D) D u G) :
    ∃ X, IsDir SD P h u X ∧ ∫ ω, X ω ^ 2 ∂P = gradE D G :=
  dir_of_finE H (nice_lip D D) (fun _ hv => dir_of_finE H (nice_zero D D)
    (fun _ hf => dir_whole B H hq hf) (lip_finE hv)) hu

theorem dir_lip_half (B : Base D SD C) (hs : MapsTo star (points D) (points D))
    (hV : points V = points D ∩ {z | 0 < z.im}) (hne : (points V).Nonempty)
    {S : Submodule ℝ (Test V)} (hS : neutral V ≤ S) (hSe : ∀ φ ∈ S, evenTest D φ ∈ SD)
    {h : Ω → Fld V} (H : CG S P h)
    (hq : ∀ φ ∈ S, ∫ ω, h ω φ ^ 2 ∂P = C (evenTest D φ) (evenTest D φ)) {u : ℂ → ℝ} {G : ℂ → ℂ}
    (hu : FinE (lipDir D) V u G) : ∃ X, IsDir S P h u X ∧ ∫ ω, X ω ^ 2 ∂P = gradE V G :=
  dir_of_finE H (nice_lip D V) (fun _ hv => dir_of_finE H (nice_even D V)
    (fun _ hf => dir_half B hs hV hne hS hSe H hq hf) (lip_finE_half hs hV hv)) hu

end MoT.S03F4
