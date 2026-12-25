import MoT.S03F4L

/-!
# F4, part M: bounded functions, translations; `(h, u)_∇` for all functions of finite energy
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03F4

open MoT.S03F1 MoT.S03F2

variable {U : Window}

/-! ## Bounded functions -/

theorem abs_arctan_le (x : ℝ) : |Real.arctan x| ≤ |x| := by
  have h : LipschitzWith 1 Real.arctan := by
    refine lipschitzWith_of_nnnorm_deriv_le Real.differentiable_arctan fun x => ?_
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.deriv_arctan, Real.norm_of_nonneg (by positivity),
      NNReal.coe_one, div_le_one (by positivity)]
    nlinarith [sq_nonneg x]
  have h1 := h.dist_le_mul x 0
  rwa [Real.arctan_zero, dist_zero_right, dist_zero_right, NNReal.coe_one, one_mul] at h1

/-- `M arctan (x / M)`, `M = n + 1`. -/
def bdd (n : ℕ) (x : ℝ) : ℝ := ((n : ℝ) + 1) * Real.arctan (x / ((n : ℝ) + 1))

theorem bdd_deriv (n : ℕ) (x : ℝ) : HasDerivAt (bdd n) (1 / (1 + (x / ((n : ℝ) + 1)) ^ 2)) x := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have h := (((hasDerivAt_id x).div_const ((n : ℝ) + 1)).arctan).const_mul ((n : ℝ) + 1)
  refine h.congr_deriv ?_
  simp only [id]
  field_simp

theorem quot_lim (x : ℝ) : Tendsto (fun n : ℕ => x / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul x
  rw [mul_zero] at this
  exact this.congr fun n => by ring

theorem bdd_lim (x : ℝ) : Tendsto (fun n => bdd n x) atTop (𝓝 x) := by
  have h1 := Real.hasDerivAt_arctan 0
  rw [hasDerivAt_iff_isLittleO_nhds_zero] at h1
  by_cases hx : x = 0
  · subst hx; simp [bdd]
  have h2 : Tendsto (fun n : ℕ => x / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨quot_lim x, Eventually.of_forall fun n => div_ne_zero hx (by positivity)⟩
  have h3 := (hasDerivAt_iff_tendsto_slope.1 (Real.hasDerivAt_arctan 0)).comp h2
  have h4 := h3.const_mul x
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, div_one, mul_one] at h4
  refine h4.congr fun n => ?_
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  simp only [Function.comp, slope_def_field, Real.arctan_zero, sub_zero, bdd]
  field_simp

theorem bdd_le (n : ℕ) (x : ℝ) : |bdd n x| ≤ |x| := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  unfold bdd
  rw [abs_mul, abs_of_pos hn]
  refine (mul_le_mul_of_nonneg_left (abs_arctan_le _) hn.le).trans (le_of_eq ?_)
  rw [abs_div, abs_of_pos hn]
  field_simp

theorem gradient_bdd (n : ℕ) {v : ℂ → ℝ} {z : ℂ} (hv : DifferentiableAt ℝ v z) :
    gradient (fun z => bdd n (v z)) z = (1 / (1 + (v z / ((n : ℝ) + 1)) ^ 2)) • gradient v z := by
  unfold gradient
  have h := (bdd_deriv n (v z)).comp_hasFDerivAt z hv.hasFDerivAt
  rw [show fderiv ℝ (fun z => bdd n (v z)) z = _ from h.fderiv]
  exact LinearIsometryEquiv.map_smul _ _

theorem finE_A {v : ℂ → ℝ} (hA : v ∈ ClA U) : FinE (ClB U) U v (gradient v) := by
  have hF := clA_free hA
  have hc : ContDiff ℝ 1 Real.arctan := Real.contDiff_arctan
  have hbc : ∀ n, ContDiff ℝ 1 (bdd n) := fun n =>
    contDiff_const.mul (hc.comp (contDiff_id.div_const _))
  have hk : ∀ (n : ℕ) (x : ℝ), 0 ≤ 1 / (1 + (x / ((n : ℝ) + 1)) ^ 2) ∧
      1 / (1 + (x / ((n : ℝ) + 1)) ^ 2) ≤ 1 := fun n x =>
    ⟨by positivity, by rw [div_le_one (by positivity)]; nlinarith [sq_nonneg (x / ((n : ℝ) + 1))]⟩
  have hg : ∀ n, ∀ᵐ z ∂(volume.restrict (points U)), gradient (fun z => bdd n (v z)) z =
      (1 / (1 + (v z / ((n : ℝ) + 1)) ^ 2)) • gradient v z := fun n =>
    Filter.eventually_of_mem (self_mem_ae_restrict (measurableSet_points U)) fun z hz =>
      gradient_bdd n (free_diff hF.1 hz)
  refine ⟨(nice_free U).loc hF, hF.2, fun n z => bdd n (v z), fun n => ⟨⟨?_, ?_⟩, ?_⟩, ?_,
    fun φ => ?_⟩
  · obtain ⟨W, h1, h2, h3⟩ := hA.1
    exact ⟨W, h1, h2, (hbc n).comp_contDiffOn h3⟩
  · refine hF.2.mono (measurable_gradient _).aestronglyMeasurable ?_
    filter_upwards [hg n] with z hz
    rw [hz, norm_smul, Real.norm_of_nonneg (hk n _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hk n _).2
  · refine ⟨((n : ℝ) + 1) * (π / 2), fun z => ?_⟩
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    unfold bdd
    rw [abs_mul, abs_of_pos hn]
    refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) hn.le
    · linarith [Real.neg_pi_div_two_lt_arctan (v z / ((n : ℝ) + 1))]
    · exact (Real.arctan_lt_pi_div_two _).le
  · refine lp_dom hF.2 (fun n => ((measurable_gradient _).sub
      (measurable_gradient _)).aestronglyMeasurable) (fun n => ?_) ?_
    · filter_upwards [hg n] with z hz
      rw [hz]
      nth_rewrite 2 [← one_smul ℝ (gradient v z)]
      rw [← sub_smul, norm_smul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [(hk n (v z)).1], by linarith [(hk n (v z)).2]⟩
    · filter_upwards [ae_all_iff.2 hg] with z hz
      simp only [hz]
      have h1 : Tendsto (fun n : ℕ => 1 / (1 + (v z / ((n : ℝ) + 1)) ^ 2)) atTop (𝓝 1) := by
        have h2 := (((quot_lim (v z)).pow 2).const_add 1).inv₀ (by norm_num)
        simpa using h2
      simpa using (h1.smul_const (gradient v z)).sub_const (gradient v z)
  · exact test_dom (B := v) (fun n => (hbc n).continuous.comp_continuousOn hF.1.continuousOn)
      φ (integrable_mul_test ((nice_free U).loc hF) φ) (fun n z _ => bdd_le n _)
      fun z _ => bdd_lim _

/-! ## Translations -/

/-- Translation is continuous in `L²`. -/
theorem lp_translate {G : ℂ → ℂ} (hG : MemLp G 2 volume) {a : ℕ → ℂ} (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun z => G (z + a n) - G z) 2 volume) atTop (𝓝 0) := by
  let g : ℂ → C(ℂ, ℂ) := fun b => ⟨fun z => z + b, by fun_prop⟩
  have hg : ∀ b, MeasurePreserving (g b) volume volume := fun b => measurePreserving_add_right volume b
  have hgc : Continuous g := ContinuousMap.continuous_of_continuous_uncurry _ (by
    show Continuous fun p : ℂ × ℂ => p.2 + p.1
    fun_prop)
  have h1 := Filter.Tendsto.compMeasurePreservingLp (l := atTop) (f := fun _ : ℕ => hG.toLp G)
    (tendsto_const_nhds (x := hG.toLp G)) ((hgc.tendsto 0).comp ha) (fun n => hg (a n)) (hg 0)
    ENNReal.ofNat_ne_top
  have h2 : Lp.compMeasurePreserving (g 0) (hg 0) (hG.toLp G) = hG.toLp G := by
    rw [Lp.toLp_compMeasurePreserving hG (hg 0)]
    refine (MemLp.toLp_eq_toLp_iff _ _).2 (Eventually.of_forall fun z => ?_)
    show G (z + 0) = G z
    rw [add_zero]
  rw [h2, Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at h1
  refine h1.congr fun n => eLpNorm_congr_ae ?_
  have h3 : Lp.compMeasurePreserving (g (a n)) (hg (a n)) (hG.toLp G) =
      (hG.comp_measurePreserving (hg (a n))).toLp _ := Lp.toLp_compMeasurePreserving hG (hg (a n))
  have h4 := (hG.comp_measurePreserving (hg (a n))).coeFn_toLp
  rw [← h3] at h4
  filter_upwards [h4, hG.coeFn_toLp] with z hz1 hz2
  show (Lp.compMeasurePreserving (g (a n)) (hg (a n)) (hG.toLp G) : ℂ → ℂ) z - (hG.toLp G) z = _
  rw [hz1, hz2]; rfl

/-- The closed domain moves into the open one under small translations upwards. -/
def Up (U : Window) : Prop := ∀ z ∈ closure (points U), ∀ t : ℝ, 0 < t → z + t * Complex.I ∈ points U

theorem up_top : Up ⊤ := fun _ _ _ _ => trivial

theorem up_half : Up hWin := by
  intro z hz t ht
  have h1 : 0 ≤ z.im := by
    have : closure (points hWin) ⊆ {z | 0 ≤ z.im} :=
      closure_minimal (fun w hw => le_of_lt (show 0 < w.im from hw))
        (isClosed_le continuous_const Complex.continuous_im)
    exact this hz
  show 0 < (z + t * Complex.I).im
  simp; linarith

theorem finE_free (hU : Up U) {v : ℂ → ℝ} (hF : v ∈ freeDir U) : FinE (ClA U) U v (gradient v) := by
  have hc := hF.1.continuousOn
  let a : ℕ → ℂ := fun n => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I
  have hpos : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have ha : Tendsto a atTop (𝓝 0) := by
    have h1 := (Complex.continuous_ofReal.tendsto 0).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have h2 := h1.mul_const Complex.I
    rw [Complex.ofReal_zero, zero_mul] at h2
    exact h2
  have hin : ∀ n, ∀ z ∈ closure (points U), z + a n ∈ points U := fun n z hz => hU z hz _ (hpos n)
  set G : ℂ → ℂ := (points U).indicator (gradient v) with hGd
  have hG : MemLp G 2 volume := (memLp_indicator_iff_restrict (measurableSet_points U)).2 hF.2
  have hgr : ∀ n, ∀ z ∈ points U, gradient (fun z => v (z + a n)) z = G (z + a n) := by
    intro n z hz
    rw [hGd, indicator_of_mem (hin n z (subset_closure hz))]
    unfold gradient
    rw [fderiv_comp_add_right]
  have hae : ∀ n, ∀ᵐ z ∂(volume.restrict (points U)), gradient (fun z => v (z + a n)) z = G (z + a n) :=
    fun n => Filter.eventually_of_mem (self_mem_ae_restrict (measurableSet_points U)) (hgr n)
  have hcn : ∀ n, ContinuousOn (fun z => v (z + a n)) (points U) := fun n =>
    hc.comp (by fun_prop) fun z hz => hin n z (subset_closure hz)
  refine ⟨(nice_free U).loc hF, hF.2, fun n z => v (z + a n), fun n => ⟨?_, ?_⟩, ?_, fun φ => ?_⟩
  · refine ⟨(fun z => z + a n) ⁻¹' points U, U.isOpen.preimage (by fun_prop), hin n, ?_⟩
    exact hF.1.comp (by fun_prop) fun z hz => hz
  · have h1 : MemLp (fun z => G (z + a n)) 2 volume :=
      hG.comp_measurePreserving (measurePreserving_add_right volume (a n))
    exact (h1.restrict _).ae_eq ((hae n).mono fun z hz => hz.symm)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (lp_translate hG ha)
      (fun _ => bot_le) fun n => ?_
    refine le_trans (le_of_eq (eLpNorm_congr_ae ?_))
      (eLpNorm_mono_measure _ (Measure.restrict_le_self (s := points U)))
    filter_upwards [hae n, self_mem_ae_restrict (measurableSet_points U)] with z hz hzU
    rw [hz, show gradient v z = G z from (indicator_of_mem hzU _).symm]
  · let K : Set ℂ := (fun p : ℂ × ℝ => p.1 + p.2 * Complex.I) '' (tsupport φ ×ˢ Icc (0 : ℝ) 1)
    have hK : IsCompact K :=
      (φ.hasCompactSupport.isCompact.prod isCompact_Icc).image (by fun_prop)
    have hKU : K ⊆ points U := by
      rintro _ ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
      have hzU : z ∈ points U := φ.tsupport_subset hz
      rcases ht.1.eq_or_lt with h | h
      · show z + (t : ℂ) * Complex.I ∈ _
        have h : t = 0 := h.symm
        rw [h]; simpa using hzU
      · exact hU z (subset_closure hzU) t h
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hc.mono hKU)
    refine test_dom (B := fun _ => M) hcn φ ((integrable_test φ).const_mul M) (fun n z hz => ?_) fun z hz => ?_
    · refine (hM _ ⟨(z, 1 / ((n : ℝ) + 1)), ⟨hz, (hpos n).le, ?_⟩, rfl⟩).trans (le_abs_self M)
      rw [div_le_one (by positivity)]
      linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    · have hzU : z ∈ points U := φ.tsupport_subset hz
      have h1 := (hc.continuousAt (U.isOpen.mem_nhds hzU)).tendsto
      refine h1.comp ?_
      simpa using ha.const_add z

/-! ## All functions of finite energy -/

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {S : Submodule ℝ (Test U)} {h : Ω → Fld U}

theorem IsDir.congr {u v : ℂ → ℝ} {X : Ω → ℝ} (hX : IsDir S P h u X)
    (e : ∀ z ∈ points U, u z = v z) : IsDir S P h v X := by
  refine ⟨hX.meas, hX.lim, fun φ hφ => (hX.cov φ hφ).trans ?_⟩
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ points U
  · simp only [e z hz]
  · simp only [image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h), mul_zero]

theorem gradE_congr {u v : ℂ → ℝ} (e : ∀ z ∈ points U, u z = v z) :
    gradE U (gradient u) = gradE U (gradient v) := by
  unfold gradE
  congr 1
  refine setIntegral_congr_fun (measurableSet_points U) fun z hz => ?_
  show ‖gradient u z‖ ^ 2 = ‖gradient v z‖ ^ 2
  rw [gradient_congr_on e z hz]

/-- From Lipschitz functions with compact support to all functions of finite energy. -/
theorem dir_free (H : CG S P h) (hU : Up U)
    (hd : ∀ u ∈ lipDir ⊤, ∃ X, IsDir S P h u X ∧ ∫ ω, X ω ^ 2 ∂P = gradE U (gradient u))
    {u : ℂ → ℝ} {G : ℂ → ℂ} (hu : FinE (freeDir U) U u G) :
    ∃ X, IsDir S P h u X ∧ ∫ ω, X ω ^ 2 ∂P = gradE U G := by
  have hK : ∀ v ∈ ClK U, ∃ X, IsDir S P h v X ∧ ∫ ω, X ω ^ 2 ∂P = gradE U (gradient v) := by
    intro v hv
    obtain ⟨w, hw, e⟩ := clK_lip hv
    obtain ⟨X, h1, h2⟩ := hd w hw
    exact ⟨X, h1.congr e, h2.trans (gradE_congr e)⟩
  exact dir_of_finE H (nice_free U) (fun _ hv => dir_of_finE H (nice_A U) (fun _ hv =>
    dir_of_finE H (nice_B U) (fun _ hv => dir_of_finE H (nice_K U) hK (finE_B hv)) (finE_A hv))
    (finE_free hU hv)) hu

end MoT.S03F4
