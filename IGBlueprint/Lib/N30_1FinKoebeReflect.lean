import IGBlueprint.Lib.N30_1FinKoebeReflectGlue

/-!
# Schwarz reflection in a circle (`GoalReflect`)

The map `u` outside the unit circle and its reflection `c + r² / conj (u (1 / conj ζ) - c)` inside are
glued by `refl_glue`. The circle goes to the circle of radius `r`, the inside to the inside, the
outside to the outside; on the circle injectivity follows from the open mapping theorem.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N30_1FinKoebe

/-- Reflection in the circle with centre `c` and radius `r`. -/
def reflC (c : ℂ) (r : ℝ) (w : ℂ) : ℂ := c + r ^ 2 / starRingEnd ℂ (w - c)

theorem reflC_sub_norm {c : ℂ} {r : ℝ} (w : ℂ) : ‖reflC c r w - c‖ = r ^ 2 / ‖w - c‖ := by
  rw [reflC, add_sub_cancel_left, norm_div, Complex.norm_conj, norm_pow, norm_real,
    Real.norm_eq_abs, sq_abs]

theorem reflC_inj {c : ℂ} {r : ℝ} (hr : 0 < r) {w z : ℂ} (h : reflC c r w = reflC c r z)
    (hw : w - c ≠ 0) (hz : z - c ≠ 0) : w = z := by
  have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  have h1 := add_left_cancel h
  rw [div_eq_div_iff ((map_ne_zero _).2 hw) ((map_ne_zero _).2 hz)] at h1
  have h2 := (starRingEnd ℂ).injective (mul_left_cancel₀ (pow_ne_zero 2 hr') h1)
  exact (sub_left_inj.1 h2).symm

theorem reflC_dist {c : ℂ} {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : r < ‖w - c‖) :
    ‖reflC c r w - w‖ ≤ 2 * (‖w - c‖ - r) := by
  have h0 : 0 < ‖w - c‖ := hr.trans hw
  have h1 : starRingEnd ℂ (w - c) ≠ 0 := (map_ne_zero _).2 (norm_pos_iff.1 h0)
  have h2 : reflC c r w - w = ((r ^ 2 - ‖w - c‖ ^ 2 : ℝ) : ℂ) / starRingEnd ℂ (w - c) := by
    rw [eq_div_iff h1, reflC]
    push_cast
    rw [← mul_conj']
    field_simp
    ring
  rw [h2, norm_div, Complex.norm_conj, norm_real, Real.norm_eq_abs, abs_of_neg (by nlinarith),
    div_le_iff₀ h0]
  nlinarith

theorem refl_inv_mem {q : ℝ} (hq : 0 < q) {ζ : ℂ} (h : ζ ∈ Ann q⁻¹ 1) :
    (starRingEnd ℂ ζ)⁻¹ ∈ Ann 1 q := by
  have h0 : 0 < ‖ζ‖ := (inv_pos.2 hq).trans h.1
  refine ⟨?_, ?_⟩ <;> rw [norm_inv, Complex.norm_conj]
  · exact (one_lt_inv₀ h0).2 h.2
  · exact inv_lt_of_inv_lt₀ hq h.1

theorem refl_inv_mem' {q : ℝ} {ζ : ℂ} (h : ζ ∈ Ann 1 q) :
    (starRingEnd ℂ ζ)⁻¹ ∈ Ann q⁻¹ 1 := by
  have h0 : 0 < ‖ζ‖ := zero_lt_one.trans h.1
  refine ⟨?_, ?_⟩ <;> rw [norm_inv, Complex.norm_conj]
  · exact inv_strictAnti₀ h0 h.2
  · exact inv_lt_one_of_one_lt₀ h.1

theorem refl_inv_inv (ζ : ℂ) : (starRingEnd ℂ (starRingEnd ℂ ζ)⁻¹)⁻¹ = ζ := by simp

/-- The reflected map is holomorphic. -/
theorem refl_inner_diff {q r : ℝ} {u : ℂ → ℂ} {c : ℂ} (hq : 0 < q)
    (hu : DifferentiableOn ℂ u (Ann 1 q)) (h0 : ∀ ζ ∈ Ann 1 q, u ζ - c ≠ 0) :
    DifferentiableOn ℂ (fun ζ => reflC c r (u (starRingEnd ℂ ζ)⁻¹)) (Ann q⁻¹ 1) := by
  intro ζ hζ
  refine DifferentiableAt.differentiableWithinAt ?_
  have hz : ζ ≠ 0 := norm_pos_iff.1 ((inv_pos.2 hq).trans hζ.1)
  have hm := refl_inv_mem hq hζ
  have h1 : DifferentiableAt ℂ (fun z => u z⁻¹ - c) (starRingEnd ℂ ζ) :=
    ((hu.differentiableAt ((isOpen_ann 1 q).mem_nhds hm)).comp _
      (differentiableAt_inv ((map_ne_zero _).2 hz))).sub_const c
  have h2 := h1.conj_conj
  rw [conj_conj] at h2
  exact ((differentiableAt_const ((r : ℂ) ^ 2)).div h2 ((map_ne_zero _).2 (h0 _ hm))).const_add c

/-- A point of the unit circle is a limit of points outside and of points inside. -/
theorem refl_frequently {ζ : ℂ} (h : ‖ζ‖ = 1) :
    (∃ᶠ z in 𝓝 ζ, 1 < ‖z‖) ∧ ∃ᶠ z in 𝓝 ζ, ‖z‖ < 1 := by
  have hc : Tendsto (fun t : ℝ => (t : ℂ) * ζ) (𝓝 1) (𝓝 ζ) := by
    have : ContinuousAt (fun t : ℝ => (t : ℂ) * ζ) 1 := by fun_prop
    simpa [ContinuousAt] using this
  have hn : ∀ t : ℝ, 0 < t → ‖(t : ℂ) * ζ‖ = t := fun t ht => by
    rw [norm_mul, h, mul_one, norm_real, Real.norm_of_nonneg ht.le]
  constructor
  · refine (hc.mono_left (nhdsWithin_le_nhds (s := Ioi 1))).frequently (Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hn t (zero_lt_one.trans ht)]
    exact ht
  · refine (hc.mono_left (nhdsWithin_le_nhds (s := Iio 1))).frequently (Eventually.frequently ?_)
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    rw [hn t ht.1]
    exact ht.2

theorem goalReflect : GoalReflect := by
  intro q u c r hq hr hu hi hout hlim
  have hq0 : 0 < q := by linarith
  have hne : ∀ ζ ∈ Ann 1 q, u ζ - c ≠ 0 := fun ζ hζ =>
    norm_pos_iff.1 (hr.trans (hout ζ hζ))
  -- shrink the collars into the annulus
  have hlim' : ∀ ε > 0, ∃ s > 1, s ≤ q ∧ ∀ ζ ∈ Ann 1 s, ‖u ζ - c‖ < r + ε := by
    intro ε hε
    obtain ⟨s, hs, h⟩ := hlim ε hε
    exact ⟨min s q, lt_min hs hq, min_le_right _ _, fun ζ hζ =>
      h ζ ⟨hζ.1, hζ.2.trans_le (min_le_left _ _)⟩⟩
  obtain ⟨v, hv, hvu, hvh⟩ := refl_glue hq hu (refl_inner_diff (r := r) hq0 hu hne)
    (by
      obtain ⟨s, hs, _, h⟩ := hlim' 1 one_pos
      refine ⟨s, hs, r + 1 + ‖c‖, fun ζ hζ => ?_⟩
      calc ‖u ζ‖ = ‖(u ζ - c) + c‖ := by rw [sub_add_cancel]
        _ ≤ ‖u ζ - c‖ + ‖c‖ := norm_add_le _ _
        _ ≤ _ := by linarith [h ζ hζ])
    (by
      intro ε hε
      obtain ⟨s, hs, hsq, h⟩ := hlim' (ε / 2) (half_pos hε)
      refine ⟨s, hs, fun ζ hζ => ?_⟩
      simp only [refl_inv_inv]
      exact (reflC_dist hr (hout ζ ⟨hζ.1, hζ.2.trans_le hsq⟩)).trans (by linarith [h ζ hζ]))
  have hvr : ∀ ζ ∈ Ann 1 q, v (starRingEnd ℂ ζ)⁻¹ = reflC c r (u ζ) := fun ζ hζ => by
    rw [hvh (refl_inv_mem' hζ)]; simp only [refl_inv_inv]
  refine ⟨v, hv, ?_, hvu, hvr⟩
  have hUo := isOpen_ann q⁻¹ q
  have hsub1 : ∀ ζ ∈ Ann q⁻¹ q, 1 < ‖ζ‖ → ζ ∈ Ann 1 q := fun ζ h h' => ⟨h', h.2⟩
  have hsub2 : ∀ ζ ∈ Ann q⁻¹ q, ‖ζ‖ < 1 → ζ ∈ Ann q⁻¹ 1 := fun ζ h h' => ⟨h.1, h'⟩
  -- the three regions go to the three regions
  have ho : ∀ ζ ∈ Ann q⁻¹ q, 1 < ‖ζ‖ → r < ‖v ζ - c‖ := fun ζ h h' => by
    rw [hvu (hsub1 ζ h h')]; exact hout ζ (hsub1 ζ h h')
  have hin : ∀ ζ ∈ Ann q⁻¹ q, ‖ζ‖ < 1 → ‖v ζ - c‖ < r := fun ζ h h' => by
    have hm := hout _ (refl_inv_mem hq0 (hsub2 ζ h h'))
    rw [hvh (hsub2 ζ h h'), reflC_sub_norm, div_lt_iff₀ (hr.trans hm), sq]
    exact mul_lt_mul_of_pos_left hm hr
  have hcont : ∀ ζ ∈ Ann q⁻¹ q, ContinuousAt v ζ := fun ζ hζ =>
    (hv.differentiableAt (hUo.mem_nhds hζ)).continuousAt
  have hon : ∀ ζ ∈ Ann q⁻¹ q, ‖ζ‖ = 1 → ‖v ζ - c‖ = r := by
    intro ζ hζ h
    have hc : ContinuousAt (fun z => ‖v z - c‖) ζ := ((hcont ζ hζ).sub continuousAt_const).norm
    refine le_antisymm (le_of_not_gt fun hlt => ?_) (le_of_not_gt fun hlt => ?_)
    · obtain ⟨z, h1, h2, h3⟩ := ((refl_frequently h).2.and_eventually
        ((hc.eventually (lt_mem_nhds hlt)).and (hUo.mem_nhds hζ))).exists
      exact lt_asymm h2 (hin z h3 h1)
    · obtain ⟨z, h1, h2, h3⟩ := ((refl_frequently h).1.and_eventually
        ((hc.eventually (gt_mem_nhds hlt)).and (hUo.mem_nhds hζ))).exists
      exact lt_asymm h2 (ho z h3 h1)
  intro x hx y hy hxy
  have hxy' : ‖v x - c‖ = ‖v y - c‖ := by rw [hxy]
  rcases lt_trichotomy ‖x‖ 1 with h1 | h1 | h1 <;> rcases lt_trichotomy ‖y‖ 1 with h2 | h2 | h2
  · -- both inside
    have m1 := refl_inv_mem hq0 (hsub2 x hx h1)
    have m2 := refl_inv_mem hq0 (hsub2 y hy h2)
    rw [hvh (hsub2 x hx h1), hvh (hsub2 y hy h2)] at hxy
    have := hi m1 m2 (reflC_inj hr hxy (hne _ m1) (hne _ m2))
    exact (starRingEnd ℂ).injective (inv_injective this)
  · linarith [hin x hx h1, hon y hy h2]
  · linarith [hin x hx h1, ho y hy h2]
  · linarith [hon x hx h1, hin y hy h2]
  · -- both on the circle
    by_contra hne'
    obtain ⟨A, B, hA, hB, hxA, hyB, hAB⟩ := t2_separation hne'
    have hanal : AnalyticAt ℂ v y := hv.analyticAt (hUo.mem_nhds hy)
    have hopen : 𝓝 (v y) ≤ map v (𝓝 y) := by
      refine hanal.eventually_constant_or_nhds_le_map_nhds.resolve_left fun hconst => ?_
      obtain ⟨z, h3, h4, h5⟩ := ((refl_frequently h2).1.and_eventually
        (hconst.and (hUo.mem_nhds hy))).exists
      have := ho z h5 h3
      rw [h4, hon y hy h2] at this
      exact lt_irrefl _ this
    have hVn : v '' (B ∩ Ann q⁻¹ q) ∈ 𝓝 (v x) := by
      rw [hxy]
      exact hopen (image_mem_map (inter_mem (hB.mem_nhds hyB) (hUo.mem_nhds hy)))
    obtain ⟨z, h3, ⟨z', ⟨hz'B, hz'm⟩, hz'⟩, h5, h6⟩ := ((refl_frequently h1).1.and_eventually
      (((hcont x hx).eventually hVn).and (Filter.Eventually.and (hA.mem_nhds hxA)
        (hUo.mem_nhds hx)))).exists
    have h7 : 1 < ‖z'‖ := by
      by_contra h8
      have h9 := ho z h6 h3
      rw [← hz'] at h9
      rcases (not_lt.1 h8).lt_or_eq with h | h
      · exact lt_asymm h9 (hin z' hz'm h)
      · exact absurd (hon z' hz'm h) h9.ne'
    have h10 : z' = z := hi (hsub1 z' hz'm h7) (hsub1 z h6 h3) (by
      rw [← hvu (hsub1 z' hz'm h7), ← hvu (hsub1 z h6 h3), hz'])
    exact disjoint_left.1 hAB h5 (h10 ▸ hz'B)
  · linarith [hon x hx h1, ho y hy h2]
  · linarith [ho x hx h1, hin y hy h2]
  · linarith [ho x hx h1, hon y hy h2]
  · have m1 := hsub1 x hx h1
    have m2 := hsub1 y hy h2
    exact hi m1 m2 (by rw [← hvu m1, ← hvu m2, hxy])

end IGBlueprint.Lib.N30_1FinKoebe
