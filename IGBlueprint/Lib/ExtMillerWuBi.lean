import IGBlueprint.Lib.ExtMillerWuPk

/-!
# Miller–Wu, intersection dimension: the boundary chart as a bi-Lipschitz map of the line
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open InteractingSLE InteractingSLE.Sec5.Aux61TwoS
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

/-- A map with increments between two multiples of the increments of the argument. -/
def BiL (c C : ℝ) (g : ℝ → ℝ) : Prop := ∀ s t, s ≤ t → c * (t - s) ≤ g t - g s ∧ g t - g s ≤ C * (t - s)

theorem BiL.strictMono {c C : ℝ} {g : ℝ → ℝ} (h : BiL c C g) (hc : 0 < c) : StrictMono g := fun s t hst => by
  have h1 := (h s t hst.le).1
  have := mul_pos hc (sub_pos.2 hst)
  linarith

theorem BiL.continuous {c C : ℝ} {g : ℝ → ℝ} (h : BiL c C g) (hc : 0 < c) : Continuous g := by
  have hC : 0 ≤ C := by
    have := h 0 1 zero_le_one
    linarith
  refine (LipschitzWith.of_dist_le_mul (K := C.toNNReal) fun s t => ?_).continuous
  rw [Real.coe_toNNReal _ hC, Real.dist_eq, Real.dist_eq]
  rcases le_total s t with hst | hst
  · have h1 := h s t hst
    have h2 := mul_nonneg hc.le (sub_nonneg.2 hst)
    rw [abs_sub_comm, abs_sub_comm s t, abs_of_nonneg (h2.trans h1.1), abs_of_nonneg (sub_nonneg.2 hst)]
    exact h1.2
  · have h1 := h t s hst
    have h2 := mul_nonneg hc.le (sub_nonneg.2 hst)
    rw [abs_of_nonneg (h2.trans h1.1), abs_of_nonneg (sub_nonneg.2 hst)]
    exact h1.2

theorem BiL.surjective {c C : ℝ} {g : ℝ → ℝ} (h : BiL c C g) (hc : 0 < c) : Function.Surjective g := by
  refine (h.continuous hc).surjective ?_ ?_
  · refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_left _ (g 0) (tendsto_id.const_mul_atTop hc))
    filter_upwards [eventually_ge_atTop 0] with t ht
    have := (h 0 t ht).1
    simp only [id]; linarith
  · refine tendsto_atBot_mono' _ ?_ (tendsto_atBot_add_const_left _ (g 0) (tendsto_id.const_mul_atBot hc))
    filter_upwards [eventually_le_atBot 0] with t ht
    have := (h t 0 ht).1
    simp only [id]; linarith

/-- Extension from an interval. -/
theorem exists_bil {a b c C : ℝ} (hab : a ≤ b) {g₀ : ℝ → ℝ}
    (h : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → c * (t - s) ≤ g₀ t - g₀ s ∧ g₀ t - g₀ s ≤ C * (t - s)) :
    ∃ g, BiL (min c 1) (max C 1) g ∧ ∀ t ∈ Icc a b, g t = g₀ t := by
  set p : ℝ → ℝ := fun t => max a (min b t) with hp
  have hpm : ∀ t, p t ∈ Icc a b := fun t => ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hpe : ∀ t ∈ Icc a b, p t = t := fun t ht => by simp only [hp]; rw [min_eq_right ht.2, max_eq_right ht.1]
  have hpq : ∀ s t, s ≤ t → p s ≤ p t ∧ p t - p s ≤ t - s := fun s t hst => by
    constructor
    · exact max_le_max le_rfl (min_le_min le_rfl hst)
    · simp only [hp]
      rcases max_cases a (min b t) with h1 | h1 <;> rcases max_cases a (min b s) with h2 | h2 <;>
        rcases min_cases b t with h3 | h3 <;> rcases min_cases b s with h4 | h4 <;> linarith [h1.1, h2.1, h3.1, h4.1]
  refine ⟨fun t => g₀ (p t) + (t - p t), fun s t hst => ?_, fun t ht => ?_⟩
  · obtain ⟨h1, h2⟩ := hpq s t hst
    obtain ⟨h3, h4⟩ := h _ (hpm s) _ (hpm t) h1
    have m1 := min_le_left c 1
    have m2 := min_le_right c 1
    have m3 := le_max_left C 1
    have m4 := le_max_right C 1
    constructor <;> nlinarith
  · simp only [hpe t ht, sub_self, add_zero]

/-- **The boundary values of a positive reflection.** -/
theorem exists_bil_of_reflect {Ξ G : ℂ → ℂ} {x δ : ℝ} (h : IsPosReflect Ξ G x δ) :
    ∃ g c C, 0 < c ∧ 0 < C ∧ BiL c C g ∧ ∀ t ∈ Icc (x - δ / 2) (x + δ / 2), (t : ℂ) ∈ ball (x : ℂ) δ ∧ G t = (g t : ℂ) := by
  have hδ := h.pos
  have hmem : ∀ t ∈ Icc (x - δ / 2) (x + δ / 2), (t : ℂ) ∈ ball (x : ℂ) δ := fun t ht => by
    rw [mem_ball, Complex.dist_of_im_eq (by simp)]
    simp only [Complex.ofReal_re, Real.dist_eq]
    rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]
  have hd : ∀ t ∈ Icc (x - δ / 2) (x + δ / 2), HasDerivAt (fun s : ℝ => (G s).re) (deriv G t).re t := fun t ht =>
    ((h.diff.differentiableAt (isOpen_ball.mem_nhds (hmem t ht))).hasDerivAt).real_of_complex
  have hc : ContinuousOn (fun t : ℝ => (deriv G t).re) (Icc (x - δ / 2) (x + δ / 2)) := by
    refine Complex.continuous_re.comp_continuousOn ?_
    exact ((h.diff.deriv isOpen_ball).continuousOn).comp Complex.continuous_ofReal.continuousOn hmem
  have hne : (Icc (x - δ / 2) (x + δ / 2)).Nonempty := nonempty_Icc.2 (by linarith)
  obtain ⟨t₁, ht₁, hmin⟩ := isCompact_Icc.exists_isMinOn hne hc
  obtain ⟨t₂, ht₂, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hc
  have hcont : ContinuousOn (fun s : ℝ => (G s).re) (Icc (x - δ / 2) (x + δ / 2)) := fun t ht =>
    (hd t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (fun s : ℝ => (G s).re) (interior (Icc (x - δ / 2) (x + δ / 2))) := fun t ht =>
    (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
  obtain ⟨g, hg, hge⟩ := exists_bil (a := x - δ / 2) (b := x + δ / 2) (c := (deriv G t₁).re) (C := (deriv G t₂).re) (by linarith)
    (g₀ := fun s : ℝ => (G s).re) fun s hs t ht hst =>
      ⟨(convex_Icc _ _).mul_sub_le_image_sub_of_le_deriv hcont hdiff
        (fun q hq => by rw [(hd q (interior_subset hq)).deriv]; exact hmin (interior_subset hq)) s hs t ht hst,
      (convex_Icc _ _).image_sub_le_mul_sub_of_deriv_le hcont hdiff
        (fun q hq => by rw [(hd q (interior_subset hq)).deriv]; exact hmax (interior_subset hq)) s hs t ht hst⟩
  refine ⟨g, _, _, lt_min (h.deriv_pos (hmem t₁ ht₁)).2 one_pos, lt_max_of_lt_right one_pos, hg, fun t ht => ⟨hmem t ht, ?_⟩⟩
  rw [hge t ht]
  exact Complex.ext (by simp) (by simp [h.im_eq_zero (hmem t ht)])

end IGBlueprint.Lib.ExtMillerWu
