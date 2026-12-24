import IGBlueprint.Lib.N11_2FinBoxA
import IGBlueprint.Lib.N17_2Close
import IGBlueprint.Lib.N5_2FinL
import IGBlueprint.Lib.N11_1WidDefs

/-!
# Node 11.2: one gate around a real point is a valid partition

The gate `gt c ρ` is the half-annulus of radii `ρ exp (-4 π)`, `ρ exp (4 π)` around the real point `c`; its longitudinal coordinate
increases towards `c`. With the core of `N11_2FinBoxA` it is a valid `Partition 1` for a word without marks in the annulus.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex

namespace IGBlueprint.Lib.N11_2FinBox

open IGBlueprint IGBlueprint.Lib.N11_2FinDefs

/-- The coordinate of the gate around its center. -/
def gq (ρ : ℝ) (z : ℂ) : ℂ := -(ρ * exp (-(Real.pi * z)))
def gc (c ρ : ℝ) (z : ℂ) : ℂ := c + gq ρ z
def gt (c ρ : ℝ) : Gate := fun z => pt (gc c ρ z)

variable {c ρ : ℝ}

theorem gc_sub (z : ℂ) : gc c ρ z - c = gq ρ z := by unfold gc; ring

theorem norm_gq (hρ : 0 < ρ) (z : ℂ) : ‖gq ρ z‖ = ρ * Real.exp (-(Real.pi * z.re)) := by
  rw [gq, norm_neg, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hρ, norm_exp]
  congr 2
  simp

theorem im_gq (z : ℂ) : (gq ρ z).im = ρ * Real.exp (-(Real.pi * z.re)) * Real.sin (Real.pi * z.im) := by
  rw [gq, neg_im, im_ofReal_mul, exp_im]
  simp only [neg_re, neg_im, re_ofReal_mul, im_ofReal_mul, Real.sin_neg]
  ring

theorem re_gq (z : ℂ) : (gq ρ z).re = -(ρ * Real.exp (-(Real.pi * z.re)) * Real.cos (Real.pi * z.im)) := by
  rw [gq, neg_re, re_ofReal_mul, exp_re]
  simp only [neg_re, neg_im, re_ofReal_mul, im_ofReal_mul, Real.cos_neg]
  ring

theorem im_gc (z : ℂ) : (gc c ρ z).im = (gq ρ z).im := by rw [gc, add_im, ofReal_im, zero_add]

theorem radius {z : ℂ} (hz : |z.re| < 4) (hρ : 0 < ρ) :
    ρ * Real.exp (-(4 * Real.pi)) < ‖gq ρ z‖ ∧ ‖gq ρ z‖ < ρ * Real.exp (4 * Real.pi) := by
  have hπ := Real.pi_pos
  obtain ⟨h1, h2⟩ := abs_lt.1 hz
  rw [norm_gq hρ]
  constructor <;> refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 ?_) hρ <;> nlinarith

theorem inj_gq (hρ : 0 < ρ) : InjOn (gq ρ) withRails := by
  intro z hz z' hz' h
  have hπ := Real.pi_pos
  have h1 := congrArg norm h
  rw [norm_gq hρ, norm_gq hρ] at h1
  have h2 : z.re = z'.re := by
    have := Real.exp_injective (mul_left_cancel₀ hρ.ne' h1)
    exact mul_left_cancel₀ hπ.ne' (neg_injective this)
  have h3 := congrArg re h
  rw [re_gq, re_gq, h2] at h3
  have h4 : Real.cos (Real.pi * z.im) = Real.cos (Real.pi * z'.im) :=
    mul_left_cancel₀ (mul_pos hρ (Real.exp_pos _)).ne' (neg_injective h3)
  have hm : ∀ y ∈ Icc (0 : ℝ) 1, Real.pi * y ∈ Icc (0 : ℝ) Real.pi := fun y hy =>
    ⟨mul_nonneg hπ.le hy.1, by nlinarith [hy.2]⟩
  exact Complex.ext h2 (mul_left_cancel₀ hπ.ne' (Real.injOn_cos (hm _ hz.2) (hm _ hz'.2) h4))

theorem im_gq_pos (hρ : 0 < ρ) {z : ℂ} (hz : z ∈ rect) : 0 < (gq ρ z).im := by
  rw [im_gq]
  have hπ := Real.pi_pos
  exact mul_pos (mul_pos hρ (Real.exp_pos _)) (Real.sin_pos_of_pos_of_lt_pi (mul_pos hπ hz.2.1) (by nlinarith [hz.2.2]))

theorem im_gq_nonneg (hρ : 0 < ρ) {z : ℂ} (hz : z ∈ withRails) : 0 ≤ (gq ρ z).im := by
  rw [im_gq]
  have hπ := Real.pi_pos
  exact mul_nonneg (mul_pos hρ (Real.exp_pos _)).le
    (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hπ.le hz.2.1) (by nlinarith [hz.2.2]))

theorem im_rail {ρ : ℝ} {z : ℂ} (hz : z ∈ withRails \ rect) : (gq ρ z).im = 0 := by
  have h : z.im = 0 ∨ z.im = 1 := by
    by_contra hn
    push Not at hn
    exact hz.2 ⟨hz.1.1, hz.1.2.1.lt_of_ne (Ne.symm hn.1), hz.1.2.2.lt_of_ne hn.2⟩
  rw [im_gq]
  rcases h with h | h <;> simp [h]

theorem gc_circle {w : ℂ} (hw : 0 ≤ (w - c).im) (hn : ‖w - c‖ = ρ) : ∃ z ∈ transverse, gc c ρ z = w := by
  have hπ := Real.pi_pos
  set θ := (w - c).arg with hθ
  have h1 : 0 ≤ θ := Complex.arg_nonneg_iff.2 hw
  have h2 : θ ≤ Real.pi := Complex.arg_le_pi _
  refine ⟨((1 - θ / Real.pi : ℝ) : ℂ) * I, ⟨⟨by simp, ?_, ?_⟩, by simp⟩, ?_⟩
  · simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
    rw [sub_nonneg, div_le_one hπ]; exact h2
  · simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
    have := div_nonneg h1 hπ.le
    linarith
  · have h3 : -((Real.pi : ℂ) * (((1 - θ / Real.pi : ℝ) : ℂ) * I)) = -(Real.pi * I) + θ * I := by
      have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
      push_cast
      field_simp
      ring
    have h4 : (‖w - c‖ : ℂ) * exp (θ * I) = w - c := Complex.norm_mul_exp_arg_mul_I _
    unfold gc gq
    rw [h3, exp_add, exp_neg, exp_pi_mul_I, ← hn]
    linear_combination h4

def part1 (w : Word) (c ρ : ℝ) : Partition 1 := ⟨⟨w, id⟩, core c ρ, fun _ => gt c ρ⟩

theorem wall_eq (hρ : 0 < ρ) (w : Word) : (part1 w c ρ).wall = pt '' {z : ℂ | 0 ≤ z.im ∧ ‖z - c‖ = ρ} := by
  ext q
  constructor
  · intro hq
    obtain ⟨-, z, hz, rfl⟩ := mem_iUnion.1 hq
    refine ⟨gc c ρ z, ⟨?_, ?_⟩, rfl⟩
    · rw [im_gc]; exact im_gq_nonneg hρ hz.1
    · rw [gc_sub, norm_gq hρ, hz.2, mul_zero, neg_zero, Real.exp_zero, mul_one]
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
    obtain ⟨u, hu, rfl⟩ := gc_circle (w := z) (c := c) (by rw [sub_im, ofReal_im, sub_zero]; exact h1) h2
    exact mem_iUnion.2 ⟨0, u, hu, rfl⟩

theorem excluded_sub (hρ : 0 < ρ) (w : Word) :
    (part1 w c ρ).excluded ⊆ pt '' Metric.closedBall (c : ℂ) (ρ * Real.exp (4 * Real.pi)) := by
  intro q hq
  obtain ⟨-, z, hz, rfl⟩ := mem_iUnion.1 hq
  refine ⟨gc c ρ z, ?_, rfl⟩
  rw [mem_closedBall_iff_norm, gc_sub]
  exact (radius hz.1 hρ).2.le

theorem common_eq (hρ : 0 < ρ) (w : Word) : (part1 w c ρ).common = pt '' outo c ρ := (core_half hρ).image_eq

theorem comp_common (hρ : 0 < ρ) (w : Word) : IsComp (half \ (part1 w c ρ).wall) (part1 w c ρ).common := by
  rw [common_eq hρ, wall_eq hρ]
  have hR := isRegion_outo (c := c) hρ
  obtain ⟨z₀, hz₀⟩ := hR.2.1
  have hsub : pt '' outo c ρ ⊆ half \ pt '' {z : ℂ | 0 ≤ z.im ∧ ‖z - c‖ = ρ} := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨N17_2Chart.mem_half.2 hz.1, ?_⟩
    rintro ⟨u, hu, e⟩
    have : u = z := OnePoint.coe_injective e
    rw [this] at hu
    exact hz.2.ne' hu.2
  refine ⟨z₀, hsub hz₀, Subset.antisymm (hR.2.isPreconnected.subset_connectedComponentIn hz₀ hsub) ?_⟩
  have hin : IsOpen (pt '' {z : ℂ | 0 < z.im ∧ ‖z - c‖ < ρ}) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ ((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt (by fun_prop : Continuous fun z : ℂ => ‖z - c‖) continuous_const))
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hR.1 hin ?_ ?_
    ⟨z₀, mem_connectedComponentIn (hsub hz₀), hz₀⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨u, hu, e⟩
    have : u = z := OnePoint.coe_injective e
    rw [this] at hu
    exact lt_asymm hz.2 hu.2
  · intro q hq
    obtain ⟨h1, h2⟩ := connectedComponentIn_subset _ _ hq
    obtain ⟨z, hz, rfl⟩ := h1
    have hz' : 0 < z.im := hz
    rcases lt_trichotomy ‖z - c‖ ρ with h | h | h
    · exact Or.inr ⟨z, ⟨hz', h⟩, rfl⟩
    · exact absurd ⟨z, ⟨hz'.le, h⟩, rfl⟩ h2
    · exact Or.inl ⟨z, ⟨hz', h⟩, rfl⟩

/-- A rail point is a real point of the side `s` inside the open annulus. -/
theorem rail_point {s : Side} {t : ℝ} (hρ : 0 < ρ) (ht : ρ * Real.exp (4 * Real.pi) < t) {z : ℂ}
    (hz : z ∈ withRails \ rect) : ∃ x ∈ s.ray, gt (s.sign * t) ρ z = realPt x ∧
      ρ * Real.exp (-(4 * Real.pi)) < |(|x| - t)| ∧ |(|x| - t)| < ρ * Real.exp (4 * Real.pi) := by
  set y := (gq ρ z).re with hy
  have h1 : gq ρ z = (y : ℂ) := Complex.ext rfl (by rw [im_rail hz, ofReal_im])
  have h2 := radius (ρ := ρ) hz.1.1 hρ
  rw [h1, norm_real, Real.norm_eq_abs] at h2
  have hs : s.sign * s.sign = 1 := by cases s <;> norm_num [Side.sign]
  have h3 := (abs_lt.1 (h2.2.trans ht))
  have h4 : |s.sign * y| = |y| := by rw [abs_mul]; cases s <;> norm_num [Side.sign]
  have h5 : 0 < t + s.sign * y := by have := (abs_lt.1 (h4 ▸ (h2.2.trans ht))).1; linarith
  have h6 : s.sign * (s.sign * t + y) = t + s.sign * y := by linear_combination t * hs
  have h7 : |s.sign * t + y| = t + s.sign * y := by
    have h8 : |s.sign * t + y| = |s.sign * (s.sign * t + y)| := by
      rw [abs_mul s.sign]; cases s <;> norm_num [Side.sign]
    rw [h8, h6, abs_of_pos h5]
  refine ⟨s.sign * t + y, ?_, ?_, ?_⟩
  · show 0 < s.sign * (s.sign * t + y); rw [h6]; exact h5
  · show pt (gc _ ρ z) = pt _
    rw [gc, h1]; push_cast; rfl
  · rw [h7, add_sub_cancel_left, h4]; exact h2

theorem notMem_marks {w : Word} (hw : w.ordered) {s : Side} {t a b x : ℝ} (hx : x ∈ s.ray) (h : Free w s t a b)
    (h1 : a < |(|x| - t)|) (h2 : |(|x| - t)| < b) : x ∉ w.marks := by
  intro hm
  obtain ⟨-, hL, -, hR⟩ := hw
  have hx' : 0 < s.sign * x := hx
  rcases hm with h0 | ⟨i, h0⟩ | ⟨i, h0⟩
  · rw [h0, mul_zero] at hx'; exact lt_irrefl _ hx'
  · have h3 := hL i
    cases s
    · exact h (w.left.get i) (List.get_mem _ _) (by change w.xL i = x at h0; change a < |(|w.xL i| - t)| ∧ _; rw [h0]; exact ⟨h1, by change |(|w.xL i| - t)| < b; rw [h0]; exact h2⟩)
    · norm_num [Side.sign] at hx'; linarith
  · have h3 := hR i
    cases s
    · norm_num [Side.sign] at hx'; linarith
    · exact h (w.right.get i) (List.get_mem _ _) (by change w.xR i = x at h0; change a < |(|w.xR i| - t)| ∧ _; rw [h0]; exact ⟨h1, by change |(|w.xR i| - t)| < b; rw [h0]; exact h2⟩)

theorem deriv_gc (z : ℂ) : HasDerivAt (gc c ρ) (ρ * Real.pi * exp (-(Real.pi * z))) z := by
  have h1 : HasDerivAt (fun z : ℂ => -((Real.pi : ℂ) * z)) (-(Real.pi : ℂ)) z := by
    have h := ((hasDerivAt_id z).const_mul (Real.pi : ℂ)).neg
    rw [mul_one] at h
    exact h
  have h2 := ((h1.cexp.const_mul (ρ : ℂ)).neg).const_add (c : ℂ)
  refine h2.congr_deriv ?_
  ring

/-- **One gate around a real point.** -/
theorem part1_valid {N : ℕ} {B σ : ℝ} {w : Word} {s : Side} {t : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) (hσt : σ * t ≤ ρ)
    (ht : ρ * Real.exp (4 * Real.pi) < t) (hw : Fit N B w)
    (hf : Free w s t (ρ * Real.exp (-(4 * Real.pi))) (ρ * Real.exp (4 * Real.pi))) :
    (part1 w (s.sign * t) ρ).valid N B σ := by
  have hπ := Real.pi_pos
  have he : 1 < Real.exp (4 * Real.pi) := Real.one_lt_exp_iff.2 (by positivity)
  have hρt : ρ < t := by nlinarith
  have hct : |s.sign * t| = t := by
    rw [abs_mul, abs_of_pos (hρ.trans hρt)]; cases s <;> norm_num [Side.sign]
  have hrd : w.ready := N5_2Fin.ready_of_cum hw.ord fun s => by rw [hw.zero]; norm_num
  refine ⟨⟨hrd, ?_, ?_⟩, fun s => ⟨hw.len s, hw.bd s⟩, fun _ => N11_1Wid.clear_of ?_ ?_ ?_ ?_ ?_ ?_, ?_, ?_, comp_common hρ w, ?_⟩
  · show Extended id half (id '' half)
    rw [image_id]
    exact N17_2Close.stripChart_id.1.1
  · show id '' half ⊆ half
    rw [image_id]
  · show ContinuousOn (fun z => pt (gc _ ρ z)) withRails
    exact (OnePoint.continuous_coe.comp (by unfold gc gq; fun_prop)).continuousOn
  · intro z hz z' hz' h
    have h1 : gc _ ρ z = gc _ ρ z' := OnePoint.coe_injective h
    exact inj_gq hρ hz hz' (add_left_cancel h1)
  · intro z hz
    exact N17_2Chart.mem_half.2 (by rw [im_gc]; exact im_gq_pos hρ hz)
  · intro z _
    exact (deriv_gc z).differentiableAt.differentiableWithinAt
  · intro z hz
    obtain ⟨x, hx, h1, h2, h3⟩ := rail_point (s := s) hρ ht hz
    exact ⟨s, x, hx, h1, notMem_marks hw.ord hx hf h2 h3⟩
  · show σ ≤ ‖deriv (gc (s.sign * t) ρ) rCenter‖ / ‖gc (s.sign * t) ρ rCenter‖
    rw [(deriv_gc _).deriv]
    have h1 : ‖(ρ : ℂ) * Real.pi * exp (-(Real.pi * rCenter))‖ = ρ * Real.pi := by
      rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hρ, abs_of_pos hπ,
        norm_exp]
      have : (-((Real.pi : ℂ) * rCenter)).re = 0 := by simp [rCenter]
      rw [this, Real.exp_zero, mul_one]
    have h2 : ‖gq ρ rCenter‖ = ρ := by
      rw [norm_gq hρ]
      have : rCenter.re = 0 := by simp [rCenter]
      rw [this, mul_zero, neg_zero, Real.exp_zero, mul_one]
    have h3 : ‖gc (s.sign * t) ρ rCenter‖ ≤ 2 * t := by
      unfold gc
      refine (norm_add_le _ _).trans ?_
      rw [h2, norm_real, Real.norm_eq_abs, hct]; linarith
    have h4 : 0 < ‖gc (s.sign * t) ρ rCenter‖ := by
      rw [norm_pos_iff]
      intro h
      have h5 : ‖gq ρ rCenter‖ = t := by
        have : gq ρ rCenter = -((s.sign * t : ℝ) : ℂ) := by unfold gc at h; linear_combination h
        rw [this, norm_neg, norm_real, Real.norm_eq_abs, hct]
      rw [h2] at h5; exact hρt.ne h5
    rw [h1, le_div_iff₀ h4]
    calc σ * _ ≤ σ * (2 * t) := mul_le_mul_of_nonneg_left h3 hσ.le
      _ ≤ 2 * ρ := by linarith
      _ ≤ ρ * Real.pi := by nlinarith [Real.pi_gt_three]
  · intro i j hij
    exact absurd (Subsingleton.elim i j) hij
  · rw [common_eq hρ]
    have := core_chart (c := s.sign * t) hρ (by rw [hct]; exact hρt)
    show StripChart (core _ ρ) _ _ (core _ ρ pole)
    rw [core_pole hρ]
    exact this
  · intro _ z hz
    rw [common_eq hρ]
    have h1 : ρ < ‖gc (s.sign * t) ρ z - ((s.sign * t : ℝ) : ℂ)‖ ↔ z.re < 0 := by
      rw [gc_sub, norm_gq hρ]
      constructor
      · intro h
        by_contra h0
        have : Real.exp (-(Real.pi * z.re)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [not_lt.1 h0])
        nlinarith
      · intro h
        have : 1 < Real.exp (-(Real.pi * z.re)) := Real.one_lt_exp_iff.2 (by nlinarith)
        nlinarith
    rw [← h1]
    constructor
    · rintro ⟨u, hu, e⟩
      have : u = gc _ ρ z := OnePoint.coe_injective e
      rw [← this]; exact hu.2
    · intro h
      exact ⟨_, ⟨by rw [im_gc]; exact im_gq_pos hρ hz, h⟩, rfl⟩

end IGBlueprint.Lib.N11_2FinBox
