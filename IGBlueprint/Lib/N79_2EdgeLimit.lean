import IGBlueprint.Lib.N79_2Glue
import IGBlueprint.Lib.N79_2LocalZero
import IGBlueprint.Lib.N79_2OuterEdge

/-! The function of `harmonicCylinder` has its left edge data as a limit from the whole strip, not only
along the horizontals. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N79_2

open IGBlueprint

/-- The left edge datum is locally constant off the two families of points. -/
theorem eventually_leftData {r driver force a b₁ b₂ y : ℝ}
    (hy : ∀ j : ℤ, y ≠ driver + 2 * π * j ∧ y ≠ force + 2 * π * j) :
    ∀ᶠ y' in 𝓝 y, leftData r driver force a b₁ b₂ y' = leftData r driver force a b₁ b₂ y := by
  set n := ⌊(y - driver) / (2 * π)⌋ with hn
  have h2 := Real.two_pi_pos
  have hne : (n : ℝ) ≠ (y - driver) / (2 * π) := fun h => (hy n).1 (by
    rw [eq_div_iff h2.ne'] at h; linarith)
  have hlt : (n : ℝ) < (y - driver) / (2 * π) := lt_of_le_of_ne (Int.floor_le _) hne
  have hfl : ∀ᶠ y' in 𝓝 y, ⌊(y' - driver) / (2 * π)⌋ = n := by
    have hc : ContinuousAt (fun y' : ℝ => (y' - driver) / (2 * π)) y :=
      (continuousAt_id.sub continuousAt_const).div_const _
    filter_upwards [hc.eventually (Ioo_mem_nhds hlt (Int.lt_floor_add_one _))] with y' h
    exact Int.floor_eq_iff.2 ⟨h.1.le, h.2⟩
  have hite : ∀ᶠ y' in 𝓝 y, (y' - 2 * π * n < force ↔ y - 2 * π * n < force) := by
    rcases lt_or_gt_of_ne (show y - 2 * π * n ≠ force from fun h => (hy n).2 (by linarith)) with h | h
    · filter_upwards [(continuousAt_id.sub continuousAt_const).eventually_lt
        (continuousAt_const (y := force)) h] with y' h'
      exact iff_of_true h' h
    · filter_upwards [(continuousAt_const (y := force)).eventually_lt
        (continuousAt_id.sub continuousAt_const) h] with y' h'
      exact iff_of_false (not_lt.2 (le_of_lt h')) (not_lt.2 h.le)
  filter_upwards [hfl, hite] with y' h h'
  unfold leftData
  rw [h, ← hn]
  simp only [h']

theorem tendsto_cylinder_left {m r driver force a b₁ b₂ : ℝ} (hm : 0 < m) {bank : Steps}
    {u : ℂ → ℝ} (hu : IsCylinder m r driver force a b₁ b₂ bank u) {y : ℝ}
    (hy : ∀ j : ℤ, y ≠ driver + 2 * π * j ∧ y ≠ force + 2 * π * j) :
    Tendsto u (𝓝[strip m] ((y : ℂ) * I))
      (𝓝 (leftData r driver force a b₁ b₂ y + r / (2 * π) * y)) := by
  obtain ⟨huh, -, ⟨C, huC⟩, hul, -⟩ := hu
  set L := leftData r driver force a b₁ b₂ y with hL
  set k := r / (2 * π) with hk
  obtain ⟨δ, hδ, hδL⟩ := Metric.eventually_nhds_iff.1
    (eventually_leftData (r := r) (a := a) (b₁ := b₁) (b₂ := b₂) hy)
  set ρ := min δ m with hρ
  have hρ0 : 0 < ρ := lt_min hδ hm
  set v : ℂ → ℝ := fun w => u (w + y * I) - k * (w.im + y) - L with hv
  have hmem (w : ℂ) (hw : 0 < w.re) (hwn : ‖w‖ < ρ) : w + y * I ∈ {z : ℂ | z.re ∈ Ioo 0 m} := by
    have h := (re_le_norm w).trans_lt (hwn.trans_le (min_le_right _ _))
    simp only [mem_setOf_eq, add_re, mul_re, ofReal_re, I_re, ofReal_im, I_im, mul_zero,
      mul_one, sub_self, add_zero]
    exact ⟨hw, h⟩
  have hvh : InnerProductSpace.HarmonicOnNhd v {w | 0 < w.re ∧ ‖w‖ < ρ} := fun w hw => by
    have h1 : InnerProductSpace.HarmonicAt (fun w => u (w + y * I)) w := by
      have hz := huh _ (hmem w hw.1 hw.2)
      have hopen : IsOpen {z : ℂ | z.re ∈ Ioo 0 m} := isOpen_Ioo.preimage continuous_re
      obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.1 hopen _ (hmem w hw.1 hw.2)
      obtain ⟨f, hf, hfu⟩ := InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq
        (fun z hz => huh z (hsub hz))
      have han : AnalyticAt ℂ (fun w => f (w + y * I)) w :=
        (hf _ (mem_ball_self hR)).comp (f := fun w : ℂ => w + y * I)
          (analyticAt_id.add analyticAt_const)
      refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 han.harmonicAt_re
      have hball : ∀ᶠ w' in 𝓝 w, w' + y * I ∈ ball (w + y * I) R :=
        (continuous_add_const _).continuousAt.preimage_mem_nhds (ball_mem_nhds _ hR)
      filter_upwards [hball] with w' hw' using hfu hw'
    have h2 : InnerProductSpace.HarmonicAt (fun w : ℂ => k * w.im + (k * y + L)) w :=
      ((analyticAt_id (𝕜 := ℂ) (z := w)).harmonicAt_im.const_smul (c := k)).add
        (InnerProductSpace.harmonicAt_const (x := w) (k * y + L))
    have h3 := h1.sub h2
    refine (InnerProductSpace.harmonicAt_congr_nhds (Eventually.of_forall fun w' => ?_)).1 h3
    simp only [hv, Pi.sub_apply]; ring
  have hbound (w : ℂ) (hw : 0 < w.re) (hwn : ‖w‖ < ρ) : |v w| ≤ C + |k| * (ρ + |y|) + |L| := by
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
      (huC _ (hmem w hw hwn)) ?_)) le_rfl)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ le_rfl)) (abs_nonneg _)
    exact (abs_im_le_norm w).trans hwn.le
  set E : Set ℝ := (range fun j : ℤ => driver + 2 * π * j - y) ∪
    (range fun j : ℤ => force + 2 * π * j - y) with hE
  have h0 := tendsto_zero_of_horizontal hρ0 hvh hbound
    (E := E) ((countable_range _).union (countable_range _)) (fun t ht htρ => by
      have hoff : ∀ j : ℤ, t + y ≠ driver + 2 * π * j ∧ t + y ≠ force + 2 * π * j := fun j =>
        ⟨fun h => ht (Or.inl ⟨j, by linarith⟩), fun h => ht (Or.inr ⟨j, by linarith⟩)⟩
      have hLt : leftData r driver force a b₁ b₂ (t + y) = L := hδL (by
        rw [Real.dist_eq, add_sub_cancel_right]; exact htρ.trans_le (min_le_left _ _))
      have h := ((hul (t + y) hoff).sub_const (k * (t + y))).sub_const L
      rw [hLt, add_sub_cancel_right, sub_self] at h
      refine h.congr fun x => ?_
      have e : (x : ℂ) + ((t + y : ℝ) : ℂ) * I = x + t * I + y * I := by push_cast; ring
      simp only [hv]
      rw [e]
      simp)
  have hsh : Tendsto (fun z : ℂ => z - y * I) (𝓝[strip m] ((y : ℂ) * I))
      (𝓝[{w | 0 < w.re}] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := (continuous_sub_right ((y : ℂ) * I)).tendsto ((y : ℂ) * I)
      rw [sub_self] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      simpa using hz.1
  have h1 := h0.comp hsh
  have h2 : Tendsto (fun z : ℂ => k * z.im + L) (𝓝[strip m] ((y : ℂ) * I)) (𝓝 (k * y + L)) := by
    have h := ((continuous_im.const_mul k).add_const L).tendsto ((y : ℂ) * I)
    simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h3 := h1.add h2
  rw [zero_add, add_comm] at h3
  refine h3.congr fun z => ?_
  simp only [Function.comp_apply, hv, sub_add_cancel, sub_im, mul_im, ofReal_re, I_im, mul_one,
    ofReal_im, I_re, mul_zero, add_zero]
  ring

end IGBlueprint.Lib.N79_2
