import InteractingSLE.WangWu.ChamberCross
import Mathlib

/-!
# Node 63.5: two paths in the closed left half-plane whose ends alternate meet

The logarithmic coordinate of the cover is the closed left half-plane; its boundary is the imaginary axis. `cross_left`: a path from `f` to `m` and
a path from `p` to `x`, points of the axis which alternate, meet. `cross_inf`: the same for a path which comes from infinity.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N63_5Fin

open Complex

/-- The left half-plane as the disk. -/
def mb (T : ℂ) : ℂ := (T + 1) / (T - 1)

theorem mb_ne {T : ℂ} (h : T.re ≤ 0) : T - 1 ≠ 0 := fun e => by
  have := congrArg Complex.re e; simp at this; linarith

theorem mb_norm {T : ℂ} (h : T.re ≤ 0) : ‖mb T‖ ≤ 1 := by
  unfold mb
  rw [norm_div, div_le_one (norm_pos_iff.2 (mb_ne h)), ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp; nlinarith

theorem mb_axis (t : ℝ) : mb (t * I) = ((t^2 - 1) / (1 + t^2) : ℝ) + ((-2 * t / (1 + t^2) : ℝ) : ℂ) * I := by
  have h1 : ((t : ℂ) * I - 1) ≠ 0 := mb_ne (by simp)
  have h2 : (1 + (t : ℂ)^2) ≠ 0 := by
    have : (1 + t^2 : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  unfold mb
  rw [div_eq_iff h1]
  push_cast
  field_simp
  ring_nf
  rw [show (I:ℂ)^2 = -1 from I_sq]
  ring

theorem mb_re (t : ℝ) : (mb (t * I)).re = (t^2 - 1) / (1 + t^2) := by
  rw [mb_axis, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re, I_re]; ring
theorem mb_im (t : ℝ) : (mb (t * I)).im = -2 * t / (1 + t^2) := by
  rw [mb_axis, Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, I_im]; ring

theorem mb_one (t : ℝ) : ‖mb (t * I)‖ = 1 := by
  have h : ‖mb (t * I)‖^2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply, mb_re, mb_im]
    have : (1 + t^2) ≠ 0 := by positivity
    field_simp; ring
  nlinarith [norm_nonneg (mb (t * I))]

theorem mb_inj {S T : ℂ} (hS : S.re ≤ 0) (hT : T.re ≤ 0) (h : mb S = mb T) : S = T := by
  unfold mb at h
  rw [div_eq_div_iff (mb_ne hS) (mb_ne hT)] at h
  linear_combination (-1/2) * h

theorem mb_ne_one {T : ℂ} (h : T.re ≤ 0) : mb T ≠ 1 := fun e => by
  unfold mb at e
  rw [div_eq_one_iff_eq (mb_ne h)] at e
  have := congrArg Complex.re e; simp at this; linarith

theorem mb_cont : ContinuousOn mb {T | T.re ≤ 0} :=
  ContinuousOn.div (by fun_prop) (by fun_prop) fun _ h => mb_ne h

/-- Each point of the circle, except one, is a point of the axis. -/
theorem mb_surj {w : ℂ} (h : ‖w‖ = 1) (h1 : w ≠ 1) : ∃ t : ℝ, w = mb (t * I) := by
  have h2 : w.re * w.re + w.im * w.im = 1 := by
    have := Complex.sq_norm w
    rw [h, Complex.normSq_apply] at this; linarith
  have h3 : 1 - w.re ≠ 0 := fun e => h1 (by
    have e1 : w.re = 1 := by linarith
    have e2 : w.im = 0 := by rw [e1] at h2; nlinarith
    exact Complex.ext e1 e2)
  have h4 : 1 + (-w.im / (1 - w.re))^2 = 2 / (1 - w.re) := by field_simp; nlinarith
  refine ⟨-w.im / (1 - w.re), Complex.ext ?_ ?_⟩
  · rw [mb_re, h4]; field_simp; nlinarith
  · rw [mb_im, h4]; field_simp

/-- **Two paths whose ends alternate meet.** -/
theorem cross_left {P Q : ℝ → ℂ} (hP : ContinuousOn P (Icc 0 1)) (hQ : ContinuousOn Q (Icc 0 1)) (rP : ∀ t ∈ Icc (0:ℝ) 1, (P t).re ≤ 0)
    (rQ : ∀ t ∈ Icc (0:ℝ) 1, (Q t).re ≤ 0) {f m p x : ℝ} (hfm : f ≠ m) (p0 : P 0 = f * I) (p1 : P 1 = m * I) (q0 : Q 0 = p * I) (q1 : Q 1 = x * I)
    (h : (p - f) * (p - m) * ((x - f) * (x - m)) < 0) : ∃ s ∈ Icc (0:ℝ) 1, ∃ t ∈ Icc (0:ℝ) 1, P s = Q t := by
  have sq : ∀ t : ℝ, 0 < 1 + t^2 := fun t => by positivity
  set g : ℂ → ℝ := fun w => (1 + w.re) / 2 + (f + m) * w.im / 2 + f * m * (1 - w.re) / 2 with hg
  have gc : Continuous g := by fun_prop
  have gv : ∀ t : ℝ, g (mb (t * I)) = (t - f) * (t - m) / (1 + t^2) := fun t => by
    simp only [hg]; rw [mb_re, mb_im]; have := (sq t).ne'; field_simp; ring
  have hsep : ∀ K ⊆ sphere (0 : ℂ) 1, IsPreconnected K → mb (p * I) ∈ K → mb (x * I) ∈ K → mb (f * I) ∈ K ∨ mb (m * I) ∈ K := by
    intro K hK hKc hp hx
    have h0 : (0:ℝ) ∈ g '' K := by
      have h1 : IsPreconnected (g '' K) := hKc.image _ gc.continuousOn
      have h2 := mem_image_of_mem g hp
      have h3 := mem_image_of_mem g hx
      rw [gv] at h2 h3
      rcases mul_neg_iff.1 h with ⟨a, b⟩ | ⟨a, b⟩
      · exact h1.ordConnected.out h3 h2 ⟨(div_neg_of_neg_of_pos b (sq x)).le, (div_pos a (sq p)).le⟩
      · exact h1.ordConnected.out h2 h3 ⟨(div_neg_of_neg_of_pos a (sq p)).le, (div_pos b (sq x)).le⟩
    obtain ⟨w, hw, e⟩ := h0
    have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 (hK hw)
    have hne : w ≠ 1 := fun h => by rw [h] at e; simp [hg] at e
    obtain ⟨t, rfl⟩ := mb_surj hw1 hne
    rw [gv, div_eq_zero_iff, or_iff_left (sq t).ne', mul_eq_zero, sub_eq_zero, sub_eq_zero] at e
    rcases e with rfl | rfl
    · exact Or.inl hw
    · exact Or.inr hw
  obtain ⟨s, hs, t, ht, e⟩ := InteractingSLE.WangWu.disc_crossing_of_sep (a := mb (f * I)) (b := mb (m * I)) (c := mb (p * I)) (d := mb (x * I))
    (P := mb ∘ P) (Q := mb ∘ Q) (mb_one f) (mb_one m)
    (fun e => hfm (by have := mb_inj (by simp) (by simp) e; have := mul_right_cancel₀ I_ne_zero this; exact_mod_cast this)) (mb_one p) (mb_one x) hsep
    (mb_cont.comp hP rP) (mb_cont.comp hQ rQ) (fun t ht => mem_closedBall_zero_iff.2 (mb_norm (rP t ht)))
    (fun t ht => mem_closedBall_zero_iff.2 (mb_norm (rQ t ht))) (by simp only [Function.comp, p0]) (by simp only [Function.comp, p1])
    (by simp only [Function.comp, q0]) (by simp only [Function.comp, q1])
  exact ⟨s, hs, t, ht, mb_inj (rP s hs) (rQ t ht) e⟩

/-- **The same for a path from infinity.** -/
theorem cross_inf {P Q : ℝ → ℂ} (hP : ContinuousOn P (Ioc 0 1)) (hQ : ContinuousOn Q (Icc 0 1)) (rP : ∀ t ∈ Ioc (0:ℝ) 1, (P t).re ≤ 0)
    (rQ : ∀ t ∈ Icc (0:ℝ) 1, (Q t).re ≤ 0) {f p x : ℝ} (p0 : Tendsto P (𝓝[>] 0) (Bornology.cobounded ℂ)) (p1 : P 1 = f * I) (q0 : Q 0 = p * I)
    (q1 : Q 1 = x * I) (h : (p - f) * (x - f) < 0) : ∃ s ∈ Ioc (0:ℝ) 1, ∃ t ∈ Icc (0:ℝ) 1, P s = Q t := by
  have sq : ∀ t : ℝ, 0 < 1 + t^2 := fun t => by positivity
  set g : ℂ → ℝ := fun w => -w.im / 2 - f * (1 - w.re) / 2 with hg
  have gc : Continuous g := by fun_prop
  have gv : ∀ t : ℝ, g (mb (t * I)) = (t - f) / (1 + t^2) := fun t => by
    simp only [hg]; rw [mb_re, mb_im]; have := (sq t).ne'; field_simp; ring
  set R : ℝ → ℂ := fun t => if t = 0 then 1 else mb (P t) with hR
  have R0 : R 0 = 1 := by simp [hR]
  have Rt : ∀ t ≠ 0, R t = mb (P t) := fun t ht => by simp [hR, ht]
  have lim : Tendsto (fun T : ℂ => mb T) (Bornology.cobounded ℂ) (𝓝 1) := by
    have h1 : Tendsto (fun T : ℂ => 1 + 2 * (T - 1)⁻¹) (Bornology.cobounded ℂ) (𝓝 (1 + 2 * 0)) := by
      refine tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_inv₀_cobounded.comp ?_))
      have h2 : (fun T : ℂ => T - 1) = fun T => T + (-1) := by funext T; ring
      rw [h2]; exact tendsto_add_const_cobounded _
    rw [mul_zero, add_zero] at h1
    refine h1.congr' ?_
    have h3 : ∀ᶠ T : ℂ in Bornology.cobounded ℂ, T ≠ 1 := by
      filter_upwards [(tendsto_norm_cobounded_atTop (E := ℂ)).eventually_gt_atTop 1] with T hT e
      rw [e] at hT; simp at hT
    filter_upwards [h3] with T hT
    have : T - 1 ≠ 0 := sub_ne_zero.2 hT
    unfold mb; field_simp; ring
  have Rc : ContinuousOn R (Icc 0 1) := by
    intro t ht
    rcases ht.1.eq_or_lt with h0 | h0
    · subst h0
      have h1 : Tendsto R (𝓝[>] 0) (𝓝 (R 0)) := by
        rw [R0]
        exact (lim.comp p0).congr' (eventually_nhdsWithin_of_forall fun t ht => (Rt t (ne_of_gt ht)).symm)
      have h2 : ContinuousWithinAt R (Ioi 0) 0 := h1
      exact (continuousWithinAt_Ioi_iff_Ici.1 h2).mono Icc_subset_Ici_self
    · have h1 : ContinuousWithinAt (mb ∘ P) (Ioc 0 1) t := mb_cont.comp hP rP t ⟨h0, ht.2⟩
      have h2 : ContinuousWithinAt R (Ioc 0 1) t := h1.congr (fun y hy => Rt y hy.1.ne') (Rt t h0.ne')
      refine h2.mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h0)] with y hy hy'
      exact ⟨hy', hy.2⟩
  have hf : (1:ℂ) ≠ mb (f * I) := (mb_ne_one (by simp)).symm
  have hsep : ∀ K ⊆ sphere (0 : ℂ) 1, IsPreconnected K → mb (p * I) ∈ K → mb (x * I) ∈ K → (1:ℂ) ∈ K ∨ mb (f * I) ∈ K := by
    intro K hK hKc hp hx
    have h0 : (0:ℝ) ∈ g '' K := by
      have h1 : IsPreconnected (g '' K) := hKc.image _ gc.continuousOn
      have h2 := mem_image_of_mem g hp
      have h3 := mem_image_of_mem g hx
      rw [gv] at h2 h3
      rcases mul_neg_iff.1 h with ⟨a, b⟩ | ⟨a, b⟩
      · exact h1.ordConnected.out h3 h2 ⟨(div_neg_of_neg_of_pos b (sq x)).le, (div_pos a (sq p)).le⟩
      · exact h1.ordConnected.out h2 h3 ⟨(div_neg_of_neg_of_pos a (sq p)).le, (div_pos b (sq x)).le⟩
    obtain ⟨w, hw, e⟩ := h0
    by_cases hne : w = 1
    · exact Or.inl (hne ▸ hw)
    obtain ⟨t, rfl⟩ := mb_surj (mem_sphere_zero_iff_norm.1 (hK hw)) hne
    rw [gv, div_eq_zero_iff, or_iff_left (sq t).ne', sub_eq_zero] at e
    exact Or.inr (e ▸ hw)
  have hRm : MapsTo R (Icc 0 1) (closedBall 0 1) := by
    intro t ht
    rcases ht.1.eq_or_lt with h0 | h0
    · rw [← h0, R0]; simp
    · rw [Rt t h0.ne']; exact mem_closedBall_zero_iff.2 (mb_norm (rP t ⟨h0, ht.2⟩))
  obtain ⟨s, hs, t, ht, e⟩ := InteractingSLE.WangWu.disc_crossing_of_sep (a := 1) (b := mb (f * I)) (c := mb (p * I)) (d := mb (x * I))
    (P := R) (Q := mb ∘ Q) norm_one (mb_one f) hf (mb_one p) (mb_one x) hsep Rc (mb_cont.comp hQ rQ) hRm
    (fun t ht => mem_closedBall_zero_iff.2 (mb_norm (rQ t ht))) R0 (by rw [Rt 1 one_ne_zero, p1])
    (by simp only [Function.comp, q0]) (by simp only [Function.comp, q1])
  rcases hs.1.eq_or_lt with h0 | h0
  · rw [← h0, R0] at e; exact absurd e.symm (mb_ne_one (rQ t ht))
  · rw [Rt s h0.ne'] at e; exact ⟨s, ⟨h0, hs.2⟩, t, ht, mb_inj (rP s ⟨h0, hs.2⟩) (rQ t ht) e⟩

end IGBlueprint.Lib.N63_5Fin
