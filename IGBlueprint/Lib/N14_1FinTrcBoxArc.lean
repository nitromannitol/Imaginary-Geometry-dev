import IGBlueprint.Lib.N30_1Arc

/-!
# Boxes on models: an arc between two circles is flat

* `exists_flat`: a homeomorphism of the plane which takes the segment `[-1, 1]` to a given arc, with the given
  parametrization, as soon as the arc can be closed.
* `detour a α β`: closes an arc in the closed upper half plane between the circles of the radii `exp (-A)` and `exp A`:
  outside this annulus down to the lower half plane.
* **`flat_of_annulus`**: such an arc is flat.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N14_1FinTrcBox
open IGBlueprint IGBlueprint.Lib.N30_1Arc
open InteractingSLE.Foundations.ThetaCurve

variable {u v : ℝ → ℂ} {a b : ℂ}

theorem loop_lo_Icc (hu : IsArcFrom u a b) (hv : IsArcFrom v a b) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    loop u v (lo x) = u ((1 + x) / 2) := by
  rcases hx.1.eq_or_lt with h | h
  · subst h
    simp [loop, lo, hu.2.2.1, hv.2.2.1]
  rcases hx.2.eq_or_lt with h' | h'
  · subst h'
    simp [loop, lo, hu.2.2.2, hv.2.2.2]
  · exact loop_lo ⟨h, h'⟩

/-- **An arc which can be closed is flat.** -/
theorem exists_flat (hu : IsArcFrom u a b) (hv : IsArcFrom v a b) (huv : arc u ∩ arc v ⊆ {a, b}) :
    ∃ F : ℂ ≃ₜ ℂ, ∀ x : ℝ, x ∈ Icc (-1 : ℝ) 1 → F x = u ((1 + x) / 2) := by
  obtain ⟨G₀, hG₀, -⟩ := exists_homeo_param (continuousOn_loop isArc_u₀ isArc_v₀)
    (injOn_loop isArc_u₀ isArc_v₀ disjoint_u₀_v₀)
  obtain ⟨G₁, hG₁, -⟩ := exists_homeo_param (continuousOn_loop hu hv) (injOn_loop hu hv huv)
  refine ⟨G₀.symm.trans G₁, fun x hx => ?_⟩
  have hm : lo x ∈ sphere (0 : ℂ) 1 := lo_mem (abs_le.2 hx)
  have h0 : G₀ (lo x) = x := by
    rw [hG₀ _ hm, loop_lo_Icc isArc_u₀ isArc_v₀ hx]
    simp only [u₀]; congr 1; ring
  rw [Homeomorph.trans_apply, ← h0, Homeomorph.symm_apply_apply, hG₁ _ hm, loop_lo_Icc hu hv hx]

/-- The closing path in the logarithmic coordinate, on `[-3, 3]`. -/
def dtr (A α β s : ℝ) : ℂ :=
  ⟨(A + 1) * max (-1) (min 1 s) + max 0 (-1 - s) / 2 - max 0 (s - 1) / 2,
    -1 + (α + 1) * (max 0 (-1 - s) / 2) + (β + 1) * (max 0 (s - 1) / 2)⟩

/-- The closing path. -/
def detour (A α β t : ℝ) : ℂ := Complex.exp (dtr A α β (6 * t - 3))

theorem dtr_low {A α β s : ℝ} (h : s ≤ -1) : dtr A α β s = ⟨-(A + 1) + (-1 - s) / 2, -1 + (α + 1) * ((-1 - s) / 2)⟩ := by
  unfold dtr
  rw [min_eq_right (by linarith), max_eq_left h, max_eq_right (by linarith), max_eq_left (by linarith : s - 1 ≤ 0)]
  apply Complex.ext <;> simp

theorem dtr_mid {A α β s : ℝ} (h : -1 ≤ s) (h' : s ≤ 1) : dtr A α β s = ⟨(A + 1) * s, -1⟩ := by
  unfold dtr
  rw [min_eq_right h', max_eq_right h, max_eq_left (by linarith : -1 - s ≤ 0), max_eq_left (by linarith : s - 1 ≤ 0)]
  apply Complex.ext <;> simp

theorem dtr_high {A α β s : ℝ} (h : 1 ≤ s) : dtr A α β s = ⟨A + 1 - (s - 1) / 2, -1 + (β + 1) * ((s - 1) / 2)⟩ := by
  unfold dtr
  rw [min_eq_left h, max_eq_right (by norm_num), max_eq_left (by linarith : -1 - s ≤ 0), max_eq_right (by linarith : 0 ≤ s - 1)]
  apply Complex.ext <;> simp

section
variable {A α β : ℝ}

theorem dtr_im (hα : 0 ≤ α) (hα' : α ≤ Real.pi) (hβ : 0 ≤ β) (hβ' : β ≤ Real.pi) {s : ℝ} (hs : s ∈ Icc (-3 : ℝ) 3) :
    -1 ≤ (dtr A α β s).im ∧ (dtr A α β s).im ≤ Real.pi := by
  have hp := Real.pi_pos
  rcases le_total s (-1) with h | h
  · rw [dtr_low h]
    have h1 : 0 ≤ (-1 - s) / 2 := by linarith
    have h2 : (-1 - s) / 2 ≤ 1 := by linarith [hs.1]
    constructor <;> dsimp only <;> nlinarith
  rcases le_total s 1 with h' | h'
  · rw [dtr_mid h h']; constructor <;> dsimp only <;> linarith
  · rw [dtr_high h']
    have h1 : 0 ≤ (s - 1) / 2 := by linarith
    have h2 : (s - 1) / 2 ≤ 1 := by linarith [hs.2]
    constructor <;> dsimp only <;> nlinarith

theorem dtr_inj (hA : 0 < A) (hα : 0 ≤ α) (hβ : 0 ≤ β) : InjOn (dtr A α β) (Icc (-3) 3) := by
  have key : ∀ s ∈ Icc (-3 : ℝ) 3, ∀ t ∈ Icc (-3 : ℝ) 3, s < t → dtr A α β s ≠ dtr A α β t := by
    intro s hs t ht hst he
    have h1 := congrArg Complex.re he
    have h2 := congrArg Complex.im he
    rcases le_total s (-1) with a1 | a1
    · rw [dtr_low a1] at h1 h2
      rcases le_total t (-1) with b1 | b1
      · rw [dtr_low b1] at h1; dsimp only at h1; linarith
      rcases le_total t 1 with b2 | b2
      · rw [dtr_mid b1 b2] at h2; dsimp only at h2
        have h3 : (α + 1) * ((-1 - s) / 2) = 0 := by linarith
        rcases mul_eq_zero.1 h3 with h | h
        · linarith
        · rw [dtr_mid b1 b2] at h1; dsimp only at h1
          have : s = -1 := by linarith
          subst this; nlinarith
      · rw [dtr_high b2] at h1; dsimp only at h1; linarith [hs.1, ht.2]
    rcases le_total s 1 with a2 | a2
    · rw [dtr_mid a1 a2] at h1 h2
      rcases le_total t 1 with b2 | b2
      · rw [dtr_mid (a1.trans hst.le) b2] at h1; dsimp only at h1; nlinarith
      · rw [dtr_high b2] at h1 h2; dsimp only at h1 h2
        have h3 : (β + 1) * ((t - 1) / 2) = 0 := by linarith
        rcases mul_eq_zero.1 h3 with h | h
        · linarith
        · nlinarith
    · rw [dtr_high a2, dtr_high (a2.trans hst.le)] at h1; dsimp only at h1; linarith
  intro s hs t ht he
  rcases lt_trichotomy s t with h | h | h
  · exact absurd he (key s hs t ht h)
  · exact h
  · exact absurd he.symm (key t ht s hs h)

theorem dtr_cont : Continuous (dtr A α β) := by
  have e : dtr A α β = fun s : ℝ =>
      (((A + 1) * max (-1) (min 1 s) + max 0 (-1 - s) / 2 - max 0 (s - 1) / 2 : ℝ) : ℂ) +
      ((-1 + (α + 1) * (max 0 (-1 - s) / 2) + (β + 1) * (max 0 (s - 1) / 2) : ℝ) : ℂ) * Complex.I := by
    funext s; apply Complex.ext <;> simp [dtr]
  rw [e]
  fun_prop

theorem six {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 6 * t - 3 ∈ Icc (-3 : ℝ) 3 := ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- The closing path is an arc. -/
theorem detour_arc (hA : 0 < A) (hα : 0 ≤ α) (hα' : α ≤ Real.pi) (hβ : 0 ≤ β) (hβ' : β ≤ Real.pi) :
    IsArcFrom (detour A α β) (Complex.exp ⟨-A, α⟩) (Complex.exp ⟨A, β⟩) := by
  refine ⟨?_, fun s hs t ht he => ?_, ?_, ?_⟩
  · unfold detour
    exact (Complex.continuous_exp.comp (dtr_cont.comp (by fun_prop))).continuousOn
  · have hp := Real.pi_gt_three
    have h1 := dtr_im (A := A) hα hα' hβ hβ' (six hs)
    have h2 := dtr_im (A := A) hα hα' hβ hβ' (six ht)
    have h3 := Complex.exp_inj_of_neg_pi_lt_of_le_pi (by linarith [h1.1]) h1.2 (by linarith [h2.1]) h2.2 he
    have := dtr_inj hA hα hβ (six hs) (six ht) h3
    linarith
  · unfold detour
    rw [dtr_low (by norm_num)]; congr 1; apply Complex.ext <;> norm_num
  · unfold detour
    rw [dtr_high (by norm_num)]; congr 1; apply Complex.ext <;> norm_num

/-- The closing path meets the closed half annulus only at its ends. -/
theorem detour_off {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h0 : 0 ≤ (detour A α β t).im)
    (h1 : Real.exp (-A) ≤ ‖detour A α β t‖) (h2 : ‖detour A α β t‖ ≤ Real.exp A) :
    detour A α β t = Complex.exp ⟨-A, α⟩ ∨ detour A α β t = Complex.exp ⟨A, β⟩ := by
  obtain ⟨s1, s2⟩ := six ht
  unfold detour at h0 h1 h2 ⊢
  rw [Complex.norm_exp, Real.exp_le_exp] at h1 h2
  set s := 6 * t - 3
  rcases le_total s (-1) with h | h
  · left
    rw [dtr_low h] at h1 ⊢; dsimp only at h1
    have : s = -3 := by linarith
    rw [this]; congr 1; apply Complex.ext <;> norm_num
  rcases le_total s 1 with h' | h'
  · exfalso
    rw [dtr_mid h h', Complex.exp_im] at h0
    have h3 : Real.sin (-1) < 0 := Real.sin_neg_of_neg_of_neg_pi_lt (by norm_num) (by linarith [Real.pi_gt_three])
    have := mul_neg_of_pos_of_neg (Real.exp_pos ((A + 1) * s)) h3
    exact absurd h0 (not_le.2 this)
  · right
    rw [dtr_high h'] at h2 ⊢; dsimp only at h2
    have : s = 3 := by linarith
    rw [this]; congr 1; apply Complex.ext <;> norm_num

/-- **An arc in the closed half annulus from the inner to the outer circle is flat.** -/
theorem flat_of_annulus (hA : 0 < A) (hα : 0 ≤ α) (hα' : α ≤ Real.pi) (hβ : 0 ≤ β) (hβ' : β ≤ Real.pi)
    (hu : IsArcFrom u (Complex.exp ⟨-A, α⟩) (Complex.exp ⟨A, β⟩))
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (u t).im ∧ Real.exp (-A) ≤ ‖u t‖ ∧ ‖u t‖ ≤ Real.exp A) :
    ∃ F : ℂ ≃ₜ ℂ, ∀ x : ℝ, x ∈ Icc (-1 : ℝ) 1 → F x = u ((1 + x) / 2) := by
  refine exists_flat hu (detour_arc hA hα hα' hβ hβ') ?_
  rintro _ ⟨⟨t, ht, rfl⟩, ⟨s, hs', e⟩⟩
  obtain ⟨h0, h1, h2⟩ := hs t ht
  rw [← e] at h0 h1 h2 ⊢
  exact detour_off hs' h0 h1 h2

end
end IGBlueprint.Lib.N14_1FinTrcBox
