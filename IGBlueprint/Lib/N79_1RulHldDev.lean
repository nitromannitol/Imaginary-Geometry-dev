import IGBlueprint.Lib.N29_5FinCell
import IGBlueprint.Lib.N29_2B

/-!
# Step 1b of 79.1, `HoldStep`: a proper line with another beginning

`dev f s₀ H` comes in from the left at height `H`, runs along the imaginary axis to `f s₀` and goes on as `f`. Here `f` is a line
which lies in the right half-plane from time 0 on. The region between `f` and `dev f s₀ H` is bounded by the two beginnings
(`gap_loop`), hence later points of `f` are not near it (`tail_off`), and every point of it in the right half-plane sees `f` on its
right (`run_right`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open InteractingSLE.WangWu (jordanIn jordanOut)

namespace IGBlueprint.Lib.N79_1RulHld

open IGBlueprint N29_1 N29_5Fin

/-- The line `f` with a new beginning at height `H`. -/
def dev (f : ℝ → ℂ) (s₀ H t : ℝ) : ℂ :=
  if t ≤ 0 then (t : ℂ) + (H : ℂ) * Complex.I
  else if t ≤ 1 then ((H + t * ((f s₀).im - H) : ℝ) : ℂ) * Complex.I else f (s₀ + (t - 1))

/-- What is asked of `f`, `s₀`, `H`. -/
structure Dev (f : ℝ → ℂ) (e s₀ H : ℝ) : Prop where
  proper : ProperLine f
  left : ∀ t ≤ 0, f t = (t : ℂ) + (e : ℂ) * Complex.I
  pos : ∀ t, 0 ≤ t → 0 ≤ (f t).re
  s0 : 0 ≤ s₀
  re0 : (f s₀).re = 0
  ne : (f s₀).im ≠ H
  off : ∀ s, s₀ < s → (f s).re = 0 → (f s).im ∉ uIcc (f s₀).im H

variable {f : ℝ → ℂ} {e s₀ H : ℝ}

theorem dev_left {t : ℝ} (ht : t ≤ 0) : dev f s₀ H t = (t : ℂ) + (H : ℂ) * Complex.I := if_pos ht

theorem dev_mid {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    dev f s₀ H t = ((H + t * ((f s₀).im - H) : ℝ) : ℂ) * Complex.I := by
  rcases h0.eq_or_lt with rfl | h
  · rw [dev_left le_rfl]; simp
  · rw [dev, if_neg (not_le.2 h), if_pos h1]

theorem eq_im {z : ℂ} (h : z.re = 0) : z = (z.im : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [h]

theorem dev_right (h : (f s₀).re = 0) {t : ℝ} (h1 : 1 ≤ t) : dev f s₀ H t = f (s₀ + (t - 1)) := by
  rcases h1.eq_or_lt with rfl | h2
  · rw [dev_mid zero_le_one le_rfl]
    rw [sub_self, add_zero, one_mul, add_sub_cancel]
    exact (eq_im h).symm
  · rw [dev, if_neg (by linarith), if_neg (not_le.2 h2)]

theorem mid_uIcc {h t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : H + t * (h - H) ∈ uIcc h H := by
  rcases le_total h H with hh | hh
  · rw [uIcc_of_le hh]; constructor <;> nlinarith
  · rw [uIcc_of_ge hh]; constructor <;> nlinarith

theorem uIcc_mid {h y : ℝ} (hn : h ≠ H) (hy : y ∈ uIcc h H) : ∃ t ∈ Icc (0 : ℝ) 1, H + t * (h - H) = y := by
  have h2 : h - H ≠ 0 := sub_ne_zero.2 hn
  refine ⟨(y - H) / (h - H), ?_, by field_simp; ring⟩
  rcases hn.lt_or_gt with hh | hh
  · rw [uIcc_of_le hh.le] at hy
    rw [← neg_div_neg_eq]
    exact ⟨div_nonneg (by linarith [hy.2]) (by linarith), (div_le_one (by linarith)).2 (by linarith [hy.1])⟩
  · rw [uIcc_of_ge hh.le] at hy
    exact ⟨div_nonneg (by linarith [hy.1]) (by linarith), (div_le_one (by linarith)).2 (by linarith [hy.2])⟩

/-- The beginning is in the closed left half-plane. -/
theorem dev_re {t : ℝ} (h1 : t ≤ 1) : (dev f s₀ H t).re ≤ 0 := by
  rcases le_total t 0 with h | h
  · rw [dev_left h]; simpa using h
  · rw [dev_mid h h1]; simp

theorem range_dev (h : (f s₀).re = 0) (hn : (f s₀).im ≠ H) {z : ℂ} : z ∈ range (dev f s₀ H) ↔
    (z.re ≤ 0 ∧ z.im = H) ∨ (z.re = 0 ∧ z.im ∈ uIcc (f s₀).im H) ∨ ∃ s, s₀ ≤ s ∧ f s = z := by
  constructor
  · rintro ⟨t, rfl⟩
    rcases le_total t 0 with h0 | h0
    · left; rw [dev_left h0]; simpa using h0
    rcases le_total t 1 with h1 | h1
    · right; left; rw [dev_mid h0 h1]; exact ⟨by simp, by simpa using mid_uIcc h0 h1⟩
    · right; right; exact ⟨s₀ + (t - 1), by linarith, (dev_right h h1).symm⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨s, hs, rfl⟩)
    · exact ⟨z.re, by rw [dev_left h1]; apply Complex.ext <;> simp [h2]⟩
    · obtain ⟨t, ht, he⟩ := uIcc_mid hn h2
      exact ⟨t, by rw [dev_mid ht.1 ht.2, he]; exact (eq_im h1).symm⟩
    · exact ⟨s - s₀ + 1, by rw [dev_right h (by linarith)]; congr 1; ring⟩

namespace Dev

variable (D : Dev f e s₀ H)
include D

theorem neg {t : ℝ} (ht : t < 0) : (f t).re < 0 := by rw [D.left t ht.le]; simpa using ht

theorem range_iff {z : ℂ} : z ∈ range (dev f s₀ H) ↔
    (z.re ≤ 0 ∧ z.im = H) ∨ (z.re = 0 ∧ z.im ∈ uIcc (f s₀).im H) ∨ ∃ s, s₀ ≤ s ∧ f s = z := range_dev D.re0 D.ne

theorem dev_proper : ProperLine (dev f s₀ H) := by
  have hr : ∀ t, 1 ≤ t → dev f s₀ H t = f (s₀ + (t - 1)) := fun t ht => dev_right D.re0 ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold dev
    refine Continuous.if_le (by fun_prop) (Continuous.if_le (by fun_prop) (D.proper.cont.comp (by fun_prop))
      continuous_id continuous_const ?_) continuous_id continuous_const ?_
    · rintro x rfl
      rw [sub_self, add_zero, one_mul, add_sub_cancel]
      exact (eq_im D.re0).symm
    · rintro x rfl
      rw [if_pos zero_le_one]; simp
  · have key : ∀ s t, s < t → dev f s₀ H s ≠ dev f s₀ H t := by
      intro s t hst he
      rcases lt_or_ge 1 t with h1 | h1
      · rcases le_or_gt 1 s with h2 | h2
        · rw [hr s h2, hr t h1.le] at he
          have := D.proper.inj he
          linarith
        · have h3 : 0 ≤ (dev f s₀ H t).re := by rw [hr t h1.le]; exact D.pos _ (by linarith [D.s0])
          have h4 := dev_re (f := f) (s₀ := s₀) (H := H) h2.le
          have h5 : (dev f s₀ H t).re = 0 := le_antisymm (he ▸ h4) h3
          have h6 : (dev f s₀ H s).im ∈ uIcc (f s₀).im H := by
            rcases le_total s 0 with h | h
            · rw [dev_left h]; simp
            · rw [dev_mid h h2.le]; simpa using mid_uIcc h h2.le
          rw [he] at h6
          rw [hr t h1.le] at h5 h6
          exact D.off _ (by linarith) h5 h6
      · have h2 : s ≤ 1 := hst.le.trans h1
        rcases le_total t 0 with h3 | h3
        · rw [dev_left h3, dev_left (hst.le.trans h3)] at he
          have := congrArg Complex.re he
          simp at this
          linarith
        · rw [dev_mid h3 h1] at he
          rcases le_total 0 s with h4 | h4
          · rw [dev_mid h4 h2] at he
            have := congrArg Complex.im he
            simp only [Complex.mul_I_im, Complex.ofReal_re, add_right_inj] at this
            exact hst.ne (mul_right_cancel₀ (sub_ne_zero.2 D.ne) this)
          · rw [dev_left h4] at he
            have a := congrArg Complex.re he
            have b := congrArg Complex.im he
            simp at a b
            subst a
            rcases b with b | b
            · exact hst.ne b.symm
            · exact D.ne (by linarith)
    intro s t he
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact key s t h he
    · exact key t s h he.symm
  · refine tendsto_id.congr' ?_
    filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
    show t = (dev f s₀ H t).re
    rw [dev_left ht]; simp
  · refine (D.proper.hi.comp (tendsto_atTop_add_const_left _ s₀ (tendsto_atTop_add_const_right _ (-1) tendsto_id))).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    show (f (s₀ + (t + -1))).re = (dev f s₀ H t).re
    rw [hr t ht]; rfl

/-- A later point of `f` is not a point of the new beginning. -/
theorem tail_ne {s t : ℝ} (hs : s₀ < s) (ht : t ≤ 1) : f s ≠ dev f s₀ H t := by
  intro he
  have h1 : f s = dev f s₀ H (s - s₀ + 1) := by rw [dev_right D.re0 (by linarith)]; congr 1; ring
  have := D.dev_proper.inj (h1.symm.trans he)
  linarith

/-- An earlier point of `f` off the closed left half-plane is not on the new line. -/
theorem early_off {s : ℝ} (hs : s < s₀) (hr : 0 < (f s).re) : f s ∉ range (dev f s₀ H) := by
  rw [D.range_iff]
  rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨t, ht, he⟩)
  · linarith
  · linarith
  · have := D.proper.inj he; linarith

/-- The new line is above `f`, if the new height is. -/
theorem above (h1 : e ≤ (f s₀).im) (h2 : (f s₀).im < H) : Above f (dev f s₀ H) := by
  have hcl := D.proper.subset_closure_sides
  have ray : ∀ z : ℂ, z.re < 0 → e < z.im → z ∈ upSet f := by
    intro z hz1 hz2
    refine D.proper.mem_upSet_of_ray ?_
    rintro t ht ⟨u, hu⟩
    have a := congrArg Complex.re hu
    have b := congrArg Complex.im hu
    simp at a b
    have hu0 : u < 0 := by
      by_contra h
      have := D.pos u (not_lt.1 h)
      linarith
    rw [D.left u hu0.le] at b
    simp at b
    linarith
  intro z hz
  rcases D.range_iff.1 hz with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨s, hs, rfl⟩
  · refine mem_closure_of_tendsto (f := fun n : ℕ => z - ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) (b := atTop) ?_
      (Eventually.of_forall fun n => ray _ ?_ ?_)
    · have := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa using tendsto_const_nhds.sub this
    · have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      simp only [Complex.sub_re, Complex.ofReal_re]; linarith
    · simp only [Complex.sub_im, Complex.ofReal_im, sub_zero]; linarith
  · rw [uIcc_of_le h2.le] at h'
    rcases h'.1.eq_or_lt with h3 | h3
    · have : z = f s₀ := Complex.ext (h.trans D.re0.symm) h3.symm
      rw [this]; exact (hcl ⟨_, rfl⟩).1
    refine mem_closure_of_tendsto (f := fun n : ℕ => z - ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) (b := atTop) ?_
      (Eventually.of_forall fun n => ray _ ?_ ?_)
    · have := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa using tendsto_const_nhds.sub this
    · have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      simp only [Complex.sub_re, Complex.ofReal_re]; linarith
    · simp only [Complex.sub_im, Complex.ofReal_im, sub_zero]; linarith
  · exact (hcl ⟨_, rfl⟩).1

end Dev

end IGBlueprint.Lib.N79_1RulHld
