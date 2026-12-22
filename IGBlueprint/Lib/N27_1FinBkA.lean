import IGBlueprint.Lib.N29_7FinLoc
import IGBlueprint.Lib.N29_8FinMean

/-!
# Node 27.1: the two banks of a stopped ray and their times

`exists_times`: on the right bank `Rb` and on the left bank `Lb` of the cover chart `Psi e t` of a fine plane
ray, the chart value at `y` is the point of the tip line at a time `T y`. The time decreases strictly on the
right bank and increases strictly on the left bank.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N27_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_6Fin
open IGBlueprint.Lib.N29_7Fin (Psi Vis Lam arc exp_real inv_exp bank_lower bank_upper vis_shift Psi_period)

variable {e : PlaneRay}

/-- The right bank of the past up to `t`, in the cover chart. -/
def Rb (e : PlaneRay) (t : ℝ) : Set ℝ := {y | y + e.U t ∈ Ioo 0 (2 * π - e.X t)}

/-- The left bank of the past up to `t`, in the cover chart. -/
def Lb (e : PlaneRay) (t : ℝ) : Set ℝ := {y | y + e.U t ∈ Ioo (-e.X t) 0}

theorem isOpen_Rb (e : PlaneRay) (t : ℝ) : IsOpen (Rb e t) := isOpen_Ioo.preimage (by fun_prop)
theorem isOpen_Lb (e : PlaneRay) (t : ℝ) : IsOpen (Lb e t) := isOpen_Ioo.preimage (by fun_prop)

theorem inv_of_vis (h : N29_7Fin.Fine e) {t y : ℝ} (hv : Vis e t (y : ℂ)) :
    e.inv t (cpt y) = pt (cexp (Psi e t (y : ℂ))) := N29_7Fin.inv_cpt h.gen hv

theorem vis_of_val (h : N29_7Fin.Fine e) {t y r : ℝ} (hy : e.inv t (cpt y) = pt (e.η r)) : Vis e t (y : ℂ) := by
  refine ⟨by simp, fun h0 => h.ne r ?_⟩
  rw [exp_real] at h0
  exact OnePoint.coe_injective (hy.symm.trans h0)

theorem time_unique {t c c' : ℝ} (h1 : c ≤ t) (h2 : ∀ s, c < s → s ≤ t → e.η s ≠ e.η c) (h1' : c' ≤ t)
    (h2' : ∀ s, c' < s → s ≤ t → e.η s ≠ e.η c') (he : e.η c = e.η c') : c = c' := by
  rcases lt_trichotomy c c' with h | h | h
  · exact (h2 c' h h1' he.symm).elim
  · exact h
  · exact (h2' c h h1 he).elim

theorem right_times (h : N29_7Fin.Fine e) (t : ℝ) : ∃ T : ℝ → ℝ,
    (∀ y ∈ Rb e t, Vis e t (y : ℂ) ∧ Psi e t (y : ℂ) = e.tipLog (T y) ∧ T y ≤ t) ∧ StrictAntiOn T (Rb e t) := by
  by_cases hX : e.X t < 2 * π
  swap
  · refine ⟨fun _ => 0, fun y hy => ?_, fun y hy => ?_⟩ <;> exact absurd (hy.1.trans hy.2) (by linarith)
  obtain ⟨T, hT⟩ := exists_bank h.good (t := t) (s := .right) hX
  have hd : 0 < 2 * π - e.X t := by linarith
  let x : ℝ → ℝ := fun y => 1 - (y + e.U t) / (2 * π - e.X t)
  have hx : ∀ y ∈ Rb e t, x y ∈ Ioo (0 : ℝ) 1 := fun y hy => by
    have h1 := div_pos hy.1 hd
    have h2 : (y + e.U t) / (2 * π - e.X t) < 1 := (div_lt_one hd).2 hy.2
    exact ⟨by simp only [x]; linarith, by simp only [x]; linarith⟩
  have ho : ∀ y, off e t .right (x y) - e.U t = y := fun y => by
    simp only [off, Side.select, reduceCtorEq, ite_false, x]
    field_simp
    ring
  refine ⟨T ∘ x, fun y hy => ?_, fun y hy y' hy' hyy => hT.mono (hx y' hy') (hx y hy) ?_⟩
  · have h1 := hT.val _ (hx y hy)
    unfold face at h1
    rw [ho] at h1
    have hv := vis_of_val h h1
    obtain ⟨c, hc, hcz, hP⟩ := bank_lower h hv hy
    have h2 : e.η c = e.η (T (x y)) := by
      rw [hcz]; exact OnePoint.coe_injective ((inv_of_vis h hv).symm.trans h1)
    have := time_unique hc.1 hc.2 (hT.le _ (hx y hy)) (hT.last _ (hx y hy)) h2
    exact ⟨hv, by rw [hP, this]; rfl, hT.le _ (hx y hy)⟩
  · simp only [x]
    have := (div_lt_div_iff_of_pos_right hd).2 (show y + e.U t < y' + e.U t by linarith)
    linarith

theorem left_times (h : N29_7Fin.Fine e) (t : ℝ) : ∃ T : ℝ → ℝ,
    (∀ y ∈ Lb e t, Vis e t (y : ℂ) ∧ Psi e t (y : ℂ) = e.tipLog (T y) ∧ T y ≤ t) ∧ StrictMonoOn T (Lb e t) := by
  by_cases hX : 0 < e.X t
  swap
  · refine ⟨fun _ => 0, fun y hy => ?_, fun y hy => ?_⟩ <;> exact absurd (hy.1.trans hy.2) (by linarith)
  obtain ⟨T, hT⟩ := exists_bank h.good (t := t) (s := .left) hX
  let x : ℝ → ℝ := fun y => (y + e.U t + e.X t) / e.X t
  have hx : ∀ y ∈ Lb e t, x y ∈ Ioo (0 : ℝ) 1 := fun y hy =>
    ⟨div_pos (by linarith [hy.1]) hX, (div_lt_one hX).2 (by linarith [hy.2])⟩
  have ho : ∀ y, off e t .left (x y) - e.U t = y + 2 * π := fun y => by
    simp only [off, Side.select, ite_true, x]
    field_simp
    ring
  refine ⟨T ∘ x, fun y hy => ?_, fun y hy y' hy' hyy => hT.mono (hx y hy) (hx y' hy') ?_⟩
  · have h1 := hT.val _ (hx y hy)
    unfold face at h1
    rw [ho] at h1
    have hv := vis_of_val h h1
    obtain ⟨c, hc, hcz, hP⟩ := bank_upper h hv ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have h2 : e.η c = e.η (T (x y)) := by
      rw [hcz]; exact OnePoint.coe_injective ((inv_of_vis h hv).symm.trans h1)
    have h3 := time_unique hc.1 hc.2 (hT.le _ (hx y hy)) (hT.last _ (hx y hy)) h2
    have hv' : Vis e t (y : ℂ) := by
      have := vis_shift hv 1
      rwa [show y + 2 * π - 2 * π * ((1 : ℤ) : ℝ) = y by push_cast; ring] at this
    refine ⟨hv', ?_, hT.le _ (hx y hy)⟩
    have h4 := Psi_period e t (y : ℂ) 1
    have h5 : ((y + 2 * π : ℝ) : ℂ) = (y : ℂ) + 2 * π * ((1 : ℤ) : ℂ) := by push_cast; ring
    rw [h5, h4, h3] at hP
    show _ = e.tipLog (T (x y))
    have h6 : (2 * π * ((1 : ℤ) : ℂ) * I : ℂ) = 2 * π * I := by push_cast; ring
    rw [h6] at hP
    exact sub_left_injective hP
  · exact (div_lt_div_iff_of_pos_right hX).2 (by linarith)

/-- **The times on the banks.** -/
theorem exists_times (h : N29_7Fin.Fine e) (t : ℝ) : ∃ T : ℝ → ℝ,
    (∀ y ∈ Rb e t ∪ Lb e t, Vis e t (y : ℂ) ∧ Psi e t (y : ℂ) = e.tipLog (T y) ∧ T y ≤ t) ∧
    StrictAntiOn T (Rb e t) ∧ StrictMonoOn T (Lb e t) := by
  classical
  obtain ⟨T₁, h1, h2⟩ := right_times h t
  obtain ⟨T₂, h3, h4⟩ := left_times h t
  have hd : ∀ y ∈ Lb e t, y ∉ Rb e t := fun y hy hy' => absurd (hy.2.trans hy'.1) (lt_irrefl _)
  refine ⟨fun y => if y ∈ Rb e t then T₁ y else T₂ y, ?_, ?_, ?_⟩
  · rintro y (hy | hy)
    · simp only [ite_eq_left hy]; exact h1 y hy
    · simp only [ite_eq_right (hd y hy)]; exact h3 y hy
  · intro y hy y' hy' hyy
    simp only [ite_eq_left hy, ite_eq_left hy']; exact h2 hy hy' hyy
  · intro y hy y' hy' hyy
    simp only [ite_eq_right (hd y hy), ite_eq_right (hd y' hy')]; exact h4 hy hy' hyy

end IGBlueprint.Lib.N27_1Fin
