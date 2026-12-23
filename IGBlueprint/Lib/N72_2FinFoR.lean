import IGBlueprint.Lib.N72_2FinFoC

/-!
# Node 72.2, FollowStep: the branch of the logarithm off a polygon

`chain p l` is the polygon through `p :: l`, continued by a vertical ray. `brL z l` is the branch of `log (1 - w/z)` off this polygon which is
the principal one on the closed lower half-plane.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Set Topology Metric InteractingSLE
open scoped NNReal ENNReal ComplexConjugate Interval

namespace IGBlueprint.Lib.N72_2Fin.Fo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.SW IGBlueprint.Lib.WinDet IGBlueprint.Lib.GapPath
  IGBlueprint.Lib.ChartPath IGBlueprint.Lib.N21_1Pair
open QuantumZipper (fwdMap fwdHull)
open InteractingSLE.MartChar.RealFlow (rightImg)
open IGBlueprint.Lib.N24_1Fin

/-- The polygon through `p :: l`, continued by a vertical ray. -/
def chain : ℂ → List ℂ → Set ℂ
  | p, [] => {w | ∃ s : ℝ, 0 ≤ s ∧ w = p + s * Complex.I}
  | p, q :: l => segment ℝ p q ∪ chain q l

/-- The branch of `log ((w - p) i)` off the polygon. -/
def chLog : ℂ → List ℂ → ℂ → ℂ
  | p, [], w => Complex.log ((w - p) * Complex.I)
  | p, q :: l, w => Complex.log ((w - p) / (w - q)) + chLog q l w

theorem chain_nil_eq (p : ℂ) : chain p [] = (fun s : ℝ => p + s * Complex.I) '' Ici 0 := by
  ext w; constructor
  · rintro ⟨s, hs, rfl⟩; exact ⟨s, hs, rfl⟩
  · rintro ⟨s, hs, rfl⟩; exact ⟨s, hs, rfl⟩

theorem mem_chain (p : ℂ) (l : List ℂ) : p ∈ chain p l := by
  cases l with
  | nil => exact ⟨0, le_rfl, by simp⟩
  | cons q l => exact Or.inl (left_mem_segment ℝ p q)

theorem isClosed_chain (p : ℂ) (l : List ℂ) : IsClosed (chain p l) := by
  induction l generalizing p with
  | nil =>
    have : chain p [] = {w : ℂ | w.re = p.re ∧ p.im ≤ w.im} := by
      ext w; constructor
      · rintro ⟨s, hs, rfl⟩; simp [hs]
      · rintro ⟨h1, h2⟩
        refine ⟨w.im - p.im, by linarith, ?_⟩
        apply Complex.ext <;> simp [h1]
    rw [this]
    exact (isClosed_eq Complex.continuous_re continuous_const).inter (isClosed_le continuous_const Complex.continuous_im)
  | cons q l ih =>
    refine IsClosed.union ?_ (ih q)
    rw [segment_eq_image]
    exact (isCompact_Icc.image (by fun_prop)).isClosed

theorem isPreconnected_chain (p : ℂ) (l : List ℂ) : IsPreconnected (chain p l) := by
  induction l generalizing p with
  | nil => rw [chain_nil_eq]; exact isPreconnected_Ici.image _ (by fun_prop)
  | cons q l ih =>
    exact IsPreconnected.union q (right_mem_segment ℝ p q) (mem_chain q l) (convex_segment p q).isPreconnected (ih q)

theorem chain_H {p : ℂ} {l : List ℂ} (hp : 0 < p.im) (hl : ∀ q ∈ l, 0 < q.im) : ∀ w ∈ chain p l, 0 < w.im := by
  induction l generalizing p with
  | nil => rintro w ⟨s, hs, rfl⟩; simp; linarith
  | cons q l ih =>
    rintro w (hw | hw)
    · exact (convex_halfSpace_im_gt 0).segment_subset hp (hl q (by simp)) hw
    · exact ih (hl q (by simp)) (fun r hr => hl r (by simp [hr])) w hw

/-- The polygon goes to infinity. -/
theorem chain_far (p : ℂ) (l : List ℂ) (R : ℝ) : ∃ w ∈ chain p l, R < ‖w‖ := by
  induction l generalizing p with
  | nil =>
    refine ⟨p + (|R| + |p.im| + 1 : ℝ) * Complex.I, ⟨_, by positivity, rfl⟩, ?_⟩
    refine lt_of_lt_of_le ?_ (Complex.abs_im_le_norm _)
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    simp
    linarith [le_abs_self R, neg_abs_le p.im]
  | cons q l ih =>
    obtain ⟨w, hw, h⟩ := ih q
    exact ⟨w, Or.inr hw, h⟩

theorem slit_ray {p w : ℂ} (hw : w ∉ chain p []) : (w - p) * Complex.I ∈ Complex.slitPlane := by
  by_contra h
  rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at h
  apply hw
  have h1 := h.1; have h2 := h.2
  simp at h1 h2
  refine ⟨w.im - p.im, by linarith, ?_⟩
  apply Complex.ext
  · simp; linarith
  · simp

theorem slit_seg {p q w : ℂ} (hw : w ∉ segment ℝ p q) : (w - p) / (w - q) ∈ Complex.slitPlane := by
  have hq : w - q ≠ 0 := fun h => hw (by rw [sub_eq_zero.1 h]; exact right_mem_segment ℝ p q)
  by_contra h
  rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at h
  apply hw
  set t : ℝ := -((w - p) / (w - q)).re with ht
  have ht0 : 0 ≤ t := by rw [ht]; linarith [h.1]
  have e : (w - p) / (w - q) = -(t : ℂ) := by
    apply Complex.ext
    · simp [ht]
    · simp [h.2]
  rw [div_eq_iff hq] at e
  have h1 : (0 : ℝ) < 1 + t := by linarith
  refine ⟨1 / (1 + t), t / (1 + t), by positivity, by positivity, by field_simp, ?_⟩
  have h2 : (1 + t : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
  simp only [Complex.real_smul]
  push_cast
  field_simp
  linear_combination -e

theorem exp_chLog {p : ℂ} {l : List ℂ} {w : ℂ} (hw : w ∉ chain p l) : Complex.exp (chLog p l w) = (w - p) * Complex.I := by
  induction l generalizing p with
  | nil => exact Complex.exp_log (Complex.slitPlane_ne_zero (slit_ray hw))
  | cons q l ih =>
    have h1 : w ∉ segment ℝ p q := fun h => hw (Or.inl h)
    have h2 : w ∉ chain q l := fun h => hw (Or.inr h)
    have hq : w - q ≠ 0 := fun h => h2 (by rw [sub_eq_zero.1 h]; exact mem_chain q l)
    rw [chLog, Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero (slit_seg h1)), ih h2]
    field_simp

theorem analyticAt_chLog {p : ℂ} {l : List ℂ} {w : ℂ} (hw : w ∉ chain p l) : AnalyticAt ℂ (chLog p l) w := by
  induction l generalizing p with
  | nil => exact ((analyticAt_id.sub analyticAt_const).mul analyticAt_const).clog (slit_ray hw)
  | cons q l ih =>
    have h1 : w ∉ segment ℝ p q := fun h => hw (Or.inl h)
    have h2 : w ∉ chain q l := fun h => hw (Or.inr h)
    have hq : w - q ≠ 0 := fun h => h2 (by rw [sub_eq_zero.1 h]; exact mem_chain q l)
    exact (((analyticAt_id.sub analyticAt_const).div (analyticAt_id.sub analyticAt_const) hq).clog (slit_seg h1)).add (ih h2)

/-- **The branch of `log (1 - w/z)` off the polygon from the pole**, zero at `0`. -/
def brL (z : ℂ) (l : List ℂ) (w : ℂ) : ℂ := chLog z l w - chLog z l 0

section Branch

variable {z : ℂ} {l : List ℂ} (hz : 0 < z.im) (hl : ∀ q ∈ l, 0 < q.im)
include hz hl

theorem low_notMem {w : ℂ} (hw : w.im ≤ 0) : w ∉ chain z l := fun h => absurd (chain_H hz hl w h) (not_lt.2 hw)

theorem exp_brL {w : ℂ} (hw : w ∉ chain z l) : Complex.exp (brL z l w) = 1 - w / z := by
  have h0 : z ≠ 0 := fun h => by simp [h] at hz
  rw [brL, Complex.exp_sub, exp_chLog hw, exp_chLog (low_notMem hz hl (by simp))]
  field_simp
  ring

theorem analyticAt_brL {w : ℂ} (hw : w ∉ chain z l) : AnalyticAt ℂ (brL z l) w := (analyticAt_chLog hw).sub analyticAt_const

/-- On the closed lower half-plane the branch is the principal one. -/
theorem brL_low {w : ℂ} (hw : w.im ≤ 0) : brL z l w = poleLog z w := by
  have h0 : z ≠ 0 := fun h => by simp [h] at hz
  have hcv : Convex ℝ {v : ℂ | v.im ≤ 0} := convex_halfSpace_im_le 0
  have c1 : ContinuousOn (fun v => brL z l v - poleLog z v) {v : ℂ | v.im ≤ 0} := fun v hv => by
    refine ((analyticAt_brL hz hl (low_notMem hz hl hv)).continuousAt.sub ?_).continuousWithinAt
    exact ((analyticAt_const.sub (analyticAt_id.div_const)).clog (slit_low hz (lt_of_le_of_lt hv hz))).continuousAt
  have c2 : ∀ v ∈ {v : ℂ | v.im ≤ 0}, ∃ n : ℤ, brL z l v - poleLog z v = n * (2 * Real.pi * Complex.I) := fun v hv => by
    refine Complex.exp_eq_one_iff.1 ?_
    have hs := slit_low hz (lt_of_le_of_lt hv hz)
    rw [Complex.exp_sub, exp_brL hz hl (low_notMem hz hl hv), poleLog, Complex.exp_log (Complex.slitPlane_ne_zero hs)]
    exact div_self (Complex.slitPlane_ne_zero hs)
  have c3 : ContinuousOn (fun v => ((brL z l v - poleLog z v) / (2 * Real.pi * Complex.I)).re) {v : ℂ | v.im ≤ 0} :=
    Complex.continuous_re.comp_continuousOn (c1.div_const _)
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have c4 : ∀ v ∈ {v : ℂ | v.im ≤ 0}, ∃ n : ℤ, ((brL z l v - poleLog z v) / (2 * Real.pi * Complex.I)).re = n := fun v hv => by
    obtain ⟨n, hn⟩ := c2 v hv
    exact ⟨n, by rw [hn, mul_div_cancel_right₀ _ hpi]; simp⟩
  have h00 : brL z l 0 - poleLog z 0 = 0 := by simp [brL, poleLog]
  have c5 : ((brL z l w - poleLog z w) / (2 * Real.pi * Complex.I)).re = 0 := by
    have := hcv.isPreconnected.image _ c3
    by_contra hne
    obtain ⟨n, hn⟩ := c4 w hw
    have z0 : (0 : ℝ) ∈ (fun v => ((brL z l v - poleLog z v) / (2 * Real.pi * Complex.I)).re) '' {v : ℂ | v.im ≤ 0} :=
      ⟨0, by simp, by show ((brL z l 0 - poleLog z 0) / (2 * Real.pi * Complex.I)).re = 0; rw [h00]; simp⟩
    have hI := this.Icc_subset z0 ⟨w, hw, rfl⟩
    have hI' := this.Icc_subset ⟨w, hw, rfl⟩ z0
    simp only [hn] at hI hI' hne
    have hn0 : n ≠ 0 := fun h => hne (by simp [h])
    rcases lt_or_gt_of_ne hn0 with h | h
    · have h1 : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
      obtain ⟨v, hv, hv'⟩ := hI' (show (-(1/2) : ℝ) ∈ _ from ⟨by linarith, by norm_num⟩)
      obtain ⟨m, hm⟩ := c4 v hv
      simp only at hv'
      rw [hm] at hv'
      have : (2 * m : ℝ) = -1 := by linarith
      have : (2 * m : ℤ) = -1 := by exact_mod_cast this
      omega
    · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast h
      obtain ⟨v, hv, hv'⟩ := hI (show (1/2 : ℝ) ∈ _ from ⟨by norm_num, by linarith⟩)
      obtain ⟨m, hm⟩ := c4 v hv
      simp only at hv'
      rw [hm] at hv'
      have : (2 * m : ℝ) = 1 := by linarith
      have : (2 * m : ℤ) = 1 := by exact_mod_cast this
      omega
  obtain ⟨n, hn⟩ := c2 w hw
  rw [hn, mul_div_cancel_right₀ _ hpi] at c5
  have : n = 0 := by exact_mod_cast (by simpa using c5 : (n : ℝ) = 0)
  rw [this] at hn
  exact sub_eq_zero.1 (by rw [hn]; simp)

theorem brL_real (x : ℝ) : (brL z l x).im = (poleLog z x).im := by rw [brL_low hz hl (by simp)]

/-- The other branch by reflection. -/
theorem conj_brL {w : ℂ} (hw : 0 ≤ w.im) : conj (brL z l (conj w)) = poleLog (conj z) w := by
  rw [brL_low hz hl (by simpa using hw)]
  unfold poleLog
  have hs := slit_conj hz hw
  rw [← Complex.log_conj]
  · congr 1; simp
  · have h2 := slit_low (w := conj w) hz (by simp; linarith)
    exact (Complex.mem_slitPlane_iff_arg.1 h2).1

end Branch

end IGBlueprint.Lib.N72_2Fin.Fo
