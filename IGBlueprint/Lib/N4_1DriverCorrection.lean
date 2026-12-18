import IGBlueprint.Lib.N4_1SegmentFamily

/-! The same continuous divided difference removes the singularities
from the shared-force drift and the difference of the two noises. -/
set_option autoImplicit false
noncomputable section
open Set Metric
namespace IGBlueprint.Lib.N4_1

def driverCorrection (f : ℂ → ℂ) (w v : ℂ) : ℂ :=
  dslope (dslope f w) w v / dslope f w v

theorem correction_diag {f : ℂ → ℂ} {w : ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (ball w r)) (hr : 0 < r) :
    driverCorrection f w w = deriv (deriv f) w / (2 * deriv f w) := by
  rw [driverCorrection,dslope_same,dslope_same,deriv_deriv_eq hf hr]
  rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev]
  ring

theorem correction_off {f : ℂ → ℂ} {w v : ℂ} (h : w ≠ v) (h' : f w ≠ f v) :
    driverCorrection f w v = deriv f w / (f w - f v) - 1 / (w-v) := by
  have hd := sub_ne_zero.2 h
  have he := sub_ne_zero.2 h'
  rw [driverCorrection,dslope_of_ne _ h.symm,slope_def_field,dslope_same,
    dslope_of_ne f h.symm,slope_def_field,← neg_sub w v,← neg_sub (f w) (f v)]
  field_simp
  ring

theorem shared_force {f : ℂ → ℂ} {w v : ℂ} (h : w ≠ v) (h' : f w ≠ f v) (b : ℂ) :
    b * (deriv f w / (w-v) - deriv f w ^ 2 / (f w - f v)) =
      -b * deriv f w * driverCorrection f w v := by
  rw [correction_off h h']
  ring

theorem shared_noise {f : ℂ → ℂ} {w z : ℂ} (h : w ≠ z) (h' : f w ≠ f z)
    (a : ℝ) (ha : deriv f w = a) :
    -2 * (1 / (z-w)).im - a * (-2 * (1 / (f z - f w)).im) =
      -2 * (driverCorrection f w z).im := by
  rw [correction_off h h',ha,← neg_sub z w,← neg_sub (f z) (f w),div_neg,div_neg,
    show (a : ℂ) / (f z - f w) = a * (1 / (f z - f w)) by ring]
  simp only [Complex.sub_im,Complex.neg_im,Complex.im_ofReal_mul]
  ring

variable {X : Type} [TopologicalSpace X] {O : Set ℂ} {w v : X → ℂ}
    (ho : IsOpen O) (hc : Convex ℝ O)
    (hw : Continuous w) (hv : Continuous v) (hwO : ∀ x, w x ∈ O) (hvO : ∀ x, v x ∈ O)
    {f : X → ℂ → ℂ} (hf : ∀ x, DifferentiableOn ℂ (f x) O)
    (hi : ∀ x, InjOn (f x) O) (ha : ∀ x, deriv (f x) (w x) ≠ 0)
    (h₁ : ContinuousOn (fun p : X × ℂ => deriv (f p.1) p.2) (univ ×ˢ O))
    (h₂ : ContinuousOn (fun p : X × ℂ => deriv (deriv (f p.1)) p.2) (univ ×ˢ O))
include ho hc hw hv hwO hvO hf hi ha h₁ h₂

theorem continuous_correction :
    Continuous fun x => driverCorrection (f x) (w x) (v x) := by
  obtain ⟨hd,hd'⟩ := continuous_differences ho hc hw hv hwO hvO hf h₁ h₂
  exact hd'.div hd (fun x => dslope_ne_zero (hi x) (hwO x) (ha x) (hvO x))

theorem bounded_correction [CompactSpace X] :
    ∃ C : ℝ, 0 < C ∧ ∀ x, ‖driverCorrection (f x) (w x) (v x)‖ ≤ C := by
  have h := continuous_correction ho hc hw hv hwO hvO hf hi ha h₁ h₂
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuousOn
  exact ⟨max 1 M,zero_lt_one.trans_le (le_max_left _ _),
    fun x => (hM x (mem_univ _)).trans (le_max_right _ _)⟩

end IGBlueprint.Lib.N4_1
