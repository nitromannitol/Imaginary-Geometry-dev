import IGBlueprint.Lib.N76_1CircleRead
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! The inner truncation in the strip is a genuine compactly supported
smooth test, with exact full-plane circle mollification and smooth
lower-bank cutoff. Its joint field/center/radius reading is Borel. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set Metric Complex
open scoped Classical

namespace IGBlueprint.Lib.N76_1InwardRead

open N76_1CircleRead N76_1CircleKernel

/-- The full-plane circle mollifier needs no boundary guard. -/
theorem circleTest_plane_apply {δ : ℝ} (hδ : 0<δ) (p : ℂ × ℝ) (z : ℂ) :
    asTest ⊤ (circleKernel δ p) z=circleKernel δ p z := by
  exact Classical.epsilon_spec (show ∃ f : PlaneTest,∀ z,f z=circleKernel δ p z from
    ⟨⟨circleKernel δ p,circleKernel_smooth hδ p,circleKernel_compact hδ p,subset_univ _⟩,fun _=>rfl⟩) z

/-- The exact lower truncation has smoothness and support in the open
strip for every admissible radius, including at n=0 and j=0. -/
theorem inward_test_good (n j : ℕ) {p : ℝ × ℝ} (hp : p.2∈Ioo (0:ℝ) 1) :
    let δ : ℝ := ((n:ℝ)+1)⁻¹
    let f := fun w : ℂ => Real.smoothTransition ((j:ℝ)*w.im-1)*circleKernel δ ((p.1:ℂ),p.2) w
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ HasCompactSupport f ∧ tsupport f⊆{w : ℂ | 0<w.im ∧ w.im<Real.pi} := by
  intro δ f
  have hδ : 0<δ := by positivity
  have hδ1 : δ≤1 := inv_le_one_of_one_le₀ (by dsimp [δ]; linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w : ℂ=>Real.smoothTransition ((j:ℝ)*w.im-1)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul (Complex.imCLM.contDiff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Complex.imCLM)).sub contDiff_const)
  have hK := circleKernel_compact hδ ((p.1:ℂ),p.2)
  have hB := circleKernel_support hδ ((p.1:ℂ),p.2)
  rw [abs_of_pos hp.1] at hB
  refine ⟨hs.mul (circleKernel_smooth hδ _),hK.mul_left,?_⟩
  have hlow : tsupport f⊆{w : ℂ | 1≤(j:ℝ)*w.im} := by
    apply closure_minimal _ (isClosed_le continuous_const (continuous_const.mul Complex.continuous_im))
    intro w hw
    by_contra hn
    change ¬ 1≤(j:ℝ)*w.im at hn
    exact hw (by change Real.smoothTransition ((j:ℝ)*w.im-1)*_ = 0
                 rw [Real.smoothTransition.zero_of_nonpos (by linarith),zero_mul])
  intro w hw
  have hlow' := hlow hw
  have hhigh : ‖w-(p.1:ℂ)‖≤p.2+δ := by
    simpa only [dist_eq_norm] using (mem_closedBall.1 (hB (tsupport_mul_subset_right hw)))
  have him : |w.im|≤p.2+δ := by
    have he := Complex.abs_im_le_norm (w-(p.1:ℂ))
    simpa using he.trans hhigh
  refine ⟨?_,?_⟩
  · by_contra! h
    have hprod := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg j) h
    exact not_le_of_gt (show 0< (1:ℝ) by norm_num) (hlow'.trans hprod)
  · linarith [le_abs_self w.im,hp.2,Real.pi_gt_three]

/-- The exact guarded inner truncation, with the factor two in the
frozen definition, is measurable for every field sample. -/
theorem measurable_inward_term {U : Window} (hU : points U={w : ℂ | 0<w.im ∧ w.im<Real.pi})
    (n j : ℕ) :
    let δ : ℝ := ((n:ℝ)+1)⁻¹
    Measurable fun p : Fld U × ℝ × ℝ=> if p.2.2∈Ioo (0:ℝ) 1 then
      2*p.1 (asTest U (fun w => Real.smoothTransition ((j:ℝ)*w.im-1)*asTest ⊤ (circleKernel δ ((p.2.1:ℂ),p.2.2)) w)) else 0 := by
  intro δ
  have hδ : 0<δ := by positivity
  let E : Set (ℝ × ℝ) := {p | p.2∈Ioo (0:ℝ) 1}
  let f (p : ℝ × ℝ) (w : ℂ) := Real.smoothTransition ((j:ℝ)*w.im-1)*circleKernel δ ((p.1:ℂ),p.2) w
  have hE : MeasurableSet E := measurable_snd measurableSet_Ioo
  have hf (w : ℂ) : Measurable fun p => f p w := by
    exact (measurable_circleKernel δ w).comp ((Complex.continuous_ofReal.measurable.comp measurable_fst).prodMk measurable_snd) |>.const_mul _
  have hgood (p : ℝ × ℝ) (hp : p∈E) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f p) ∧ HasCompactSupport (f p) ∧ tsupport (f p)⊆points U := by
    rw [hU]
    exact inward_test_good n j hp
  have hm := (measurable_guarded_pairing hE hf hgood).const_mul 2
  simpa only [f,E,mem_setOf_eq,mul_ite,mul_zero,circleTest_plane_apply hδ] using hm

end IGBlueprint.Lib.N76_1InwardRead

#print axioms IGBlueprint.Lib.N76_1InwardRead.circleTest_plane_apply
#print axioms IGBlueprint.Lib.N76_1InwardRead.inward_test_good
#print axioms IGBlueprint.Lib.N76_1InwardRead.measurable_inward_term
