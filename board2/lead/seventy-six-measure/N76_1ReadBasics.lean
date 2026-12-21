import IGBlueprint.Fields
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Deterministic inputs for the approved local quantum measure encoding.
The guarded scalar limit is Borel, and the exact radial mollifier has
positive finite normalization and smooth compact support. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N76_1ReadBasics

/-- The explicit real-sequence limit with zero default is measurable
for every measurable family of real pairings. -/
theorem measurable_scalarChoice {A : Type*} [MeasurableSpace A] {a : ℕ → A → ℝ}
    (ha : ∀ n, Measurable (a n)) :
    Measurable fun x => if h : ∃ v, Tendsto (fun n => a n x) atTop (𝓝 v) then h.choose else 0 := by
  have hlim : Measurable fun x => limUnder atTop (fun n => a n x) :=
    (StronglyMeasurable.limUnder fun n => (ha n).stronglyMeasurable).measurable
  have hset := measurableSet_exists_tendsto (l:=atTop) ha
  have he : (fun x => if h : ∃ v, Tendsto (fun n => a n x) atTop (𝓝 v) then h.choose else 0) =
      fun x => if ∃ v, Tendsto (fun n => a n x) atTop (𝓝 v) then limUnder atTop (fun n => a n x) else 0 := by
    funext x
    by_cases hx : ∃ v, Tendsto (fun n => a n x) atTop (𝓝 v)
    · rw [dif_pos hx,if_pos hx,hx.choose_spec.limUnder_eq]
    · rw [dif_neg hx,if_neg hx]
  rw [he]
  exact Measurable.ite hset hlim measurable_const

/-- The actual closed-ball containment predicate is Borel, including
at the available radius and for an empty complement. -/
theorem measurableSet_ball_inside {E : Type*} [MetricSpace E] [ProperSpace E]
    [MeasurableSpace E] [BorelSpace E] {O : Set E} (hO : IsOpen O) :
    MeasurableSet {p : E × ℝ | closedBall p.1 p.2 ⊆ O} := by
  by_cases hne : Oᶜ.Nonempty
  · have he : {p : E × ℝ | closedBall p.1 p.2 ⊆ O} =
        {p : E × ℝ | p.2 < infDist p.1 Oᶜ} := by
      ext p
      constructor
      · intro hp
        by_contra h
        obtain ⟨y,hy,hd⟩ := hO.isClosed_compl.exists_infDist_eq_dist hne p.1
        have hball : y∈closedBall p.1 p.2 := by
          rw [mem_closedBall,dist_comm,←hd]
          exact le_of_not_gt h
        exact hy (hp hball)
      · intro hp y hy
        by_contra h
        have hdist := infDist_le_dist_of_mem (show y∈Oᶜ from h) (x:=p.1)
        exact (not_le_of_gt hp) (hdist.trans (by simpa [dist_comm] using hy))
    rw [he]
    exact measurableSet_lt measurable_snd ((continuous_infDist_pt Oᶜ).measurable.comp measurable_fst)
  · have he : O = univ := by
      apply Set.eq_univ_of_forall
      intro x
      by_contra hx
      exact hne ⟨x,hx⟩
    rw [he]
    simp

/-- The exact frozen mollifier is the standard smooth exponential glue
evaluated at one minus the squared Euclidean norm. -/
theorem radial_mollifier_eq :
    (fun z : ℂ => if ‖z‖<1 then Real.exp (-(1-‖z‖^2)⁻¹) else 0) =
      expNegInvGlue ∘ fun z : ℂ => 1-‖z‖^2 := by
  funext z
  by_cases h : ‖z‖<1
  · have hp : 0<1-‖z‖^2 := by nlinarith [norm_nonneg z]
    simp [Function.comp_apply,expNegInvGlue,h,not_le_of_gt hp]
  · have hp : 1-‖z‖^2≤0 := by nlinarith [le_of_not_gt h,norm_nonneg z]
    simp [Function.comp_apply,expNegInvGlue,h,hp]

theorem radial_mollifier_smooth :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : ℂ => if ‖z‖<1 then Real.exp (-(1-‖z‖^2)⁻¹) else 0) := by
  rw [radial_mollifier_eq]
  exact expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

theorem radial_mollifier_support :
    HasCompactSupport (fun z : ℂ => if ‖z‖<1 then Real.exp (-(1-‖z‖^2)⁻¹) else 0) := by
  apply (isCompact_closedBall (0:ℂ) 1).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  rw [mem_closedBall,dist_zero_right]
  by_contra hn
  exact hz (if_neg (not_lt_of_ge (le_of_not_ge hn)))

theorem radial_mollifier_normalizer :
    0<∫ z : ℂ, if ‖z‖<1 then Real.exp (-(1-‖z‖^2)⁻¹) else 0 := by
  apply radial_mollifier_smooth.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    radial_mollifier_support
  · intro z
    change 0 ≤ (if ‖z‖ < 1 then Real.exp (-(1-‖z‖^2)⁻¹) else 0)
    split_ifs
    · exact (Real.exp_pos _).le
    · exact le_rfl
  · exact (show (if ‖(0:ℂ)‖<1 then Real.exp (-(1-‖(0:ℂ)‖^2)⁻¹) else 0)≠0 from by
      simp [Real.exp_ne_zero])

end IGBlueprint.Lib.N76_1ReadBasics

#print axioms IGBlueprint.Lib.N76_1ReadBasics.measurable_scalarChoice
#print axioms IGBlueprint.Lib.N76_1ReadBasics.measurableSet_ball_inside
#print axioms IGBlueprint.Lib.N76_1ReadBasics.radial_mollifier_smooth
#print axioms IGBlueprint.Lib.N76_1ReadBasics.radial_mollifier_normalizer
