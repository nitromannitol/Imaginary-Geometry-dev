import IGBlueprint.Lib.N29_4Observation
import InteractingSLE.Foundations.Brownian.Exit
import InteractingSLE.Spec.Ito.FiltrationBasic

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE InteractingSLE.Ito

/-- Stopping a continuous path at its first radius exit bounds the entire
filled prefix through the exit, including the terminal point. -/
theorem track_bounded_of_before_exit {a : HalfPath} (ha : a.valid) {R : ℝ} (hR : 0 < R)
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) ≤ exitTime (ball 0 R) a.η) :
    a.track t ⊆ closedBall 0 R := by
  unfold HalfPath.track
  rintro z ⟨s,hs,rfl⟩
  have he : (s : ℝ≥0∞) ≤ exitTime (ball 0 R) a.η := (ENNReal.coe_le_coe.2 hs.2).trans ht
  rcases he.lt_or_eq with hlt | heq
  · exact ball_subset_closedBall (mem_of_lt_exitTime hlt)
  · have hh := exitPoint_mem_closure isOpen_ball ha.1 (by rw [ha.2.1]; exact mem_ball_self hR)
      (by rw [←heq]; exact ENNReal.coe_ne_top)
    rwa [exitPoint,←heq,ENNReal.toNNReal_coe,closure_ball _ hR.ne'] at hh

/-- The filling of the stopped bounded prefix lies in the same closed ball. -/
theorem hull_bounded_of_before_exit {a : HalfPath} (ha : a.valid) {R : ℝ} (hR : 0 < R)
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) ≤ exitTime (ball 0 R) a.η) :
    fillH (a.track t) ⊆ closedBall 0 R :=
  fillH_subset_closedBall_zero (closure_minimal (track_bounded_of_before_exit ha hR ht) isClosed_closedBall)

/-- There is a bounded stopping time, observed in the null augmentation,
which on every valid sample agrees with the exit from the radius bound
capped at a fixed original time. -/
theorem exists_hull_stop {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {X : Ω → HalfPath} (hX : ∀ᵐ x ∂P, (X x).valid)
    (hA : ∀ t, Measurable[F t] fun x => (X x).η t) {R : ℝ} (hR : 0 < R) (T : ℝ≥0) :
    ∃ τ : Ω → WithTop ℝ≥0, IsStoppingTime (nullAugmented F P) τ ∧ (∀ x, τ x ≤ T) ∧
      ∀ᵐ x ∂P, τ x = min ((exitTime (ball 0 R) (X x).η : ℝ≥0∞) : WithTop ℝ≥0) T ∧
        ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ x → fillH ((X x).track t) ⊆ closedBall 0 R := by
  let good : Set Ω := {x | (X x).valid}
  let N := toMeasurable P goodᶜ
  let G := Nᶜ
  have hN0 : P N = 0 := by dsimp only [N]; rw [measure_toMeasurable]; exact ae_iff.1 hX
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hG (x : Ω) (hx : x ∈ G) : (X x).valid := by
    by_contra h; exact hx (subset_toMeasurable _ _ h)
  let η : ℝ≥0 → Ω → ℂ := fun t => G.indicator (fun x => (X x).η t)
  have hc (x : Ω) : Continuous (η · x) := by
    by_cases hx : x ∈ G
    · simpa [η,hx] using (hG x hx).1
    · simp [η,hx,continuous_const]
  have hm (t : ℝ≥0) : Measurable[nullAugmented F P t] (η t) :=
    ((hA t).mono (le_nullAugmented F P t) le_rfl).indicator (measurableSet_nullAugmented_of_null hNm hN0 t).compl
  have hex := isStoppingTime_exitTime hm hc (D := ball 0 R) isOpen_ball
  let τ : Ω → WithTop ℝ≥0 := fun x => min ((exitTime (ball 0 R) (η · x) : ℝ≥0∞) : WithTop ℝ≥0) T
  refine ⟨τ,hex.min_const _,fun _ => min_le_right _ _,?_⟩
  have hGae : ∀ᵐ x ∂P, x ∈ G := by rw [ae_iff]; simpa [G] using hN0
  filter_upwards [hGae] with x hx
  have he : (η · x) = (X x).η := by funext t; simp [η,hx]
  have hτ : τ x = min ((exitTime (ball 0 R) (X x).η : ℝ≥0∞) : WithTop ℝ≥0) T := by simp [τ,he]; rfl
  refine ⟨hτ,fun t ht => hull_bounded_of_before_exit (hG x hx) hR ?_⟩
  rw [hτ] at ht
  exact_mod_cast ht.trans (min_le_left _ _)

end IGBlueprint.Lib.N29_4
