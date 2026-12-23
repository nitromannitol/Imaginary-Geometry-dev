import IGBlueprint.Lib.N40_2RepTheta
import IGBlueprint.Lib.N37_4FinTipHar
import LQGMetric.Field.HarmLocA

/-!
# Node 78.1, sub-part E0: a jointly measurable value of a distribution

`exists_value`: there is one Borel function `v` of a field of the half plane and a point which, on every open set
on which the field is a harmonic function, equals this function. It is the limit of the means over small discs,
read at a countable dense set of points.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N78_Kmn

open IGBlueprint IGBlueprint.Lib LQGMetric LQGMetric.HarmLoc

theorem rad_pos (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity

/-- The normalized bump of radius `1/(n+1)` at `x`, or zero when it does not fit in the half plane. -/
def bmp (n : ℕ) (x : ℂ) : HTest :=
  if h : closedBall x (1 / ((n : ℝ) + 1)) ⊆ points hWin then
    ⟨unitBump _ (rad_pos n) x, (unitBump _ (rad_pos n) x).contDiff, (unitBump _ (rad_pos n) x).hasCompactSupport,
      (tsupport_unitBump _ (rad_pos n) x).trans h⟩
  else 0

/-- The limit of the means over small discs. -/
def val (T : HField) (x : ℂ) : ℝ := limUnder atTop fun n => T (bmp n x)

theorem measurable_val (x : ℂ) : Measurable fun T : HField => val T x :=
  (StronglyMeasurable.limUnder fun n => (measurable_distOn_apply (bmp n x)).stronglyMeasurable).measurable

theorem val_eq {T : HField} {A : Set ℂ} (hA : IsOpen A) (hAH : A ⊆ points hWin) {g : ℂ → ℝ} (hg : Harmonic A g)
    (hr : Represents T A g) {x : ℂ} (hx : x ∈ A) : val T x = g x := by
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hA x hx
  have hev : ∀ᶠ n : ℕ in atTop, T (bmp n x) = g x := by
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hδ)] with n hn
    have hB : closedBall x (1 / ((n : ℝ) + 1)) ⊆ A := (closedBall_subset_ball hn).trans hb
    have e : ∀ z, bmp n x z = unitBump _ (rad_pos n) x z := fun z => by
      unfold bmp
      rw [dite_eq_left (hB.trans hAH)]
      rfl
    have hs : tsupport (bmp n x : ℂ → ℝ) ⊆ A := by
      rw [show (bmp n x : ℂ → ℝ) = unitBump _ (rad_pos n) x from funext e]
      exact (tsupport_unitBump _ (rad_pos n) x).trans hB
    rw [hr _ hs]
    simp only [e]
    exact integral_mul_unitBump hA hg (rad_pos n) hB
  exact (tendsto_const_nhds.congr' (hev.mono fun n hn => hn.symm)).limUnder_eq

/-- **A jointly measurable value.** -/
theorem exists_value : ∃ v : HField × ℂ → ℝ, Measurable v ∧
    ∀ (T : HField) (A : Set ℂ), IsOpen A → A ⊆ points hWin → HarmonicDist T A →
      Harmonic A (fun z => v (T, z)) ∧ Represents T A (fun z => v (T, z)) := by
  obtain ⟨v, hv, he⟩ := N40_2Rep.joint_version (Ω := HField) (X := ℂ) (u := val) measurable_val
  refine ⟨v, hv, fun T A hA hAH ⟨g, hg, hr⟩ => ?_⟩
  have key : ∀ x ∈ A, v (T, x) = g x := fun x hx => by
    have h1 : val T =ᶠ[𝓝 x] g := by
      filter_upwards [hA.mem_nhds hx] with y hy using val_eq hA hAH hg hr hy
    rw [he T x ((hg x hx).1.continuousAt.congr h1.symm)]
    exact val_eq hA hAH hg hr hx
  refine ⟨fun x hx => ?_, fun φ hφ => ?_⟩
  · refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 (hg x hx)
    filter_upwards [hA.mem_nhds hx] with y hy using key y hy
  · rw [hr φ hφ]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ A
    · simp only [key z hz]
    · have h0 : φ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (hφ h)
      simp only [h0, mul_zero]

end IGBlueprint.Lib.N78_Kmn
