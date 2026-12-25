import MoT.S05M4A
import MoT.Sk04Def

/-!
# 5.M4, part D: the places of the sizes exist (text 07-charts 112 to 120)

For a thick wedge and a cone from `Sk04.Grows` (4.L5). For a finite bead from: finite area, no mass on circles about the root, full support.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S05M4

theorem root_grows {A : ℝ → ℝ≥0∞} (H : Sk04.Grows A) {m : ℝ≥0∞} (h0 : 0 < m) (h1 : m < ⊤) : ∃ x, IsRoot A m x :=
  root H.cont H.mono H.zero H.top h0 h1

/-- **A finite bead**: half the area is attained at exactly one distance from the opening. -/
theorem root_half {μ : Measure ℂ} (hH : μ (points hWin)ᶜ = 0) (h0 : 0 < μ univ) (h1 : μ univ < ⊤) (hs : ∀ r : ℝ, μ (Metric.sphere 0 r) = 0)
    (hp : ∀ B ⊆ points hWin, IsOpen B → B.Nonempty → 0 < μ B) : ∃ x, IsRoot (fun a => μ (Metric.ball 0 a)) (μ univ / 2) x := by
  have hf : IsFiniteMeasure μ := ⟨h1⟩
  have lim : ∀ {l : Filter ℝ} [l.IsCountablyGenerated] {S : Set ℂ}, MeasurableSet S →
      (∀ᵐ z ∂μ, ∀ᶠ a in l, z ∈ Metric.ball (0 : ℂ) a ↔ z ∈ S) → Tendsto (fun a => μ (Metric.ball 0 a)) l (𝓝 (μ S)) := fun hS h =>
    tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure _ hS (fun _ => measurableSet_ball) h
  refine root (lo := 0) (hi := μ univ) (fun a ha => ?_) (fun a ha b hb hab => ?_) ?_ ?_ (ENNReal.half_pos h0.ne') (ENNReal.half_lt_self h0.ne' h1.ne)
  · -- no mass on the circle of radius `a`
    have h2 : ∀ᵐ z ∂μ, z ∉ Metric.sphere (0 : ℂ) a := by rw [ae_iff]; simpa only [not_not, ofPred_mem_eq] using hs a
    refine ((lim measurableSet_ball (h2.mono fun z hz => ?_) : Tendsto _ (𝓝 a) _)).mono_left nhdsWithin_le_nhds
    simp only [mem_ball_zero_iff]
    rw [mem_sphere_zero_iff_norm] at hz
    rcases lt_or_gt_of_ne hz with h | h
    · exact (eventually_gt_nhds h).mono fun b hb => iff_of_true hb h
    · exact (eventually_lt_nhds h).mono fun b hb => iff_of_false hb.not_gt h.not_gt
  · -- a half-ring has mass
    have ha' : (0 : ℝ) < a := ha
    set O : Set ℂ := {z | a < ‖z‖ ∧ ‖z‖ < b} ∩ points hWin
    have hO : IsOpen O := ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)).inter hWin.isOpen
    have hne : O.Nonempty := by
      refine ⟨((a + b) / 2 : ℝ) * Complex.I, ?_, ?_⟩
      · show a < ‖_‖ ∧ ‖_‖ < b
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        constructor <;> linarith
      · show 0 < (((a + b) / 2 : ℝ) * Complex.I).im
        rw [Complex.im_ofReal_mul, Complex.I_im]
        linarith
    have hd : Disjoint (Metric.ball (0 : ℂ) a) O := disjoint_left.2 fun z hz hz' => (mem_ball_zero_iff.1 hz).not_gt hz'.1.1
    calc μ (Metric.ball 0 a) < μ (Metric.ball 0 a) + μ O := ENNReal.lt_add_right (measure_ne_top _ _) (hp O inter_subset_right hO hne).ne'
      _ = μ (Metric.ball 0 a ∪ O) := (measure_union hd hO.measurableSet).symm
      _ ≤ μ (Metric.ball 0 b) := measure_mono (union_subset (Metric.ball_subset_ball hab.le) fun z hz => mem_ball_zero_iff.2 hz.1.2)
  · rw [← measure_empty (μ := μ)]
    have h2 : ∀ᵐ z ∂μ, z ∈ points hWin := hH
    refine lim MeasurableSet.empty (h2.mono fun z hz => ?_)
    have hz0 : 0 < ‖z‖ := norm_pos_iff.2 (by rintro rfl; exact lt_irrefl (0 : ℝ) hz)
    filter_upwards [Ioo_mem_nhdsGT hz0] with a ha
    exact iff_of_false (fun h => (mem_ball_zero_iff.1 h).not_gt ha.2) (notMem_empty z)
  · refine lim MeasurableSet.univ (ae_of_all _ fun z => ?_)
    exact (eventually_gt_atTop ‖z‖).mono fun a ha => iff_of_true (mem_ball_zero_iff.2 ha) (mem_univ z)

end MoT.S05M4
