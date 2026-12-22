import IGBlueprint.Lib.N27_4_CapBasics
import IGBlueprint.Lib.N27_4_DiskAtlas

/-! Countable tests for a real boundary value (Node 27.4, card 153). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

def WallTest (r : ℝ) (F : ℂ → ℂ) : Prop :=
  ∀ m : ℕ, ∃ n : ℕ, ∀ i : ℕ, ‖denseHPt i‖ < r →
    (denseHPt i).im < 1 / ((n : ℝ) + 1) →
      (F (denseHPt i)).im ≤ 1 / ((m : ℝ) + 1)

theorem measurableSet_wallTest {Ω : Type} [MeasurableSpace Ω] {F : Ω → ℂ → ℂ}
    (hm : ∀ z ∈ H, Measurable fun ω => F ω z) (r : ℝ) :
    MeasurableSet {ω | WallTest r (F ω)} := by
  change MeasurableSet {ω | ∀ m : ℕ, ∃ n : ℕ, ∀ i : ℕ, ‖denseHPt i‖ < r →
    (denseHPt i).im < 1 / ((n : ℝ) + 1) → (F ω (denseHPt i)).im ≤ 1 / ((m : ℝ) + 1)}
  refine mset_forall fun m => mset_exists fun n => mset_forall fun i => ?_
  by_cases h1 : ‖denseHPt i‖ < r
  · by_cases h2 : (denseHPt i).im < 1 / ((n : ℝ) + 1)
    · have h3 : MeasurableSet {ω | (F ω (denseHPt i)).im ≤ 1 / ((m : ℝ) + 1)} :=
        measurableSet_le (Complex.measurable_im.comp (hm _ (denseHPt_mem_H i))) measurable_const
      refine h3.congr (ext fun ω => ⟨fun h _ _ => h, fun h => h h1 h2⟩)
    · exact MeasurableSet.univ.congr (eq_univ_of_forall fun ω => fun _ h => absurd h h2).symm
  · exact MeasurableSet.univ.congr (eq_univ_of_forall fun ω => fun h => absurd h h1).symm

theorem wallTest_limit {F : ℂ → ℂ} {r : ℝ} (hc : ContinuousOn F H)
    (hh : MapsTo F H H) (hw : WallTest r F) (x : ℝ) (hx : x ∈ Ioo (-r) r) :
    Tendsto (fun z => (F z).im) (𝓝[H] (x : ℂ)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨n, hn⟩ := hw m
  have hn0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hxb : (x : ℂ) ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨hx.1, hx.2⟩
  have hV : IsOpen {z : ℂ | z.im < 1 / ((n : ℝ) + 1)} :=
    isOpen_lt Complex.continuous_im continuous_const
  have hxV : (x : ℂ) ∈ {z : ℂ | z.im < 1 / ((n : ℝ) + 1)} := by
    change ((x : ℂ)).im < 1 / ((n : ℝ) + 1)
    rw [Complex.ofReal_im]
    exact hn0
  filter_upwards [eventually_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hxb),
    nhdsWithin_le_nhds (hV.mem_nhds hxV)] with z hz h1 h2
  have h3 : (F z).im ≤ 1 / ((m : ℝ) + 1) := by
    by_contra h4
    have hcz : ContinuousAt (fun w => (F w).im) z :=
      Complex.continuous_im.continuousAt.comp (hc.continuousAt (N1_1.isOpen_H.mem_nhds hz))
    have h5 : ∀ᶠ w in 𝓝 z, 1 / ((m : ℝ) + 1) < (F w).im ∧ w ∈ ball (0 : ℂ) r ∧
        w ∈ {z : ℂ | z.im < 1 / ((n : ℝ) + 1)} :=
      Filter.Eventually.and (hcz.eventually (lt_mem_nhds (not_le.1 h4)))
        (Filter.Eventually.and (Metric.isOpen_ball.mem_nhds h1) (hV.mem_nhds h2))
    obtain ⟨η, hη, hb⟩ := Metric.eventually_nhds_iff.1 h5
    obtain ⟨i, hi⟩ := dense_range_denseHPt z hz η hη
    obtain ⟨h6, h7, h8⟩ := hb (by rw [dist_eq_norm]; exact hi)
    exact absurd (hn i (mem_ball_zero_iff.1 h7) h8) (not_le.2 h6)
  have h9 : 0 < (F z).im := hh hz
  rw [Real.dist_eq, sub_zero, abs_of_pos h9]
  exact h3.trans_lt hm

end IGBlueprint.Lib.N27_4
