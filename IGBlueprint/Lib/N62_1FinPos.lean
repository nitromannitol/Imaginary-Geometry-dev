import IGBlueprint.Lib.N62_1FinPol
import IGBlueprint.Lib.N40_2RepPol

/-!
# Node 62.1, first clause: a given point of the circle is not hit

`ae_circle_polar_cls`: for a word of the class `Cls a ε` with `crit q < -2 + ε` the radial path does not hit a given point of the circle
other than its start. The proof is the one of `N40_2RepPol`: the short window rule `ae_esc_cls` is applied to the restarts at rational
times.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N62_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Cor IGBlueprint.Lib.N23_1 RadSew IGBlueprint.Lib.N23_1Fin
open IGBlueprint.Lib.N24_2Fin IGBlueprint.Lib.N40_2Rep
open IGBlueprint.Lib.N35_2Fin (Cls)

variable {q ε : ℝ} {r : Radial} {a b : CircleWord}

/-- The access of the point `y` at the time `s` is not hit soon after `s`. -/
theorem ae_esc_rest_cls (hq : 0 < q) (hε : 0 < ε) (hcr : crit q < -2 + ε) (h : Cls a ε a) (μ : ℝ) (y : ℂ) (s : ℝ≥0) :
    ∀ᵐ r ∂radial q μ a, cutAccess s y r.W ∈ circle → cutAccess s y r.W ≠ cis (r.W s) →
      (cutAccess s y r.W, r.rest s) ∈ Esc := by
  have hrg := ae_rg (μ := μ) hq hε h
  have : IsProbabilityMeasure (radial q μ a) := prob_radial hq h.ord
  have hν : (radial q μ a).restrict {r | (s:ℝ≥0∞) < r.life} = radial q μ a :=
    Measure.restrict_eq_self_of_ae_mem (hrg.mono fun r h => by
      change (s:ℝ≥0∞) < r.life
      rw [h.good.life]; exact ENNReal.coe_lt_top)
  have hG := N21_1Pair.radialMarkov_given_all (μ := μ) hq h.ord (fun _ => s) (N21_2Fin.recordStop_const s)
  rw [hν] at hG
  let A : ℝ≥0 × PastR × CircleWord → ℂ := fun z => accessRead s y z.2.1.1
  have hA : Measurable A := (measurable_accessRead s y).comp measurable_snd.fst.fst
  have hc : Measurable cis := by unfold cis; fun_prop
  have hw : Measurable fun z : ℝ≥0 × PastR × CircleWord => cis (z.2.1.1 s) :=
    hc.comp ((measurable_pi_apply s).comp measurable_snd.fst.fst)
  let E : Set ((ℝ≥0 × PastR × CircleWord) × Radial) :=
    ({x | A x.1 ∈ circle}ᶜ ∪ {x | A x.1 = cis (x.1.2.1.1 s)}) ∪ (fun x => (A x.1, x.2)) ⁻¹' Esc
  have hE : MeasurableSet E := by
    refine (MeasurableSet.union (MeasurableSet.compl ?_) ?_).union ?_
    · exact (hA.comp measurable_fst) (isClosed_sphere.measurableSet)
    · exact measurableSet_eq_fun (hA.comp measurable_fst) (hw.comp measurable_fst)
    · exact ((hA.comp measurable_fst).prodMk measurable_snd) measurableSet_esc
  have hread : ∀ r : Radial, A (r.record a s) = cutAccess s y r.W := fun r => by
    show accessRead s y (fun u => r.W (min s u)) = accessRead s y fun u => r.W (min u s)
    simp only [min_comm]
  have hdrv : ∀ r : Radial, (r.record a s).2.1.1 s = r.W s := fun r => by
    show r.W (min s s) = _
    rw [min_self]
  have h1 : ∀ᵐ r ∂radial q μ a, ∀ᵐ d ∂radial q μ (r.record a s).2.2, (r.record a s, d) ∈ E := by
    filter_upwards [hrg] with r hr
    by_cases h2 : cutAccess s y r.W ∈ circle ∧ cutAccess s y r.W ≠ cis (r.W s)
    · filter_upwards [ae_esc_cls hq hε hcr (hr.good.cut s) μ h2.1 h2.2] with d hd
      refine Or.inr ?_
      show (A (r.record a s), d) ∈ Esc
      rw [hread]; exact hd
    · refine ae_of_all _ fun d => Or.inl ?_
      by_cases h3 : cutAccess s y r.W ∈ circle
      · refine Or.inr ?_
        show A (r.record a s) = cis ((r.record a s).2.1.1 s)
        rw [hread, hdrv]
        by_contra h4
        exact h2 ⟨h3, h4⟩
      · refine Or.inl ?_
        show ¬ A (r.record a s) ∈ circle
        rw [hread]; exact h3
  filter_upwards [N8_1Fin.ae_of_given hG hE h1] with r hr h2 h3
  rcases hr with (h4 | h4) | h4
  · exact absurd (show A (r.record a s) ∈ circle by rw [hread]; exact h2) h4
  · have h5 : A (r.record a s) = cis ((r.record a s).2.1.1 s) := h4
    rw [hread, hdrv] at h5
    exact absurd h5 h3
  · have h5 : (A (r.record a s), r.rest s) ∈ Esc := h4
    rwa [hread] at h5

/-- **The radial path does not hit a given point of the circle other than its start.** -/
theorem ae_circle_polar_cls (hq : 0 < q) (hε : 0 < ε) (hcr : crit q < -2 + ε) (h : Cls a ε a) (μ : ℝ) {y : ℂ} (hy : y ∈ circle)
    (hy0 : y ≠ cis a.w) : ∀ᵐ r ∂radial q μ a, ∀ t, r.tip t ≠ y := by
  filter_upwards [ae_gen_cls hq hε h μ, ae_rg (μ := μ) hq hε h,
    ae_all_iff.2 fun s : ℚ => ae_esc_rest_cls hq hε hcr h μ y (s : ℝ).toNNReal] with r h1 h2 h3
  have h0 : r.W 0 = a.w := congrArg CircleWord.w h2.start
  exact no_hit h1 hy (by rwa [h0]) h3

end IGBlueprint.Lib.N62_1Fin
