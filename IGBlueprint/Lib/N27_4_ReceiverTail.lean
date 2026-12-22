import IGBlueprint.Lib.N27_4LocalRecMeas

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem receiver_tail {δ : ℝ} {g : GatePair} {p : CorridorNestSpec g δ}
    {Ψ : Fld p.obsWin → Curve × Curve} {w : Fld p.obsWin}
    {s d : ℝ} (hs : s ∈ Ico (0 : ℝ) d) (hd : d < 1)
    (ha : InjOn (fun v => value ((Ψ w).1.run v)) (Icc 0 1))
    (hc : ContinuousOn (fun v => value ((Ψ w).1.run v)) (Icc 0 1)) :
    ∃ ε > 0, ∀ (j : LocalRecSpec p) (F : ℂ → ℂ), MapsTo F (halfDisk 4) (ball (value ((Ψ w).1.run s)) ε) →
      d ≤ localRec_uEx Ψ j w →
      ∃ m : ℕ, ∀ i : ℕ, denseHPt i ∈ halfDisk 4 → ∀ q : ℚ, localRec_uEx Ψ j w ≤ (q : ℝ) →
        (q : ℝ) ≤ 1 → 1 / ((m : ℝ) + 1) < dist (F (denseHPt i)) (value ((Ψ w).1.run q)) := by
  set A : ℝ → ℂ := fun v => value ((Ψ w).1.run v) with hA
  have hd0 : 0 ≤ d := hs.1.trans hs.2.le
  have hsub : Icc d 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hd0 le_rfl
  obtain ⟨v₀, hv₀, hmin⟩ := (isCompact_Icc (a := d) (b := 1)).exists_isMinOn
    (nonempty_Icc.mpr hd.le)
    (f := fun v => dist (A s) (A v)) (continuous_dist.comp_continuousOn (continuousOn_const.prodMk (hc.mono hsub)))
  have hm0 : 0 < dist (A s) (A v₀) := by
    refine dist_pos.mpr fun h => ?_
    have := ha ⟨hs.1, hs.2.le.trans hd.le⟩ (hsub hv₀) h
    linarith [hs.2, hv₀.1]
  refine ⟨dist (A s) (A v₀) / 3, by positivity, fun j F hF hu => ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < dist (A s) (A v₀) / 3 by positivity)
  refine ⟨m, fun i hi q hq hq1 => ?_⟩
  have h1 : dist (A s) (A v₀) ≤ dist (A s) (A q) := hmin ⟨hu.trans hq, hq1⟩
  have h2 : dist (F (denseHPt i)) (A s) < dist (A s) (A v₀) / 3 := Metric.mem_ball.mp (hF hi)
  have h3 := dist_triangle (A s) (F (denseHPt i)) (A q)
  rw [dist_comm] at h2
  linarith

end IGBlueprint.Lib.N27_4
