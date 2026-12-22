import IGBlueprint.Meetings
import IGBlueprint.GateLines
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.N17_2Window

/-!
# Node 27.4: no common piece of two visible segments

A piece of a boundary passage has the image of its time interval as trace. If one curve leaves the
other in every rational time interval, the two passages have no common outgoing piece.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE


theorem visible_piece {c : Curve} {k θ s t : ℝ}
    (hc : MapsTo c.run (Ioo 0 1) half) (hs : 0 < s) (hst : s < t) (ht : t < 1) :
    ((boundaryPassage k θ c).piece s t).trace = c.run '' Icc s t := by
  have hts : 0 < t - s := sub_pos.2 hst
  have hl : ∀ r ∈ unitInterval, s + (t - s) * r ∈ Icc s t := fun r hr =>
    ⟨le_add_of_nonneg_right (mul_nonneg hts.le hr.1),
      by linarith [mul_le_of_le_one_right hts.le hr.2]⟩
  have hpt : ∀ r ∈ unitInterval,
      pt ((boundaryPassage k θ c).pos (s + (t - s) * r)) = c.run (s + (t - s) * r) := fun r hr => by
    obtain ⟨z, -, hze⟩ := hc ⟨hs.trans_le (hl r hr).1, (hl r hr).2.trans_lt ht⟩
    show pt (value (c.run (s + (t - s) * r))) = c.run (s + (t - s) * r)
    exact (congrArg (fun p => pt (value p)) hze.symm).trans hze
  have hcont : ContinuousOn (fun r : ℝ => pt ((boundaryPassage k θ c).pos (s + (t - s) * r)))
      unitInterval :=
    ((N17_2Window.continuous_run c).comp
      (continuous_const.add (continuous_const.mul continuous_id))).continuousOn.congr hpt
  show (Curve.ofFun fun r : ℝ => pt ((boundaryPassage k θ c).pos (s + (t - s) * r))).trace = _
  rw [N30_2Trace.trace_ofFun hcont]
  ext y
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨_, hl r hr, (hpt r hr).symm⟩
  · rintro ⟨u, hu, rfl⟩
    have hr : (u - s) / (t - s) ∈ unitInterval :=
      ⟨div_nonneg (sub_nonneg.2 hu.1) hts.le, (div_le_one hts).2 (by linarith [hu.2])⟩
    have h1 : s + (t - s) * ((u - s) / (t - s)) = u := by
      rw [mul_div_cancel₀ _ hts.ne', add_sub_cancel]
    exact ⟨(u - s) / (t - s), hr, (hpt _ hr).trans (congrArg c.run h1)⟩

theorem visible_gap {a b : Curve} {k α β s t : ℝ}
    (ha : MapsTo a.run (Ioo 0 1) half) (hb : MapsTo b.run (Ioo 0 1) half)
    (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hn : ∀ q₁ q₂ : ℚ, 0 < (q₁ : ℝ) → (q₁ : ℝ) < (q₂ : ℝ) → (q₂ : ℝ) < 1 →
        ∃ q : ℚ, (q₁ : ℝ) < (q : ℝ) ∧ (q : ℝ) < (q₂ : ℝ) ∧ a.run q ∉ b.trace) :
    (boundaryPassage k α a).noCommonNear (boundaryPassage k β b) s t := by
  refine ⟨Ioo 0 1, Ioo_mem_nhds hs.1 hs.2, Ioo 0 1, Ioo_mem_nhds ht.1 ht.2, ?_⟩
  rintro p hp r hr ⟨u, hu, v, hv, hpu, hrv, hpc⟩
  have hu1 : u < 1 := (show u ∈ Ioo (0 : ℝ) 1 from hu).2
  have hv1 : v < 1 := (show v ∈ Ioo (0 : ℝ) 1 from hv).2
  have h1 : a.run '' Icc p u = b.run '' Icc r v :=
    (visible_piece (k := k) (θ := α) ha hp.1 hpu hu1).symm.trans
      ((congrArg Curve.trace hpc).trans (visible_piece (k := k) (θ := β) hb hr.1 hrv hv1))
  obtain ⟨q₁, hq1, hq1'⟩ := exists_rat_btwn hpu
  obtain ⟨q₂, hq2, hq2'⟩ := exists_rat_btwn hq1'
  obtain ⟨q, h3, h4, h5⟩ := hn q₁ q₂ (hp.1.trans hq1) hq2 (hq2'.trans hu1)
  have h6 : a.run q ∈ b.run '' Icc r v := by
    rw [← h1]
    exact ⟨q, ⟨(hq1.trans h3).le, (h4.trans hq2').le⟩, rfl⟩
  obtain ⟨w, hw, hwe⟩ := h6
  exact h5 ⟨w, ⟨hr.1.le.trans hw.1, hw.2.trans hv1.le⟩, hwe⟩

end IGBlueprint.Lib.N27_4
