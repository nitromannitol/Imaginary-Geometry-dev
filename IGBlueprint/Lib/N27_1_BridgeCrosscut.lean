import IGBlueprint.Lib.N59_2ParametricArc
import IGBlueprint.Lib.N59_2SimpleJoin
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N17_2Far
import IGBlueprint.Lib.N5_4ActualCorridor
import IGBlueprint.Lib.N27_1_ReachStep
import IGBlueprint.Lib.N27_1_ReachSpread
import IGBlueprint.Lib.N27_1_RealLeg

/-! 27.1: a crosscut through a connected set joining two real points. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open N59_2

theorem BridgeCrosscut {O S : Set ℂ} (ho : IsOpen O) (hc : IsConnected S)
    (hs : S ⊆ O ∩ IGBlueprint.H) {y : ℝ} (hy : y ≠ 0)
    (ha : (0 : ℂ) ∈ closure S) (hb : (y : ℂ) ∈ closure S)
    (h0 : (0 : ℂ) ∈ O) (h1 : (y : ℂ) ∈ O) :
    ∃ c : Curve, Crosscut half c ∧ c.start = pt 0 ∧ c.finish = realPt y ∧ c.trace ⊆ pt '' O := by

  set D : Set ℂ := (O ∩ IGBlueprint.H) ∪ {0, (y : ℂ)} with hD
  have hHo : IsOpen IGBlueprint.H := isOpen_lt continuous_const Complex.continuous_im
  obtain ⟨r0, hr0, hb0⟩ := Metric.isOpen_iff.1 ho _ h0
  obtain ⟨r1, hr1, hb1⟩ := Metric.isOpen_iff.1 ho _ h1
  obtain ⟨u, hu, hu0⟩ := Metric.mem_closure_iff.1 ha r0 hr0
  obtain ⟨v, hv, hv0⟩ := Metric.mem_closure_iff.1 hb r1 hr1
  have huH : u ∈ IGBlueprint.H := (hs hu).2
  have hvH : v ∈ IGBlueprint.H := (hs hv).2
  have hz : ((0 : ℝ) : ℂ) = 0 := Complex.ofReal_zero
  have hD0 : ((0 : ℝ) : ℂ) ∈ D := by
    rw [hz]
    exact Or.inr (Or.inl rfl)
  have hDy : (y : ℂ) ∈ D := Or.inr (Or.inr rfl)
  have leg0 := (RealLeg (D := D) (x := 0) (u := u) (r := r0)
    ⟨by rw [hz, mem_ball, dist_comm]; exact hu0, huH⟩ hD0
    (fun w hw => Or.inl ⟨hb0 (by simpa only [hz] using hw.1), hw.2⟩)).1
  have leg1 := (RealLeg (D := D) (x := y) (u := v) (r := r1)
    ⟨by rw [mem_ball, dist_comm]; exact hv0, hvH⟩ hDy
    (fun w hw => Or.inl ⟨hb1 hw.1, hw.2⟩)).2
  rw [hz] at leg0
  have h0S : (0 : ℂ) ∉ S := by
    intro h
    have : 0 < (0 : ℂ).im := (hs h).2
    simp at this
  have hspread := ReachSpread (D := D) hc
    (fun z hz => mem_of_superset ((ho.inter hHo).mem_nhds (hs hz)) subset_union_left)
    h0S ⟨u, hu, leg0⟩ v hv
  have h0y : (0 : ℂ) ≠ (y : ℂ) := by
    intro h
    exact hy (Complex.ofReal_eq_zero.1 h.symm)
  obtain ⟨c, hcs, c0, c1, ctr⟩ := ReachStep hspread leg1 h0y
  have hDO : D ⊆ O := by
    rintro w (hw | hw | hw)
    · exact hw.1
    · rw [hw]; exact h0
    · rw [mem_singleton_iff.1 hw]; exact h1
  refine ⟨c, ⟨hcs, ?_, ?_, ?_⟩, c0, c1, ctr.trans (image_mono hDO)⟩
  · rintro _ ⟨s, hs', rfl⟩
    have hsI : s ∈ unitInterval := Ioo_subset_Icc_self hs'
    obtain ⟨w, hw, hwe⟩ := ctr ⟨s, hsI, rfl⟩
    rcases hw with hw | hw | hw
    · exact ⟨w, hw.2, hwe⟩
    · exfalso
      have e : c.run s = c.run 0 := by
        rw [← hwe, hw]
        exact c0.symm
      exact (ne_of_gt hs'.1) (hcs hsI (left_mem_Icc.2 zero_le_one) e)
    · exfalso
      have e : c.run s = c.run 1 := by
        rw [← hwe, mem_singleton_iff.1 hw]
        exact c1.symm
      exact (ne_of_lt hs'.2) (hcs hsI (right_mem_Icc.2 zero_le_one) e)
  · rw [c0]
    simpa only [Complex.ofReal_zero] using N17_2Far.pt_real_mem 0
  · rw [c1]
    exact N17_2Far.pt_real_mem y

end IGBlueprint.Lib.N27_1
