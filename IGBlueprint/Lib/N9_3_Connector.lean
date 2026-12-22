import IGBlueprint.Bands
import IGBlueprint.Lib.N9_2
import IGBlueprint.Lib.N10_1Tail
import IGBlueprint.Lib.N10_1MarkedTail
import IGBlueprint.Lib.N10_2Ext
import IGBlueprint.Lib.N5_4Mirror
import IGBlueprint.Lib.N25_1ZeroOnly
import IGBlueprint.Lib.N25_2Dual
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N9_3_OpenImage
import IGBlueprint.Lib.N9_3_StripInterior

/-! 9.3/31. A connector only traverses the closed ray. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_3

open IGBlueprint IGBlueprint.Lib

/-- Trace and start of a mapped curve, for maps continuous on the closed half-plane. -/
theorem trace_mapOn {c : Curve} {g : SphereMap} (hc : c.trace ⊆ closure half)
    (hg : ContinuousOn g (closure half)) : (c.map g).trace = g '' c.trace := by
  rw [N17_2Chart.map_eq isClosed_closure.isCompact hc hg, N15_3G1Cut.trace_ofRaw,
    N15_3G1Cut.trace_eq_range c, ← range_comp]
  rfl

theorem start_mapOn {c : Curve} {g : SphereMap} (hc : c.trace ⊆ closure half)
    (hg : ContinuousOn g (closure half)) : (c.map g).start = g c.start := by
  rw [N17_2Chart.map_eq isClosed_closure.isCompact hc hg, N4_3Rep.start_ofRaw,
    N17_2Chart.comp_apply]
  exact congrArg g (N1_2.run_eq_rep c 0).symm

theorem Connector {k : ℝ} {s : Side} {u : Wall} {h : HField} {c : Cursor}
    (hg : N7_3Geometry.CursorGeom k s u h c) (hd : c.done = false) :
    ¬ c.w.ready → (c.step k s).past.trace ⊆ c.past.trace ∪ closure s.physicalRay := by
  intro hr
  obtain ⟨y, α, _, hc, _⟩ := hg.chart_spec hd
  have hray := (OpenImage hg hd).2.2
  have hcl : closure s.physicalRay ⊆ closure half :=
    closure_minimal (by rintro _ ⟨x, _, rfl⟩; exact N4_5J.realPt_mem_closure x) isClosed_closure
  have hfin : c.past.finish = c.chart (pt 0) := by
    have := hg.finish_eq
    rwa [hd] at this
  have key : ∀ d : Curve, d.start = pt 0 → d.trace ⊆ closure s.physicalRay →
      (c.past.join (d.map c.chart)).trace ⊆ c.past.trace ∪ closure s.physicalRay := by
    intro d h0 hdt
    have hd2 := hdt.trans hcl
    rw [N7_3Pocket.trace_join (by rw [start_mapOn hd2 hc, h0, hfin]), trace_mapOn hd2 hc]
    refine union_subset_union_right _ ?_
    rintro _ ⟨p, hp, rfl⟩
    exact hray (hdt hp)
  have hstep : c.step k s = c.connect k s := by
    simp only [Cursor.step, hd, hr, Bool.false_eq_true, ↓reduceIte]
  rw [hstep]
  have hreal : ∀ x : ℝ, x = 0 ∨ 0 < s.sign * x → realPt x ∈ closure s.physicalRay := by
    rintro x (rfl | hx)
    · simpa [realPt] using pt_zero_mem_closure_ray s
    · exact subset_closure ⟨x, hx, rfl⟩
  unfold Cursor.connect
  dsimp only
  split_ifs with hE
  · refine key _ (N7_3Base.alongRay_start s) ?_
    rw [N7_3Base.alongRay_eq_ofRaw, N15_3G1Cut.trace_ofRaw]
    rintro _ ⟨w, rfl⟩
    show (if (w : ℝ) < 1 then realPt (s.sign * (w : ℝ) / (1 - (w : ℝ))) else pole)
      ∈ closure s.physicalRay
    split_ifs with h1
    · refine hreal _ ?_
      rcases w.2.1.eq_or_lt with h0 | h0
      · left; rw [← h0]; simp
      · right
        have e : s.sign * (s.sign * (w : ℝ) / (1 - (w : ℝ))) = (w : ℝ) / (1 - (w : ℝ)) := by
          cases s <;> simp [Side.sign, neg_div]
        rw [e]; exact div_pos h0 (by linarith)
    · exact pole_mem_closure_ray s
  · set x := s.sign * sInf (abs '' (c.w.sites s ∩ s.ray)) with hx
    have hcont : ContinuousOn (fun t : ℝ => realPt (0 + t * (x - 0))) unitInterval :=
      (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp
        (continuous_const.add (continuous_id.mul continuous_const)))).continuousOn
    refine key (linePiece 0 x) ?_ ?_
    · show (Curve.ofFun fun t => realPt (0 + t * (x - 0))).start = pt 0
      rw [N1_2.ofFun_eq_ofRaw (q := ⟨fun w : unitInterval => realPt (0 + (w : ℝ) * (x - 0)),
        hcont.comp_continuous continuous_subtype_val Subtype.prop⟩) fun _ => rfl,
        N4_3Rep.start_ofRaw]
      simp [realPt]
    · show (Curve.ofFun fun t => realPt (0 + t * (x - 0))).trace ⊆ _
      rw [N5_2.trace_ofFun hcont]
      rintro _ ⟨t, ht, rfl⟩
      refine hreal _ ?_
      have hI : 0 ≤ sInf (abs '' (c.w.sites s ∩ s.ray)) :=
        Real.sInf_nonneg (by rintro _ ⟨z, _, rfl⟩; exact abs_nonneg z)
      have e : s.sign * (0 + t * (x - 0)) = t * sInf (abs '' (c.w.sites s ∩ s.ray)) := by
        rw [hx]; cases s <;> simp [Side.sign, neg_div]
      rcases (mul_nonneg ht.1 hI).eq_or_lt with h0 | h0
      · left
        have h1 : s.sign * (0 + t * (x - 0)) = 0 := by rw [e, ← h0]
        cases s <;> simpa [Side.sign] using h1
      · right; rw [e]; exact h0

end IGBlueprint.Lib.N9_3
