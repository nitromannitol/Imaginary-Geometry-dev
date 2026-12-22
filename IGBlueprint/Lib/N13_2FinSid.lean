import IGBlueprint.Lib.N13_2FinInc
import IGBlueprint.Lib.N8_1FinPw
import IGBlueprint.Lib.N6_4FinPair

/-!
# Node 13.2: one piece of a pass on either side

`stage_side`: the chart image of one piece of a pass along the side `s`, for an inclusion whose missing
interval is on the opposite side.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N13_2Fin

open IGBlueprint IGBlueprint.Lib.N6_4Fin
open IGBlueprint.Lib.N8_1Fin (reO reO_apply mvW mvM heights_mv mvW_ready mvW_ordered)
open IGBlueprint.Lib.N7_3Fin (sign_opp sign_sq)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {s : Side} {F : SphereMap} {a b k : ℝ}

theorem marks_mv {T : ℝ ≃o ℝ} (h0 : T 0 = 0) (w : Word) (x : ℝ) :
    x ∈ w.marks ↔ T x ∈ (mvW T w).marks := by
  rw [N7_1H.mem_marks, N7_1H.mem_marks]
  have h1 : ∀ l : Marks, (∃ m ∈ l, m.1 = x) ↔ ∃ m ∈ mvM T l, m.1 = T x := fun l => by
    constructor
    · rintro ⟨m, hm, rfl⟩
      exact ⟨_, List.mem_map.2 ⟨m, hm, rfl⟩, rfl⟩
    · rintro ⟨m, hm, e⟩
      obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hm
      exact ⟨n, hn, T.injective e⟩
  have h2 : T x = 0 ↔ x = 0 := ⟨fun h => T.injective (h.trans h0.symm), fun h => by rw [h, h0]⟩
  rw [h2]
  exact or_congr Iff.rfl (or_congr (h1 _) (h1 _))

theorem same_mv {T : ℝ ≃o ℝ} (h0 : T 0 = 0) (hT : ∀ x ∉ Icc a b, F (realPt x) = realPt (T x))
    (w : Word) : Same k F a b w (mvW T w) := by
  intro x hx
  have e : rl F x = T x := by
    unfold rl
    rw [hT x hx]
    rfl
  rw [e]
  exact ⟨marks_mv h0 w x, fun _ => heights_mv h0 w k x⟩

theorem sw_mv (s : Side) (T : ℝ ≃o ℝ) (w : Word) :
    sw s (mvW T w) = mvW (reO s.opp T) (sw s w) := by
  cases s
  · show mvW T w = mvW (reO .right T) w
    congr 1
    funext x
    simp [reO_apply, Side.sign]
  · show (mvW T w).swap = mvW (reO .left T) w.swap
    simp only [Word.swap, mvW, mvM, List.map_map]
    congr 1 <;>
    · refine List.map_congr_left fun m _ => ?_
      simp [reO_apply, Side.sign]

theorem sw_ready {w : Word} (hw : w.ready) (s : Side) : (sw s w).ready := by
  refine N61_1.ready_of (sw_ordered hw.1 s) fun σ => ?_
  cases σ
  · rw [sw_left]; exact N8_1Fin.cum_of_ready hw s
  · rw [sw_right]; exact N8_1Fin.cum_of_ready hw s.opp

/-- **The chart image of one piece of a pass along `s`.** -/
theorem stage_side {T : ℝ ≃o ℝ} (hk : ordinary k) (hF : Inc s F T a b) {w : Word} (hw : w.ready)
    (hc : ∀ r, 0 ≤ r → avoid k ≤ w.cum s.opp r) (hc' : ∀ r, 0 ≤ r → avoid k ≤ (mvW T w).cum s.opp r) :
    (chordal k w).map (fun c => c.map F) ≪ chordal k (mvW T w) := by
  have hv : (mvW T w).ready := (mvW_ready hF.zero hw.1).2 hw
  have hT0 : reO s.opp T 0 = 0 := by rw [reO_apply, mul_zero, hF.zero, mul_zero]
  have hreal : ∀ x ∉ Icc a b, (fl s ∘ F ∘ fl s) (realPt x) = realPt (reO s.opp T x) := by
    intro x hx
    have h1 := hF.real (s.opp.sign * x) (by
      show s.opp.sign * (s.opp.sign * x) ∉ Icc a b
      rwa [← mul_assoc, sign_sq, one_mul])
    simp only [Function.comp_apply]
    rw [fl_realO, h1, fl_realO, reO_apply]
  have key := stage_ac hk hF.incl (w := sw s w) (v := sw s (mvW T w)) (sw_ready hw s) (sw_ready hv s)
    (fun r hr => by rw [sw_right]; exact hc r hr) (fun r hr => by rw [sw_right]; exact hc' r hr)
    (by rw [sw_mv]; exact same_mv hT0 hreal _)
  -- undo the reflection
  have hm : Measurable fun c : Curve => c.map (fl s) :=
    (N17_2Chart.continuous_mapCurve (fl_cont s)).measurable
  have e : (chordal k w).map (fun c => c.map F) =
      ((chordal k (sw s w)).map fun c => c.map (fl s ∘ F ∘ fl s)).map fun c => c.map (fl s) := by
    have h1 : ∀ᵐ c ∂chordal k w, c.trace ⊆ closure half := by
      have h2 := chordal_sw hk.1 hw.1 s
      have h3 := ae_chd hk (sw_ready hw s) fun r hr => by rw [sw_right]; exact hc r hr
      rw [h2] at h3
      filter_upwards [ae_of_ae_map hm.aemeasurable h3] with c hc'
      have h4 := hc'.sub
      have h5 : (c.map (fl s)).map (fl s) = c := by
        rw [N17_2Chart.map_map isCompact_univ isCompact_univ (subset_univ _) (fl_cont s).continuousOn
          (mapsTo_univ _ _) (fl_cont s).continuousOn]
        have : fl s ∘ fl s = id := funext (fl_fl s)
        rw [this, N1_1.map_id]
      have h6 := trace_map_on cpt_half h4 (fl_cont s).continuousOn
      rw [h5] at h6
      rw [h6]
      rintro _ ⟨x, hx, rfl⟩
      exact fl_closed s (h4 hx)
    have hF' : ContinuousOn (fl s ∘ F ∘ fl s) (closure half) := hF.incl.cont
    have hsub : ∀ {c : Curve}, c.trace ⊆ closure half → (c.map (fl s)).trace ⊆ closure half := by
      intro c hc
      rw [trace_map_on cpt_half hc (fl_cont s).continuousOn]
      rintro _ ⟨x, hx, rfl⟩
      exact fl_closed s (hc hx)
    have h7 : ∀ᵐ c ∂(chordal k w).map (fun c => c.map (fl s)), c.trace ⊆ closure half :=
      (ae_map_iff hm.aemeasurable (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet).2
        (h1.mono fun c hc => hsub hc)
    have hm2 := N17_2Chart.aemeasurable_map cpt_half hF' h7
    rw [chordal_sw hk.1 hw.1 s, AEMeasurable.map_map_of_aemeasurable hm2 hm.aemeasurable,
      AEMeasurable.map_map_of_aemeasurable hm.aemeasurable (hm2.comp_aemeasurable hm.aemeasurable)]
    refine Measure.map_congr ?_
    filter_upwards [h1] with c hc
    simp only [Function.comp_apply]
    rw [N17_2Chart.map_map cpt_half cpt_half hc (fl_cont s).continuousOn (fl_closed s) hF',
      N17_2Chart.map_map cpt_half isCompact_univ hc (hF'.comp (fl_cont s).continuousOn (fl_closed s))
        (mapsTo_univ _ _) (fl_cont s).continuousOn, unconj]
  rw [e]
  have h8 := key.map hm
  rw [chordal_sw hk.1 hv.1 s, Measure.map_map hm hm] at h8
  have h9 : (fun c : Curve => c.map (fl s)) ∘ (fun c : Curve => c.map (fl s)) = id := by
    funext c
    show (c.map (fl s)).map (fl s) = c
    rw [N17_2Chart.map_map isCompact_univ isCompact_univ (subset_univ _) (fl_cont s).continuousOn
      (mapsTo_univ _ _) (fl_cont s).continuousOn]
    have : fl s ∘ fl s = id := funext (fl_fl s)
    rw [this, N1_1.map_id]
  rwa [h9, Measure.map_id] at h8

end IGBlueprint.Lib.N13_2Fin
