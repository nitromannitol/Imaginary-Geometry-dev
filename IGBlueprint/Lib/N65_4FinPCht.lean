import IGBlueprint.Lib.N65_4FinCut
import IGBlueprint.Lib.N65_4FinMat
import IGBlueprint.Lib.N1_1LiftCut

/-!
# Node 65.4, the lap rule: the last piece of the walk in the witness of 65.1

`ae_charts`: for countably many candidates and cuts the chart of the slit and the chart behind the cut are continuous up to the real line. `flow_after`: when a held
turn is a flow stage, the new piece of its walk is the image of the path of the strand.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N65_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N47_2Fin (runOf dual_flowing moved_valid profile_valid slit_inv slit_ae slit_state slit_permits live_of_available side_mem)
open IGBlueprint.Lib.N47_3Fin (shiftT pre_launch)

/-- **The charts behind the cuts are continuous.** -/
theorem slit_charts {K : ℝ} {w : Word} {d : Candidate} (hK : 4 < K) (hw : w.branching K) (hd : d.valid K w) {τ : BoundaryTurn} {s : Side}
    (hτ : τ.valid) (hs : τ.θ = s.θ) : ∀ᵐ g ∂w.field K, d.available K w g → let L := d.slit K w g
      ContinuousOn L.state.chart (closure half) ∧ ∀ n, (runOf (dual K) [shiftT L.log τ] L n).state.done = false →
        Geo (runOf (dual K) [shiftT L.log τ] L n).state.chart (runOf (dual K) [shiftT L.log τ] L n).state.past := by
  have hk := dual_flowing hK
  have hv : BoundaryPlan.valid [τ] := ⟨by simp, fun i hi => by rw [List.mem_singleton.1 hi]; exact hτ, fun i hi j hj => by
    rw [List.mem_singleton.1 hi, List.mem_singleton.1 hj, sub_self, abs_zero]; exact Real.pi_pos.le⟩
  have := N42_1Fin.prob_law hk (moved_valid (profile_valid d K w) d.x)
  obtain ⟨C, m1, m2, e, Φ, γ, n, hI⟩ := slit_inv hK hw hd
  have h1 : ∀ m, _ := fun m => (inv_runL hk hv hI ((slit_permits hK hw hd).mono fun h a hl i hi => by
    rw [List.mem_singleton.1 hi]
    intro σ x hx hm
    have h2 := a hl _ (side_mem s) σ x hx hm
    unfold Steps.reading at h2 ⊢
    rw [hs]; exact h2) m).2
  filter_upwards [slit_ae hK hw hd (ae_all_iff.2 h1), slit_ae hK hw hd (slit_state hK hw hd), slit_good hK hw hd] with g a1 a2 a3 ha
  have hl := live_of_available (K := K) (w := w) a2 ha
  exact ⟨(a3.1.live hl).1.geo.cont, fun n hn => ((a1 n hl).1.live hn).1.geo⟩

theorem ae_charts {K : ℝ} {w : Word} (hK : 4 < K) (hw : w.branching K) {B : Set Candidate} (hB : B.Countable) (hv : ∀ c ∈ B, c.valid K w)
    {D : Set BoundaryTurn} (hD : D.Countable) (hDv : ∀ τ ∈ D, τ.valid ∧ ∃ s : Side, τ.θ = s.θ ∧ τ.atTie = s) :
    ∀ᵐ g ∂w.field K, ∀ c ∈ B, c.available K w g → ∀ τ ∈ D, ContinuousOn (c.slit K w g).state.chart (closure half) ∧ ∀ i : BoundaryTurn,
      let o := Outward.atStage (dual K) ((c.slit K w g).stepMean (dual K)) [shiftT (c.slit K w g).log τ, i] (c.slit K w g).state.h 1
      o.state.done = false → Geo o.state.chart o.state.past := by
  have key : ∀ᵐ g ∂w.field K, ∀ c ∈ B, ∀ τ ∈ D, c.available K w g → _ :=
    (ae_ball_iff hB).2 fun c hc => (ae_ball_iff hD).2 fun τ hτ => by
      obtain ⟨h1, s₀, h2, -⟩ := hDv τ hτ
      exact slit_charts hK hw (hv c hc) h1 h2
  filter_upwards [key] with g hg c hc ha τ hτ
  obtain ⟨h1, h2⟩ := hg c hc τ hτ ha
  refine ⟨h1, fun i => ?_⟩
  rw [first_stage]; exact h2 1

/-- The rest of a join. -/
theorem after_join {P Y : Curve} (h : P.finish = Y.start) (hY : Y.start ≠ Y.finish) : (P.join Y).after P = Y := by
  obtain ⟨a, ha, e1, e2⟩ := N60_4Fin.join_split h
  have h1 := N60_4Fin.part_start (P.join Y) a 1
  have h2 := N60_4Fin.part_finish (P.join Y) a 1
  rw [e2] at h1 h2
  obtain ⟨φ, hφ⟩ := N67_1Fin.exists_pic (F := id) (c := P.join Y) continuousOn_id ha (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc (0 : ℝ) 1)
    (show (P.join Y).run a ≠ (P.join Y).run 1 by rw [← h1, ← h2]; exact hY)
  have h3 := hφ.len
  rw [N1_1.map_id] at h3
  have h4 := N1_1.after_part (P.join Y) ha h3
  rw [e1, e2] at h4; exact h4

/-- **The new piece of a held turn** which is a flow stage. -/
theorem flow_after {k φ : ℝ} {σ : Side} {a : Outward} {v : Word} (hX : Reg v (a.state.strand k φ)) (hl : 0 < (a.state.strand k φ).life)
    (hG : Geo a.state.chart a.state.past) (hi : InjOn a.state.chart (a.state.strand k φ).path.trace) :
    (a.flow k (foreverTurn φ σ)).state.past.after a.state.past = (a.state.strand k φ).path.map a.state.chart := by
  have e : (a.flow k (foreverTurn φ σ)).state.past = a.state.past.join ((a.state.strand k φ).path.map a.state.chart) := by
    have h0 : ftime a k (foreverTurn φ σ) = (a.state.strand k φ).life := min_eq_right le_top
    rcases lt_or_eq_of_le (le_top : ftime a k (foreverTurn φ σ) ≤ ⊤) with ht | ht
    · rw [flow_fin ht]
      show a.state.past.join (((a.state.strand k φ).segment (ftime a k (foreverTurn φ σ)).toNNReal).map a.state.chart) = _
      rw [h0] at ht ⊢
      rw [← path_seg hX hl ht]
    · rw [flow_top ht]; rfl
  obtain ⟨m1, m2, -⟩ := N7_3Fin.map_facts (N4_1.trace_path_subset hX.gen) hG.cont
  rw [e]
  refine after_join ?_ ?_
  · rw [m1, N4_3Start.path_start hX.gen]; exact hG.tip.symm
  · rw [m1, m2]
    intro h1
    have h2 : (a.state.strand k φ).path.run 0 = (a.state.strand k φ).path.run 1 :=
      hi ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩ h1
    exact zero_ne_one (reg_simple hX hl ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ h2)

end IGBlueprint.Lib.N65_4Fin
