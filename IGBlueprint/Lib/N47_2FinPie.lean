import IGBlueprint.Lib.N47_2FinPieRay
import IGBlueprint.Lib.N42_1FinWorks

/-!
# Node 47.2: `PieceStep`

**`pieceFresh : PieceFresh`** and **`pieceStep : PieceStep`**. The outward program of a candidate runs in a translate of the outward field
(`slit_move`). Given the slit, the walk at the tip is a run for fixed boundary data; so it follows the curves of the slit field
(`tip_fol`), which are translates of beginnings of the rays (`exists_lists`). `pieces_disc` goes over to the disc.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N47_2Fin.Pie

/-- A walk of one turn which runs forever is a simple chord. -/
theorem Pie.walk_chord {k : ℝ} (hk : flowing k) {b : Steps} {h : HField} (s : Side) (hP : N42_1Fin.Path k b [foreverTurn s.θ s] h) :
    ∃ n, Outward.result k b [foreverTurn s.θ s] h = Outward.atStage k b [foreverTurn s.θ s] h n ∧
      (Outward.atStage k b [foreverTurn s.θ s] h n).state.past.Simple ∧
      (Outward.atStage k b [foreverTurn s.θ s] h n).state.past.start = pt 0 ∧
      (Outward.atStage k b [foreverTurn s.θ s] h n).state.past.trace ⊆ closure half := by
  have hv := (side_valid s).2.2
  refine ⟨_, result_eq hk hv hP, ?_⟩
  set c := Outward.atStage k b [foreverTurn s.θ s] h (bound b [foreverTurn s.θ s]) with hc
  have h1 := hP.st (bound b [foreverTurn s.θ s])
  have hd : c.state.done = true := by
    rcases ended_bound hk hv hP with h2 | h2
    · exact h2
    · exact complete_done ⟨foreverTurn s.θ s, rfl, fun _ _ => rfl, fun _ _ => rfl⟩ _ h2
  have hf := h1.dead hd
  refine ⟨h1.tame.simple ⟨_, run_mem _ N43_4Fin.mem0, _, run_mem _ N43_4Fin.mem1, fun e => ?_⟩, h1.tame.start, h1.tame.sub⟩
  have h2 : pt 0 = pole := h1.tame.start.symm.trans (e.trans hf)
  exact OnePoint.coe_ne_infty _ h2

/-- **The interior pieces of the walks are fresh pieces of the rays of the original field.** -/
theorem pieceFresh : PieceFresh := by
  intro K w u z d hK hw hu hz hd
  have hk := dual_flowing hK
  have hbv := moved_valid (profile_valid d K w) d.x
  have hPr := prob_law hk hbv
  have key : ∀ s : Side, ∀ᵐ g ∂w.field K, d.available K w g →
      ∀ p ∈ Ioo (0 : ℝ) 1, ∀ q ∈ Ioo p 1, ((d.banks K w u g s).part p q).trace ⊆ disc →
      ∃ i n, ∃ r ∈ Ico (0 : ℝ) 1, ∃ t ∈ Ioc r 1,
        ((Ray.geometry hWin (z i) (halfRay (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g)) n).map
          (roundOut u)).part r t = (d.banks K w u g s).part p q ∧
        ∀ y ∈ Ico (0 : ℝ) r,
          ((Ray.geometry hWin (z i) (halfRay (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g)) n).map
            (roundOut u)).run y ∉ ((d.banks K w u g s).part p q).trace := by
    intro s
    obtain ⟨ι, _, q, v, hq, hvB, hR⟩ := exists_lists hK hw hd hz s.θ
    obtain ⟨C, m1, m2, e, Φ, γ, n, hI⟩ := slit_inv hK hw hd
    have hL : ∀ᵐ ω ∂((d.profile K w).moved d.x).law,
        Lifted (dual K) (Outward.result (dual K) ((d.profile K w).moved d.x) d.plan ω) ω := by
      have hpl := hd.2.2.1.1
      filter_upwards [ae_path hk hbv hpl (profile_permits hK hw hd (plan_angles hd))] with ω h1
      rw [result_eq hk hpl.2.2 h1]
      exact lifted_path h1 _
    have hF := ae_all_iff.2 fun m => tip_fol hk (Pie.shortHelpers hk) (Pie.planeVersion hk) (side_valid s) hI
      ((slit_permits hK hw hd).mono fun h a hl => permits_mono (a hl) (side_sub s)) hL hq hvB m
    obtain ⟨o1, o2⟩ := out_law K w
    have hG := rays_known hk (outerSteps_valid K w) hz s.θ
    rw [← o2] at hG
    filter_upwards [slit_ae hK hw hd hF, slit_ae hK hw hd (slit_path hK hw hd s), slit_ae hK hw hd (slit_state hK hw hd),
      slitStep K w d hK hw hd, hR, ae_of_ae_map o1 hG] with g g1 g2 g3 g4 g5 g6 ha p hp q' hq' hs
    have hl := live_of_available (K := K) (w := w) g3 ha
    have hS := g4 ha
    obtain ⟨m, e1, e2, e3, e4⟩ := Pie.walk_chord hk s (g2 hl)
    have hW : d.walks K w g s = (runOf (dual K) [foreverTurn s.θ s] (d.slit K w g) m).state.past :=
      congrArg (fun c : Outward => c.state.past) e1
    have hoff := hS.off s
    have hb : d.banks K w u g s = (d.walks K w g s).map (d.place u ∘ (d.slit K w g).state.chart) := rfl
    rw [hb, hW] at hs ⊢
    rw [hW] at hoff
    obtain ⟨j, r, hr, t, ht, h1, h2⟩ := pieces_disc hu hd.1 hd.2.1 hS.geo e2 e3 e4 hoff (fun p => (g5 p).1)
      (G := fun j : ℕ × ℕ => Ray.geometry hWin (z j.1) (halfRay (dual K) s.θ (w.outerSteps K) (z j.1) (centeredOut (dual K) g)) j.2)
      (fun j => g6.2 j.1 j.2) (fun p => (g5 p).2) (g1 m hl) hp.1 hq'.1 hq'.2 hs
    exact ⟨j.1, j.2, r, hr, t, ht, h1, h2⟩
  filter_upwards [key .left, key .right] with g g1 g2 ha s
  cases s
  · exact g1 ha
  · exact g2 ha

/-- **PieceStep** of node 47.2. -/
theorem pieceStep : PieceStep := pieceStep_of_fresh pieceFresh

end IGBlueprint.Lib.N47_2Fin
