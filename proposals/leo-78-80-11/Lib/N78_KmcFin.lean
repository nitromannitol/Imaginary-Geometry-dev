import IGBlueprint.Lib.N78_KmcLip
import IGBlueprint.Lib.N78_KmcTim
import IGBlueprint.Lib.N78_KmcUni
import IGBlueprint.Lib.N78_KmvGau

/-!
# Node 78.1: the means converge at the closing time (`ConvStep`)

`mean_conv`: for a ready word the means of a coupling converge, locally uniformly, at the closing time of every point off the path.
The integrals against countably many small bumps converge along all times (`pair_lim`); one Lipschitz bound holds for all times
before the closing time (`mean_lip`); together they give uniform convergence on a disc (`unif_of_lip`). `conv_step` is
`E3.ConvStep` in its exact words, and `flowMean_stopped_thin` leaves two inputs for `flowMean_stopped`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N78_Kmc

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N78_Kmn IGBlueprint.Lib.N78_Kmv
open IGBlueprint.Lib.N4_5ClosingMean IGBlueprint.Lib.N4_5CompactMeanLimit
open IGBlueprint.Lib.N4_5K (offTr)
open IGBlueprint.Lib.N7_3Fin (Facts)
open IGBlueprint.Lib.N18_1Fin (toClose MeanConv closing_const eventually_lt_close)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {k : ℝ} {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

/-- **The means of a coupling converge at the closing time of every point off the path**, for every ready word. -/
theorem mean_conv (hk : 0 < k) (hw : w.ready) (hC : SignedCoupling k w P F X B h) (hfa : ∀ᵐ ω ∂P, Facts w (X ω)) :
    ∀ᵐ ω ∂P, MeanConv k w (X ω) := by
  have : IsProbabilityMeasure P := hC.1
  have r : RecordedDrive w X := N2_2.recordedDrive_of_coupling hC
  obtain ⟨R, -, hRae⟩ := N2_2.announced_of_coupling hk hw hC r
  have hl0 : ∀ᵐ ω ∂P, 0 < (X ω).life := by
    filter_upwards [hRae] with ω ⟨_, hl, _⟩ using bot_le.trans_lt (hl 0).1
  have hb : ∀ n i : ℕ, ∀ᵐ ω ∂P, closedBall (TopologicalSpace.denseSeq ℂ i) (1 / ((n : ℝ) + 1)) ⊆ (offTr (X ω).path : Set ℂ) →
      ∃ l : ℝ, Tendsto (pr k w (X ω) (bmp n (TopologicalSpace.denseSeq ℂ i))) (toClose (X ω) (TopologicalSpace.denseSeq ℂ i))
        (𝓝 l) := fun n i => by
    by_cases hKH : closedBall (TopologicalSpace.denseSeq ℂ i) (1 / ((n : ℝ) + 1)) ⊆ QuantumZipper.H
    · exact pair_lim hk hw hC hfa r (convex_closedBall _ _).isPreconnected hKH (mem_closedBall_self (rad_pos n).le) _ (bmp_supp n _)
    · exact Eventually.of_forall fun ω hc => absurd (hc.trans (N4_5K.offTr_sub _)) hKH
  obtain ⟨C, hC0, hLip⟩ := mean_lip k w
  filter_upwards [hfa, hl0, ae_all_iff.2 fun n => ae_all_iff.2 (hb n)] with ω hF hl hb z hz
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 (offTr (X ω).path).isOpen z hz
  set ρ : ℝ := δ / 4 with hρe
  have hρ : 0 < ρ := by positivity
  have hsub4 : ball z (2 * (2 * ρ)) ⊆ (offTr (X ω).path : Set ℂ) := by
    rwa [show 2 * (2 * ρ) = δ by rw [hρe]; ring]
  have hsub2 : ball z (2 * ρ) ⊆ (offTr (X ω).path : Set ℂ) := (ball_subset_ball (by linarith)).trans hsub4
  have hzH : z ∈ QuantumZipper.H := N4_5K.offTr_sub _ hz
  have hne : (toClose (X ω) z).NeBot := close_neBot hF hl hzH
  obtain ⟨m, hm⟩ := unif_of_lip (l := toClose (X ω) z) (f := fun (s : ℝ≥0) y => N4_5W.stageMean k w (X ω) s y) (L := C / (2 * ρ)) hρ
    (by positivity) (hsub2.trans (N4_5K.offTr_sub _)) (by
      filter_upwards [eventually_lt_close (a := X ω) z] with s hs y hy y' hy'
      refine hLip (cont_drv hF) s (by positivity : 0 < 2 * ρ) (fun x hx => ⟨N4_5K.offTr_sub _ (hsub4 hx), ?_⟩) hy hy'
      exact Set.disjoint_left.1 (disjoint_hull hF.gen (convex_ball z _).isPreconnected hsub4 (mem_ball_self (by positivity)) hs) hx)
    fun n i hi => by
      obtain ⟨c, hc⟩ := hb n i (hi.trans hsub2)
      have he : toClose (X ω) (TopologicalSpace.denseSeq ℂ i) = toClose (X ω) z := by
        unfold toClose
        rw [closing_const hF.gen (convex_ball z (2 * ρ)).isPreconnected hsub2 (hi (mem_closedBall_self (rad_pos n).le))
          (mem_ball_self (by positivity))]
      rw [he] at hc
      exact ⟨c, hc⟩
  exact ⟨ρ, m, hρ, hm⟩

end IGBlueprint.Lib.N78_Kmc

namespace IGBlueprint.E3

open IGBlueprint.Lib

/-- **`ConvStep`**: the means converge for words which are ready and not legal. -/
theorem conv_step : ConvStep := fun _ hq hq4 _ hw _ _ _ _ _ _ _ _ hC hXm hfg =>
  N78_Kmc.mean_conv hq hw hC ((N78_Kmv.ae_facts ⟨hq, hq4.le⟩ hw hC hXm hfg).mono fun _ h => h.1)

/-- `flowMean_stopped` from the two inputs which are left. -/
theorem flowMean_stopped_thin (hThin : ThinTraceStep) (hMeas : FlowMeasStmt) (q : ℝ) (hq : 0 < q) (hq4 : q < 4) (w : Word)
    (hw : w.ready) (S : Set Sph) (hS : IsClosed S) : StoppedMean q w S (flowMean q w) :=
  flowMean_stopped_of' hThin hMeas conv_step q hq hq4 w hw S hS

end IGBlueprint.E3
