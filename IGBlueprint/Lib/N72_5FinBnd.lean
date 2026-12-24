import IGBlueprint.Lib.N72_5FinChd
import IGBlueprint.Lib.N72_2FinChG
import IGBlueprint.Lib.N72_3FinDen

/-!
# Node 72.5, the walks: the band of a prefix of the chord in the half-plane

`Chd.band`: the prefix up to the tip of a candidate has a band in the half-plane, whose sides are the ends of the curves of the long programs.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N60_4Fin (ordered_homeo)
open IGBlueprint.Lib.N72_2Fin (round round_eq map_round seenH map_symm symm_map disks_disc emb_round_symm)

variable {K : ℝ} {v : Word} {d : Candidate} {S : WalkTests} {g : HField}

/-- The side of a walk in the half-plane. -/
def sd (d : Candidate) (K : ℝ) (v : Word) (g : HField) : BankPair := fun s => ((d.walks K v g s).map (d.slit K v g).state.chart).map (fr d.x)

theorem Chd.walk_sub (h : Chd K S v g d) (s : Side) : (d.walks K v g s).trace ⊆ closure half := by
  obtain ⟨-, -, h1, h2, -⟩ := h.cmp.2.1
  cases s
  · exact h1.2.2
  · exact h2.2.2

theorem Chd.banks_eq (h : Chd K S v g d) (s : Side) : d.banks K v Complex.I g s = (sd d K v g s).map round := by
  have hc := h.slt.geo.cont.mono (h.walk_sub s)
  have h1 : MapsTo (d.slit K v g).state.chart (closure half) (closure half) := (h.slt.geo.up.mono_right sdiff_subset).closure_of_continuousOn h.slt.geo.cont
  show (d.walks K v g s).map (d.place Complex.I ∘ (d.slit K v g).state.chart) = _
  unfold sd
  rw [N60_4Fin.map_comp hc (turn_fr d.x).cont.continuousOn, N60_4Fin.map_comp ((turn_fr d.x).cont.comp_continuousOn hc) round.continuous.continuousOn]
  refine N17_2Chart.map_congr (h.walk_sub s) fun y hy => ?_
  show roundIn Complex.I ((if d.e = pole then id else _) (fr d.x _)) = round (fr d.x _)
  rw [ite_eq_left h.e]
  exact (round_eq ((turn_fr d.x).maps' (h1 hy))).symm

/-- **The band of the prefix.** -/
theorem Chd.band (h : Chd K S v g d) (hY : (graphPath K v g).trace ⊆ closure half) :
    (sd d K v g).ordered ((graphPath K v g).part 0 ((graphPath K v g).firstTime {tp d K v g})) ∧ (sd d K v g).closed ⊆ closure half ∧
      ∀ C ∈ (sd d K v g).disks, C.U ⊆ half := by
  set X := graphPath K v g with hX
  obtain ⟨α, hα⟩ := seenH round X
  have ht := h.tp_on hY
  have hτ := N4_1.firstTime_mem X {tp d K v g}
  set τ := X.firstTime {tp d K v g} with hτd
  have hcut : N47_2Fin.cut d K v Complex.I g = (X.part 0 τ).map round := by
    show (N47_2Fin.boundary d K v Complex.I g).part 0 ((N47_2Fin.boundary d K v Complex.I g).firstTime _) = _
    rw [h.bd_eq hY, h.tip_eq, hα.first ht]
    have := hα.part ⟨le_rfl, zero_le_one⟩ hτ hτ.1
    rwa [hα.zero] at this
  have hsub : (X.part 0 τ).trace ⊆ closure half := (N30_1Subparts.trace_part_subset le_rfl hτ.1 hτ.2).trans hY
  have hA : d.banks K v Complex.I g = (sd d K v g).projected round := funext h.banks_eq
  have p1 := h.cmp.2.2.1
  rw [hA] at p1
  rw [show N47_2Fin.cut d K v Complex.I g = (X.part 0 τ).map round from hcut] at p1
  have ho := (ordered_homeo round.symm p1.1 (emb_round_symm fun _ hC => disks_disc p1.2.2.1 hC)).1
  rw [map_symm, N72_2Fin.proj_symm] at ho
  have hZs : ∀ s, (sd d K v g s).trace ⊆ closure half := fun s => (ho.2.2.2.2.2.2.1 s).1.trans hsub
  have hA' : (sd d K v g).projected round = (sd d K v g).projected (roundIn Complex.I) := funext fun s => (map_round (hZs s)).symm
  rw [hA', ← map_round hsub] at p1
  obtain ⟨b1, b2, -⟩ := N72_3Fin.band_half ho hsub p1
  exact ⟨ho, b1, b2⟩

end IGBlueprint.Lib.N72_5Fin
