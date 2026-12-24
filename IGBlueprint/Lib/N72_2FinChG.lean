import IGBlueprint.Lib.N72_2FinChB
import IGBlueprint.Lib.N72_2FinChE
import IGBlueprint.Lib.N72_2FinChF
import IGBlueprint.Lib.N72_2FinFrs
import IGBlueprint.Lib.N47_2FinEdg

/-!
# Node 72.2: `ChordStep`

`chordStep`: the chord of a legal word has bands, pieces and cells at a dense set of first visits. The cuts are the tips of countably many stopped words
(`tipStep`); at each of them `word_facts` gives the band, `cut_pieces` the pieces and `cand_cells` the cells.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_2Fin.Ch

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N60_4Fin (ordered_homeo)

variable {K : ℝ} {u : ℂ} {w : Word} {d : Candidate}

local notation "I" => unitInterval

theorem cut_pieces (h42 : Open42_2L) (hK : 4 < K) (hw : Leg d w) (hu : u ∈ H) {z : ℕ → ℂ}
    (hz : denseList hWin z) (hd : d.valid K w) :
    ∀ᵐ g ∂w.field K, d.available K w g → originalPieces K w u z g (cut d K w u g) := by
  filter_upwards [word_facts h42 hK hw hu hd, pieceStep K w u z d hK hw hu hz hd] with g h1 h2 ha
  obtain ⟨⟨-, -, hb, -⟩, hst⟩ := h1 ha
  intro s a hs k G p hp q hq
  have h0 : (cut d K w u g).start ∉ disc := by
    rw [hst]
    rintro ⟨x, hx, he⟩
    rw [OnePoint.coe_injective he] at hx
    have h1 := mem_ball_zero_iff.1 hx
    unfold cis at h1
    rw [Complex.norm_exp_ofReal_mul_I] at h1
    exact lt_irrefl _ h1
  obtain ⟨p', hp', q', hq', he⟩ := edgeStep K _ _ hb h0 s a hs p hp q hq
  have h3 : ((d.banks K w u g s).part p' q').trace ⊆ disc := by
    rw [he]
    exact (N30_1Subparts.trace_part_subset hp.1.le hq.1.le hq.2.le).trans fun x hx => (hs.2.2.1 hx).1
  obtain ⟨i, n, r, hr, t, ht, h4⟩ := h2 ha s p' hp' q' hq' h3
  exact ⟨i, n, r, hr, t, ht, h4.trans he⟩

/-- The chosen graph and the graph of the field agree. -/
theorem graphs_eq (hK : 0 < K) (hw : w.ordered) : ∀ᵐ g ∂w.field K, jointGraph ((K, w), g) = graphPath K w g := by
  have h1 := Wal.jointGraph_spec.2 K w hK hw
  have h2 := N47_3Fin.graph_spec hK hw
  rw [← N37_3.paired_snd hK hw]
  have hE : MeasurableSet {g : HField | jointGraph ((K, w), g) = graphPath K w g} := measurableSet_eq_fun h1.1 h2.1
  refine (ae_map_iff measurable_snd.aemeasurable hE).2 ?_
  filter_upwards [h1.2, h2.2] with p a1 a2 using a1.trans a2.symm

/-- **`ChordStep`.** -/
theorem chordStep : ChordStep := by
  intro h42 K w z hK hw hz
  have hK0 : 0 < K := by linarith
  have h0 : pole ≠ pt 0 := OnePoint.infty_ne_coe _
  obtain ⟨B, hBc, hB, hBd⟩ := tipStep h42 K w Complex.I pole hK hw N72_2Fin.I_mem rfl h0
  have hL : ∀ d ∈ B, Leg d w := fun d hd => ⟨hw, (hB d hd).1⟩
  have e1 : ∀ᵐ g ∂w.field K, ∀ d ∈ B, d.available K w g → (d.banks K w Complex.I g).bandLaw K (cut d K w Complex.I g) ∧ originalPieces K w Complex.I z g (cut d K w Complex.I g) ∧
      ∀ C ∈ (d.banks K w Complex.I g).disks, ∃ R : RoundCell, R.valid K w Complex.I (d.banks K w Complex.I g) C ∧
        N47_2Fin.drawn R K Complex.I C (cut d K w Complex.I g) g :=
    (ae_ball_iff hBc).2 fun d hd => by
      filter_upwards [word_facts h42 hK (hL d hd) N72_2Fin.I_mem (hB d hd).2, cut_pieces h42 hK (hL d hd) N72_2Fin.I_mem hz (hB d hd).2,
        cand_cells h42 hK (hL d hd) N72_2Fin.I_mem (hB d hd).2] with g a1 a2 a3 ha
      exact ⟨(a1 ha).1.2.2.1, a2 ha, a3 ha⟩
  filter_upwards [graphs_eq hK0 hw.1, N49_3Fin.graph_side hK0 hw, hBd, e1] with g g1 ⟨g2, _, g3⟩ g4 g5
  rw [← g1] at g2 g3
  refine ⟨g2, g3, fun a b ha hab hb => ?_⟩
  set X := jointGraph ((K, w), g) with hX
  obtain ⟨α, hα⟩ := seenH round X
  have hbd : ∀ d ∈ B, N47_2Fin.boundary d K w Complex.I g = X.map round := fun d hd => by
    show (N47_2Fin.targetBranch K w d.e g).map (roundIn Complex.I) = _
    rw [branch_eq (hB d hd).1, ← g1]; exact map_round g3
  have haI : a ∈ I := ⟨ha, hab.le.trans hb⟩
  have hbI : b ∈ I := ⟨ha.trans hab.le, hb⟩
  obtain ⟨d, hd, hav, hft⟩ := g4 (α a) (α b) (hα.mem haI).1 (hα.mono haI hbI hab) (hα.mem hbI).2
  rw [branch_eq rfl, ← g1, map_round g3] at hft
  obtain ⟨p1, p2, p3⟩ := g5 d hd hav
  -- the tip is on the chord
  have htip : d.tip K w Complex.I g ∈ (X.map round).trace := by
    by_contra hn
    have h1 : (X.map round).firstTime {d.tip K w Complex.I g} = 1 := by
      unfold Curve.firstTime
      rw [show {t ∈ I | (X.map round).run t ∈ ({d.tip K w Complex.I g} : Set Sph)} = ∅ from eq_empty_of_forall_notMem fun t ht => hn (ht.2 ▸ run_mem _ ht.1)]
      simp
    rw [h1] at hft
    exact absurd (hα.mem hbI).2 (not_le.2 hft.2)
  rw [hα.trace] at htip
  obtain ⟨y, hy, hye⟩ := htip
  rw [← hye, hα.first hy] at hft
  have hτ := N4_1.firstTime_mem X {y}
  set τ := X.firstTime {y} with hτd
  have hrun : X.run τ = y := first_run hy
  refine ⟨τ, ⟨(hα.mono.lt_iff_lt haI hτ).1 hft.1, (hα.mono.lt_iff_lt hτ hbI).1 hft.2⟩, by rw [hrun], ?_⟩
  have hcut : cut d K w Complex.I g = (X.part 0 τ).map round := by
    show (N47_2Fin.boundary d K w Complex.I g).part 0 ((N47_2Fin.boundary d K w Complex.I g).firstTime _) = _
    rw [hbd d hd, ← hye, hα.first hy]
    have := hα.part ⟨le_rfl, zero_le_one⟩ hτ hτ.1
    rwa [hα.zero] at this
  have hsub : (X.part 0 τ).trace ⊆ closure half := (N30_1Subparts.trace_part_subset le_rfl hτ.1 hτ.2).trans g3
  have hR : (X.part 0 τ).map (roundIn Complex.I) = (X.part 0 τ).map round := map_round hsub
  rw [hcut] at p1 p2 p3
  set A := d.banks K w Complex.I g with hA
  have ho := (ordered_homeo round.symm p1.1 (emb_round_symm fun _ hC => disks_disc p1.2.2.1 hC)).1
  rw [map_symm] at ho
  have hZs : ∀ s, (A.projected round.symm s).trace ⊆ closure half := fun s => (ho.2.2.2.2.2.2.1 s).1.trans hsub
  have hAe : (A.projected round.symm).projected (roundIn Complex.I) = A := by
    funext s
    exact (map_round (hZs s)).trans (symm_map round (A s))
  refine ⟨A.projected round.symm, ho, ?_⟩
  rw [hR, hAe]
  exact ⟨p1, p2, fun C hC => p3 C hC.1⟩

end IGBlueprint.Lib.N72_2Fin.Ch
