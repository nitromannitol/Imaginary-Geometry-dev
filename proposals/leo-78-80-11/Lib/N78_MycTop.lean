import IGBlueprint.Lib.N78_Myc
import IGBlueprint.Lib.N78_MxaBar
import IGBlueprint.Lib.N78_MtoFin
import IGBlueprint.Lib.N78_MugTrm
import IGBlueprint.Lib.N79_1RulFsm

/-!
# Node 78.1: `RunHeld` and `MatchAe`

Both are read from `FlowPart` for one cut and one held path.

* `runs_part`: the complete chambers are countably many and the piece in each is the graph path of a field with the law of the word. The canonical record
  of the last chamber is one chamber, its word is one (`Tgt`), and the law of the rest of the path does not depend on the record (`terminal_law`).
* `match_part`: the rest of the path from the entrance of the last chamber starts there and stays in the closed chamber; then `N79_1Rul.matchStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Myc

open IGBlueprint IGBlueprint.E3
open IGBlueprint.Lib.N79_1Rul (complete IsLast)
open IGBlueprint.Lib.N78_Mug (tight_iff term_uniq)

attribute [-instance] IGBlueprint.curveTopology

variable {p : PairParameters} {I : AnnularCut} {A : Curve} {s : Bool} {ν : Measure Curve}

/-- The last piece, for ANY record of the last chamber and any terminal word of it. -/
theorem last_any (hp : p.good) (hI : I.marked) (hA : HeldPath I A s) [IsProbabilityMeasure ν] (h : FlowPart I p A s ν) {D : Chamber}
    (hD : D ∈ I.disks A s) (hne : (closure D.U ∩ I.oneEdge).Nonempty) {v : Word} (hv : I.terminalWord p s A D v) :
    ∀ᵐ B ∂ν, (B.after (B.through {D.enter})).start = D.enter ∧ (B.after (B.through {D.enter})).trace ⊆ closure D.U ∧
      ∃ a, IsRunOf v ((B.after (B.through {D.enter})).map (InverseOn D.chart (closure half))) a := by
  obtain ⟨-, ⟨D₀, hD₀, hne₀, w, hw, hg⟩, -, -⟩ := h
  have hlaw := terminal_law p hp I hI A s hA D₀ D hD₀ hD hne₀ hne w v hw hv
  have hA' := hA
  obtain ⟨X, o⟩ := hA'
  have hen := (N78_Mto.last_same hI o hD₀ hD hne₀ hne).2
  have h1 := (law_of_given hg).trans hlaw
  have h2 := hg.2.1
  rw [hen] at h1 h2
  exact last_piece hp.1 hD.2.1 (N78_Mhg.far_pole hI o hD) hv.1 h2 h1

/-- **The moving path has a run in each chamber of the held one.** -/
theorem runs_part (hp : p.good) (hI : I.marked) (hA : HeldPath I A s) [IsProbabilityMeasure ν] (h : FlowPart I p A s ν) :
    ∀ᵐ B ∂ν, ∀ D ∈ I.disks A s, canonLeave I D = D → ∀ v : Word, ChamberWord p I A s D v → ∃ a, IsRunOf v (cellPiece I D B) a := by
  have hF := h
  obtain ⟨⟨G, hG, -⟩, -⟩ := h
  have hA' := hA
  obtain ⟨X, o⟩ := hA'
  -- the complete chambers
  have h1 : ∀ᵐ B ∂ν, ∀ D ∈ complete I A s, ∃ a, IsRunOf (I.word p s A D) ((D.piece B).map (InverseOn D.chart (closure half))) a := by
    refine (ae_ball_iff (N78_Mhd.countable_disks hI o)).2 fun D hD => ?_
    obtain ⟨g1, g2, g3⟩ := hG D hD
    have h2 := runs_through hp.1 (word_ready hp g1) isClosed_empty
    simp only [N78_Kmn.through_none] at h2
    rw [← N79_1Rul.law_graph hp.1.1 g1, ← g2.2] at h2
    have h3 := ae_of_ae_map g2.1 (ae_of_ae_map (N15_6.fieldGraph_graphPath hp.1.1 g1).1.aemeasurable h2)
    filter_upwards [g3, h3] with B b1 b2
    rw [b1]; exact b2
  -- the last chamber
  have h2 : ∀ᵐ B ∂ν, ∀ D ∈ I.disks A s, (closure D.U ∩ I.oneEdge).Nonempty → canonLeave I D = D → ∀ v : Word, I.terminalWord p s A D v →
      TightWord v → ∃ a, IsRunOf v ((B.after (B.through {D.enter})).map (InverseOn D.chart (closure half))) a := by
    by_cases hex : ∃ D ∈ I.disks A s, (closure D.U ∩ I.oneEdge).Nonempty ∧ canonLeave I D = D ∧ ∃ v : Word, I.terminalWord p s A D v ∧ TightWord v
    swap
    · exact .of_forall fun B D hD hne hc v hv ht => absurd ⟨D, hD, hne, hc, v, hv, ht⟩ hex
    obtain ⟨D, hD, hne, hc, v, hv, ht⟩ := hex
    filter_upwards [last_any hp hI hA hF hD hne hv] with B hB D' hD' hne' hc' v' hv' ht'
    obtain ⟨e1, e2⟩ := N78_Mto.last_same hI o hD hD' hne hne'
    have e : D' = D := by
      rw [← hc, ← hc']
      unfold canonLeave edgeHeights
      rw [← e1, ← e2]
      simp only [not_disjoint_iff_nonempty_inter.2 hne, ite_false]
    subst e
    have ev : v' = v := term_uniq hp.1.1 hD.2.1 (IGBlueprint.PassesProof.passes_at I hI (N78_Mub.sep_of hI o) A X s o _ hD.2.2.2.1).2
      (N78_Mto.last_facts hI o hD hne).2.1 hv' hv (tight_iff.1 ⟨hv'.1.1, ht'⟩) (tight_iff.1 ⟨hv.1.1, ht⟩)
    rw [ev]; exact hB.2.2
  filter_upwards [h1, h2] with B b1 b2 D hD hc v hv
  unfold cellPiece
  rcases hv with ⟨k, rfl⟩ | ⟨k, k1, k2⟩
  · rw [ite_eq_left k]; exact b1 D ⟨hD, k⟩
  · rw [ite_eq_right (not_disjoint_iff_nonempty_inter.2 k)]; exact b2 D hD k hc v k1 k2

/-- **A moving path which crosses with the held one has the first match.** -/
theorem match_part (hp : p.good) (hI : I.marked) (hA : HeldPath I A s) [IsProbabilityMeasure ν] (h : FlowPart I p A s ν) :
    ∀ᵐ B ∂ν, I.crossing (if s then (A, B) else (B, A)) → B ∈ Tests I A s := by
  have hF := h
  obtain ⟨-, ⟨D, hD, hne, w, hw, -⟩, -, -⟩ := h
  have hA' := hA
  obtain ⟨X, o⟩ := hA'
  obtain ⟨-, -, -, f, g, e, e', s₀, s₀', H, Y, Y', ρ, σ, S⟩ := N78_Mhd.exists_seat hI o
  have hL : IsLast I A s D := N78_Mhd.last_of S.stage hD hne
  filter_upwards [last_any hp hI hA hF hD hne hw] with B hB hc
  exact ⟨⟨D, hD, N79_1Rul.matchStep I hI s A B D hc hL hB.1 hB.2.1⟩, hc⟩

/-- What `MovingLaw` gives for almost every held datum. -/
theorem slice_flow {δ : Decor} {u D : ℝ} {J : Measure DirectedPair} {e : Exp} {S : Source p J e} (hae : AEMeasurable (S.trial δ u D) S.μ) {j : Bool}
    {ρ : Measure Seen} {κ : AnnularCut × Curve → Measure Curve} (hML : MovingLaw p (S.R δ u D) j ρ κ) :
    ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) →
      z.1.marked ∧ HeldPath z.1 z.2.2 (!j) ∧ FlowPart z.1 p z.2.2 (!j) (κ (z.1, z.2.2)) := by
  have hfm : Measurable fun z : Seen => (z.1, z.2.2) := measurable_fst.prodMk measurable_snd.snd
  filter_upwards [N78_Mhd.rho_facts hae hML, ae_of_ae_map hfm.aemeasurable hML.2.2.2.2] with z a1 a2 hpos
  exact ⟨(a1 hpos).1, (a1 hpos).2.1, a2 hpos⟩

/-- **`RunHeld`.** -/
theorem runHeld : N78_Mxa.RunHeld := by
  intro p P hp hP u hu δ hm ht J hJ e S D hae j ρ κ hML
  filter_upwards [slice_flow hae hML] with z hz hpos
  obtain ⟨hI, hA, hF⟩ := hz hpos
  have : IsProbabilityMeasure (κ (z.1, z.2.2)) := hML.2.1 _
  filter_upwards [runs_part hp hI hA hF] with B hB
  unfold N78_Mue.Runs
  rw [N78_Mxa.pr_held, N78_Mxa.pr_moved]
  exact fun D hD hc _ v hv => hB D hD hc v hv

/-- **`MatchAe`.** -/
theorem matchAe : N78_Mxa.MatchAe := by
  intro p P hp hP u hu δ hm ht J hJ e S D hae j ρ κ hML
  filter_upwards [slice_flow hae hML] with z hz hpos
  obtain ⟨hI, hA, hF⟩ := hz hpos
  have : IsProbabilityMeasure (κ (z.1, z.2.2)) := hML.2.1 _
  filter_upwards [match_part hp hI hA hF] with B hB hc
  exact hB (by rwa [N78_Mxa.tests_pair])

end IGBlueprint.Lib.N78_Myc
