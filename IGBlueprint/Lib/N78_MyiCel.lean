import IGBlueprint.Lib.N78_MubCel

/-!
# Node 78.1, `GrowStep`: the piece of the moving path in the chart of any chamber

`cell_all`: `N78_Mub.cell_facts` without the canonical end. The chart may have any end on the outer edge: the piece is the moving path from the entrance on.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Classical

namespace IGBlueprint.Lib.N78_Myi

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N78_Mhd IGBlueprint.Lib.N78_Mub IGBlueprint.Lib.N78_Mpq
open IGBlueprint.E3 (canonLeave cellPiece)
open IGBlueprint.Lib.N79_1PosSta (inv)

variable {I : AnnularCut} {A B : Curve} {second : Bool} {D : Chamber}

/-- The piece of the moving path in a chamber at the outer edge. -/
theorem piece_last (hI : I.marked) (o : I.ordered (if second then (A, B) else (B, A))) (hD : D ∈ I.disks A second)
    (dis : ¬ Disjoint (closure D.U) I.oneEdge) :
    ∃ P : Curve, cellPiece I D B = P.map (InverseOn D.chart (closure half)) ∧ P.Simple ∧ P.trace ⊆ closure D.U ∧ P.trace ⊆ B.trace := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hs := sep_of hI o
  have hB : B.Simple := by cases second; exacts [(o.1 false).1, (o.1 true).1]
  obtain ⟨qB, off⟩ := IGBlueprint.PassesProof.passes_at I hI hs A B second o _ hD.2.2.2.1
  obtain ⟨F, h₀, h₁, b, c, a₀, a₁, R⟩ := exists_fr I hI hs A B second o
  obtain ⟨t1, t2⟩ := N17_2Step.firstTime_spec qB
  have lt : B.firstTime {D.enter} < 1 := lt_of_le_of_ne t1.2 fun h => off (by
    rw [← t2, h]; cases second; exacts [(o.1 false).2.2.1, (o.1 true).2.2.1])
  have ht : (B.part (B.firstTime {D.enter}) 1).trace = B.run '' Icc (B.firstTime {D.enter}) 1 := N15_1.trace_part B t1.1 lt.le le_rfl
  refine ⟨B.part (B.firstTime {D.enter}) 1, ?_, ?_, ?_, ?_⟩
  · unfold cellPiece; rw [ite_eq_right dis, N14_1.after_through_simple hB]
  · exact N12_2Fin.part_simple hB (s := ⟨_, t1⟩) (t := ⟨1, right_mem_Icc.2 zero_le_one⟩) fun h => lt.ne (congrArg Subtype.val h)
  · rw [ht]
    rintro _ ⟨t, h, rfl⟩
    exact Fr.last_in R hm (finish_off hI o) hD (not_disjoint_iff_nonempty_inter.1 dis) qB off t h
  · rw [ht]; exact image_mono (Icc_subset_Icc_left t1.1)

/-- **The piece in the chart of any chamber**: a simple curve, and the points of the chamber off the moving path are read off it. -/
theorem cell_all (hI : I.marked) (o : I.ordered (if second then (A, B) else (B, A))) (hD : D ∈ I.disks A second) :
    (cellPiece I D B).Simple ∧ ∀ w : ℂ, pt w ∈ D.U → pt w ∉ B.trace → inv D.chart w ∈ H \ (cellPiece I D B).finiteTrace := by
  by_cases dis : Disjoint (closure D.U) I.oneEdge
  · have h := cell_facts hI o hD
    have e : canonLeave I D = D := by unfold canonLeave; rw [ite_eq_left dis]
    rwa [e] at h
  obtain ⟨P, e, h1, h2, h3⟩ := piece_last hI o hD dis
  have hM : D.marked := hD.2.1
  have hc : ContinuousOn (InverseOn D.chart (closure half)) (closure D.U) := by
    rw [← N79_1RulWtr.chart_onto hM]
    exact N14_1.continuousOn_inverseOn N79_1Rul.isCompact_half (N79_1Rul.chart_cont hM) (N79_1Rul.chart_inj hM)
  have back : ∀ x ∈ closure D.U, D.chart (InverseOn D.chart (closure half) x) = x := fun x hx => by
    obtain ⟨q, -, e1, e2, -⟩ := place hM hx
    rw [e2, e1]
  have hi : InjOn (InverseOn D.chart (closure half)) (closure D.U) := fun x hx y hy h => by
    rw [← back x hx, ← back y hy, h]
  rw [e]
  refine ⟨N7_4Fin.simple_map' h1 (hc.mono h2) (hi.mono h2), fun w hw hB => ?_⟩
  obtain ⟨k1, k2⟩ := coord_eq hD hw
  refine ⟨k1, fun h => hB ?_⟩
  have h : pt (inv D.chart w) ∈ (P.map (InverseOn D.chart (closure half))).trace := h
  rw [(N7_4Fin.map_facts' (hc.mono h2)).2.2] at h
  obtain ⟨x, hx, ex⟩ := h
  rw [← k2] at ex
  exact h3 (hi (h2 hx) (subset_closure hw) ex ▸ hx)

end IGBlueprint.Lib.N78_Myi
