import IGBlueprint.Lib.N78_MubLst
import IGBlueprint.Lib.N78_MubFlw
import IGBlueprint.Lib.N78_MhgGeo
import IGBlueprint.Lib.N7_4FinC
import IGBlueprint.Lib.N12_2FinViwMat

/-!
# Node 78.1, `pair_harmonic`: the piece of the moving path in the chart of a chamber

`canon_facts`: the chamber with its canonical exit is a chamber with the same region and entrance. `piece_facts`: the piece of the moving path is a
simple curve in the closed chamber. `cell_simple`, `cell_off`: in the chart it is simple, and the points off the moving path are read off it.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Classical

namespace IGBlueprint.Lib.N78_Mub

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N78_Mpq IGBlueprint.Lib.N78_Mhd
open IGBlueprint.E3 (canonLeave edgeHeights cellPiece)
open IGBlueprint.Lib.N79_1PosSta (inv inv_spec inv_diff chart_pt)

variable {I : AnnularCut} {A B : Curve} {second : Bool} {D : Chamber}

theorem sep_of (hI : I.marked) (o : I.ordered (if second then (A, B) else (B, A))) : I.separated := by
  cases second
  · exact separated_of hI (show I.ordered (B, A) from o)
  · exact separated_of hI (show I.ordered (A, B) from o)

/-- **The chamber with its canonical exit is a chamber.** -/
theorem canon_facts (hI : I.marked) (o : I.ordered (if second then (A, B) else (B, A))) (hD : D ∈ I.disks A second) :
    canonLeave I D ∈ I.disks A second ∧ (canonLeave I D).U = D.U ∧ (canonLeave I D).enter = D.enter := by
  by_cases dis : Disjoint (closure D.U) I.oneEdge
  · have e : canonLeave I D = D := by unfold canonLeave; rw [ite_eq_left dis]
    rw [e]; exact ⟨hD, rfl, rfl⟩
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hs := sep_of hI o
  obtain ⟨F, h₀, h₁, b, c, a₀, a₁, R⟩ := exists_fr I hI hs A B second o
  obtain ⟨P, -⟩ := R.pocket D hD (not_disjoint_iff_nonempty_inter.1 dis)
  have hin : ∀ y ∈ Icc h₀ h₁, pt ((I.modulus : ℂ) + (y : ℂ) * Complex.I) ∈ closure D.U := fun y hy =>
    IGBlueprint.Piece.far_mem_closure P hm R.lt (R.pb.bank hm) (R.pc.bank hm) ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  have eh : edgeHeights I D = Icc h₀ h₁ := by
    ext y
    refine ⟨fun h => ?_, hin y⟩
    have := P.heights ((I.modulus : ℂ) + (y : ℂ) * Complex.I) (by simp) h
    simpa using this
  have e : canonLeave I D = ⟨D.U, D.enter, pt ((I.modulus : ℂ) + (((h₀ + h₁) / 2 : ℝ) : ℂ) * Complex.I)⟩ := by
    unfold canonLeave; rw [ite_eq_right dis, eh, csInf_Icc R.lt.le, csSup_Icc R.lt.le]
  have edge : pt ((I.modulus : ℂ) + (((h₀ + h₁) / 2 : ℝ) : ℂ) * Complex.I) ∈ I.oneEdge := ⟨_, by simp, rfl⟩
  have lt := R.lt
  refine ⟨?_, by rw [e], by rw [e]⟩
  rw [e]
  refine IGBlueprint.Root782.remark_disk I A second D hD _ (hin _ ⟨by linarith, by linarith⟩) (fun h => ?_) edge (fun h => ?_)
    (N78_Mhg.far_pole hI o hD)
  · obtain ⟨w, hw, e1⟩ := N79_1RulMov.disk_sub hD h
    have h1 : w.re = I.modulus := by rw [N79_1RulHld.pt_emb.injective e1]; simp
    exact absurd hw.2 (by rw [h1]; exact lt_irrefl _)
  · exact (IGBlueprint.PassesProof.passes_at I hI hs A B second o _ hD.2.2.2.1).2 (h ▸ edge)

/-- **The piece of the moving path in a chamber** is a simple curve in the closed chamber. -/
theorem piece_facts (hI : I.marked) (o : I.ordered (if second then (A, B) else (B, A))) (hD : D ∈ I.disks A second) :
    ∃ P : Curve, cellPiece I (canonLeave I D) B = P.map (InverseOn (canonLeave I D).chart (closure half)) ∧ P.Simple ∧ P.trace ⊆ closure D.U ∧
      P.trace ⊆ B.trace := by
  obtain ⟨c1, c2, c3⟩ := canon_facts hI o hD
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hs := sep_of hI o
  have hB : B.Simple := by cases second; exacts [(o.1 false).1, (o.1 true).1]
  have pas := fun w hw => IGBlueprint.PassesProof.passes_at I hI hs A B second o w hw
  obtain ⟨qB, off⟩ := pas _ hD.2.2.2.1
  by_cases dis : Disjoint (closure D.U) I.oneEdge
  · have e : canonLeave I D = D := by unfold canonLeave; rw [ite_eq_left dis]
    have hl : D.leave ∈ (I.pieces A second).1.trace ∩ (I.pieces A second).2.trace ∧
        (I.pieces A second).1.firstTime {D.enter} < (I.pieces A second).1.firstTime {D.leave} := by
      rcases hD.2.2.2.2 with h | h
      · exact absurd h fun h => disjoint_left.1 dis (by
          rw [← N79_1RulWtr.chart_onto hD.2.1]
          exact ⟨pole, N4_5.pole_mem_closure_half, (N79_1Rul.chart_strip hD.2.1).1.2.2⟩) h
      · exact h
    refine ⟨D.piece B, by unfold cellPiece; rw [e, ite_eq_left dis], ?_, IGBlueprint.Piece.pocket_inside I hI hs A B second o D hD dis,
      IGBlueprint.Root782.between_sub _ _ _⟩
    obtain ⟨t1, t2⟩ := N17_2Step.firstTime_spec qB
    obtain ⟨t3, t4⟩ := N17_2Step.firstTime_spec (pas _ hl.1).1
    refine N12_2Fin.part_simple hB (s := ⟨_, t1⟩) (t := ⟨_, t3⟩) fun h => ?_
    have h1 : B.firstTime {D.enter} = B.firstTime {D.leave} := congrArg Subtype.val h
    have h2 : D.enter = D.leave := by rw [← t2, ← t4, h1]
    exact absurd hl.2 (by rw [h2]; exact lt_irrefl _)
  · obtain ⟨F, h₀, h₁, b, c, a₀, a₁, R⟩ := exists_fr I hI hs A B second o
    obtain ⟨t1, t2⟩ := N17_2Step.firstTime_spec qB
    have lt : B.firstTime {D.enter} < 1 := lt_of_le_of_ne t1.2 fun h => off (by
      rw [← t2, h]; cases second; exacts [(o.1 false).2.2.1, (o.1 true).2.2.1])
    have ht : (B.part (B.firstTime {D.enter}) 1).trace = B.run '' Icc (B.firstTime {D.enter}) 1 := N15_1.trace_part B t1.1 lt.le le_rfl
    refine ⟨B.part (B.firstTime {D.enter}) 1, ?_, ?_, ?_, ?_⟩
    · unfold cellPiece; rw [c2, c3, ite_eq_right dis, N14_1.after_through_simple hB]
    · exact N12_2Fin.part_simple hB (s := ⟨_, t1⟩) (t := ⟨1, right_mem_Icc.2 zero_le_one⟩) fun h => lt.ne (congrArg Subtype.val h)
    · rw [ht]
      rintro _ ⟨t, h, rfl⟩
      exact Fr.last_in R hm (finish_off hI o) hD (not_disjoint_iff_nonempty_inter.1 dis) qB off t h
    · rw [ht]; exact image_mono (Icc_subset_Icc_left t1.1)

/-- The chart of a chamber, on the plane points of the chamber. -/
theorem cham_chart {A : Curve} (hD : D ∈ I.disks A second) : ChordChart D.chart (pt '' (pt ⁻¹' D.U)) D.enter D.leave := by
  have e : pt '' (pt ⁻¹' D.U) = D.U := image_preimage_eq_of_subset fun x hx => by
    obtain ⟨w, -, rfl⟩ := N79_1RulMov.disk_sub hD hx; exact ⟨w, rfl⟩
  rw [e]; exact (N79_1Rul.chart_strip hD.2.1).1

/-- The coordinate of a point of a chamber. -/
theorem coord_eq {A : Curve} (hD : D ∈ I.disks A second) {w : ℂ} (hw : pt w ∈ D.U) :
    inv D.chart w ∈ H ∧ InverseOn D.chart (closure half) (pt w) = pt (inv D.chart w) := by
  have hC := cham_chart hD
  obtain ⟨h1, h2⟩ := inv_spec hC (show w ∈ pt ⁻¹' D.U from hw)
  have h3 : D.chart (pt (inv D.chart w)) = pt w := by rw [(chart_pt hC h1).2, h2]
  obtain ⟨q, hq, e1, e2, -⟩ := place hD.2.1 (subset_closure hw)
  exact ⟨h1, e2.trans (N79_1Rul.chart_inj hD.2.1 hq (subset_closure ⟨_, h1, rfl⟩) (e1.trans h3.symm))⟩

/-- **The piece in the chart**: a simple curve, and the points of the chamber off the moving path are read off it. -/
theorem cell_facts (hI : I.marked) (o : I.ordered (if second then (A, B) else (B, A))) (hD : D ∈ I.disks A second) :
    (cellPiece I (canonLeave I D) B).Simple ∧ ∀ w : ℂ, pt w ∈ D.U → pt w ∉ B.trace →
      inv (canonLeave I D).chart w ∈ H \ (cellPiece I (canonLeave I D) B).finiteTrace := by
  obtain ⟨c1, c2, -⟩ := canon_facts hI o hD
  obtain ⟨P, e, h1, h2, h3⟩ := piece_facts hI o hD
  set D' := canonLeave I D with hD'
  rw [← c2] at h2
  have hM : D'.marked := c1.2.1
  have hc : ContinuousOn (InverseOn D'.chart (closure half)) (closure D'.U) := by
    rw [← N79_1RulWtr.chart_onto hM]
    exact N14_1.continuousOn_inverseOn N79_1Rul.isCompact_half (N79_1Rul.chart_cont hM) (N79_1Rul.chart_inj hM)
  have back : ∀ x ∈ closure D'.U, D'.chart (InverseOn D'.chart (closure half) x) = x := fun x hx => by
    obtain ⟨q, -, e1, e2, -⟩ := place hM hx
    rw [e2, e1]
  have hi : InjOn (InverseOn D'.chart (closure half)) (closure D'.U) := fun x hx y hy h => by
    rw [← back x hx, ← back y hy, h]
  rw [e]
  refine ⟨N7_4Fin.simple_map' h1 (hc.mono h2) (hi.mono h2), fun w hw hB => ?_⟩
  rw [← c2] at hw
  obtain ⟨k1, k2⟩ := coord_eq c1 hw
  refine ⟨k1, fun h => hB ?_⟩
  have h : pt (inv D'.chart w) ∈ (P.map (InverseOn D'.chart (closure half))).trace := h
  rw [(N7_4Fin.map_facts' (hc.mono h2)).2.2] at h
  obtain ⟨x, hx, ex⟩ := h
  rw [← k2] at ex
  exact h3 (hi (h2 hx) (subset_closure hw) ex ▸ hx)

end IGBlueprint.Lib.N78_Mub
