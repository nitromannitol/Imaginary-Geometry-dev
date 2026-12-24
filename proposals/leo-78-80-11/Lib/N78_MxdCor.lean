import IGBlueprint.Lib.N78_MxdCht
import IGBlueprint.Lib.N78_MxdHit
import IGBlueprint.Lib.N78_MugEx
import IGBlueprint.Lib.N78_MuaInn
import IGBlueprint.Lib.N78_MubLoc
import IGBlueprint.Lib.N78_MhdCel
import IGBlueprint.Lib.N78_MofCrv

/-!
# Node 78.1, `corr_cell`: in each cell the correction is read from the piece of the moving path

`corr_cell`: the words of `MeansFlowRoot.lean` (commit 8e0a8bb3a3db of the other group), with the one further hypothesis `hB`: almost every moving path
is ordered with the held one. `CorrCell'` is this statement as a proposition.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real ENNReal

namespace IGBlueprint.Lib.N78_Mxd

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib

variable {p : PairParameters} {I : AnnularCut} {A B : Curve} {second : Bool} {D D' E K : Chamber} {x : ℂ}

theorem str_of (hD : D ∈ I.disks A second) {u : ℂ} (hu : pt u ∈ D.U) : u ∈ I.openStrip := by
  obtain ⟨v, hv, e⟩ := N79_1RulMov.disk_sub hD hu
  rwa [← N79_1RulHld.pt_emb.injective e]

/-- **There is one point over `x` in the chambers** (`N78_Mug.one_lift`, for both paths). -/
theorem one_lift (hI : I.marked) (hA : HeldPath I A second) (hD : D ∈ I.disks A second) (hD' : D' ∈ I.disks A second) {u v : ℂ} (hu : pt u ∈ D.U)
    (hv : pt v ∈ D'.U) (e : I.logPoint u = I.logPoint v) : u = v := by
  have gap : ∀ {D : Chamber}, D ∈ I.disks A second → ∀ {u : ℂ}, pt u ∈ D.U → u ∈ I.gap A second := fun {D} hD {u} hu => by
    obtain ⟨v, hv, e⟩ := hD.2.2.1 hu
    rwa [← N79_1RulHld.pt_emb.injective e]
  have h1 := N78_Mub.read_E hI (str_of hD hu)
  have h2 := N78_Mub.read_E hI (str_of hD' hv)
  exact N78_Mua.point_same hI hA (gap hD hu) (gap hD' hv) (str_of hD hu) (str_of hD' hv) (N79_1RulHld.pt_emb.injective (h1.symm.trans (e.trans h2)))

/-- Chambers over one point have one region. -/
theorem same_region (hI : I.marked) (hA : HeldPath I A second) (hD : D ∈ I.disks A second) (hD' : D' ∈ I.disks A second) (hx : x ∈ cellDomain I D)
    (hx' : x ∈ cellDomain I D') : D.U = D'.U := by
  obtain ⟨u, hu, e⟩ := hx
  obtain ⟨v, hv, e'⟩ := hx'
  have h := one_lift hI hA hD hD' hu hv (e.trans e'.symm)
  exact N78_Mua.disks_region hD hD' ⟨_, hu, h ▸ hv⟩

/-- The canonical chamber depends on the region and the entrance only. -/
theorem canon_same (hd : ¬ Disjoint (closure D.U) I.oneEdge) (hU : D.U = D'.U) (he : D.enter = D'.enter) : canonLeave I D = canonLeave I D' := by
  have hd' := hd
  rw [hU] at hd'
  unfold canonLeave
  rw [ite_eq_right hd, ite_eq_right hd', hU, he]
  unfold edgeHeights; rw [hU]

/-- The moving path from the entrance on, in a chamber at the outer edge. -/
theorem last_piece (hI : I.marked) (o : I.ordered (if second then (A, B) else (B, A))) (hD : D ∈ I.disks A second)
    (dis : ¬ Disjoint (closure D.U) I.oneEdge) :
    (B.after (B.through {D.enter})).trace ⊆ closure D.U ∧ (B.after (B.through {D.enter})).trace ⊆ B.trace := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hs := N78_Mub.sep_of hI o
  have hB : B.Simple := by cases second; exacts [(o.1 false).1, (o.1 true).1]
  obtain ⟨qB, off⟩ := IGBlueprint.PassesProof.passes_at I hI hs A B second o _ hD.2.2.2.1
  obtain ⟨F, h₀, h₁, b, c, a₀, a₁, R⟩ := N78_Mpq.exists_fr I hI hs A B second o
  obtain ⟨t1, t2⟩ := N17_2Step.firstTime_spec qB
  have lt : B.firstTime {D.enter} < 1 := lt_of_le_of_ne t1.2 fun h => off (by
    rw [← t2, h]; cases second; exacts [(o.1 false).2.2.1, (o.1 true).2.2.1])
  rw [N14_1.after_through_simple hB, N15_1.trace_part B t1.1 lt.le le_rfl]
  refine ⟨?_, image_mono (Icc_subset_Icc_left t1.1)⟩
  rintro _ ⟨t, h, rfl⟩
  exact N78_Mub.Fr.last_in R hm (N78_Mub.finish_off hI o) hD (not_disjoint_iff_nonempty_inter.1 dis) qB off t h

/-- The piece of the moving path in a chamber: a curve of the closed chamber, read in the chart. -/
theorem piece_in (hI : I.marked) (o : I.ordered (if second then (A, B) else (B, A))) (hD : D ∈ I.disks A second) :
    ∃ P : Curve, cellPiece I D B = P.map (InverseOn D.chart (closure half)) ∧ P.trace ⊆ closure D.U ∧ P.trace ⊆ B.trace := by
  by_cases dis : Disjoint (closure D.U) I.oneEdge
  · obtain ⟨P, h1, -, h2, h3⟩ := N78_Mub.piece_facts hI o hD
    have e : canonLeave I D = D := by unfold canonLeave; rw [ite_eq_left dis]
    rw [e] at h1
    exact ⟨P, h1, h2, h3⟩
  · obtain ⟨h1, h2⟩ := last_piece hI o hD dis
    exact ⟨_, by unfold cellPiece; rw [ite_eq_right dis], h1, h2⟩

theorem inv_cont (hM : D.marked) : ContinuousOn (InverseOn D.chart (closure half)) (closure D.U) := by
  rw [← N79_1RulWtr.chart_onto hM]
  exact N14_1.continuousOn_inverseOn N79_1Rul.isCompact_half (N79_1Rul.chart_cont hM) (N79_1Rul.chart_inj hM)

/-- **A piece which enters the half plane** shows that the moving path enters the chamber. -/
theorem entered (hI : I.marked) (o : I.ordered (if second then (A, B) else (B, A))) (hD : D ∈ I.disks A second)
    (h : ((cellPiece I D B).trace ∩ half).Nonempty) : (B.openTrace ∩ D.U).Nonempty := by
  have hM := hD.2.1
  obtain ⟨P, e, h1, h2⟩ := piece_in hI o hD
  rw [e, (N7_4Fin.map_facts' ((inv_cont hM).mono h1)).2.2] at h
  obtain ⟨_, ⟨y, hy, rfl⟩, hh⟩ := h
  have hyU : y ∈ D.U := by
    obtain ⟨q, hq, e1, e2, -⟩ := N78_Mhd.place hM (h1 hy)
    rw [e2] at hh
    rw [← e1]
    exact (N79_1Rul.chart_strip hM).1.1.1.2.2.1.mapsTo hh
  obtain ⟨t, ht, rfl⟩ := h2 hy
  obtain ⟨u, hu, hue⟩ := N79_1RulMov.disk_sub hD hyU
  have hu : 0 < u.re ∧ u.re < I.modulus := hu
  have hs : ∃ e : Bool, B.run 0 = I.start e ∧ B.run 1 ∈ I.oneEdge := by
    cases second
    exacts [⟨false, (o.1 false).2.1, (o.1 false).2.2.1⟩, ⟨true, (o.1 true).2.1, (o.1 true).2.2.1⟩]
  obtain ⟨e, hs0, ⟨y, hy1, hs1⟩⟩ := hs
  refine ⟨_, ⟨t, ⟨lt_of_le_of_ne ht.1 fun h => ?_, lt_of_le_of_ne ht.2 fun h => ?_⟩, rfl⟩, hyU⟩
  · rw [← h, hs0] at hue
    have h3 : u.re = 0 := by rw [N79_1RulHld.pt_emb.injective hue]; cases e <;> simp
    linarith [hu.1]
  · rw [h, ← hs1] at hue
    have h3 : u.re = I.modulus := by rw [N79_1RulHld.pt_emb.injective hue]; exact hy1
    linarith [hu.2]

/-- The coordinate of a point of a cell in two charts of one region. -/
theorem coord_two (hE : E ∈ I.disks A second) (hK : K ∈ I.disks A second) (hU : K.U = E.U) {T : SphereMap} (hT : MapsTo T (closure half) (closure half))
    (h : ∀ u ∈ closure half, E.chart u = K.chart (T u)) (hx : x ∈ cellDomain I E) : cellCoord I K x = value (T (pt (cellCoord I E x))) := by
  obtain ⟨h1, -⟩ := Classical.epsilon_spec (p := fun w => pt w ∈ E.U ∧ I.logPoint w = pt x) hx
  obtain ⟨h3, h4⟩ := N78_Mub.coord_eq hE h1
  have e : cellCoord I E x = N79_1PosSta.inv E.chart (Classical.epsilon fun w => pt w ∈ E.U ∧ I.logPoint w = pt x) := by
    unfold cellCoord; rw [h4]; rfl
  have hq : pt (cellCoord I E x) ∈ closure half := by rw [e]; exact subset_closure ⟨_, h3, rfl⟩
  have e2 : pt (Classical.epsilon fun w => pt w ∈ E.U ∧ I.logPoint w = pt x) = E.chart (pt (cellCoord I E x)) := by
    rw [e, ← h4]
    obtain ⟨q, -, e1, e2, -⟩ := N78_Mhd.place hE.2.1 (subset_closure h1)
    rw [e2, e1]
  have e3 : cellCoord I K x = value (InverseOn K.chart (closure half) (pt (Classical.epsilon fun w => pt w ∈ E.U ∧ I.logPoint w = pt x))) := by
    unfold cellCoord; rw [hU]
  rw [e3, e2, h _ hq, inv_ch hK.2.1 (hT hq)]

/-- The piece in two charts of the last chamber. -/
theorem piece_two (hI : I.marked) (o : I.ordered (if second then (A, B) else (B, A))) (hE : E ∈ I.disks A second) (hK : K ∈ I.disks A second)
    (hU : K.U = E.U) (hen : K.enter = E.enter) (dis : ¬ Disjoint (closure E.U) I.oneEdge) {T : SphereMap}
    (hT : MapsTo T (closure half) (closure half)) (h : ∀ u ∈ closure half, E.chart u = K.chart (T u)) :
    cellPiece I K B = (cellPiece I E B).map T := by
  obtain ⟨h1, -⟩ := last_piece hI o hE dis
  unfold cellPiece
  rw [hU, hen, ite_eq_right dis, ite_eq_right dis, N78_Mof.map_map' isClosed_closure.isCompact h1 (inv_cont hE.2.1)]
  refine N78_Mof.map_congr' fun y hy => ?_
  obtain ⟨q, hq, e1, e2, -⟩ := N78_Mhd.place hE.2.1 (h1 hy)
  show _ = T (InverseOn (Chamber.chart E) (closure half) y)
  rw [e2, ← e1, h q hq, inv_ch hK.2.1 (hT hq)]

/-- `cellCorr` where a chamber is entered. -/
theorem corr_at (h : ∃ D ∈ I.disks A second, x ∈ cellDomain I D ∧ (B.openTrace ∩ D.U).Nonempty) (hK : canonLeave I h.choose = K) :
    cellCorr p I A second B x = flowMean p.q (Classical.epsilon (ChamberWord p I A second K)) (cellPiece I K B) (cellCoord I K x) -
      (Classical.epsilon (ChamberWord p I A second K)).mean p.q (cellCoord I K x) := by
  subst hK
  unfold cellCorr; rw [dite_eq_left h]

/-- **`corr_cell`**: in each cell the correction is read from the piece of the moving path. -/
theorem corr_cell (p : PairParameters) (hp : p.good) (I : AnnularCut) (hI : I.marked) (A : Curve) (second : Bool)
    (hA : HeldPath I A second) {V : Set ℂ} {W : Curve → Set ℂ} {ν : Measure Curve} (C : Cells p.q V W ν)
    (ch : C.ι → Chamber) (hC : Canon I p A second C ch) (hB : ∀ᵐ B ∂ν, I.ordered (if second then (A, B) else (B, A))) :
    ∀ᵐ B ∂ν, ∀ i, ∀ᵐ x ∂volume.restrict (C.U i), cellCorr p I A second B x =
      flowMean p.q (C.w i) (cellPiece I (ch i) B) (C.g i x) - (C.w i).mean p.q (C.g i x) := by
  have := C.countable
  refine ae_all_iff.2 fun i => ?_
  obtain ⟨hE, hU, hg, hS, hw, hX⟩ := hC i
  have hEM := hE.2.1
  obtain ⟨B₀, o₀⟩ := id hA
  have h0 : ∀ {D : Chamber}, D ∈ I.disks A second → D.enter ∉ I.oneEdge := fun hD =>
    (IGBlueprint.PassesProof.passes_at I hI (N78_Mub.sep_of hI o₀) A B₀ second o₀ _ hD.2.2.2.1).2
  have c0 : pt (0 : ℂ) ∈ closure half := by
    have h := N9_8.realPt_mem_closure_half 0
    rwa [show realPt 0 = pt (0 : ℂ) by show pt ((0 : ℝ) : ℂ) = _; rw [Complex.ofReal_zero]] at h
  have z0 : pt 0 ∉ C.S i := by
    rw [hS, mem_stop hEM c0, N79_1Rul.chart_zero hEM]; exact h0 hE
  have hit : ∀ᵐ B ∂ν, ((C.X i B).trace ∩ half).Nonempty :=
    ae_of_ae_map (C.meas i).aemeasurable (by rw [C.law i]; exact ae_hit hp.1 (C.ready i) (C.closed i) z0)
  have hUm : ∀ᵐ x ∂volume.restrict (C.U i), x ∈ C.U i := ae_restrict_mem (C.isOpen i).measurableSet
  rcases hw with ⟨hd, hw⟩ | ⟨hd, hw, ht⟩
  · filter_upwards [hB, hit, hX] with B o h1 h2
    filter_upwards [hUm] with x hx
    rw [hU] at hx
    rw [h2] at h1
    have hen : ∃ D ∈ I.disks A second, x ∈ cellDomain I D ∧ (B.openTrace ∩ D.U).Nonempty := ⟨ch i, hE, hx, entered hI o hE h1⟩
    have hs := hen.choose_spec
    have e : hen.choose = ch i := by
      have hr := same_region hI hA hE hs.1 hx hs.2.1
      obtain ⟨u, hu, -⟩ := hx
      exact (N78_Mua.inner_same hI hA hE hs.1 ⟨_, hu, hr ▸ hu⟩ hd).symm
    have e1 : canonLeave I hen.choose = ch i := by rw [e]; unfold canonLeave; rw [ite_eq_left hd]
    have e2 : Classical.epsilon (ChamberWord p I A second (ch i)) = C.w i := by
      rcases Classical.epsilon_spec (p := ChamberWord p I A second (ch i)) ⟨_, Or.inl ⟨hd, rfl⟩⟩ with h | ⟨h, -⟩
      · rw [h.2, hw]
      · exact absurd hd (not_disjoint_iff_nonempty_inter.2 h)
    rw [corr_at hen e1, e2, hg]
  · have dis : ¬ Disjoint (closure (ch i).U) I.oneEdge := not_disjoint_iff_nonempty_inter.2 hd
    obtain ⟨k1, k2, k3⟩ := N78_Mub.canon_facts hI o₀ hE
    set K := canonLeave I (ch i) with hK
    have kd : (closure K.U ∩ I.oneEdge).Nonempty := by rw [k2]; exact hd
    set v := Classical.epsilon (ChamberWord p I A second K) with hv
    have hv' : I.terminalWord p second A K v := by
      obtain ⟨v', a1, a2⟩ := terminalWord_exists p hp I hI A second hA K k1 kd
      rcases Classical.epsilon_spec (p := ChamberWord p I A second K) ⟨v', Or.inr ⟨kd, a1, a2⟩⟩ with ⟨h, -⟩ | h
      · exact absurd h (not_disjoint_iff_nonempty_inter.2 kd)
      · exact h.2.1
    obtain ⟨T, -, hT, hTe, h5⟩ := two_records hp hI ⟨hE, hw, N78_Mto.last_facts hI o₀ hE hd, h0 hE⟩
      ⟨k1, hv', N78_Mto.last_facts hI o₀ k1 kd, h0 k1⟩ k2 k3
    rw [← hS] at h5
    have h6 := ae_of_ae_map (C.meas i).aemeasurable (by rw [C.law i]; exact h5)
    filter_upwards [hB, hit, hX, h6] with B o h1 h2 h7
    rw [h2] at h7 h1
    filter_upwards [hUm, N78_Mhd.ae_chart C i _ h7] with x hx h8
    rw [hU] at hx
    have hen : ∃ D ∈ I.disks A second, x ∈ cellDomain I D ∧ (B.openTrace ∩ D.U).Nonempty := ⟨ch i, hE, hx, entered hI o hE h1⟩
    have hs := hen.choose_spec
    have e1 : canonLeave I hen.choose = K := by
      have hr := same_region hI hA hs.1 hE hs.2.1 hx
      have dc : ¬ Disjoint (closure hen.choose.U) I.oneEdge := by rw [hr]; exact dis
      exact canon_same dc hr (N78_Mto.last_same hI o₀ hs.1 hE (not_disjoint_iff_nonempty_inter.1 dc) hd).2
    rw [corr_at hen e1, ← hv, h8, hg, piece_two hI o hE k1 k2 k3 dis hT hTe, coord_two hE k1 k2 hT hTe hx]

/-- The corrected words of `corr_cell` (`N78_Mhd.CorrCell` with the order of the pair). -/
def CorrCell' : Prop := ∀ (p : PairParameters), p.good → ∀ (I : AnnularCut), I.marked → ∀ (A : Curve) (second : Bool), HeldPath I A second →
    ∀ {V : Set ℂ} {W : Curve → Set ℂ} {ν : Measure Curve} (C : Cells p.q V W ν) (ch : C.ι → Chamber), Canon I p A second C ch →
    (∀ᵐ B ∂ν, I.ordered (if second then (A, B) else (B, A))) →
    ∀ᵐ B ∂ν, ∀ i, ∀ᵐ x ∂volume.restrict (C.U i), cellCorr p I A second B x =
      flowMean p.q (C.w i) (cellPiece I (ch i) B) (C.g i x) - (C.w i).mean p.q (C.g i x)

theorem corrCell' : CorrCell' := fun p hp I hI A second hA _ _ _ C ch hC hB => corr_cell p hp I hI A second hA C ch hC hB

end IGBlueprint.Lib.N78_Mxd
