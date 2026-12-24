import IGBlueprint.Lib.N78_MugScl
import IGBlueprint.Lib.N78_MugTrm
import IGBlueprint.Lib.N78_MubLoc
import IGBlueprint.Lib.N78_MofCrv
import IGBlueprint.Lib.N78_MhgFwd

/-!
# Node 78.1: the correction read in one coded chamber

`Cod`: a chart `f` of a chamber over `x` with its canonical exit, a word `w`, the piece `d` in the chart and the point `ζ`. `cod_eval`: the correction
`cellCorr` is `flowMean - mean` of these data. `cod_ex`: where a chamber is entered there are such data.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Classical

namespace IGBlueprint.Lib.N78_Mug

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N78_Mhd IGBlueprint.Lib.N78_Mhg
open QuantumZipper (H)
open IGBlueprint.E3 (flowMean HeldPath inRegion canonLeave edgeHeights cellPiece cellCorr cellDomain cellCoord ChamberWord)
open IGBlueprint.Lib.N77_3Fin (HP Maps ext ext_cont ext_eq)
open IGBlueprint.Lib.N61_1 (wdil)

variable {p : PairParameters} {I : AnnularCut} {A B : Curve} {D D' : Chamber} {x : ℂ}

theorem str_of (hD : D ∈ I.disks A true) {u : ℂ} (hu : pt u ∈ D.U) : u ∈ I.openStrip := by
  obtain ⟨v, hv, e⟩ := N79_1RulMov.disk_sub hD hu
  rwa [← N79_1RulHld.pt_emb.injective e]

/-- **There is one point over `x` in the chambers.** -/
theorem one_lift (hI : I.marked) (o : I.ordered (A, B)) (hD : D ∈ I.disks A true) (hD' : D' ∈ I.disks A true) {u v : ℂ} (hu : pt u ∈ D.U) (hv : pt v ∈ D'.U)
    (e : I.logPoint u = I.logPoint v) : v = u := by
  have o' : I.ordered (if true then (A, B) else (B, A)) := o
  obtain ⟨-, hT, ⟨y, P⟩, -⟩ := exists_seat hI o'
  have gap : ∀ {D : Chamber}, D ∈ I.disks A true → ∀ {u : ℂ}, pt u ∈ D.U → u ∈ I.gap A true := fun {D} hD {u} hu => by
    obtain ⟨v, hv, e⟩ := hD.2.2.1 hu
    rwa [← N79_1RulHld.pt_emb.injective e]
  have h1 := N78_Mub.read_E hI (str_of hD hu)
  have h2 := N78_Mub.read_E hI (str_of hD' hv)
  obtain ⟨j, hj⟩ := (N79_1PosSta.map_facts hI).2.1 u (str_of hD hu) v (str_of hD' hv) (N79_1RulHld.pt_emb.injective (h1.symm.trans (e.trans h2)))
  have hj : v = IGBlueprint.deck j u := by rw [hj]; simp only [IGBlueprint.deck, fullTurn]; push_cast; ring
  rw [hj]
  exact N79_1RulPstVal.Ins.gap_deck P ⟨hT.1.1, hT.1.2.1⟩ (gap hD hu) (subset_closure (hj ▸ gap hD' hv))

/-- **The canonical chamber over `x` is one.** -/
theorem canon_same (hI : I.marked) (o : I.ordered (A, B)) (hD : D ∈ I.disks A true) (hD' : D' ∈ I.disks A true) (hx : x ∈ cellDomain I D)
    (hx' : x ∈ cellDomain I D') : canonLeave I D = canonLeave I D' := by
  have o' : I.ordered (if true then (A, B) else (B, A)) := o
  obtain ⟨u, hu, e⟩ := hx
  obtain ⟨v, hv, e'⟩ := hx'
  have h := one_lift hI o hD hD' hu hv (e.trans e'.symm)
  have hU : D.U = D'.U := comp_same hD.1 hD'.1 hu (h ▸ hv)
  by_cases hd : Disjoint (closure D.U) I.oneEdge
  · rw [same_marks hI o' ⟨hD, hd⟩ ⟨hD', by rw [← hU]; exact hd⟩ hU]
  · have hd' := hd
    rw [hU] at hd'
    have he := (N78_Mto.last_same hI o' hD hD' (not_disjoint_iff_nonempty_inter.1 hd) (not_disjoint_iff_nonempty_inter.1 hd')).2
    unfold canonLeave
    rw [ite_eq_right hd, ite_eq_right hd', hU, he]
    unfold edgeHeights; rw [hU]

theorem canon_far (h : ¬ Disjoint (closure D.U) I.oneEdge) : canonLeave I D =
    ⟨D.U, D.enter, pt ((I.modulus : ℂ) + ((sInf (edgeHeights I D) + sSup (edgeHeights I D)) / 2 : ℝ) * Complex.I)⟩ := by
  unfold canonLeave; exact ite_eq_right h

theorem canon_idem (hI : I.marked) (o : I.ordered (A, B)) (hD : D ∈ I.disks A true) : canonLeave I (canonLeave I D) = canonLeave I D := by
  have o' : I.ordered (if true then (A, B) else (B, A)) := o
  obtain ⟨-, h2, h3⟩ := N78_Mub.canon_facts hI o' hD
  by_cases hd : Disjoint (closure D.U) I.oneEdge
  · have e : canonLeave I D = D := by unfold canonLeave; rw [ite_eq_left hd]
    rw [e, e]
  · have hd' := hd
    rw [← h2] at hd'
    have : edgeHeights I (canonLeave I D) = edgeHeights I D := by unfold edgeHeights; rw [h2]
    rw [canon_far hd', this, h2, h3]
    exact (canon_far hd).symm

theorem tight_dil {a : ℝ} (ha : 0 < a) {w : Word} (h : TightWord w) : TightWord (wdil a w) := by
  obtain ⟨h1, h2, h3⟩ := h
  have nd : ∀ l : Marks, (l.map Prod.fst).Nodup → ((l.map fun m => (a * m.1, m.2)).map Prod.fst).Nodup := fun l h => by
    have e : (l.map fun m => (a * m.1, m.2)).map Prod.fst = (l.map Prod.fst).map fun x => a * x := by simp [List.map_map, Function.comp_def]
    rw [e]
    exact h.map fun x y h => mul_left_cancel₀ ha.ne' h
  refine ⟨fun m hm => ?_, nd _ h2, nd _ h3⟩
  rcases List.mem_append.1 hm with hm | hm <;> obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hm
  · exact h1 n (List.mem_append.2 (Or.inl hn))
  · exact h1 n (List.mem_append.2 (Or.inr hn))

/-- The piece of the moving path in the strip. -/
def pce (I : AnnularCut) (f : Maps) (B : Curve) : Curve := if f o1 ∈ I.oneEdge then B.after (B.through {f o0}) else B.between (f o0) (f o1)

/-- The piece stays in the closed chamber. -/
theorem pce_in (hI : I.marked) (o : I.ordered (A, B)) {f : Maps} (hf : Cht I A true f) : (pce I f B).trace ⊆ closure (ch f).U := by
  have o' : I.ordered (if true then (A, B) else (B, A)) := o
  have hD := hf.1
  have hoff := off_iff hI o' hD
  have hs := N78_Mub.sep_of hI o'
  by_cases k : f o1 ∈ I.oneEdge
  · have dis : ¬ Disjoint (closure (ch f).U) I.oneEdge := fun k' => hoff.1 k' k
    obtain ⟨F, h₀, h₁, b, c, a₀, a₁, R⟩ := N78_Mpq.exists_fr I hI hs A B true o'
    obtain ⟨qB, off⟩ := IGBlueprint.PassesProof.passes_at I hI hs A B true o' _ hD.2.2.2.1
    have hB : B.Simple := (o.1 true).1
    obtain ⟨t1, t2⟩ := N17_2Step.firstTime_spec qB
    have lt : B.firstTime {(ch f).enter} < 1 := lt_of_le_of_ne t1.2 fun h => off (by rw [← t2, h]; exact (o.1 true).2.2.1)
    unfold pce
    rw [ite_eq_left k, show f o0 = (ch f).enter from rfl, N14_1.after_through_simple hB, N15_1.trace_part B t1.1 lt.le le_rfl]
    rintro _ ⟨t, h, rfl⟩
    exact N78_Mub.Fr.last_in R hI.2.2.2.1 (N78_Mub.finish_off hI o') hD (not_disjoint_iff_nonempty_inter.1 dis) qB off t h
  · have h1 := IGBlueprint.Piece.pocket_inside I hI hs A B true o' _ hD (hoff.2 k)
    have h2 : pce I f B = (ch f).piece B := ite_eq_right k
    rw [h2]; exact h1

/-- The data in one chart. -/
structure Cod (p : PairParameters) (I : AnnularCut) (A B : Curve) (x : ℂ) (f : Maps) (w : Word) (d : Curve) (ζ : ℂ) : Prop where
  cht : Cht I A true f
  can : canonLeave I (ch f) = ch f
  wrd : (f o1 ∉ I.oneEdge ∧ w = p.word) ∨ (f o1 ∈ I.oneEdge ∧ Trm p true I (ext f) p.word w ∧ TightWord w)
  tr : d.trace ⊆ closure half
  crv : d.map (ext f) = pce I f B
  pos : ζ ∈ H
  pnt : I.logPoint (value (ext f (pt ζ))) = pt x
  ent : (B.openTrace ∩ (ch f).U).Nonempty

/-- The point of the chart in the strip. -/
theorem Cod.lift {f : Maps} {w : Word} {d : Curve} {ζ : ℂ} (h : Cod p I A B x f w d ζ) :
    pt (value (ext f (pt ζ))) ∈ (ch f).U ∧ pt (value (ext f (pt ζ))) = ext f (pt ζ) := by
  have h1 : ext f (pt ζ) ∈ (ch f).U := ⟨pt ζ, N17_2Chart.mem_half.2 h.pos, rfl⟩
  obtain ⟨v, -, e⟩ := N79_1RulMov.disk_sub h.cht.1 h1
  have e2 : pt (value (ext f (pt ζ))) = ext f (pt ζ) := by rw [← e]; rfl
  exact ⟨by rw [e2]; exact h1, e2⟩

theorem Cod.dom {f : Maps} {w : Word} {d : Curve} {ζ : ℂ} (h : Cod p I A B x f w d ζ) : x ∈ cellDomain I (ch f) := ⟨_, h.lift.1, h.pnt⟩

theorem Cod.entered {f : Maps} {w : Word} {d : Curve} {ζ : ℂ} (h : Cod p I A B x f w d ζ) : N78_Muc.Entered I (A, B) x := ⟨ch f, h.cht.1, h.dom, h.ent⟩

/-- The word of a chamber is one. -/
theorem word_uniq (hq : 0 < p.q) (hI : I.marked) (o : I.ordered (A, B)) (hD : D ∈ I.disks A true) {v w : Word} (h : ChamberWord p I A true D v)
    (h' : ChamberWord p I A true D w) : v = w := by
  have o' : I.ordered (if true then (A, B) else (B, A)) := o
  rcases h with ⟨a, rfl⟩ | ⟨a, b, c⟩
  · rcases h' with ⟨-, rfl⟩ | ⟨a', -⟩
    · rfl
    · exact absurd a (not_disjoint_iff_nonempty_inter.2 a')
  · rcases h' with ⟨a', -⟩ | ⟨a', b', c'⟩
    · exact absurd a' (not_disjoint_iff_nonempty_inter.2 a)
    · exact term_uniq hq hD.2.1 (IGBlueprint.PassesProof.passes_at I hI (N78_Mub.sep_of hI o') A B true o' _ hD.2.2.2.1).2
        (N78_Mto.last_facts hI o' hD a).2.1 b b' (tight_iff.1 ⟨b.1.1, c⟩) (tight_iff.1 ⟨b'.1.1, c'⟩)

/-- **The correction is read off the data.** -/
theorem cod_eval (hp : p.good) (hI : I.marked) (o : I.ordered (A, B)) {f : Maps} {w : Word} {d : Curve} {ζ : ℂ} (h : Cod p I A B x f w d ζ) :
    cellCorr p I A true B x = flowMean p.q w d ζ - w.mean p.q ζ := by
  have o' : I.ordered (if true then (A, B) else (B, A)) := o
  have hE : ∃ D ∈ I.disks A true, x ∈ cellDomain I D ∧ (B.openTrace ∩ D.U).Nonempty := h.entered
  set D := canonLeave I hE.choose with hDd
  have hf : ch f = D := h.can.symm.trans (canon_same hI o h.cht.1 hE.choose_spec.1 h.dom hE.choose_spec.2.1)
  have hD : D ∈ I.disks A true := hf ▸ h.cht.1
  have hM := hD.2.1
  have hC : StripChart (ext f) D.U D.enter D.leave := hf ▸ h.cht.2
  have f0 : f o0 = D.enter := congrArg Chamber.enter hf
  have f1 : f o1 = D.leave := congrArg Chamber.leave hf
  obtain ⟨a, ha, he⟩ := exists_dil hM (far_pole hI o' hD) hC
  have hdil : MapsTo (dilation a) (closure half) (closure half) := N6_5.dilation_mapsTo_closure_half ha
  have hoff := off_iff hI o' hD
  -- the word
  have hpw : wdil a p.word = p.word := ExtWangWuLevel.wdil_adjacent _ _ _
  have hr : w.ready := by
    rcases h.wrd with ⟨-, rfl⟩ | ⟨-, h1, -⟩
    · rw [← word_true p I A D]; exact ready_true hp I A D
    · exact h1.1
  have hw : ChamberWord p I A true D (wdil a w) := by
    rcases h.wrd with ⟨h1, rfl⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨hoff.2 (f1 ▸ h1), by rw [hpw, word_true]⟩
    · have h4 : ¬ Disjoint (closure D.U) I.oneEdge := fun k => hoff.1 k (f1 ▸ h1)
      exact Or.inr ⟨not_disjoint_iff_nonempty_inter.1 h4, term_of ha he (by rw [hpw, word_true]) h2, tight_dil ha h3⟩
  have hv : Classical.epsilon (ChamberWord p I A true D) = wdil a w := word_uniq hp.1.1 hI o hD (Classical.epsilon_spec ⟨_, hw⟩) hw
  -- the inverse chart
  have back : ∀ q ∈ closure half, InverseOn D.chart (closure half) (ext f q) = dilation a q := fun q hq => by
    have h1 : ∃ y ∈ closure half, D.chart y = ext f q := ⟨_, hdil hq, (he hq).symm⟩
    have h2 := Classical.epsilon_spec (p := fun y => y ∈ closure half ∧ D.chart y = ext f q) h1
    exact N79_1Rul.chart_inj hM h2.1 (hdil hq) (h2.2.trans (he hq))
  -- the piece
  have hc : cellPiece I D B = d.map (dilation a) := by
    have e1 : (if Disjoint (closure D.U) I.oneEdge then D.piece B else B.after (B.through {D.enter})) = pce I f B := by
      unfold pce
      by_cases k : f o1 ∈ I.oneEdge
      · rw [ite_eq_left k, ite_eq_right (fun k' => hoff.1 k' (f1 ▸ k)), f0]
      · rw [ite_eq_right k, ite_eq_left (hoff.2 (f1 ▸ k)), f0, f1]; rfl
    unfold cellPiece
    rw [e1, ← h.crv, N78_Mof.map_map' N79_1Rul.isCompact_half h.tr (ext_cont f).continuousOn]
    exact N78_Mof.map_congr' fun q hq => back q (h.tr hq)
  -- the point
  have hz : cellCoord I D x = (a : ℂ) * ζ := by
    obtain ⟨l1, l2⟩ := h.lift
    rw [hf] at l1
    obtain ⟨k1, k2⟩ := Classical.epsilon_spec (p := fun u => pt u ∈ D.U ∧ I.logPoint u = pt x) ⟨_, l1, h.pnt⟩
    unfold cellCoord
    rw [one_lift hI o hD hD l1 k1 (h.pnt.trans k2.symm), l2, back _ (subset_closure (N17_2Chart.mem_half.2 h.pos))]
    rfl
  have hfin : cellCorr p I A true B x = flowMean p.q (Classical.epsilon (ChamberWord p I A true D)) (cellPiece I D B) (cellCoord I D x) -
      (Classical.epsilon (ChamberWord p I A true D)).mean p.q (cellCoord I D x) := by
    unfold cellCorr; rw [dite_eq_left hE]
  rw [hfin, hv, hc, hz, flowScale p.q hp.1.1 hp.1.2 w hr d a ha ζ, mean_dil p.q w ha h.pos]

/-- **Where a chamber is entered there are such data.** -/
theorem cod_ex (hp : p.good) (hI : I.marked) (o : I.ordered (A, B)) (h : N78_Muc.Entered I (A, B) x) : ∃ f w d ζ, Cod p I A B x f w d ζ := by
  have o' : I.ordered (if true then (A, B) else (B, A)) := o
  obtain ⟨D₀, hD₀, hx, hen⟩ := h
  obtain ⟨hD, c2, c3⟩ := N78_Mub.canon_facts hI o' hD₀
  have ci := canon_idem hI o hD₀
  have hT : ¬ Disjoint (closure D₀.U) I.oneEdge → ∃ w, I.terminalWord p true A (canonLeave I D₀) w ∧ Tgt w := fun k =>
    term_ex hp hI o hD₀ (not_disjoint_iff_nonempty_inter.1 k)
  set D := canonLeave I D₀ with hDd
  rw [← c2] at hT
  have hM := hD.2.1
  have hoff := off_iff hI o' hD
  obtain ⟨f, f1, f2, f3⟩ := cht_ex hD
  have f0 : f o0 = D.enter := congrArg Chamber.enter f1
  have f1' : f o1 = D.leave := congrArg Chamber.leave f1
  obtain ⟨u, hu, eu⟩ := hx
  have hu' : pt u ∈ D.U := by rw [c2]; exact hu
  have hu'' : pt u ∈ (ch f).U := by rw [f1]; exact hu'
  obtain ⟨q, hq, eq⟩ := hu''
  obtain ⟨ζ, hζ, rfl⟩ : ∃ ζ : ℂ, ζ ∈ H ∧ pt ζ = q := by
    have hne : q ≠ pole := fun k => N17_2Comp.pole_not_mem_half (k ▸ hq)
    obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hne
    exact ⟨z, N17_2Chart.mem_half.1 hq, rfl⟩
  have hw : ∃ w, (f o1 ∉ I.oneEdge ∧ w = p.word) ∨ (f o1 ∈ I.oneEdge ∧ Trm p true I (ext f) p.word w ∧ TightWord w) := by
    by_cases k : f o1 ∈ I.oneEdge
    · obtain ⟨w, w1, w2⟩ := hT fun k' => hoff.1 k' (f1' ▸ k)
      have := trm_of f2 w1
      rw [word_true] at this
      exact ⟨w, Or.inr ⟨k, this, (tight_iff.2 w2).2⟩⟩
    · exact ⟨_, Or.inl ⟨k, rfl⟩⟩
  obtain ⟨w, hw⟩ := hw
  have hinv : ∀ y ∈ closure D.U, InverseOn D.chart (closure half) y ∈ closure half ∧ ext f (InverseOn D.chart (closure half) y) = y := fun y hy => by
    obtain ⟨q, q1, q2, q3, -⟩ := place hM hy
    rw [q3]; exact ⟨q1, (f2 q1).trans q2⟩
  have hco : ContinuousOn (InverseOn D.chart (closure half)) (closure D.U) := by
    rw [← N79_1RulWtr.chart_onto hM]
    exact N14_1.continuousOn_inverseOn N79_1Rul.isCompact_half (N79_1Rul.chart_cont hM) (N79_1Rul.chart_inj hM)
  have h2 : (pce I f B).trace ⊆ closure D.U := f1 ▸ pce_in hI o f3
  refine ⟨f, w, (pce I f B).map (InverseOn D.chart (closure half)), ζ, f3, by rw [f1]; exact ci, hw, ?_, ?_, hζ, ?_, ?_⟩
  · rw [(N7_4Fin.map_facts' (hco.mono h2)).2.2]
    rintro _ ⟨y, hy, rfl⟩; exact (hinv y (h2 hy)).1
  · rw [N78_Mof.map_map' isClosed_closure.isCompact h2 hco]
    refine (N78_Mof.map_congr' (g := id) fun y hy => (hinv y (h2 hy)).2).trans (N7_4Fin.map_ident _)
  · rw [eq]; exact eu
  · rw [f1, c2]; exact hen

end IGBlueprint.Lib.N78_Mug
