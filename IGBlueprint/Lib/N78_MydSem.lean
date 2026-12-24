import IGBlueprint.Lib.N78_Mug
import IGBlueprint.Lib.N78_MucChb
import IGBlueprint.Lib.N78_KmeGph

/-!
# Node 78.1, `BareMeas`: a chamber without a run, on codes

For both flags `s` of the held path: the exit in the middle, the visit of the chamber and the piece of the moving path on codes (the clauses of
`N78_MugCod`, which are written there for the first path held). `Nb`: the Borel clauses. `noRun_iff`: some canonical chamber which is entered has a
chamber word without a run if and only if there is a code.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical

namespace IGBlueprint.Lib.N78_Myd

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N78_Mhd IGBlueprint.Lib.N78_Mhg IGBlueprint.Lib.N78_Mug
open IGBlueprint.E3 (HeldPath canonLeave edgeHeights cellPiece ChamberWord IsRunOf)
open IGBlueprint.Lib.N77_3Fin (HP Maps ext ext_cont ext_eq)
open IGBlueprint.Lib.N78_CcdFin (Pth Lk lk_ex)
open IGBlueprint.Lib.N78_Muc (Ox ww)
open IGBlueprint.Lib.N61_1 (wdil)

attribute [-instance] IGBlueprint.curveTopology instEDistOnePoint instWeakPseudoEMetricSpaceOnePoint instWeakEMetricSpaceOnePoint
attribute [local instance] Piece.GACross.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable

variable {p : PairParameters} {I : AnnularCut} {A B : Curve} {D : Chamber} {s : Bool} {f : Maps}

theorem hit_iff (hf : Cht I A s f) {z : Sph} : Hit f z ↔ z ∈ closure (ch f).U := by
  have h1 : ext f '' closure half = closure (ch f).U := N78_2Mark.chart_image hf.2
  unfold Hit
  rw [← h1, not_forall]
  constructor
  · rintro ⟨q, h⟩
    refine ⟨q.1, q.2, (ext_eq f q.2).trans ?_⟩
    by_contra hn; exact h (dist_pos.2 hn)
  · rintro ⟨q, hq, e⟩
    exact ⟨⟨q, hq⟩, fun h => dist_pos.1 h ((ext_eq f hq).symm.trans e)⟩

theorem heights_form (hI : I.marked) (o : I.ordered (if s then (A, B) else (B, A))) (hD : D ∈ I.disks A s) (h : (closure D.U ∩ I.oneEdge).Nonempty) :
    ∃ c d : ℝ, c < d ∧ edgeHeights I D = Icc c d := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨F, h₀, h₁, b, c, a₀, a₁, R⟩ := N78_Mpq.exists_fr I hI (N78_Mub.sep_of hI o) A B s o
  obtain ⟨P, -⟩ := R.pocket D hD h
  refine ⟨h₀, h₁, R.lt, ?_⟩
  ext y
  refine ⟨fun h => ?_, fun hy => IGBlueprint.Piece.far_mem_closure P hm R.lt (R.pb.bank hm) (R.pc.bank hm) ⟨_, ⟨y, hy, rfl⟩, rfl⟩⟩
  have := P.heights ((I.modulus : ℂ) + (y : ℂ) * Complex.I) (by simp) h
  simpa using this

/-- **The exit is canonical if and only if it is in the middle.** -/
theorem mid_iff (hI : I.marked) (o : I.ordered (if s then (A, B) else (B, A))) (hf : Cht I A s f) (h : f o1 ∈ I.oneEdge) :
    canonLeave I (ch f) = ch f ↔ ∃ h, Mid I.modulus f h := by
  have hd : ¬ Disjoint (closure (ch f).U) I.oneEdge := fun k => (off_iff hI o hf.1).1 k h
  obtain ⟨c, d, hcd, e⟩ := heights_form hI o hf.1 (not_disjoint_iff_nonempty_inter.1 hd)
  have key : ∀ y : ℝ, Hit f (ept I.modulus y) ↔ y ∈ Icc c d := fun y => by rw [hit_iff hf, ← e]; rfl
  have e1 : canonLeave I (ch f) = ch f ↔ f o1 = ept I.modulus ((c + d) / 2) := by
    rw [canon_far hd, e, csInf_Icc hcd.le, csSup_Icc hcd.le]
    exact ⟨fun k => (congrArg Chamber.leave k).symm, fun k => by unfold ch; rw [k]; rfl⟩
  rw [e1]
  constructor
  · intro k
    refine ⟨(c, d), ⟨(key c).2 ⟨le_rfl, hcd.le⟩, (key d).2 ⟨hcd.le, le_rfl⟩⟩, fun r hr hn => ?_, k⟩
    have := (key r).1 hn
    rcases hr with hr | hr
    · exact absurd this.1 (not_le.2 hr)
    · exact absurd this.2 (not_le.2 hr)
  · rintro ⟨⟨a, b⟩, ⟨h1, h2⟩, h3, h4⟩
    have h1 := (key a).1 h1
    have h2 := (key b).1 h2
    have ea : a = c := by
      refine le_antisymm (not_lt.1 fun k => ?_) h1.1
      obtain ⟨r, r1, r2⟩ := exists_rat_btwn k
      exact h3 r (Or.inl r2) ((key r).2 ⟨r1.le, r2.le.trans h1.2⟩)
    have eb : b = d := by
      refine le_antisymm h2.2 (not_lt.1 fun k => ?_)
      obtain ⟨r, r1, r2⟩ := exists_rat_btwn k
      exact h3 r (Or.inr r1) ((key r).2 ⟨h2.1.trans r1.le, r2.le⟩)
    rw [← ea, ← eb]; exact h4

theorem etr_iff (hf : Cht I A s f) : (B.openTrace ∩ (ch f).U).Nonempty ↔ Etr f B := by
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, h⟩
    have ho : IsOpen (Ioo (0 : ℝ) 1 ∩ B.run ⁻¹' (ch f).U) := isOpen_Ioo.inter (hf.2.1.1.1.2.1.1.preimage (N17_2Window.continuous_run B))
    obtain ⟨r, h1⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open ho ⟨t, ht, h⟩
    exact ⟨r, h1.1, inH_iff.2 h1.2⟩
  · rintro ⟨t, h1, h2⟩
    exact ⟨_, ⟨t, h1, rfl⟩, inH_iff.1 h2⟩

/-- The piece stays in the closed chamber. -/
theorem pce_in (hI : I.marked) (o : I.ordered (if s then (A, B) else (B, A))) (hf : Cht I A s f) : (pce I f B).trace ⊆ closure (ch f).U := by
  have hD := hf.1
  have hoff := off_iff hI o hD
  have hs := N78_Mub.sep_of hI o
  by_cases k : f o1 ∈ I.oneEdge
  · have dis : ¬ Disjoint (closure (ch f).U) I.oneEdge := fun k' => hoff.1 k' k
    obtain ⟨F, h₀, h₁, b, c, a₀, a₁, R⟩ := N78_Mpq.exists_fr I hI hs A B s o
    obtain ⟨qB, off⟩ := IGBlueprint.PassesProof.passes_at I hI hs A B s o _ hD.2.2.2.1
    have hB' : B.Simple ∧ B.finish ∈ I.oneEdge := by
      cases s
      · exact ⟨(o.1 false).1, (o.1 false).2.2.1⟩
      · exact ⟨(o.1 true).1, (o.1 true).2.2.1⟩
    have hB : B.Simple := hB'.1
    obtain ⟨t1, t2⟩ := N17_2Step.firstTime_spec qB
    have lt : B.firstTime {(ch f).enter} < 1 := lt_of_le_of_ne t1.2 fun h => off (by rw [← t2, h]; exact hB'.2)
    unfold pce
    rw [ite_eq_left k, show f o0 = (ch f).enter from rfl, N14_1.after_through_simple hB, N15_1.trace_part B t1.1 lt.le le_rfl]
    rintro _ ⟨t, h, rfl⟩
    exact N78_Mub.Fr.last_in R hI.2.2.2.1 (N78_Mub.finish_off hI o) hD (not_disjoint_iff_nonempty_inter.1 dis) qB off t h
  · have h1 := IGBlueprint.Piece.pocket_inside I hI hs A B s o _ hD (hoff.2 k)
    have h2 : pce I f B = (ch f).piece B := ite_eq_right k
    rw [h2]; exact h1

theorem pcb_eq (I : AnnularCut) (f : Maps) (B : Curve) : pcb I.modulus f B = pce I f B := by
  unfold pcb pce
  by_cases k : f o1 ∈ I.oneEdge
  · rw [ite_eq_left k, ite_eq_left (show Oe I.modulus f from edge_mem.1 k)]
  · rw [ite_eq_right k, ite_eq_right (show ¬ Oe I.modulus f from fun k' => k (edge_mem.2 k'))]

/-- The piece in the strip, for the exit of the chamber. -/
theorem raw_eq (hoff : Disjoint (closure D.U) I.oneEdge ↔ D.leave ∉ I.oneEdge) (f0 : f o0 = D.enter) (f1 : f o1 = D.leave) :
    (if Disjoint (closure D.U) I.oneEdge then D.piece B else B.after (B.through {D.enter})) = pce I f B := by
  unfold pce
  by_cases k : f o1 ∈ I.oneEdge
  · rw [ite_eq_left k, ite_eq_right (fun k' => hoff.1 k' (f1 ▸ k)), f0]
  · rw [ite_eq_right k, ite_eq_left (hoff.2 (f1 ▸ k)), f0, f1]; rfl

/-- **A run is kept by a dilation of the chart**, in both directions. -/
theorem run_scale {a : ℝ} (ha : 0 < a) (w : Word) (d : Curve) : (∃ b, IsRunOf (wdil a w) (d.map (dilation a)) b) ↔ ∃ b, IsRunOf w d b := by
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨c', hc', e⟩ := sqrt_scale (inv_pos.2 ha)
    have h1 := run_dil hc' hb
    rw [e, N61_1.map_map_dil ha, wdil_inv ha.ne'] at h1
    exact ⟨_, h1⟩
  · rintro ⟨b, hb⟩
    obtain ⟨c, hc, rfl⟩ := sqrt_scale ha
    exact ⟨_, run_dil hc hb⟩

/-- Codes: the held line, the edge, the bases; the chart with the places of the bases; the word with its dense places; the ends of the edge of the
chamber; the piece in the chart. -/
abbrev Nc := ((Bc × (Maps × (Side → ℝ))) × (Word × (ℕ → ℝ))) × ((ℝ × ℝ) × Curve)

/-- The Borel clauses; `G` is the set of the words and curves which have a run. -/
def Nb (G : Set (Word × Curve)) (p : PairParameters) (s : Bool) (I : AnnularCut) (A B : Curve) (c : Nc) : Prop :=
  let b := c.1.1.1; let f := c.1.1.2.1; let y := c.1.1.2.2; let v := c.1.2.1; let h := c.2.1; let d := c.2.2
  let m := I.modulus
  (Lk b.1.1 A ∧ (s = false → Bas I b.1.1 b.2.1 b.2.2)) ∧
    (Chb m (bk s I A b.2.1 b.2.2).1 (bk s I A b.2.1 b.2.2).2 (g1 s b.1.1) (g2 s b.1.1) f ∧ Fre f ∧ Ptc s I b.2.1 b.2.2 f y) ∧
    (Ox m f → (Trc p s I b.1.2 c.1.2.2 f (wd p s I (f o0) y) v ∧ TightWord v) ∧ Mid m f h) ∧
    (d.trace ⊆ closure half ∧ d.map (ext f) = pcb m f B) ∧ Etr f B ∧ (ww p s I f y v, d) ∉ G

/-- A canonical chamber which is entered and has a chamber word without a run. -/
def Bad (p : PairParameters) (s : Bool) (I : AnnularCut) (A B : Curve) : Prop :=
  ∃ D ∈ I.disks A s, canonLeave I D = D ∧ (B.openTrace ∩ D.U).Nonempty ∧ ∃ v : Word, ChamberWord p I A s D v ∧ ¬ ∃ a, IsRunOf v (cellPiece I D B) a

variable {G : Set (Word × Curve)}

/-- **From the chamber to codes.** -/
theorem code_of_bad (hG : ∀ q, q ∈ G ↔ ∃ a, IsRunOf q.1 q.2 a) (hI : I.marked) (o : I.ordered (if s then (A, B) else (B, A))) (h : Bad p s I A B) :
    ∃ c : Nc, Rdg I c.1.1.1.1.2 ∧ Nb G p s I A B c := by
  have o0' : HeldPath I A s := ⟨B, o⟩
  obtain ⟨D, hD, hcan, hen, v, hv, hno⟩ := h
  obtain ⟨β, hβ⟩ : ∃ β, Lk β A := by
    have hnp := Root782.ordered_no_pole _ _ o
    cases s
    · exact lk_ex (o.1 true).1 hnp.2
    · exact lk_ex (o.1 false).1 hnp.1
  obtain ⟨E, hE⟩ := rdg_ex hI
  obtain ⟨f, y, f1, f2, f3, f4, f5, f6⟩ := code_dom (p := p) hI o hD
  have hbas : s = false → Bas I β (I.nearestBase A .right) (I.nearestBase A .left) := fun hs => by
    subst hs
    exact (bas_iff hI.2.2.2.2.2.2.1 hβ (o.1 true).2.1).2 ⟨rfl, rfl⟩
  have hpc := pieces_code hI hβ o0' hbas
  have hoff := off_iff hI o hD
  have f0 : f o0 = D.enter := congrArg Chamber.enter f1
  have f1' : f o1 = D.leave := congrArg Chamber.leave f1
  have hon : Ox I.modulus f ↔ D.leave ∈ I.oneEdge := by rw [← f1']; exact edge_mem.symm
  -- the word and the middle
  obtain ⟨xs, h, hxs⟩ : ∃ (xs : ℕ → ℝ) (h : ℝ × ℝ), Ox I.modulus f → (Trc p s I E xs f (wd p s I (f o0) y) v ∧ TightWord v) ∧ Mid I.modulus f h := by
    by_cases k : Ox I.modulus f
    · rcases hv with ⟨k1, -⟩ | ⟨-, k2, k3⟩
      · exact absurd (hon.1 k) (hoff.1 k1)
      · have h1 := trm_of f2 k2
        rw [f6] at h1
        obtain ⟨xs, h2⟩ := (trm_iff hI hE (fre_ne f5)).1 h1
        obtain ⟨h, hh⟩ := (mid_iff hI o f3 (edge_mem.2 k)).1 (by rw [f1]; exact hcan)
        exact ⟨xs, h, fun _ => ⟨⟨h2, k3⟩, hh⟩⟩
    · exact ⟨fun _ => 0, 0, fun k' => absurd k' k⟩
  have hww : ww p s I f y v = v := by
    unfold ww
    by_cases k : Ox I.modulus f
    · exact ite_eq_left k
    · rw [ite_eq_right k, ← f6]
      rcases hv with ⟨-, k2⟩ | ⟨k1, -⟩
      · exact k2.symm
      · exact absurd (hoff.2 fun h => k (hon.2 h)) (not_disjoint_iff_nonempty_inter.2 k1)
  -- the piece
  have hM := hD.2.1
  have hinv : ∀ y ∈ closure D.U, InverseOn D.chart (closure half) y ∈ closure half ∧ ext f (InverseOn D.chart (closure half) y) = y := fun y hy => by
    obtain ⟨q, q1, q2, q3, -⟩ := place hM hy
    rw [q3]; exact ⟨q1, (f2 q1).trans q2⟩
  have hco : ContinuousOn (InverseOn D.chart (closure half)) (closure D.U) := by
    rw [← N79_1RulWtr.chart_onto hM]
    exact N14_1.continuousOn_inverseOn N79_1Rul.isCompact_half (N79_1Rul.chart_cont hM) (N79_1Rul.chart_inj hM)
  have h2 : (pce I f B).trace ⊆ closure D.U := f1 ▸ pce_in hI o f3
  have hcell : cellPiece I D B = (pce I f B).map (InverseOn D.chart (closure half)) := by
    unfold cellPiece; rw [raw_eq hoff f0 f1']
  refine ⟨(((((β, E), (I.nearestBase A .right, I.nearestBase A .left)), (f, y)), (v, xs)), (h, cellPiece I D B)), hE,
    ⟨hβ, hbas⟩, ⟨(chb_iff hpc (N78_CcdFin.ln_lin _ _) (N78_CcdFin.ln_lin _ _) (gap_code hβ s) f).1 f3, f5, (ptc_iff hI hβ o0' hbas f y).1 f4⟩, hxs, ⟨?_, ?_⟩,
    (etr_iff f3).1 (by rw [f1]; exact hen), ?_⟩
  · show (cellPiece I D B).trace ⊆ _
    rw [hcell, (N7_4Fin.map_facts' (hco.mono h2)).2.2]
    rintro _ ⟨y, hy, rfl⟩; exact (hinv y (h2 hy)).1
  · show (cellPiece I D B).map (ext f) = pcb I.modulus f B
    rw [hcell, pcb_eq, N78_Mof.map_map' isClosed_closure.isCompact h2 hco]
    exact (N78_Mof.map_congr' (g := id) fun y hy => (hinv y (h2 hy)).2).trans (N7_4Fin.map_ident _)
  · show (ww p s I f y v, cellPiece I D B) ∉ G
    rw [hww, hG]; exact hno

/-- **From codes to the chamber.** -/
theorem bad_of_code (hG : ∀ q, q ∈ G ↔ ∃ a, IsRunOf q.1 q.2 a) (hI : I.marked) (o : I.ordered (if s then (A, B) else (B, A))) {c : Nc}
    (h1 : Rdg I c.1.1.1.1.2) (h2 : Nb G p s I A B c) : Bad p s I A B := by
  have o0' : HeldPath I A s := ⟨B, o⟩
  obtain ⟨⟨⟨⟨⟨β, E⟩, u, v'⟩, f, y⟩, ⟨v, xs⟩⟩, h, d⟩ := c
  obtain ⟨⟨hβ, hbas⟩, ⟨k1, f5, k2⟩, hxs, ⟨hd, hcrv⟩, hen, hno⟩ := h2
  have hE : Rdg I E := h1
  dsimp only at hβ hbas k1 f5 k2 hxs hd hcrv hen hno
  have hpc := pieces_code hI hβ o0' hbas
  have f3 : Cht I A s f := (chb_iff hpc (N78_CcdFin.ln_lin _ _) (N78_CcdFin.ln_lin _ _) (gap_code hβ s) f).2 k1
  have f4 : Pts I A s (ch f).enter (ext f) y := (ptc_iff hI hβ o0' hbas f y).2 k2
  have hcan : canonLeave I (ch f) = ch f := by
    by_cases k : Ox I.modulus f
    · exact (mid_iff hI o f3 (edge_mem.2 k)).2 ⟨h, (hxs k).2⟩
    · unfold canonLeave
      exact ite_eq_left ((off_iff hI o f3.1).2 fun k' => k (edge_mem.1 k'))
  have hen' := (etr_iff f3).2 hen
  have f0 : f o0 = (ch f).enter := rfl
  have f1 : f o1 = (ch f).leave := rfl
  set D := ch f with hDd
  have hD : D ∈ I.disks A s := f3.1
  have hM := hD.2.1
  obtain ⟨a, ha, he⟩ := exists_dil hM (far_pole hI o hD) f3.2
  have hdil : MapsTo (dilation a) (closure half) (closure half) := N6_5.dilation_mapsTo_closure_half ha
  have hon : Ox I.modulus f ↔ D.leave ∈ I.oneEdge := edge_mem.symm
  have hoff := off_iff hI o hD
  have hword := word_of (p := p) hM ha he f4
  have hv : ChamberWord p I A s D (wdil a (ww p s I f y v)) := by
    unfold ww
    by_cases k : Ox I.modulus f
    · rw [ite_eq_left k]
      obtain ⟨h1, h2⟩ := (hxs k).1
      exact .inr ⟨not_disjoint_iff_nonempty_inter.1 fun k' => hoff.1 k' (hon.1 k), term_of ha he hword ((trm_iff hI hE (fre_ne f5)).2 ⟨xs, h1⟩), N78_Mug.tight_dil ha h2⟩
    · rw [ite_eq_right k]
      exact .inl ⟨hoff.2 fun h => k (hon.2 h), hword.symm⟩
  have back : ∀ q ∈ closure half, InverseOn D.chart (closure half) (ext f q) = dilation a q := fun q hq => by
    have h1 : ∃ y ∈ closure half, D.chart y = ext f q := ⟨_, hdil hq, (he hq).symm⟩
    have h2 := Classical.epsilon_spec (p := fun y => y ∈ closure half ∧ D.chart y = ext f q) h1
    exact N79_1Rul.chart_inj hM h2.1 (hdil hq) (h2.2.trans (he hq))
  have hc : cellPiece I D B = d.map (dilation a) := by
    unfold cellPiece
    rw [raw_eq hoff f0 f1, ← pcb_eq, ← hcrv, N78_Mof.map_map' N79_1Rul.isCompact_half hd (ext_cont f).continuousOn]
    exact N78_Mof.map_congr' fun q hq => back q (hd hq)
  refine ⟨D, hD, hcan, hen', _, hv, ?_⟩
  rw [hc, run_scale ha, ← hG (_, d)]
  exact hno

theorem noRun_iff (hG : ∀ q, q ∈ G ↔ ∃ a, IsRunOf q.1 q.2 a) (hI : I.marked) (o : I.ordered (if s then (A, B) else (B, A))) :
    Bad p s I A B ↔ ∃ c : Nc, Rdg I c.1.1.1.1.2 ∧ Nb G p s I A B c :=
  ⟨code_of_bad hG hI o, fun ⟨_, h1, h2⟩ => bad_of_code hG hI o h1 h2⟩

end IGBlueprint.Lib.N78_Myd
