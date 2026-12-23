import IGBlueprint.Lib.N78_MhdLoc
import IGBlueprint.Lib.N79_1RulMovDsk
import IGBlueprint.Lib.N79_1RulWtrRod
import IGBlueprint.Lib.N79_1RulMrkWrd
import IGBlueprint.Lib.N35_4FinCho

/-!
# Node 78.1: `flowPart_misses`

The moving path misses a point of the open strip which the held line and its turn do not both visit, and it closes the region off no point outside.
In a disk the path is a chord, which misses each point of the closed half plane but its two ends (`chordal_miss`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mhd

open IGBlueprint
open IGBlueprint.Lib.N79_1Rul (complete IsLast)
open IGBlueprint.Lib.N79_1RulHld (Arm)

variable {p : PairParameters} {I : AnnularCut} {A B : Curve} {second : Bool} {D : Chamber}

/-- **A chord misses a given point**, unless this is one of its two ends or a point of the line behind which its word is not above the threshold. -/
theorem chordal_miss {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ready) {q : Sph} (hq : q ∈ closure half) (h0 : q ≠ pt 0) (h1 : q ≠ pole)
    (hc : ∀ (s : Side) (r : ℝ), 0 ≤ r → q = realPt (s.sign * r) → -2 < w.cum s r) : ∀ᵐ c ∂chordal k w, q ∉ c.trace := by
  obtain ⟨z, rfl⟩ := N79_1RulHld.exists_pt h1
  by_cases hz : z.im = 0
  · obtain ⟨x, rfl⟩ : ∃ x : ℝ, z = x := ⟨z.re, Complex.ext (by simp) (by simpa using hz)⟩
    have hx : x ≠ 0 := fun h => h0 (by rw [h]; simp)
    filter_upwards [N79_1RulMrk.ae_point hk hw hx, N8_3Fin.ae_finish hk hw] with c c1 c2 h
    have h3 : c.finish = pt (x : ℂ) := c1 h
    obtain ⟨z, hz, hb⟩ := c2 (by rw [h3]; exact OnePoint.coe_ne_infty _)
    obtain ⟨s, r, r0, h4, h5⟩ := N79_1RulMov.bad_cum hw.1 hb
    exact absurd h5 (not_le.2 (hc s r r0 (h3.symm.trans (hz.trans h4))))
  · exact N35_4FinCho.ae_notMem_chordal hk.1 (by linarith [hk.2]) hw.1 hz

/-- A point of a closed disk and its place in the chart. -/
theorem place (hD : D.marked) {x : Sph} (hx : x ∈ closure D.U) : ∃ q ∈ closure half, D.chart q = x ∧
    InverseOn D.chart (closure half) x = q ∧ (q = pt 0 → x = D.enter) ∧ (q = pole → x = D.leave) := by
  rw [← N79_1RulWtr.chart_onto hD] at hx
  obtain ⟨q, hq, rfl⟩ := hx
  have hi : ∃ y ∈ closure half, D.chart y = D.chart q := ⟨q, hq, rfl⟩
  refine ⟨q, hq, rfl, ?_, fun h => ?_, fun h => ?_⟩
  · have h1 : InverseOn D.chart (closure half) (D.chart q) ∈ closure half ∧ D.chart (InverseOn D.chart (closure half) (D.chart q)) = D.chart q :=
      Classical.epsilon_spec (p := fun x => x ∈ closure half ∧ D.chart x = D.chart q) hi
    exact N79_1Rul.chart_inj hD h1.1 hq h1.2
  · rw [h]; exact N79_1Rul.chart_zero hD
  · rw [h]; exact (N79_1Rul.chart_strip hD).1.2.2

/-- The moving path in a complete disk misses each given point but the two marks. -/
theorem miss_complete (hp : p.good) {ν : Measure Curve} {G : Curve → HField} (hD : D ∈ complete I A second)
    (ho : (I.word p second A D).ordered) (hl : HasLawOn ν G ((I.word p second A D).field p.q))
    (hg : ∀ᵐ B ∂ν, (D.piece B).map (InverseOn D.chart (closure half)) = graphPath p.q (I.word p second A D) (G B))
    (hs : ∀ᵐ B ∂ν, (D.piece B).trace ⊆ closure D.U) {x : Sph} (h1 : x ≠ D.enter) (h2 : x ≠ D.leave) :
    ∀ᵐ B ∂ν, x ∉ (D.piece B).trace := by
  have hdm : D.marked := hD.1.2.1
  by_cases hx : x ∈ closure D.U
  swap
  · filter_upwards [hs] with B h h' using hx (h h')
  obtain ⟨q, hq, hqx, hinv, q0, q1⟩ := place hdm hx
  have hk : ordinary p.q := ⟨hp.1.1, hp.1.2.le⟩
  have hr : (I.word p second A D).ready := by
    refine N5_2.ready_of_legal ⟨ho, fun s r hr => ?_⟩
    exact N79_1RulMov.cum_word hp s hr
  have h3 := chordal_miss hk hr hq (fun h => h1 (q0 h)) (fun h => h2 (q1 h)) fun s r h0 _ => N79_1RulMov.cum_word hp s h0
  have hG := (N15_6.fieldGraph_graphPath hp.1.1 ho).1
  rw [← N79_1Rul.law_graph hp.1.1 ho, ← hl.2] at h3
  have h4 := ae_of_ae_map hl.1 (ae_of_ae_map hG.aemeasurable h3)
  filter_upwards [h4, hg, hs] with B c1 c2 c3 hB
  refine c1 ?_
  rw [← c2, N61_3Fin.map_trace ((N14_1.continuousOn_inverseOn N79_1Rul.isCompact_half (N79_1Rul.chart_cont hdm) (N79_1Rul.chart_inj hdm)).mono
    (c3.trans (N79_1RulWtr.chart_onto hdm).ge))]
  exact ⟨x, hB, hinv⟩

/-- The end of the moving path misses each given point of the open strip but the entrance of the last disk. -/
theorem miss_last (hp : p.good) {ν : Measure Curve} [IsProbabilityMeasure ν] (hD : IsLast I A second D) (hpole : pole ∉ closure D.U) {w : Word}
    (hw : I.terminalWord p second A D w)
    (hg : Given ν (fun B => B.through {D.enter}) (fun B => B.after (B.through {D.enter}))
        (fun _ => (inChart D.chart (chordal p.q w)).map (fun B => B.through I.oneEdge)))
    {ζ : ℂ} (hζ : ζ ∈ I.openStrip) (h1 : pt ζ ≠ D.enter) : ∀ᵐ B ∂ν, pt ζ ∉ (B.after (B.through {D.enter})).trace := by
  have hdm : D.marked := hD.1.2.1
  have hoff : pt ζ ∉ I.oneEdge := by
    rintro ⟨z, hz, h⟩
    have hz : z.re = I.modulus := hz
    rw [N79_1RulHld.pt_emb.injective h] at hz
    linarith [hζ.2]
  have hk : ordinary p.q := ⟨hp.1.1, hp.1.2.le⟩
  have hr := hw.1
  have hm : MeasurableSet {c : Curve | pt ζ ∉ c.trace} := (N15_3.measurableSet_mem_trace' (pt ζ)).compl
  -- the chord
  have h2 : ∀ᵐ c ∂(inChart D.chart (chordal p.q w)).map (fun B => B.through I.oneEdge), pt ζ ∉ c.trace := by
    rw [N79_1Rul.last_law hdm hpole hp.1.1 hr.1]
    have hmm := (N79_1Rul.measurable_edge I).comp (N17_2Layout.measurable_mapK (N79_1Rul.chart_cont hdm))
    refine (ae_map_iff hmm.aemeasurable hm).2 ?_
    have h3 : ∀ᵐ c ∂chordal p.q w, ∀ q ∈ closure half, D.chart q = pt ζ → q ∉ c.trace := by
      by_cases hx : pt ζ ∈ closure D.U
      swap
      · refine Eventually.of_forall fun c q hq h => absurd (h ▸ ?_) hx
        exact N79_1Rul.chart_image hdm ⟨q, hq, rfl⟩
      obtain ⟨q, hq, hqx, -, q0, q1⟩ := place hdm hx
      have h4 := chordal_miss hk hr hq (fun h => h1 (q0 h)) (fun h => hoff (by rw [q1 h]; exact hD.2)) fun s r h0 h5 => by
        rw [hw.2.1 s r h0 (by rw [← h5, hqx]; exact hoff)]
        exact N79_1RulMov.cum_word hp s h0
      filter_upwards [h4] with c c1 q' hq' h5
      rwa [N79_1Rul.chart_inj hdm hq' hq (h5.trans hqx.symm)]
    filter_upwards [h3, N3_2.ae_trace hp.1.1 hr.1] with c c1 c2 h4
    have h5 := N17_2Layout.mapK_of (f := D.chart) c2
    simp only [Function.comp_apply] at h4
    rw [h5] at h4
    have h6 : pt ζ ∈ (c.map D.chart).trace := by
      have h0 := N15_3G1Cut.firstTime_mem (c.map D.chart) (N79_1Rul.edge' I)
      rw [Curve.through, N60_4Fin.part_tr _ le_rfl h0.1 h0.2] at h4
      exact image_mono (Icc_subset_Icc_right h0.2) h4
    rw [N61_3Fin.map_trace ((N79_1Rul.chart_cont hdm).mono c2)] at h6
    obtain ⟨q, hq, hq'⟩ := h6
    exact c1 q (c2 hq) hq' hq
  -- the rest of the path has this law
  have h3 := hg.2.2.2.2 univ {c : Curve | pt ζ ∉ c.trace}ᶜ MeasurableSet.univ hm.compl
  have h4 : ((inChart D.chart (chordal p.q w)).map (fun B => B.through I.oneEdge)) {c : Curve | pt ζ ∉ c.trace}ᶜ = 0 := h2
  simp only [h4, mem_univ, true_and, preimage_univ, lintegral_const, zero_mul] at h3
  exact h3

/-- A point of the open strip is not on the left edge. -/
theorem off_line {x y : ℝ} {ζ : ℂ} (hζ : ζ ∈ I.openStrip) : pt ζ ∉ ((linePiece x y).map (atInfinity fun z => z * Complex.I)).trace := fun h => by
  obtain ⟨t, ht⟩ := (N79_1Rul.line_spec x y).2.2 h
  have h1 := congrArg Complex.re (N79_1RulHld.pt_emb.injective ht)
  simp at h1; linarith [hζ.1]

theorem shift_back {j : ℤ} (hA : pole ∉ A.trace) {ζ : ℂ} (h : pt ζ ∈ (AnnularCut.liftShift A j).trace) : pt (ζ - fullTurn * j * Complex.I) ∈ A.trace := by
  rw [N79_1Rul.shift_trace] at h
  obtain ⟨x, hx, he⟩ := h
  obtain ⟨w, rfl⟩ := N79_1RulHld.exists_pt (fun h => hA (h ▸ hx) : x ≠ pole)
  have h1 : deck j w = ζ := N79_1RulHld.pt_emb.injective he
  have h2 : ζ - fullTurn * j * Complex.I = w := by rw [← h1]; simp only [deck]; ring
  rwa [h2]

/-- A contact of the two walls in the open strip lies on the held line and on its turn. -/
theorem contact_both (hI : I.marked) (o : I.ordered (if second then (A, B) else (B, A))) {ζ : ℂ} (hζ : ζ ∈ I.openStrip)
    (h : pt ζ ∈ (I.pieces A second).1.trace ∩ (I.pieces A second).2.trace) :
    pt ζ ∈ A.trace ∧ pt (ζ - (if second then 1 else -1) * (fullTurn * Complex.I)) ∈ A.trace := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  cases second
  · have o : I.ordered (B, A) := o
    obtain ⟨-, P⟩ := arms_of hm o
    have hs := separated_of hI o
    have hH : IGBlueprint.Piece.N78_LastChamber.Held I.modulus I.force A := by
      obtain ⟨q1, q2, q3, q4, q5, -⟩ := o.1 true
      exact ⟨q1, q2, q3, q4, q5, P.pole⟩
    have n1 := IGBlueprint.Piece.near_right hs hH
    have n2 := IGBlueprint.Piece.near_left hs hH
    have fin : ∀ d : Curve, d.finish ∈ d.trace := fun d => ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    obtain ⟨h1, h2⟩ := h
    have h1 : pt ζ ∈ (((linePiece I.driver (I.nearestBase A .right)).map (atInfinity (fun z => z*Complex.I))).join
       ((AnnularCut.liftShift A (-1)).between (pt ((I.nearestBase A .right)*Complex.I)) (AnnularCut.liftShift A (-1)).finish)).trace := h1
    have h2 : pt ζ ∈ (((linePiece I.driver (I.nearestBase A .left)).map (atInfinity (fun z => z*Complex.I))).join
       (A.between (pt ((I.nearestBase A .left)*Complex.I)) A.finish)).trace := h2
    rw [N7_3Fin.trace_join ((N79_1Rul.line_spec _ _).2.1.trans (IGBlueprint.Piece.between_start (d := AnnularCut.liftShift A (-1)) n1).symm)] at h1
    rw [N7_3Fin.trace_join ((N79_1Rul.line_spec _ _).2.1.trans (IGBlueprint.Piece.between_start n2).symm)] at h2
    have h3 := IGBlueprint.Piece.between_sub n1 (fin _) (h1.resolve_left (off_line hζ))
    refine ⟨IGBlueprint.Piece.between_sub n2 (fin _) (h2.resolve_left (off_line hζ)), ?_⟩
    have h4 := shift_back (j := -1) P.pole h3
    convert h4 using 3
    simp
  · have o : I.ordered (A, B) := o
    obtain ⟨P, -⟩ := arms_of hm o
    obtain ⟨h1, h2⟩ := h
    have h1 : pt ζ ∈ (((linePiece I.force I.driver).map (atInfinity (fun z => z*Complex.I))).join A).trace := h1
    have h2 : pt ζ ∈ (((linePiece I.force (I.driver+fullTurn)).map (atInfinity (fun z => z*Complex.I))).join
       (AnnularCut.liftShift A 1)).trace := h2
    have e2 : ((linePiece I.force (I.driver+fullTurn)).map (atInfinity (fun z => z*Complex.I))).finish = (AnnularCut.liftShift A 1).start := by
      rw [(N79_1Rul.line_spec _ _).2.1, (P.shift 1).start]; push_cast; rw [mul_one]
    rw [N7_3Fin.trace_join ((N79_1Rul.line_spec _ _).2.1.trans P.start.symm)] at h1
    rw [N7_3Fin.trace_join e2] at h2
    refine ⟨h1.resolve_left (off_line hζ), ?_⟩
    have h4 := shift_back (j := 1) P.pole (h2.resolve_left (off_line hζ))
    convert h4 using 3
    simp

/-- The held line has countably many complete disks. -/
theorem countable_disks (hI : I.marked) (o : I.ordered (if second then (A, B) else (B, A))) : (complete I A second).Countable := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨hs, hT, -, -⟩ := exists_seat hI o
  cases second
  · have o : I.ordered (B, A) := o
    obtain ⟨-, P⟩ := arms_of hm o
    obtain ⟨q1, q2, q3, q4, q5, -⟩ := o.1 true
    exact (N79_1RulHld.hold_of_tame (second := false) hm hs q1 q2 q3 q5 (trace_strip hm q4 P.pole) hT).1
  · have o : I.ordered (A, B) := o
    obtain ⟨P, -⟩ := arms_of hm o
    obtain ⟨q1, q2, q3, q4, q5, -⟩ := o.1 false
    exact (N79_1RulHld.hold_of_tame (second := true) hm hs q1 q2 q3 q5 (trace_strip hm q4 P.pole) hT).1

/-- **The first clause of `flowPart_misses`.** -/
theorem misses_strip (hp : p.good) (hI : I.marked) {ν : Measure Curve} [IsProbabilityMeasure ν] (h : E3.FlowPart I p A second ν) {ζ : ℂ}
    (hζ : ζ ∈ I.openStrip) : ∀ᵐ B ∂ν, pt ζ ∈ B.trace → pt ζ ∈ A.trace ∧
      pt (ζ - (if second then 1 else -1) * (fullTurn * Complex.I)) ∈ A.trace := by
  obtain ⟨⟨G, hG, -⟩, ⟨D₀, hD₀, hne, w, hw, hlast⟩, -, hord⟩ := h
  obtain ⟨B₀, o₀⟩ := hord.exists
  obtain ⟨hs, -, -, f, g, e, e', s₀, s₀', H, Y, Y', ρ, σ, S₀⟩ := exists_seat hI o₀
  have hL := last_of S₀.stage hD₀ hne
  by_cases hc : pt ζ ∈ (I.pieces A second).1.trace ∩ (I.pieces A second).2.trace
  · exact Eventually.of_forall fun B _ => contact_both hI o₀ hζ hc
  have hcount : Countable (complete I A second) := (countable_disks hI o₀).to_subtype
  have m1 : ∀ᵐ B ∂ν, ∀ D : complete I A second, pt ζ ∉ (D.1.piece B).trace := by
    refine ae_all_iff.2 fun ⟨D, hD⟩ => ?_
    obtain ⟨a1, a2, a3⟩ := hG D hD
    refine miss_complete hp hD a1 a2 a3 (hord.mono fun B o => IGBlueprint.Piece.pocket_inside I hI hs A B second o D hD.1 hD.2) (fun h => hc ?_) fun h => hc ?_
    · rw [h]; exact hD.1.2.2.2.1
    · rw [h]
      refine (hD.1.2.2.2.2.resolve_left fun h1 => ?_).1
      exact Set.disjoint_left.1 hD.2 (N79_1Rul.leave_mem hD.1.2.1) h1
  have m2 := miss_last hp hL (S₀.stage.last_spec hL).2.1 hw hlast hζ (fun h => hc (h ▸ hL.1.2.2.2.1))
  filter_upwards [hord, m1, m2] with B o c1 c2 hB
  obtain ⟨-, -, -, f, g, e, e', s₀, s₀', H, Y, Y', ρ, σ, S⟩ := exists_seat hI o
  rcases S.locate hL hζ hB with h | ⟨D, hD, h⟩ | h
  · exact absurd h hc
  · exact absurd h (c1 ⟨D, hD⟩)
  · exact absurd h c2

/-- The closed strip is read in the closed region. -/
theorem read_closed (hI : I.marked) {z : ℂ} (hz : z.re ∈ Icc 0 I.modulus) : I.logPoint z ∈ closure I.region := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨hU, hcl⟩ := hI.2.2.2.2.1
  have h1 : z ∈ closure I.openStrip := by
    have h2 : I.openStrip = Complex.re ⁻¹' Ioo 0 I.modulus := rfl
    rw [h2, Complex.closure_preimage_re, closure_Ioo hm.ne]; exact hz
  have h2 : MapsTo (fun w : ℂ => pt (Complex.exp (w - (I.modulus : ℂ)))) (closure I.openStrip) (closure (pt '' AnnularCut.ring I.modulus)) :=
    MapsTo.closure (fun w (hw : w.re ∈ Ioo 0 I.modulus) => by
      refine ⟨_, ?_, rfl⟩
      change Real.exp (-I.modulus) < ‖Complex.exp (w - (I.modulus : ℂ))‖ ∧ ‖Complex.exp (w - (I.modulus : ℂ))‖ < 1
      rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re]
      exact ⟨Real.exp_lt_exp.2 (by linarith [hw.1]), Real.exp_lt_one_iff.2 (by linarith [hw.2])⟩)
      (OnePoint.continuous_coe.comp (Complex.continuous_exp.comp (continuous_id.sub continuous_const)))
  have h3 := hcl.image_closure (mem_image_of_mem I.map (h2 h1))
  exact closure_mono hU.2.2.1.image_eq.subset h3

/-- **The second clause of `flowPart_misses`.** -/
theorem misses_out (hI : I.marked) (o : I.ordered (if second then (A, B) else (B, A))) {x : Sph} (hx : x ∉ closure I.region) : x ∉ E3.inRegion I B := by
  rintro ⟨s, ⟨t, ht, rfl⟩, rfl⟩
  obtain ⟨-, -, -, f, g, e, e', s₀, s₀', H, Y, Y', ρ, σ, S⟩ := exists_seat hI o
  obtain ⟨y, P⟩ := S.arm
  exact hx (read_closed hI (P.re t ht))

end IGBlueprint.Lib.N78_Mhd

namespace IGBlueprint.E3

/-- The moving crossing passes through a fixed point of the strip only where the held crossing and its shift
meet, and it misses a fixed point off the closed region. -/
theorem flowPart_misses (p : PairParameters) (hp : p.good) (I : AnnularCut) (hI : I.marked) (second : Bool) (A : Curve)
    (hA : HeldPath I A second) (ν : Measure Curve) [IsProbabilityMeasure ν] (h : FlowPart I p A second ν) :
    (∀ ζ ∈ I.openStrip, ∀ᵐ B ∂ν, pt ζ ∈ B.trace → pt ζ ∈ A.trace ∧
      pt (ζ - (if second then 1 else -1) * (fullTurn * Complex.I)) ∈ A.trace) ∧
    (∀ x ∉ closure I.region, x ∉ I.fill → ∀ᵐ B ∂ν, x ∉ inRegion I B) :=
  have _ := hA
  ⟨fun _ hζ => Lib.N78_Mhd.misses_strip hp hI h hζ, fun _ hx _ => h.2.2.2.mono fun _ o => Lib.N78_Mhd.misses_out hI o hx⟩

end IGBlueprint.E3
