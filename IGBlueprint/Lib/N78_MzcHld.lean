import IGBlueprint.Lib.N78_MzcOne
import IGBlueprint.Lib.N78_MzcTop
import IGBlueprint.Lib.N78_MzeEdg
import IGBlueprint.Lib.N78_Mze
import IGBlueprint.Lib.N78_MxvLnk

/-!
# Node 78.1, `cx_mass`: `N78_Mzc.HeldPart`

`hld_of`: the observed held line of a witness is an `Hld`. `seed_side`: the side of the held seed is the flag of the experiment. `joint_fin`: finitely many points of the edge go to the joint.
`held_wit`: the statement on one witness: the sheets come from `lens_wit` (its three pinned runs). **`heldPart`**: `HeldPart K` for every `K`, without a hypothesis.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mzc
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf IGBlueprint.Lib.N78_Mxy IGBlueprint.Lib.N78_Myz IGBlueprint.Lib.N78_Mzd
open IGBlueprint.Lib.N78_Muf (wOf ta)
open IGBlueprint.Lib.N79_1Rul (place edge_place chart_inj)
open IGBlueprint.Lib.N78_Myu (Ln)

attribute [-instance] IGBlueprint.curveTopology

/-- **Finitely many points of the edge go to a given point of the plane.** -/
theorem joint_fin {e : Exp} {m : Curve × Curve} {I : AnnularCut} {A B : Curve} {second : Bool} {D : Chamber} {l : Lens} {F : SphereMap} (hI : I.marked)
    (o : I.ordered (if second then (A, B) else (B, A))) (hD : D ∈ I.disks A second) (hc : I.outer.diskChart = (Datum.bare e m).diskChart)
    (hs : ∀ z ∈ closure half, look l (F z) = I.logPoint (value (D.chart z))) (hS : ∀ x, N78_Bds.SideReads e m x) {q : Sph}
    (hT : ∀ i, {s ∈ Icc (0 : ℝ) 1 | (Datum.lineOf m i).run s = q}.Finite) : {t : ℝ | D.chart (realPt t) ∈ I.oneEdge ∧ look l (F (realPt t)) = q}.Finite := by
  obtain ⟨a, b, hab⟩ : ∃ a b : ℝ, ∀ y : ℝ, pt ((I.modulus : ℂ) + (y : ℂ) * Complex.I) ∈ closure D.U → y ∈ Icc a b := by
    cases second
    · exact ⟨_, _, fun y h => (N78_Mza.edge_icc hI o hD h).2 rfl⟩
    · exact ⟨_, _, fun y h => (N78_Mza.edge_icc hI o hD h).1 rfl⟩
  have hm : D.marked := hD.2.1
  have hmo := I.edgeAngle_mono hI
  have h1 : {y ∈ Icc a b | Datum.edge e m (I.edgeAngle y) = q}.Finite :=
    ((seen_fin hS hT (I.edgeAngle a) (I.edgeAngle b)).preimage hmo.injective.injOn).subset fun y hy => ⟨⟨hmo.monotone hy.1.1, hmo.monotone hy.1.2⟩, hy.2⟩
  refine Set.Finite.of_finite_image (f := place D) (h1.subset ?_) ?_
  · rintro _ ⟨t, ⟨ht, hw⟩, rfl⟩
    refine ⟨hab _ (edge_place ht ▸ N79_1Rul.chart_image hm ⟨_, N9_8.realPt_mem_closure_half t, rfl⟩), ?_⟩
    rw [← edge_point hI hc, ← hw, hs _ (N9_8.realPt_mem_closure_half t), edge_place ht]
    rfl
  · intro t ht t' ht' he
    have h2 : D.chart (realPt t) = D.chart (realPt t') := by rw [edge_place ht.1, edge_place ht'.1, he]
    exact Complex.ofReal_injective (OnePoint.coe_injective (chart_inj hm (N9_8.realPt_mem_closure_half t) (N9_8.realPt_mem_closure_half t') h2))

section Trial
variable {e : Exp} {x : DirectedPair} {γ : Ray × Ray} (hB : Base e x γ) {j : Bool}
include hB

/-- The auxiliary of the held path does not end on the moving path. -/
theorem fin_off (δ : Decor) : (E3.aux e x γ j).finish ∉ (pr x (!j)).trace := by
  rintro ⟨w, hw, e1⟩
  have h7 := hB.2.2.2.2.2.2.1 j
  have harc : (E3.aux e x γ j).finish ∈ (line e x γ j).run '' e.arc j := h7.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hdis : Disjoint ((line e x γ j).run '' e.arc j) (line e x γ (!j)).trace := h7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rcases lt_or_ge w (arrive e x γ (!j)) with h1 | h1
  · have h2 := N78_Mza.region_off (N78_Mza.before_in (δ := δ) (!j) hB ⟨hw.1, h1⟩)
    refine h2 (N78_Mza.lines_of j ?_)
    rw [e1, (N78_Mxi.arr hB j).2.2]
    exact Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  · exact disjoint_left.1 hdis harc (e1 ▸ N78_Mza.tail_on (!j) hB ⟨h1, hw.2⟩)

theorem fin_ne : (E3.aux e x γ j).finish ≠ pole ∧ (E3.aux e x γ j).finish ≠ pt 0 := by
  obtain ⟨y, -, h⟩ := (hB.2.2.2.2.2.2.1 j).2.2.1
  rw [h]
  exact ⟨OnePoint.coe_ne_infty _, fun h => Complex.exp_ne_zero _ (OnePoint.coe_injective h)⟩

variable {a b : Passage} (h : orderedLifts a b (pr x j, pr x (!j))) {l : Lens} (hl : l.incident a (a.translate 1))
include h hl

/-- The auxiliary of the held path is the held seed line, read by `look`. -/
theorem held_map {lh : Lens} (hlh : lh.incident a (a.translate 1)) (hlk : look lh = look l) (hju : E3.aux e x γ j ≠ N78_Mze.junk) {zh : ℂ} {Lh X : Curve} (hLh : Ln zh Lh)
    (ha : E3.aux e x γ j = (Lh.through X.trace).map (atInfinity lh.project)) : E3.aux e x γ j = Lh.map (look l) := by
  have e1 := N78_Myu.held_line hB j h hlh hLh ha
  have hc := N78_Mxy.look_cont h.1.1 hl
  by_cases hf : ContinuousOn (atInfinity lh.project ∘ Lh.run) unitInterval
  swap
  · exact absurd (e1.trans (N78_Mze.ofFun_junk hf)) hju
  have hg : ContinuousOn (look l ∘ Lh.run) unitInterval := hc.comp (N17_2Window.continuous_run Lh).continuousOn fun v hv => hLh.shut ⟨v, hv, rfl⟩
  have h1 : EqOn (atInfinity lh.project ∘ Lh.run) (look l ∘ Lh.run) (Ico 0 1) := fun v hv => by
    show atInfinity lh.project (Lh.run v) = look l (Lh.run v)
    rw [← N78_Myu.look_plane hlh.1 (hLh.half hv.1 hv.2), hlk]
  have h2 : EqOn (atInfinity lh.project ∘ Lh.run) (look l ∘ Lh.run) unitInterval := by
    refine h1.of_subset_closure hf hg Ico_subset_Icc_self ?_
    rw [closure_Ico zero_ne_one]
  rw [e1]
  exact N6_3.ofFun_congr fun v hv => h2 hv

/-- **The observed held line of a trial.** -/
theorem hld_of (δ : Decor) {lh : Lens} (hlh : lh.incident a (a.translate 1)) (hlk : look lh = look l) (hju : E3.aux e x γ j ≠ N78_Mze.junk) {zh : ℂ} {Lh X : Curve} (hLh : Ln zh Lh)
    (ha : E3.aux e x γ j = (Lh.through X.trace).map (atInfinity lh.project)) :
    Hld e (two e x γ) j l a b (pr x j) (pr x (!j)) Lh ((pr x j).part (arrive e x γ j) 1) zh (arrive e x γ j) ∧ look l (Lh.run 1) = (E3.aux e x γ j).finish := by
  have hm := held_map hB h hl hlh hlk hju hLh ha
  have hc := N78_Mxy.look_cont h.1.1 hl
  have h7 := hB.2.2.2.2.2.2.1 j
  obtain ⟨a1, a2, a3⟩ := N78_Mxi.arr hB j
  have hpr := N78_Mwd.pr_proper hB.1 hB.2.1 j
  have hend : (pr x j).start ≠ (pr x j).finish := by rw [hpr.1, hpr.2.1]; exact OnePoint.coe_ne_infty _
  have hfin : look l (Lh.run 1) = (E3.aux e x γ j).finish := by
    rw [hm, N7_4.finish_map_of_continuousOn N78_Myu.shut_compact hLh.shut hc]; rfl
  have hlo : Datum.lineOf (two e x γ) j = line e x γ j := Piece.lineOf_line e x γ j
  have hlink : (E3.aux e x γ j).finish = ((pr x j).part (arrive e x γ j) 1).start := by rw [N60_4Fin.part_start, a2]
  have h1 : arrive e x γ j ≠ 1 := fun h1 => by
    rw [h1, show (pr x j).run 1 = pole from hpr.2.1] at a2
    exact (fin_ne hB).1 a2.symm
  refine ⟨⟨h, hl, ⟨hc, hLh.shut, fun v hv => hLh.half hv.1 hv.2, ?_, ?_, fun z hz => (N78_Mze.look_open h hl hz).2, fun z hz w hw e => N78_Mze.look_inj h hl hz (subset_closure hw) e, ?_, ?_, ?_⟩,
    rfl, ⟨a1.1, lt_of_le_of_ne a1.2 h1⟩, hend, Piece.fit_of_base e x γ hB, hLh.mem, hLh.start, fun v hv => ?_⟩, hfin⟩
  · rw [hlo, ← hm]; rfl
  · rw [← hm]; exact hlink
  · exact N78_Myu.part_sub (subset_refl _) a1.1 a1.2 le_rfl
  · have h2 : (line e x γ j).start = pt (e.seed j) := (N31_6.start_join hlink).trans h7.2.2.2.2.1
    rw [hlo, h2, h7.2.2.2.2.2.2.2.2.2.1]
    exact OnePoint.coe_ne_infty _
  · rw [hfin, hlo, h7.2.2.2.2.2.2.2.2.2.1]
    exact (fin_ne hB).1
  · by_cases h2 : look l (Lh.run v) = (E3.aux e x γ j).finish
    · rw [h2]; exact fin_off hB δ
    · intro h3
      have h4 : look l (Lh.run v) ∈ (E3.aux e x γ j).trace := by
        rw [hm, N61_3Fin.map_trace (hc.mono hLh.shut)]; exact ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      refine disjoint_left.1 h7.2.2.2.2.2.2.2.2.1 ⟨h4, h2⟩ ?_
      rw [N78_Mwd.pr_union x j]; exact Or.inr h3

end Trial

/-- **The side of the held seed.** -/
theorem seed_side {e : Exp} {x : DirectedPair} {γ : Ray × Ray} (hB : Base e x γ) {j : Bool} {a b : Passage} (h : orderedLifts a b (pr x j, pr x (!j))) {s : ℂ}
    (hs : s ∈ a.gapRegion (a.translate 1)) (he : Complex.exp s = e.seed j) :
    (e.side j ≠ j → s ∈ N29_1.downSet b.pos) ∧ (e.side j = j → s ∈ N29_1.upSet b.pos) := by
  obtain ⟨l₀, h0⟩ := (hB.2.2.2.2.2.2.1 j).1
  obtain ⟨m, hok, hm⟩ := N78_Mxv.place_lens hB.2.2.1 h h0
  obtain ⟨g1, -⟩ := N78_Mxv.gap_hel h ⟨_, hm⟩
  have h1 : s = deck (-m) (e.logSeed j) := N78_Mlp.exp_inj h hs g1 (by
    rw [he, N29_5Fin.exp_deck, N78_Mxv.exp_logSeed (N78_Mxv.seed_ne hB j)])
  have h2 : s ∈ (sidePair a b (N78_Mxv.near e j j)).1.gapRegion (sidePair a b (N78_Mxv.near e j j)).2 := by
    obtain ⟨q, -, hq⟩ := hm.1.2.1
    have h3 := hm.2.2
    rw [hq] at h3
    rw [h1]; exact connectedComponentIn_subset _ _ h3
  constructor
  · intro hn
    have h3 : N78_Mxv.near e j j = true := by unfold N78_Mxv.near; simpa using hn
    rw [h3] at h2
    exact h2.2
  · intro hn
    have h3 : N78_Mxv.near e j j = false := by unfold N78_Mxv.near; simpa using hn
    rw [h3] at h2
    exact h2.1

variable {p : PairParameters} {e : Exp} {δ : Decor} {u D : ℝ} {j : Bool} {x x' : DirectedPair} {γ : Ray × Ray}

/-- **`HeldPart` on one witness.** -/
theorem held_wit (hsm : Smp p e δ x' γ) (hO : SeedM.Good (ta j x')) (hSc : Succeeds e δ u D x' γ) (hj : pr x' j = pr x j) (hs : SameLens e j (pr x j)) {D₀ : Chamber}
    (hD : D₀ ∈ (wOf e δ u D j x' γ).1.disks (wOf e δ u D j x' γ).2 (!j)) (hl : (closure D₀.U ∩ (wOf e δ u D j x' γ).1.oneEdge).Nonempty) {V : Set ℂ} {tip : Sph} {F : SphereMap}
    (hF : ChamberFits (lensM e j x) (wOf e δ u D j x' γ).1 D₀ V (edgeOf (lensM e j x) (obs e δ x' γ)) tip F)
    (hju : E3.aux e x' γ j ≠ N78_Mze.junk) {Lh X : Curve} (hLh : Ln (zH e j x) Lh)
    (ha : E3.aux e x' γ j = (Lh.through X.trace).map (atInfinity (lensAtSeed (pr x j) (e.seed j)).project)) :
    let I := (wOf e δ u D j x' γ).1
    let φ := localCoord F
    ∃ E₀ : Finset ℝ, ∀ t : ℝ, t ≠ 0 → t ∉ E₀ → D₀.chart (realPt t) ∈ I.oneEdge → ∀ (k : ℤ) (up : Bool), ReadAt e (two e x' γ) I D₀ t j k up →
      (k = sheetL j (e.side j) ∧ if up then FwdT φ Lh t else BwdT φ Lh t) ∨
      (WallAt φ t ∧ 0 < (φ t).re ∧ k = sheetR j ∧ up = true) ∨
      (WallAt φ t ∧ (φ t).re < 0 ∧ k = sheetR j + 1 ∧ up = false) := by
  intro I φ
  obtain ⟨⟨N, E₀, hN⟩, -, p1, p2⟩ := lens_wit hsm hO hSc hj hs hD hl hF
  have hB := hsm.base
  have ho : orderedLifts (heldLift (pr x j)) (relativeLift (heldLift (pr x j)) (pr x' (!j))) (pr x' j, pr x' (!j)) := by
    rw [← hj]; exact hO
  have gl := (N78_Myx.lens_spec hs.1).1
  obtain ⟨glh, gs⟩ := N78_Myx.lens_spec hs.2.1
  have hch := N78_Mlp.chart_same ho glh.1 gl.1 glh.2.1 gl.2.1 hs.2.2.symm
  have hlk : look (lensAtSeed (pr x j) (e.seed j)) = look (lensM e j x) := N78_Myw.look_congr hch
  obtain ⟨hH, hfin⟩ := hld_of hB ho gl.1 δ glh.1 hlk hju hLh ha
  obtain ⟨θ, ρ, ζ, n₀, c, T⟩ := exists_tms hH
  -- the side of the seed
  have hz : (lensM e j x).liftMap (zH e j x) = liftSeed (heldLift (pr x j)) (e.seed j) := by
    have h1 : zH e j x ∈ H ∧ (lensAtSeed (pr x j) (e.seed j)).liftMap (zH e j x) = liftSeed (heldLift (pr x j)) (e.seed j) :=
      Classical.epsilon_spec (p := fun u => u ∈ H ∧ (lensAtSeed (pr x j) (e.seed j)).liftMap u = liftSeed (heldLift (pr x j)) (e.seed j)) glh.2.2.2
    rw [← h1.2]
    show unpack ((lensM e j x).chart (pt (zH e j x))) = unpack ((lensAtSeed (pr x j) (e.seed j)).chart (pt (zH e j x)))
    rw [hch (subset_closure ⟨_, h1.1, rfl⟩)]
  have hgap : liftSeed (heldLift (pr x j)) (e.seed j) ∈ (heldLift (pr x j)).gapRegion ((heldLift (pr x j)).translate 1) := by
    obtain ⟨q, -, hq⟩ := glh.1.2.1
    have := glh.2.2.1
    rw [hq] at this; exact connectedComponentIn_subset _ _ this
  obtain ⟨s1, s2⟩ := seed_side hB ho hgap gs
  rw [← hz] at s1 s2
  -- the chart
  obtain ⟨z₀, -, hext⟩ := hF.ext
  have hFin : MapsTo F half half := fun z hz => by
    obtain ⟨w, hw, e1⟩ := hext.1.2.2.1.mapsTo hz
    exact ⟨w, (connectedComponentIn_subset _ _ hw).1, e1⟩
  have hC : Cht F := ⟨hext.2, hFin, hext.1.2.2.1.injOn, fun z hz => hext.1.2.2.2.2 z ⟨z, hz, rfl⟩ fun h0 => by
    obtain ⟨w, -, hw⟩ := hFin ⟨z, hz, rfl⟩
    exact OnePoint.coe_ne_infty _ (hw.trans h0)⟩
  -- the joint
  obtain ⟨c1, c2, ⟨B, c3⟩, -⟩ := N78_Mza.wit_cross (j := j) hSc
  have hq : (E3.aux e x' γ j).finish ∈ x'.1.trace ∪ x'.2.trace := by
    rw [N78_Mwd.pr_union x' j]; exact Or.inl ((hB.2.2.2.2.2.2.1 j).2.2.2.2.2.2.2.1)
  have hjf := joint_fin c1 c3 hD (e := e) (m := two e x' γ) (by rw [c2]; exact diskChart_obs e δ x' γ) hF.same hsm.reads
    (q := (E3.aux e x' γ j).finish) fun i => by
      have := line_times hB i hq (fin_ne hB).2
      rwa [two, Piece.lineOf_line]
  -- every run
  have key : ∀ t : ℝ, t ≠ 0 → t ∉ E₀ ∪ hjf.toFinset → D₀.chart (realPt t) ∈ I.oneEdge → ∀ (k : ℤ) (up : Bool), ReadAt e (two e x' γ) I D₀ t j k up →
      (k + N = n₀ ∧ if up then FwdT φ Lh t else BwdT φ Lh t) ∨ (WallAt φ t ∧ 0 < (φ t).re ∧ k + N = -c ∧ up = true) ∨
      (WallAt φ t ∧ (φ t).re < 0 ∧ k + N = 1 - c ∧ up = false) := fun t h0 hE he k up hr =>
    one_run hH T hC (hN t h0 (fun h => hE (Finset.mem_union_left _ h)) he j k up hr) fun h =>
      hE (Finset.mem_union_right _ (hjf.mem_toFinset.2 ⟨he, h.trans hfin⟩))
  have hn : (e.side j ≠ j → n₀ + c = 0) ∧ (e.side j = j → n₀ + c = 1) := ⟨fun h => sheet_near hH T (s1 h), fun h => sheet_far hH T (s2 h)⟩
  have two : n₀ + c = 0 ∨ n₀ + c = 1 := (em (e.side j = j)).elim (fun h => Or.inr (hn.2 h)) fun h => Or.inl (hn.1 h)
  have pin : ∀ k : ℤ, Pinned e (N78_Mzc.two e x' γ) I D₀ j k → k + N = -c ∨ k + N = 1 - c := fun k hk => by
    obtain ⟨t, ⟨h0, he, up, hr⟩, hE⟩ := hk.exists_notMem_finset (E₀ ∪ hjf.toFinset)
    rcases key t h0 hE he k up hr with ⟨h, -⟩ | ⟨-, -, h, -⟩ | ⟨-, -, h, -⟩ <;> omega
  have q1 := pin 0 p1
  have q2 := pin (far j) p2
  have hN' : -c - N = sheetR j := by
    cases j
    · simp only [far, sheetR] at q2 ⊢; simp at q2 ⊢; omega
    · simp only [far, sheetR] at q2 ⊢; simp at q2 ⊢; omega
  have hL : n₀ - N = sheetL j (e.side j) := by
    obtain ⟨h1, h2⟩ := hn
    revert h1 h2 hN'
    cases j <;> cases e.side _ <;> simp [sheetL, sheetR] <;> intros <;> omega
  refine ⟨E₀ ∪ hjf.toFinset, fun t h0 hE he k up hr => ?_⟩
  rcases key t h0 hE he k up hr with ⟨h, h'⟩ | ⟨h, h', h'', h3⟩ | ⟨h, h', h'', h3⟩
  · exact Or.inl ⟨by omega, h'⟩
  · exact Or.inr (Or.inl ⟨h, h', by omega, h3⟩)
  · exact Or.inr (Or.inr ⟨h, h', by omega, h3⟩)

/-- **`HeldPart K`**, for every `K`. -/
theorem heldPart (K : Cond) : HeldPart K := by
  intro p P hp hP u _ δ _ _ ht e D j
  refine ⟨smpSet p e δ j, smpSet_conull hp hP ht e j, ?_⟩
  filter_upwards [N78_Mze.junk_off hp hP j] with x hx hs Cn _ S _
  filter_upwards [N78_Myu.ae_ln (θ := turn p j (e.side j)) hp.1 (N78_Mxf.point_mem hs.2.1)] with h hLh _ x' γ W
  intro _ _ _ _ _ _ _ D₀ hD hl v _ F hF
  have hB := W.2.1.1
  exact held_wit (W.1.1 hB) W.1.2 W.2.1 W.2.2.1 hs hD hl hF (N78_Mze.aux_junk hB (W.2.2.1 ▸ hx)) hLh W.2.2.2.2.2.2

end IGBlueprint.Lib.N78_Mzc
