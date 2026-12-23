import IGBlueprint.Lib.N78_XoneGeoBal
import IGBlueprint.Lib.N78_XoneFinClk
import IGBlueprint.Lib.N81_2FinTip

/-!
# Later visits of the tip of the first curve: `GeomStep`

A later point of the lift, `k ≠ 0` turns away from the tip, lies on a wall (`walls_of_turns`). When it is not on both
walls it is a boundary point, not an end, of one lens (`gap_lens`), hence a nonzero real point of the chart. The line up
to the tip is closed and does not contain it, so a rational ball separates them (`exists_bal`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_XoneFin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_2Fin

/-- **Walls.** Two points of a line between `a` and its translate which differ by `k ≥ 1` turns lie on the
two walls: the lower one on `a`, the upper one on the translate. (Text and proof of `N78_Xone.walls_of_turns`.) -/
theorem walls_of_turns {a b : ℝ → ℂ} (h : Core a b) {t t' : ℝ} {k : ℤ} (hk : 1 ≤ k)
    (he : b t' = b t + k * (2 * π * Complex.I)) :
    b t ∈ range a ∧ b t' ∈ range (deck 1 ∘ a) := by
  have ha := h.lf
  have hc := N29_2.properLine_deck ha 1
  have hab : N29_5Fin.Below a (deck 1 ∘ a) := h.lo.trans h.hi
  have hdk : deck k (b t) = b t' := by
    rw [he]
    simp only [deck, fullTurn]
    push_cast
    ring
  have s1 := N29_5Fin.side_deck ha 0 k (b t)
  have s2 := N29_5Fin.side_deck ha (1 - k) k (b t)
  rw [zero_add, N29_5Fin.deck_zero_comp, hdk] at s1
  rw [show (1 : ℤ) - k + k = 1 by ring, hdk] at s2
  have hlow : b t ∉ N29_1.upSet a := fun hz =>
    h.hi.down h.lg t' ((N29_5Fin.below_deck ha hab hk).2 (s1.1.2 hz))
  have hhigh : b t' ∉ N29_1.downSet (deck 1 ∘ a) := fun hz => by
    have h1 := (N29_5Fin.below_deck ha hab (show 1 - k ≤ 0 by omega)).1 (s2.2.1 hz)
    rw [N29_5Fin.deck_zero_comp] at h1
    exact h.lo.up h.lg t h1
  exact ⟨N29_5Fin.mem_range_of_notMem ha hlow (h.lo.up h.lg t),
    N29_5Fin.mem_range_of_notMem hc (h.hi.down h.lg t') hhigh⟩

/-- The line up to time `T`, with both ends, is closed; another point of the line in it is not later than `T`. -/
theorem past_closed {a : Passage} (ha : N29_1.ProperLine a.pos) (T : ℝ) :
    ∃ F : Set Sph, IsClosed F ∧ (∀ u, T < u → packed (a.pos u) ∉ F) ∧
      ∀ y ∈ a.packedLine.trace, y ∉ F → ∃ u, T ≤ u ∧ packed (a.pos u) = y := by
  obtain ⟨σ, hσ, rfl⟩ := N29_5Fin.exists_lt T
  have hI : Icc (0 : ℝ) σ ⊆ Icc 0 1 := Icc_subset_Icc le_rfl hσ.2.le
  refine ⟨pt '' (N29_5Fin.lineArc a.pos '' Icc 0 σ) ∪ {pt 1}, ?_, ?_, ?_⟩
  · exact (((isCompact_Icc.image_of_continuousOn ((N29_5Fin.lineArc_continuousOn ha).mono hI)).image
      OnePoint.continuous_coe).isClosed).union isClosed_singleton
  · rintro u hu h
    obtain ⟨τ, hτ, rfl⟩ := N29_5Fin.exists_lt u
    have hτ' : τ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hτ
    have e : packed (a.pos (N29_5Fin.lt τ)) = pt (N29_5Fin.lineArc a.pos τ) := by
      rw [N29_5Fin.lineArc_mid hτ]; rfl
    rw [e] at h
    rcases h with ⟨_, ⟨x, hx, rfl⟩, h⟩ | h
    · have h1 := N29_5Fin.lineArc_injOn ha (hI hx) hτ' (OnePoint.coe_injective h)
      exact not_lt.2 (N29_5Fin.lt_strictMono.monotoneOn hτ hσ (h1 ▸ hx.2)) hu
    · have h1 : N29_5Fin.lineArc a.pos τ = N29_5Fin.lineArc a.pos 1 := by
        rw [N29_5Fin.lineArc_one]; exact OnePoint.coe_injective h
      exact hτ.2.ne (N29_5Fin.lineArc_injOn ha hτ' ⟨zero_le_one, le_rfl⟩ h1)
  · intro y hy hF
    obtain ⟨x, hx, rfl⟩ := N29_5Fin.packed_point ha hy
    have hσx : σ < x := not_le.1 fun h => hF (Or.inl ⟨_, ⟨x, ⟨hx.1, h⟩, rfl⟩, rfl⟩)
    have hx1 : x ∈ Ioo (0 : ℝ) 1 := ⟨hσ.1.trans hσx, lt_of_le_of_ne hx.2 fun h => hF (Or.inr (by
      rw [h, N29_5Fin.lineArc_one]; rfl))⟩
    exact ⟨N29_5Fin.lt x, (N29_5Fin.lt_strictMono hσ hx1 hσx).le, by rw [N29_5Fin.lineArc_mid hx1]; rfl⟩

/-- The traversal of a lens: it starts at `0`, stays in the closed half plane, and its chart image is on the line. -/
theorem traversal_facts {l : Lens} (hv : l.valid) {q : Curve} (hq : l.crosses q) :
    (l.traversal q).start = pt 0 ∧ ∀ x ∈ (l.traversal q).trace, x ∈ closure half ∧ l.chart x ∈ q.trace := by
  have hbij : BijOn l.chart (closure half) (closure l.room) := hv.2.2.2.1
  have hinv : ∀ y ∈ closure l.room, InverseOn l.chart (closure half) y ∈ closure half ∧
      l.chart (InverseOn l.chart (closure half) y) = y := fun y hy =>
    Classical.epsilon_spec (p := fun x => x ∈ closure half ∧ l.chart x = y) (hbij.surjOn hy)
  have hcont : ContinuousOn (InverseOn l.chart (closure half)) (closure l.room) := by
    rw [continuousOn_iff_isClosed]
    intro C hC
    refine ⟨l.chart '' (closure half ∩ C), ((isClosed_closure.inter hC).isCompact.image_of_continuousOn
      (hv.2.2.1.mono inter_subset_left)).isClosed, ?_⟩
    ext y
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨_, ⟨(hinv y h2).1, h1⟩, (hinv y h2).2⟩, h2⟩
    · rintro ⟨⟨x, ⟨hx, hxC⟩, rfl⟩, h2⟩
      have h3 : InverseOn l.chart (closure half) (l.chart x) = x := hbij.injOn (hinv _ h2).1 hx (hinv _ h2).2
      exact ⟨show InverseOn l.chart (closure half) (l.chart x) ∈ C from h3.symm ▸ hxC, h2⟩
  have htr : (q.between l.entry l.exit).trace = q.trace ∩ closure l.room := hq.2.1
  have hsub : (q.between l.entry l.exit).trace ⊆ closure l.room := htr ▸ inter_subset_right
  constructor
  · change ((q.between l.entry l.exit).map (InverseOn l.chart (closure half))).start = _
    rw [N53_2Fin.start_map_on (hcont.mono hsub), (N79_1Rul.between_spec hq.1.1 _).1]
    have h0 : l.entry ∈ closure l.room := hbij.mapsTo N29_7.zero_mem_closureHalf
    exact hbij.injOn (hinv _ h0).1 N29_7.zero_mem_closureHalf (hinv _ h0).2
  · intro x hx
    change x ∈ ((q.between l.entry l.exit).map (InverseOn l.chart (closure half))).trace at hx
    rw [N6_4Fin.trace_map_on isClosed_closure.isCompact hsub hcont] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [htr] at hy
    exact ⟨(hinv y hy.2).1, by rw [(hinv y hy.2).2]; exact hy.1⟩

theorem geomStep : GeomStep := by
  intro B C hC A hG s u hsu k hk he hnot
  have hcore := core_of_ordered hG.1
  set a := heldLift' B with ha
  set b := bl B A with hb
  have hP : N29_1.ProperLine a.pos := hcore.lf
  have hc : (a.translate 1).pos = deck 1 ∘ a.pos := rfl
  have hac : N29_5Fin.Below a.pos (a.translate 1).pos := hcore.lo.trans hcore.hi
  set w := tip B A u with hw
  have hdeck : w ∈ range (a.translate 1).pos ↔ w - 2 * π * Complex.I ∈ range a.pos := by
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨x, ?_⟩
      rw [← hx, hc]; simp only [Function.comp_apply, deck, fullTurn]; push_cast; ring
    · rintro ⟨x, hx⟩
      refine ⟨x, ?_⟩
      rw [hc]; simp only [Function.comp_apply, deck, fullTurn]; rw [hx]; push_cast; ring
  have hone : w ∈ range a.pos ∨ w ∈ range (a.translate 1).pos := by
    rcases lt_or_gt_of_ne hk with h | h
    · refine Or.inl (walls_of_turns hcore (t := clk B A u) (t' := clk B A s) (k := -k) (by omega) ?_).1
      change tip B A s = tip B A u + _
      rw [show tip B A u = _ from he]; push_cast; ring
    · exact Or.inr (walls_of_turns hcore (t := clk B A s) (t' := clk B A u) (k := k) (by omega) he).2
  have hnot' : ¬(w ∈ range a.pos ∧ w ∈ range (a.translate 1).pos) := fun h => hnot ⟨h.1, hdeck.1 h.2⟩
  -- the lens
  obtain ⟨U, hU, hlens⟩ := N78_Tips.gap_lens hP hc hac hone hnot'
  obtain ⟨l, hlC, hlU⟩ := hC.2.2 U hU
  have hl : l ∈ Lns B := hC.1 hlC
  obtain ⟨hcl, hen, hex⟩ := hlens l hl.1 hlU
  have hv : l.valid := hl.1.1
  have hcr : l.crosses b.packedLine := hG.2.1 l hl
  have hbij : BijOn l.chart (closure half) (closure l.room) := hv.2.2.2.1
  -- the point of the chart
  obtain ⟨x, hx, hxw⟩ := hbij.surjOn hcl
  have hxh : x ∉ half := fun h => by
    obtain ⟨y, hy, e⟩ := hv.2.1 h
    have hyw : y = w := N29_5Fin.pk_injective (OnePoint.coe_injective (e.trans hxw))
    rw [hlU, hyw] at hy
    obtain ⟨z0, -, rfl⟩ := hU
    have hg : w ∈ N29_1.upSet a.pos ∩ N29_1.downSet (a.translate 1).pos := connectedComponentIn_subset _ _ hy
    rcases hone with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact (N29_5Fin.range_notMem_sides hP t).1 (ht ▸ hg.1)
    · exact (N29_5Fin.range_notMem_sides (hc ▸ N29_2.properLine_deck hP 1) t).2 (ht ▸ hg.2)
  obtain ⟨z, hz, rfl⟩ := N78_Tips.real_of_boundary hx hxh (fun h => hen (by rw [← hxw, h]; rfl))
    (fun h => hex (by rw [← hxw, h]; rfl))
  have hwt : packed w ∈ b.packedLine.trace := by
    obtain ⟨σ, hσ, e⟩ := N29_5Fin.exists_lt (clk B A u)
    rw [N29_5Fin.packed_trace hcore.lg]
    refine ⟨_, ⟨σ, Ioo_subset_Icc_self hσ, rfl⟩, ?_⟩
    rw [N29_5Fin.lineArc_mid hσ, e]; rfl
  have hzt : realPt z ∈ (trv B l A).trace := by
    have h1 := N78_Tips.mem_traversal hv hcr hwt hcl
    have h2 : InverseOn l.chart (closure half) (packed w) = realPt z := by
      have h3 := Classical.epsilon_spec (p := fun x => x ∈ closure half ∧ l.chart x = packed w) (hbij.surjOn hcl)
      exact hbij.injOn h3.1 hx (h3.2.trans hxw.symm)
    rwa [h2] at h1
  -- the ball
  obtain ⟨F, hF, hF1, hF2⟩ := past_closed hcore.lg (clk B A s)
  obtain ⟨h0, htr⟩ := traversal_facts hv hcr
  obtain ⟨d, h1, h2, h3⟩ := exists_bal (c := trv B l A) h0 hz hzt
    (hv.2.2.1.preimage_isClosed_of_isClosed isClosed_closure hF) fun h => by
      have h4 : l.chart (realPt z) ∈ F := h.2
      rw [hxw] at h4
      exact hF1 _ ((clk B A).strictMono hsu) h4
  obtain ⟨m1, m2⟩ := htr _ h2
  obtain ⟨v, hv1, hv2⟩ := hF2 _ m2 fun h => h3 ⟨m1, h⟩
  exact ⟨l, hlC, d, z, ⟨v, hv1, hv2⟩, hxw, hzt, h1⟩

end IGBlueprint.Lib.N78_XoneFin
