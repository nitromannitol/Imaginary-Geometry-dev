import IGBlueprint.Lib.N78_MxiLns
import IGBlueprint.Lib.N78_MxiGat
import IGBlueprint.Lib.N77_5FinFstSwp

/-!
# Node 78.1: `PastStep`

`lens_region`: a lens of the held path before the lens `m` lies in the region of the observation: its walls are in the region, and no observed line comes into it.
`moving_region`: so every moving path which goes through the lenses in their order is in the region up to the gate. **`pastStep`** : `N78_Mwd.PastStep`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Mxi
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N29_5Fin (lineArc lt)
open IGBlueprint.Lib.N77_5Second (Span gap triple_of)
open IGBlueprint.Lib.N77_5FinFst.Len (ex exists_clk)
open IGBlueprint.Lib.N78_SlnFin (phys phys_open ex_translate)
open IGBlueprint.Lib.N78_Muf (Hit lensGate)
open IGBlueprint.Lib.N78_Mwd (Nice Past PastStep gateTime kept_tail firstTime_spec pr_union)

attribute [-instance] IGBlueprint.curveTopology

local notation "I" => unitInterval

variable {e : Exp} {δ : Decor} {j : Bool} {x : DirectedPair} {γ : Ray × Ray} {a b : Passage} {l m : Lens}

/-- **A lens before `m` lies in the region.** -/
theorem lens_region (hB : Base e x γ) (h : orderedLifts a b (pr x j, pr x (!j))) (hl : l.incident a (a.translate 1))
    (hm : m.incident a (a.translate 1)) {α α₁ β β₁ s t s' t' : ℝ} (A : Span m a α α₁) (B : Span m b β β₁) (S : Span l a s t) (hle : t ≤ α)
    (S' : Span l (a.translate 1) s' t') (hw : ex a '' Icc s t ⊆ (obs e δ x γ).region) (hw' : ex a '' Icc s' t' ⊆ (obs e δ x γ).region)
    (hb : ex b '' Icc 0 β ⊆ (obs e δ x γ).region) : phys l ⊆ (obs e δ x γ).region := by
  have hF := phys_off h hl
  have hcl : closure (phys l) ⊆ phys l ∪ (obs e δ x γ).region := (closure_sub h hl S S').trans (union_subset_union_right _ (union_subset hw hw'))
  have hM : phys l ∩ (pr x (!j)).trace ⊆ (obs e δ x γ).region := (phys_moving h hl hm A B S hle).trans hb
  -- the ends of the auxiliaries are not in the lens
  have hend : ∀ i, (E3.aux e x γ i).finish ∉ phys l := fun i hz => by
    have h1 : (E3.aux e x γ i).finish ∈ (pr x i).trace := ⟨_, (arr hB i).1, (arr hB i).2.1⟩
    rcases Bool.eq_or_eq_not i j with rfl | rfl
    · exact disjoint_left.1 hF hz h1
    · exact finish_off (δ := δ) hB _ (hM ⟨hz, h1⟩)
  have haux : ∀ i, Disjoint (phys l) (E3.aux e x γ i).trace := fun i => by
    obtain ⟨c1, c2, c3⟩ := aux_open hB i
    refine disjoint_left.2 ?_
    rintro _ hz ⟨r, hr, rfl⟩
    rcases hr.2.eq_or_lt with rfl | hr1
    · exact hend i hz
    · have hsub := sub_phys h hl c1 (c2.mono_right (by rw [pr_union x j]; exact subset_union_left)) ⟨_, ⟨r, ⟨hr.1, hr1⟩, rfl⟩, hz⟩
      rcases hcl (closure_mono hsub c3) with h1 | h1
      · exact hend i h1
      · exact finish_off hB i h1
  have hline : ∀ i, Disjoint (phys l) (line e x γ i).trace := fun i => by
    rw [(arr hB i).2.2, disjoint_union_right]
    refine ⟨haux i, disjoint_left.2 ?_⟩
    rintro _ hz ⟨r, hr, rfl⟩
    have h1 : (pr x i).run r ∈ (pr x i).trace := ⟨r, ⟨(arr hB i).1.1.trans hr.1, hr.2⟩, rfl⟩
    rcases Bool.eq_or_eq_not i j with rfl | rfl
    · exact disjoint_left.1 hF hz h1
    · exact after_off (δ := δ) hB _ r hr (hM ⟨hz, h1⟩)
  have hoff : phys l ⊆ ((line e x γ false).trace ∪ (line e x γ true).trace)ᶜ := fun z hz h1 =>
    h1.elim (disjoint_left.1 (hline false) hz) (disjoint_left.1 (hline true) hz)
  have hLc : IsClosed ((line e x γ false).trace ∪ (line e x γ true).trace) :=
    ((N4_1.isCompact_trace _).union (N4_1.isCompact_trace _)).isClosed
  have hU : (obs e δ x γ).region = connectedComponentIn ((line e x γ false).trace ∪ (line e x γ true).trace)ᶜ (pt 0) := rfl
  have ho : IsOpen (obs e δ x γ).region := by rw [hU]; exact hLc.isOpen_compl.connectedComponentIn
  -- the entrance of the lens is in the region and in the closure of the lens
  have hent : ex a s ∈ closure (phys l) := by
    have T := (triple_of h).1
    rw [N78_SlnFin.closure_phys T.ha T.hc hl]
    refine ⟨l.entry, ?_, by rw [S.entry]⟩
    rw [← N77_5Second.room_closed l hl.1]
    exact ⟨pt 0, N10_7.mem_closure_half_pt (by simp), rfl⟩
  obtain ⟨z, hzU, hzl⟩ := mem_closure_iff.1 hent _ ho (hw ⟨s, ⟨le_rfl, S.lt.le⟩, rfl⟩)
  rw [hU] at hzU ⊢
  rw [connectedComponentIn_eq hzU]
  exact (phys_conn h hl).isPreconnected.subset_connectedComponentIn hzl hoff

/-- **A moving path is in the region up to the gate**, when the lenses before the gate are. -/
theorem moving_region {F M' : Curve} {b' : Passage} {U : Set Sph} (h' : orderedLifts a b' (F, M')) (hm : m.incident a (a.translate 1))
    {α α₁ β β₁ c c₁ : ℝ} (A : Span m a α α₁) (B : Span m b' β β₁) (C : Span m (a.translate 1) c c₁) (hα : ex a '' Icc 0 α ⊆ U)
    (hc : ex a '' Icc 0 c ⊆ U) (hlens : ∀ l : Lens, l.incident a (a.translate 1) → (∃ s t, Span l a s t ∧ t ≤ α) →
      (∃ s t, Span l (a.translate 1) s t ∧ t ≤ c) → phys l ⊆ U) : ex b' '' Icc 0 β ⊆ U := by
  rintro _ ⟨r, hr, rfl⟩
  have h0 : ex a 0 ∈ U := hα ⟨0, ⟨le_rfl, A.s0.1⟩, rfl⟩
  rcases hr.1.eq_or_lt with rfl | hr0
  · rw [N77_5FinFst.Len.ex_zero] at h0 ⊢; exact h0
  rcases hr.2.eq_or_lt with rfl | hrβ
  · have e1 : ex b' r = ex a α := congrArg expPacked (B.entry.symm.trans A.entry)
    rw [e1]; exact hα ⟨α, ⟨A.s0.1, le_rfl⟩, rfl⟩
  have hrI : r ∈ Ioo (0 : ℝ) 1 := ⟨hr0, hrβ.trans_le B.s0.2⟩
  by_cases hg : b'.pos (lt r) ∈ gap a (a.translate 1)
  · obtain ⟨l, hl, hz, h1, h2⟩ := before h' hm A B C hrI hrβ hg
    exact hlens l hl h1 h2 hz
  · exact (contact h' A B C hrI hrβ hg).elim (fun h1 => hα h1) fun h1 => hc h1

/-- The frame of the held path, for both colours. -/
theorem frame {u : ℝ} (hx : Nice u x) (j : Bool) :
    orderedLifts (heldLift (pr x j)) (relativeLift (heldLift (pr x j)) (pr x (!j))) (pr x j, pr x (!j)) := by
  cases j
  · exact hx.lifts
  · exact N77_5FinFst.ord_lifts ((N77_1Fin.ordered_iff _).2 ⟨_, _, hx.lifts⟩)

/-- **`PastStep`.** -/
theorem pastStep : PastStep := by
  intro e δ u D j k i x y γ hx hy hk hH
  have hB : Base e x γ := hH.1.1
  obtain ⟨g1, g2⟩ := gate_mem hH
  obtain ⟨f1, f2, -⟩ := firstTime_spec g1
  have hlt : gateTime j i x < arrive e x γ (!j) := not_le.1 fun hle => after_off (δ := δ) hB (!j) _ ⟨hle, f1.2⟩ (by
    show (pr x (!j)).run ((pr x (!j)).firstTime _) ∈ _
    rw [f2]; exact g2)
  refine ⟨hlt, ?_⟩
  obtain ⟨k1, -, -⟩ := kept_tail hx.first hx.second hy.first hy.second hk
  have h := frame hx j
  have h' := frame hy j
  rw [k1] at h'
  set a := heldLift (pr x j) with ha
  set b := relativeLift a (pr x (!j)) with hb
  set b' := relativeLift a (pr y (!j)) with hb'
  have hidx : i ∈ lensIdx (pr x j) := hH.2.2.1
  have hm : (lensAt (pr x j) i).incident a (a.translate 1) := (Classical.epsilon_spec (p := stubLensAt (pr x j) i) hidx).1.1
  have hgate : lensGate (pr x j) i = expPacked (lensAt (pr x j) i).entry := rfl
  set m := lensAt (pr x j) i
  obtain ⟨⟨α, α₁, A⟩, ⟨c, c₁, C⟩, ⟨β, β₁, B⟩⟩ := spans h hm
  obtain ⟨-, -, ⟨β', β₁', B'⟩⟩ := spans h' hm
  have eA : ex a α = lensGate (pr x j) i := by rw [hgate, A.entry]
  have eC : ex a c = lensGate (pr x j) i := by rw [← ex_translate a C.s0, hgate, C.entry]
  have eB : ex b β = lensGate (pr x j) i := by rw [hgate, B.entry]
  have eB' : ex b' β' = lensGate (pr x j) i := by rw [hgate, B'.entry]
  have pA : ex a '' Icc 0 α ⊆ (obs e δ x γ).region := past_in h.1 (inside hB j) (after_off hB j) A.s0 (by rw [eA]; exact g2)
  have pC : ex a '' Icc 0 c ⊆ (obs e δ x γ).region := past_in h.1 (inside hB j) (after_off hB j) C.s0 (by rw [eC]; exact g2)
  have pB : ex b '' Icc 0 β ⊆ (obs e δ x γ).region := past_in h.2.1 (inside hB (!j)) (after_off hB (!j)) B.s0 (by rw [eB]; exact g2)
  have key : ex b' '' Icc 0 β' ⊆ (obs e δ x γ).region := moving_region h' hm A B' C pA pC fun l hl ⟨s, t, S, h1⟩ ⟨s', t', S', h2⟩ =>
    lens_region hB h hl hm A B S h1 S' ((image_mono (Icc_subset_Icc S.s0.1 h1)).trans pA) ((image_mono (Icc_subset_Icc S'.s0.1 h2)).trans pC) pB
  obtain ⟨φ, ψ, hc⟩ := exists_clk h'.2.1
  have e2 : (pr y (!j)).run (φ β') = lensGate (pr y j) i := by rw [hc.run _ B'.s0, eB', k1]
  have hg : gateTime j i y ≤ φ β' := (firstTime_spec ⟨_, hc.mφ B'.s0, e2⟩).2.2 _ (hc.mφ B'.s0) e2
  rintro _ ⟨r, hr, rfl⟩
  have hrI : r ∈ I := ⟨hr.1, (hr.2.trans hg).trans (hc.mφ B'.s0).2⟩
  refine key ⟨ψ r, ⟨(hc.mψ hrI).1, ?_⟩, ?_⟩
  · refine (hc.mono.le_iff_le (hc.mψ hrI) B'.s0).1 ?_
    rw [hc.φψ r hrI]; exact hr.2.trans hg
  · show ex b' (ψ r) = _
    rw [← hc.run _ (hc.mψ hrI), hc.φψ r hrI]

end IGBlueprint.Lib.N78_Mxi
