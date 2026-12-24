import IGBlueprint.Lib.N78_MufTip
import IGBlueprint.Lib.N78_1FinSln
import IGBlueprint.Lib.N1_1LiftCut
import IGBlueprint.Lib.N1_1Prefix

/-!
# Node 78.1, `LawStep`, part (a): the kept tail of the moving path is fixed by its chords in the lens `m` and the later lenses

`Moves A B`: what is used of the moving path `B` over the held path `A`. `From A m`: the lens `m` and the later ones.
`tailAt A m B`: the path after the gate of the lens `m`, in the words of `kept`. `tail_fixed`: two moving paths which visit the gate once and have the same
chords in the lenses `From A m` have the same tail.
-/

set_option autoImplicit false
noncomputable section

attribute [-instance] IGBlueprint.curveTopology

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Muf

open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N29_5Fin (lineArc lt pk)
open IGBlueprint.Lib.N77_5Second (Triple Span pl gap)
open IGBlueprint.Lib.N77_5FinFst.Len (ex Clk exists_clk)

local notation "I" => unitInterval

/-- What is used of the held path: each component of the gap has a lens. -/
def Whole (A : Curve) : Prop := ∀ U, IsComp ((heldLift A).gapRegion ((heldLift A).translate 1)) U →
  ∃ l : Lens, (l.incident (heldLift A) ((heldLift A).translate 1) ∧ l.scaled) ∧ points l.dom = U

/-- What is used of the moving path. -/
structure Moves (A B : Curve) : Prop where
  lifts : orderedLifts (heldLift A) (relativeLift (heldLift A) B) (A, B)
  cross : ∀ l : Lens, l.incident (heldLift A) ((heldLift A).translate 1) ∧ l.scaled → l.crosses (relativeLift (heldLift A) B).packedLine
  order : ∀ l j : Lens, l.incident (heldLift A) ((heldLift A).translate 1) ∧ l.scaled →
    j.incident (heldLift A) ((heldLift A).translate 1) ∧ j.scaled →
    (heldLift A).packedLine.precedes l.exit j.entry → (relativeLift (heldLift A) B).packedLine.precedes l.exit j.entry

/-- The lens `m` and the later ones. -/
def From (A : Curve) (m : ℕ) : Set ℕ := {n ∈ lensIdx A | n = m ∨ Later A m n}

/-- The path after its first visit of the gate of the lens `m`. -/
def tailAt (A : Curve) (m : ℕ) (B : Curve) : Curve := B.after (B.through {expPacked (lensAt A m).entry})

variable {A B B' : Curve} {m : ℕ}

/-- Each component of the gap is a lens of the list. -/
theorem exists_idx (hW : Whole A) (hB : Moves A B) {y : ℂ} (hy : y ∈ gap (heldLift A) ((heldLift A).translate 1)) :
    ∃ n ∈ lensIdx A, points (lensAt A n).dom = connectedComponentIn (gap (heldLift A) ((heldLift A).translate 1)) y := by
  obtain ⟨-, -, hbij, -⟩ := (N77_5Second.triple_of hB.lifts).2.2.2
  obtain ⟨l, hl, e⟩ := hW _ ⟨y, hy, rfl⟩
  have hD : DenseRange planeList := Classical.epsilon_spec (p := fun f : ℕ → ℂ => DenseRange f)
    ⟨_, TopologicalSpace.denseRange_denseSeq ℂ⟩
  have hex : ∃ i, planeList i ∈ l.physical :=
    hD.exists_mem_open (Complex.isOpenMap_exp _ l.dom.isOpen) ⟨_, y, e ▸ mem_connectedComponentIn hy, rfl⟩
  classical
  have hm : Nat.find hex ∈ lensIdx A := ⟨l, hl, Nat.find_spec hex, fun i hi => Nat.find_min hex hi⟩
  refine ⟨_, hm, ?_⟩
  have hk := lensAt_spec hm
  obtain ⟨v, hv, ev⟩ := hk.2.1
  obtain ⟨w, hw, ew⟩ := Nat.find_spec hex
  obtain ⟨y', hy', e'⟩ := hk.1.1.2.1
  have hvg : v ∈ gap (heldLift A) ((heldLift A).translate 1) := connectedComponentIn_subset _ _ (e' ▸ hv)
  have hwg : w ∈ gap (heldLift A) ((heldLift A).translate 1) := connectedComponentIn_subset _ _ (e ▸ hw)
  have hvw : v = w := hbij.injOn hvg hwg (ev.trans ew.symm)
  subst hvw
  rw [e'] at hv ⊢
  rw [e] at hw
  exact (connectedComponentIn_eq hv).trans (connectedComponentIn_eq hw).symm

theorem Moves.span (hB : Moves A B) {n : ℕ} (hn : n ∈ lensIdx A) : ∃ s t, Span (lensAt A n) (relativeLift (heldLift A) B) s t :=
  N77_5Second.exists_span (lensAt_spec hn).1.1.1 (N77_5Second.triple_of hB.lifts).1.hb (hB.cross _ (lensAt_spec hn).1).1

/-- The times inside the lenses are dense. -/
theorem Moves.dense (hB : Moves A B) (hW : Whole A) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) : ∃ x ∈ Ioo u v,
    ∃ n ∈ lensIdx A, ∀ s t, Span (lensAt A n) (relativeLift (heldLift A) B) s t → x ∈ Ioo s t := by
  have T := (N77_5Second.triple_of hB.lifts).1
  obtain ⟨p, q, hp, hpq, hq, h1, h2⟩ := N77_5Second.inner_interval hu huv hv
  obtain ⟨x, hx', hg⟩ := N77_5Second.exists_param T hp hpq hq
  have hx : x ∈ Ioo (0 : ℝ) 1 := ⟨hp.trans_le hx'.1, hx'.2.trans_lt hq⟩
  refine ⟨x, ⟨h1.trans_le hx'.1, hx'.2.trans_lt h2⟩, ?_⟩
  obtain ⟨n, hn, e⟩ := exists_idx hW hB hg
  have hroom : pt (lineArc (relativeLift (heldLift A) B).pos x) ∈ (lensAt A n).room := by
    rw [N77_5Second.arc_mid hx]
    refine mem_image_of_mem _ ?_
    rw [e]; exact mem_connectedComponentIn hg
  refine ⟨n, hn, fun s t hs => ?_⟩
  have ho : IsOpen (lensAt A n).room := N77_5Second.packed_openEmbedding.isOpenMap _ (lensAt A n).dom.isOpen
  have hc : ContinuousWithinAt (fun w => pt (lineArc (relativeLift (heldLift A) B).pos w)) (Icc 0 1) x :=
    (N77_2Fin.arc_cont (pl T.hb)) x (Ioo_subset_Icc_self hx)
  have h3 : ∀ᶠ w in 𝓝 x, w ∈ Icc s t := by
    have h4 := hc.continuousAt (Icc_mem_nhds hx.1 hx.2)
    filter_upwards [h4 (ho.mem_nhds hroom), Icc_mem_nhds hx.1 hx.2] with w hw hwI
    exact N77_5Second.mem_span T.hb hs (hB.cross _ (lensAt_spec hn).1) hwI (subset_closure hw)
  have h5 : x ∈ interior (Icc s t) := mem_interior_iff_mem_nhds.2 h3
  rwa [interior_Icc] at h5

/-- Two different lenses: one is later than the other, on the held path. -/
theorem later_or (hB : Moves A B) {n k : ℕ} (hn : n ∈ lensIdx A) (hk : k ∈ lensIdx A) (hne : n ≠ k) : Later A n k ∨ Later A k n := by
  obtain ⟨T, hac, -⟩ := N77_5Second.triple_of hB.lifts
  have hl := (lensAt_spec hn).1
  have hj := (lensAt_spec hk).1
  have hd : points (lensAt A n).dom ≠ points (lensAt A k).dom := fun e => hne (by
    have e' : (lensAt A n).physical = (lensAt A k).physical := by rw [Lens.physical, Lens.physical, e]
    rcases lt_trichotomy n k with c | c | c
    · exact ((lensAt_spec hk).2.2 n c (e' ▸ (lensAt_spec hn).2.1)).elim
    · exact c
    · exact ((lensAt_spec hn).2.2 k c (e' ▸ (lensAt_spec hk).2.1)).elim)
  obtain ⟨s, t, S⟩ := N77_5Second.exists_span hl.1.1 T.ha hl.1.2.2.1
  obtain ⟨s', t', S'⟩ := N77_5Second.exists_span hj.1.1 T.ha hj.1.2.2.1
  have wa : ∀ {l : Lens}, l.incident (heldLift A) ((heldLift A).translate 1) →
      ((heldLift A).packedLine.between l.entry l.exit).openTrace ⊆ closure l.room := fun {l} hl => by
    rw [hl.2.2.2.2.1]; exact N77_5Second.openTrace_closure hl.1 _
  rcases N77_5Second.wall_disjoint T hac hl.1 hj.1 hd _ (Or.inl rfl) S S' (wa hl.1) (wa hj.1) (hB.cross _ hl) (hB.cross _ hj) with h | h
  · exact Or.inl ⟨hk, (N77_5Second.precedes_span T.ha S S').2 h⟩
  · exact Or.inr ⟨hn, (N77_5Second.precedes_span T.ha S' S).2 h⟩

/-- The later lens is later on the moving path. -/
theorem Moves.later (hB : Moves A B) {n k : ℕ} (hn : n ∈ lensIdx A) (h : Later A n k) {s t s' t' : ℝ}
    (S : Span (lensAt A n) (relativeLift (heldLift A) B) s t) (S' : Span (lensAt A k) (relativeLift (heldLift A) B) s' t') : t ≤ s' :=
  (N77_5Second.precedes_span (N77_5Second.triple_of hB.lifts).1.hb S S').1 (hB.order _ _ (lensAt_spec hn).1 (lensAt_spec h.1).1 h.2)

/-- Later is not both ways. -/
theorem later_asymm (hB : Moves A B) {n k : ℕ} (h : Later A n k) (h' : Later A k n) : False := by
  obtain ⟨s, t, S⟩ := hB.span h'.1
  obtain ⟨s', t', S'⟩ := hB.span h.1
  linarith [hB.later h'.1 h S S', hB.later h.1 h' S' S, S.lt, S'.lt]

theorem later_trans (hB : Moves A B) {n k i : ℕ} (hn : n ∈ lensIdx A) (h : Later A n k) (h' : Later A k i) : Later A n i := by
  obtain ⟨s, t, S⟩ := hB.span hn
  obtain ⟨s', t', S'⟩ := hB.span h.1
  obtain ⟨u, v, U⟩ := hB.span h'.1
  have h1 := hB.later hn h S S'
  have h2 := hB.later h.1 h' S' U
  have hne : n ≠ i := by
    rintro rfl
    exact later_asymm hB h h'
  rcases later_or hB hn h'.1 hne with a | a
  · exact a
  · linarith [hB.later h'.1 a U S, S.lt, S'.lt, U.lt]

/-- **The tail of the lift is the closure of its chords.** -/
theorem Moves.trace (hB : Moves A B) (hW : Whole A) (hm : m ∈ lensIdx A) {σ τ : ℝ}
    (S : Span (lensAt A m) (relativeLift (heldLift A) B) σ τ) :
    (fun x => pt (lineArc (relativeLift (heldLift A) B).pos x)) '' Icc σ 1 =
      closure (⋃ n ∈ From A m, ((relativeLift (heldLift A) B).packedLine.between (lensAt A n).entry (lensAt A n).exit).trace) := by
  have T := (N77_5Second.triple_of hB.lifts).1
  have hc := N77_2Fin.arc_cont (pl T.hb)
  have hsub : Icc σ 1 ⊆ I := Icc_subset_Icc S.s0.1 le_rfl
  have hσ1 : σ < 1 := S.lt.trans_le S.t1.2
  refine subset_antisymm ?_ (closure_minimal ?_ (isCompact_Icc.image_of_continuousOn (hc.mono hsub)).isClosed)
  · rintro _ ⟨x, hx, rfl⟩
    have hd : x ∈ closure {y | y ∈ I ∧ ∃ n ∈ From A m, ∀ s t, Span (lensAt A n) (relativeLift (heldLift A) B) s t → y ∈ Ioo s t} := by
      refine Metric.mem_closure_iff.2 fun ε hε => ?_
      obtain ⟨y, hy, n, hn, hs⟩ := hB.dense hW (u := max σ (x - ε)) (v := min 1 (x + ε)) (le_max_of_le_left S.s0.1)
        (max_lt (lt_min hσ1 (by linarith [hx.1])) (lt_min (by linarith [hx.2]) (by linarith))) (min_le_left _ _)
      have h1 := (le_max_left σ (x - ε)).trans_lt hy.1
      have h2 := (le_max_right σ (x - ε)).trans_lt hy.1
      have h3 := hy.2.trans_le (min_le_right 1 (x + ε))
      have h4 := hy.2.trans_le (min_le_left 1 (x + ε))
      refine ⟨y, ⟨⟨S.s0.1.trans h1.le, h4.le⟩, n, ⟨hn, ?_⟩, hs⟩, ?_⟩
      · by_cases hne : n = m
        · exact Or.inl hne
        refine Or.inr ((later_or hB hm hn (Ne.symm hne)).resolve_right fun hl => ?_)
        obtain ⟨s, t, U⟩ := hB.span hn
        linarith [hB.later hn hl U S, (hs s t U).2]
      · rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    have h1 := ((hc x (hsub hx)).mono (fun y hy => hy.1)).mem_closure_image hd
    refine closure_mono ?_ h1
    rintro _ ⟨y, ⟨-, n, hn, hs⟩, rfl⟩
    obtain ⟨s, t, hst⟩ := hB.span hn.1
    refine mem_iUnion₂.2 ⟨n, hn, ?_⟩
    rw [(N77_5Second.between_span T.hb hst).1]
    exact ⟨_, ⟨y, Ioo_subset_Icc_self (hs s t hst), rfl⟩, rfl⟩
  · refine iUnion₂_subset fun n hn => ?_
    obtain ⟨s, t, hst⟩ := hB.span hn.1
    rw [(N77_5Second.between_span T.hb hst).1, image_image]
    refine image_mono (Icc_subset_Icc ?_ hst.t1.2)
    rcases hn.2 with rfl | h
    · exact (N77_5Second.arc_inj T.hb S.s0 hst.s0 (S.entry.symm.trans hst.entry)).le
    · exact S.lt.le.trans (hB.later hm h S hst)

/-- **The tail**: the image of a tail of the packed lift, whose trace is the closure of the chords. -/
theorem Moves.tail (hB : Moves A B) (hW : Whole A) (hm : m ∈ lensIdx A) (honce : ∃ τ : ℝ, B.times (expPacked (lensAt A m).entry) = {τ}) :
    ∃ ω : ℝ, 0 ≤ ω ∧ ω < 1 ∧ tailAt A m B = ((relativeLift (heldLift A) B).packedLine.part ω 1).map expPacked ∧
      ((relativeLift (heldLift A) B).packedLine.part ω 1).finish = pt 1 ∧
      ((relativeLift (heldLift A) B).packedLine.part ω 1).trace =
        closure (⋃ n ∈ From A m, ((relativeLift (heldLift A) B).packedLine.between (lensAt A n).entry (lensAt A n).exit).trace) := by
  have T := (N77_5Second.triple_of hB.lifts).1
  obtain ⟨σ, τ, S⟩ := hB.span hm
  obtain ⟨φ, ψ, hc⟩ := exists_clk hB.lifts.2.1
  have hc : Clk B (relativeLift (heldLift A) B) φ ψ := hc
  obtain ⟨ω, P⟩ := N29_5Fin.packed_par (pl T.hb)
  have h1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have h0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have hσ1 : σ < 1 := S.lt.trans_le S.t1.2
  have hω : ω σ < 1 := by rw [← P.one]; exact P.mono S.s0 h1 hσ1
  refine ⟨ω σ, (P.mem σ S.s0).1, hω, ?_, ?_, ?_⟩
  · have hg : B.run (φ σ) = expPacked (lensAt A m).entry := by rw [hc.run σ S.s0, S.entry]
    have hft : B.firstTime {expPacked (lensAt A m).entry} = φ σ := by
      obtain ⟨t, ht⟩ := honce
      have h2 : φ σ ∈ B.times (expPacked (lensAt A m).entry) := ⟨hc.mφ S.s0, hg⟩
      have h3 : {t ∈ I | B.run t ∈ ({expPacked (lensAt A m).entry} : Set Sph)} = {φ σ} := by
        rw [ht, mem_singleton_iff] at h2
        rw [h2]; exact ht
      unfold Curve.firstTime
      rw [h3]
      exact (isLeast_pair.csInf_eq).trans (min_eq_right (hc.mφ S.s0).2)
    have hL : 0 < N1_1.Lc B := N1_1.Lc_pos_of_ne (by
      intro e
      have e1 : B.run 0 = pt 0 := by rw [← hc.zero, hc.run 0 h0, N77_5FinFst.Len.ex_zero]
      have e2 : B.run 1 = pole := by rw [← hc.one, hc.run 1 h1, N77_5FinFst.Len.ex_one]
      exact OnePoint.coe_ne_infty (0 : ℂ) (e1.symm.trans (Eq.trans e e2)))
    rw [tailAt, Curve.through, hft, N1_1.after_part B (hc.mφ S.s0) hL]
    exact N78_SlnFin.tail_curve hc P S.s0
  · rw [N1_1J.part_finish, ← P.one, P.run 1 h1, N29_5Fin.lineArc_one]
  · rw [N15_1.trace_part _ (P.mem σ S.s0).1 hω.le le_rfl, ← hB.trace hW hm S]
    have := P.image S.s0 h1
    rwa [P.one] at this

/-- Equal chords in the chart are equal chords of the lift. -/
theorem between_eq (hB : Moves A B) (hB' : Moves A B') {n : ℕ} (hn : n ∈ lensIdx A) (h : lensPart A (lensAt A n) B = lensPart A (lensAt A n) B') :
    (relativeLift (heldLift A) B).packedLine.between (lensAt A n).entry (lensAt A n).exit =
      (relativeLift (heldLift A) B').packedLine.between (lensAt A n).entry (lensAt A n).exit := by
  have hl := (lensAt_spec hn).1
  have hv := hl.1.1
  set l := lensAt A n with hlm
  have hbij : BijOn l.chart (closure half) (closure l.room) := hv.2.2.2.1
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hco : ContinuousOn (InverseOn l.chart (closure half)) (closure l.room) := by
    rw [← hbij.image_eq]
    exact N14_1.continuousOn_inverseOn hK hv.2.2.1 hbij.injOn
  have hinj : InjOn (InverseOn l.chart (closure half)) (closure l.room) := by
    intro x hx y hy hxy
    rw [← hbij.image_eq] at hx hy
    rw [← (N14_1.inverseOn_spec hx).2, ← (N14_1.inverseOn_spec hy).2, hxy]
  have hsub : ∀ {C : Curve}, Moves A C → ((relativeLift (heldLift A) C).packedLine.between l.entry l.exit).trace ⊆ closure l.room := fun hC => by
    rw [(hC.cross l hl).2.1]; exact inter_subset_right
  exact N7_4.map_injective_on isClosed_closure.isCompact (hsub hB) (hsub hB') hco hinj h

/-- **The tail is fixed by the chords.** -/
theorem tail_fixed (hW : Whole A) (hm : m ∈ lensIdx A) (hB : Moves A B) (hB' : Moves A B')
    (h1 : ∃ τ : ℝ, B.times (expPacked (lensAt A m).entry) = {τ}) (h1' : ∃ τ : ℝ, B'.times (expPacked (lensAt A m).entry) = {τ})
    (hch : ∀ n ∈ From A m, lensPart A (lensAt A n) B = lensPart A (lensAt A n) B') : tailAt A m B = tailAt A m B' := by
  obtain ⟨σ, h0, hl, hP, hfin, htr⟩ := hB.tail hW hm h1
  obtain ⟨σ', h0', hl', hP', hfin', htr'⟩ := hB'.tail hW hm h1'
  rw [hP, hP']
  set b := (relativeLift (heldLift A) B).packedLine with hb
  set b' := (relativeLift (heldLift A) B').packedLine with hb'
  have hbs : b.Simple := N29_5Fin.packed_simple (pl hB.lifts.2.1.1)
  have hbs' : b'.Simple := N29_5Fin.packed_simple (pl hB'.lifts.2.1.1)
  have htrace : (b.part σ 1).trace = (b'.part σ' 1).trace := by
    rw [htr, htr']
    exact congrArg closure (iUnion₂_congr fun n hn => by rw [between_eq hB hB' hn.1 (hch n hn)])
  have hs1 : (b.part σ 1).Simple := N4_5B.simple_part hbs h0 hl le_rfl
  have hs2 : (b'.part σ' 1).Simple := N4_5B.simple_part hbs' h0' hl' le_rfl
  have hfn : (b.part σ 1).finish = (b'.part σ' 1).finish := by rw [hfin, hfin']
  rw [N7_4.eq_of_simple_trace_ends hs1 hs2 (E3.start_of_trace_finish hs1 hs2 hfn htrace) hfn htrace]

end IGBlueprint.Lib.N78_Muf
