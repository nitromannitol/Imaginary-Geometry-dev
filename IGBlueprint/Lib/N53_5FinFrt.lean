import IGBlueprint.Lib.N53_5FinKer

/-!
# Node 53.5: from eight on the chord of the strip visits both walls backwards

`Hi`: the one lens of the strip with its chord. `Hi.covers`, `Hi.order`: each point of a wall is visited, and a point which is farther on
the wall is visited before. `frontStep`: hence every clause of `sectorFrontiers`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N53_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N48_4Fin (Chd Str Wal Con Ck crd i0 i1 isComp_of frontier_down exists_wal)
open IGBlueprint.Lib.N46_3Fin (pat pat_cont ends_full dom_full packed_adm)
open IGBlueprint.Lib.N42_4Fin (gchord ChordOK)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (lineArc lineArc_zero lineArc_one Icc_cases pk pk_mem pk_injective packed_trace mem_closure_upSet mem_closure_downSet Adm pk_mem_Adm Diam precedes_iff lineArc_injOn range_notMem_sides range_pk)

variable {K : ℝ} {p : Seed} {g : PlaneField} {l : Lens} {a c e : Passage} {Z : Set ℝ} {u w : Lens → ℝ}

theorem exch_real {x : ℝ} (hx : x ≠ 0) : exchange (realPt (-x⁻¹)) = realPt x := by
  have h1 : ((-x⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (neg_ne_zero.2 (inv_ne_zero hx))
  show exchange (pt ((-x⁻¹ : ℝ) : ℂ)) = pt (x : ℂ)
  rw [N17_2Raw.exchange_pt h1]
  congr 1
  push_cast
  rw [inv_neg, inv_inv]; ring

/-- One lens between two disjoint walls, and its chord. -/
structure Hi (a c : Passage) (l : Lens) (b : Curve) : Prop where
  str : Str a c
  apart : range a.pos ∩ range c.pos = ∅
  conn : IsConnected (a.gapRegion c)
  inc : l.incident a c
  chd : Chd b

variable {b : Curve}

/-- The path of the chord. -/
def way (l : Lens) (b : Curve) (t : ℝ) : Sph := l.chart (exchange (b.run t))

namespace Hi

variable (H : Hi a c l b)
include H

theorem mem {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : exchange (b.run t) ∈ closure half :=
  N48_4Fin.exch_closure (H.chd.sub ⟨t, ht, rfl⟩)

theorem cont : ContinuousOn (way l b) (Icc 0 1) :=
  H.inc.1.2.2.1.comp (N17_2Rev.continuous_exchange.comp_continuousOn (N1_2.continuousOn_run _)) fun _ ht => H.mem ht

theorem inj {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (e : way l b s = way l b t) : b.run s = b.run t := by
  rw [← N3_2.exchange_exchange (b.run s), H.inc.1.2.2.2.1.injOn (H.mem hs) (H.mem ht) e, N3_2.exchange_exchange]

theorem zero : way l b 0 = pt 1 := by
  unfold way
  rw [H.chd.st, N33_1Fin.exchange_zero]
  exact (ends_full H.str H.apart H.inc).2

theorem one : way l b 1 = pt (-1) := by
  unfold way
  rw [H.chd.fn, N17_2Ends.exchange_pole]
  exact (ends_full H.str H.apart H.inc).1

theorem zero_only {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (e : way l b t = pt 1) : t = 0 := by
  by_contra h
  exact H.chd.st' t ⟨lt_of_le_of_ne ht.1 (Ne.symm h), ht.2⟩ ((H.inj ht i0 (e.trans H.zero.symm)).trans H.chd.st)

theorem one_only {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (e : way l b t = pt (-1)) : t = 1 := by
  by_contra h
  exact H.chd.fn' t ⟨ht.1, lt_of_le_of_ne ht.2 h⟩ ((H.inj ht i1 (e.trans H.one.symm)).trans H.chd.fn)

/-- The clock of the chord is strictly increasing. -/
theorem exists_ck : ∃ χ, Ck (Curve.ofFun (way l b)) (way l b) χ := by
  obtain ⟨χ, h⟩ := N62_7Fin.exists_clocked H.cont
  refine ⟨χ, H.cont, h.strict fun s t hs hst ht => ?_, h.maps, h.surj, h.toClk.cont, h.toClk.zero, h.toClk.one, h.run⟩
  by_contra hn
  push Not at hn
  have ms : s ∈ Icc (0:ℝ) 1 := ⟨hs, hst.le.trans ht⟩
  have h9 := N47_2Fin.no_rest b ms ⟨hs.trans hst.le, ht⟩ hst
    (fun r hr => H.inj ⟨hs.trans hr.1, hr.2.trans ht⟩ ms (hn r hr)) 1 i1
  rw [H.chd.fn, H.chd.st] at h9
  exact OnePoint.coe_ne_infty _ h9.symm

/-- The one lens covers the whole wall. -/
theorem full (W : Wal a c {l} e.pos Z u w) : u l = 0 ∧ w l = 1 := by
  obtain ⟨e0, e1⟩ := ends_full H.str H.apart H.inc
  have hl : l ∈ ({l} : Set Lens) := rfl
  have m : ∀ {x : Sph}, x ∈ closure half → l.chart x ∈ closure l.room := fun hx => H.inc.1.2.2.2.1.mapsTo hx
  have m0 : l.entry ∈ closure l.room := by
    have := m (H.mem i1); rwa [H.chd.fn, N17_2Ends.exchange_pole] at this
  have m1 : l.exit ∈ closure l.room := by
    have := m (H.mem i0); rwa [H.chd.st, N33_1Fin.exchange_zero] at this
  have hu := W.Zs (W.uZ l hl)
  have hw := W.Zs (W.wZ l hl)
  have huw := W.uw l hl
  constructor
  · rcases W.ends l hl 0 W.zero (by rw [lineArc_zero, ← e0]; exact m0) with h | h
    · exact h.symm
    · linarith [hu.1]
  · rcases W.ends l hl 1 W.one (by rw [lineArc_one, ← e1]; exact m1) with h | h
    · linarith [hw.2]
    · exact h.symm

/-- **Each point of a wall is visited.** -/
theorem covers (W : Wal a c {l} e.pos Z u w) {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) : ∃ s ∈ Icc (0:ℝ) 1, way l b s = pt (lineArc e.pos y) := by
  obtain ⟨hu, hw⟩ := H.full W
  rcases Icc_cases hy with rfl | rfl | h
  · exact ⟨1, i1, by rw [H.one, lineArc_zero]⟩
  · exact ⟨0, i0, by rw [H.zero, lineArc_one]⟩
  · obtain ⟨y', h1, h2⟩ := exists_between h.2
    obtain ⟨x, x', hx, e1, -⟩ := W.par l rfl y y' (by rw [hu]; exact h.1) h1 (by rw [hw]; exact h2)
    have hx0 : x ≠ 0 := by rcases hx with hx | hx <;> [exact hx.1.ne'; exact hx.2.ne]
    obtain ⟨s, hs, e2⟩ := H.chd.real (-x⁻¹)
    exact ⟨s, hs, by unfold way; rw [e2, exch_real hx0, e1]⟩

/-- **A farther point of a wall is visited before.** -/
theorem order (W : Wal a c {l} e.pos Z u w) {y y' : ℝ} (hy : 0 ≤ y) (hyy : y < y') (hy' : y' ≤ 1) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (e1 : way l b s = pt (lineArc e.pos y)) : ∃ s' ∈ Icc (0:ℝ) 1, s' < s ∧ way l b s' = pt (lineArc e.pos y') := by
  obtain ⟨hu, hw⟩ := H.full W
  have my : y ∈ Icc (0:ℝ) 1 := ⟨hy, hyy.le.trans hy'⟩
  have my' : y' ∈ Icc (0:ℝ) 1 := ⟨hy.trans hyy.le, hy'⟩
  have hne : ∀ {s'}, way l b s' = pt (lineArc e.pos y') → s' ≠ s := fun e2 h => by
    rw [h, e1] at e2
    exact hyy.ne (lineArc_injOn W.line my my' (OnePoint.coe_injective e2))
  rcases hy'.eq_or_lt with rfl | hy1
  · have e2 : way l b 0 = pt (lineArc e.pos 1) := by rw [H.zero, lineArc_one]
    exact ⟨0, i0, lt_of_le_of_ne hs.1 (hne e2), e2⟩
  rcases hy.eq_or_lt with rfl | hy0
  · obtain ⟨s', hs', e2⟩ := H.covers W my'
    rw [lineArc_zero] at e1
    exact ⟨s', hs', lt_of_le_of_ne (H.one_only hs e1 ▸ hs'.2) (hne e2), e2⟩
  · obtain ⟨x, x', hx, e2, e3⟩ := W.par l rfl y y' (by rw [hu]; exact hy0) hyy (by rw [hw]; exact hy1)
    have hx0 : x ≠ 0 := by rcases hx with hx | hx <;> [exact hx.1.ne'; exact hx.2.ne]
    have hx0' : x' ≠ 0 := by rcases hx with hx | hx <;> [exact (hx.1.trans hx.2).ne'; exact (hx.1.trans hx.2).ne]
    have h1 : b.run s = realPt (-x⁻¹) := by
      have h2 : l.chart (exchange (b.run s)) = l.chart (exchange (realPt (-x⁻¹))) := by rw [exch_real hx0, e2]; exact e1
      have h3 := H.inc.1.2.2.2.1.injOn (H.mem hs) (N48_4Fin.exch_closure (N9_8.realPt_mem_closure_half _)) h2
      rw [← N3_2.exchange_exchange (b.run s), h3, N3_2.exchange_exchange]
    obtain ⟨s', hs', h2⟩ := H.chd.order s hs (-x⁻¹) (-x'⁻¹) (by
      rcases hx with ⟨h, h'⟩ | ⟨h, h'⟩
      · right
        have := inv_strictAnti₀ h h'
        have h3 := inv_pos.2 (h.trans h')
        constructor <;> linarith
      · left
        have := inv_strictAnti₀ (neg_pos.2 h') (neg_lt_neg h)
        rw [inv_neg, inv_neg] at this
        have h3 := inv_lt_zero.2 (h.trans h')
        constructor <;> linarith) ⟨s, ⟨hs.1, le_rfl⟩, h1⟩
    have e4 : way l b s' = pt (lineArc e.pos y') := by unfold way; rw [h2, exch_real hx0', e3]
    exact ⟨s', ⟨hs'.1, hs'.2.trans hs.2⟩, lt_of_le_of_ne hs'.2 (hne e4), e4⟩

/-- **The chord visits a wall backwards.** -/
theorem backwards (W : Wal a c {l} e.pos Z u w) {χ : ℝ → ℝ} (hX : Ck (Curve.ofFun (way l b)) (way l b) χ) :
    BackwardsOn (Curve.ofFun (way l b)) e.packedLine := by
  have hm : ∀ {y : ℝ}, y ∈ Icc (0:ℝ) 1 → pt (lineArc e.pos y) ∈ way l b '' Icc 0 1 := fun hy => H.covers W hy
  have key : ∀ {y y' : ℝ}, y ∈ Icc (0:ℝ) 1 → y' ∈ Icc (0:ℝ) 1 → y < y' → (Curve.ofFun (way l b)).firstTime {pt (lineArc e.pos y')} <
      (Curve.ofFun (way l b)).firstTime {pt (lineArc e.pos y)} := by
    intro y y' hy hy' h
    obtain ⟨s, hs, e1, e2, -⟩ := hX.first_eq (hm hy)
    obtain ⟨s', hs', h1, e3⟩ := H.order W hy.1 h hy'.2 hs e1
    rw [e2, ← e3]
    exact (hX.first_le hs').trans_lt (hX.mono hs' hs h1)
  refine ⟨?_, ?_⟩
  · rw [packed_trace W.line, hX.trace]
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact hm hy
  · rw [packed_trace W.line]
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩ _ ⟨_, ⟨y', hy', rfl⟩, rfl⟩
    rw [precedes_iff W.line hy hy']
    unfold Curve.precedes
    rw [hX.trace]
    constructor
    · intro h
      refine ⟨hm hy', hm hy, ?_⟩
      rcases h.eq_or_lt with rfl | h
      · exact le_rfl
      · exact (key hy hy' h).le
    · rintro ⟨-, -, h⟩
      exact not_lt.1 fun h' => (key hy' hy h').not_ge h

/-- **Both walls.** -/
theorem both {χ : ℝ → ℝ} (hX : Ck (Curve.ofFun (way l b)) (way l b) χ) :
    BackwardsOn (Curve.ofFun (way l b)) a.packedLine ∧ BackwardsOn (Curve.ofFun (way l b)) c.packedLine := by
  obtain ⟨s₀, s₁, t₀, t₁, -, W, W'⟩ := exists_wal (T := {l}) H.str (by rintro _ rfl; exact H.inc)
    (fun l' h' => ⟨l, rfl, by rw [dom_full H.conn H.inc, dom_full H.conn h']⟩) (by rintro _ rfl _ rfl _; rfl)
  exact ⟨H.backwards W hX, H.backwards W' hX⟩

end Hi

/-- **The chord between the walls.** -/
theorem frontStep : FrontStep := by
  intro K p hK hp
  filter_upwards [two_ae hp] with x ⟨T, _⟩
  obtain ⟨o1, o2⟩ := T.lens
  have hG := T.shape.2.2.2.2.2.1 hK
  have H : Hi _ _ (occupiedStrip p (sectorWalls p x.rep)) (crd K p x.rep (occupiedStrip p (sectorWalls p x.rep))) :=
    ⟨T.str, hG.1, hG.2, o1.1, T.chd _ o1 o2⟩
  have hXe : highStrip K p x.rep = Curve.ofFun (way (occupiedStrip p (sectorWalls p x.rep))
    (crd K p x.rep (occupiedStrip p (sectorWalls p x.rep)))) := rfl
  have htr := T.trace hK
  rw [hXe] at htr ⊢
  obtain ⟨χ, hX⟩ := H.exists_ck
  obtain ⟨b1, b2⟩ := H.both hX
  have h0 := H.zero
  have h1 := H.one
  have h0' := fun t ht => H.zero_only (t := t) ht
  have h1' := fun t ht => H.one_only (t := t) ht
  have hc0 := H.cont
  have la := T.str.la
  have lc := T.str.lc
  set F : ℝ → Sph := way (occupiedStrip p (sectorWalls p x.rep)) (crd K p x.rep (occupiedStrip p (sectorWalls p x.rep))) with hFd
  set X := Curve.ofFun F with hXd
  set a := (wallLines p (sectorWalls p x.rep)).1 with ha
  set c := (wallLines p (sectorWalls p x.rep)).2 with hc
  have hlog : ∀ z, z ∈ X.onLog ↔ z ∉ downSet a.pos ∧ z ∉ upSet c.pos := fun z => by
    show packed z ∈ X.trace ↔ _
    rw [htr]
    constructor
    · rintro ⟨w, hw, h⟩
      have h : w = pk z := OnePoint.coe_injective h
      rw [h] at hw
      exact ⟨fun h => hw.2.2 ⟨z, h, rfl⟩, fun h => hw.2.1 ⟨z, h, rfl⟩⟩
    · exact fun h => ⟨pk z, pk_mem_Adm h.2 h.1, rfl⟩
  have ha' : range a.pos ⊆ X.onLog := by
    rintro _ ⟨t, rfl⟩
    exact (hlog _).2 ⟨(range_notMem_sides la t).2, fun h => (range_notMem_sides la t).1 (T.str.h1.2 h)⟩
  have hc' : range c.pos ⊆ X.onLog := by
    rintro _ ⟨t, rfl⟩
    exact (hlog _).2 ⟨fun h => (range_notMem_sides lc t).2 (T.str.h1.1 h), (range_notMem_sides lc t).1⟩
  have hF : ∀ t ∈ Icc (0:ℝ) 1, ∃ w ∈ Adm a.pos c.pos, pt w = F t := fun t ht => by
    have h2 : F t ∈ X.trace := by rw [hX.trace]; exact mem_image_of_mem _ ht
    rwa [htr] at h2
  -- the inner values
  have hin : ∀ t ∈ Ioo (0:ℝ) 1, ∃ z : ℂ, F t = pt (pk z) := fun t ht => by
    have htI := Ioo_subset_Icc_self ht
    obtain ⟨w, hw, h⟩ := hF t htI
    rcases hw.1 with h1 | rfl | rfl
    · obtain ⟨z, rfl⟩ : w ∈ range pk := by rw [range_pk]; exact h1
      exact ⟨z, h.symm⟩
    · exact absurd (h0' t htI h.symm) ht.1.ne'
    · exact absurd (h1' t htI h.symm) ht.2.ne
  have hEc : ContinuousOn (fun t => expPacked (F t)) (Icc 0 1) := by
    have hE : ContinuousOn expPacked (pt '' Adm a.pos c.pos) := by
      rintro _ ⟨w, hw, rfl⟩
      have h1 : ContinuousWithinAt (fun w : ℂ => expPacked (pt w)) (Adm a.pos c.pos) w := (N42_4Fin.expPacked_cont.mono fun w hw => hw.1) w hw
      show Tendsto expPacked (𝓝[pt '' Adm a.pos c.pos] (pt w)) _
      rw [show 𝓝[pt '' Adm a.pos c.pos] (pt w) = map pt (𝓝[Adm a.pos c.pos] w) from
        (OnePoint.isOpenEmbedding_coe.isEmbedding.map_nhdsWithin_eq _ _).symm]
      exact h1
    exact hE.comp hc0 fun t ht => hF t ht
  have hme := N62_7Fin.map_ofFun (P := expPacked) hc0 hEc
  obtain ⟨ψ, hψ⟩ := N62_7Fin.exists_clocked hEc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, (frontier_down la).1, (frontier_down lc).2, b1, b2, ?_, ?_, ?_⟩
  · have := hX.run 0 i0
    rw [hX.zero] at this
    exact this.trans h0
  · have := hX.run 1 i1
    rw [hX.one] at this
    exact this.trans h1
  · intro y hy
    obtain ⟨r, hr, rfl⟩ := hX.openTrace hy
    obtain ⟨z, h⟩ := hin r hr
    exact ⟨z, h.symm⟩
  · rw [htr]
    exact (packed_adm la lc).symm.subset
  · refine isComp_of la.sides'.2.1 ⟨let ⟨Y, h⟩ := la.sides'.2.2.2.2.2.2.2.1; ⟨_, h Y le_rfl⟩, la.sides'.2.2.2.2.2.1⟩
      (fun z hz h => ((hlog z).1 h).1 hz) ?_
    rw [show frontier a.below = _ from (frontier_down la).1]
    exact disjoint_compl_right_iff_subset.2 ha'
  · refine isComp_of lc.sides'.1 ⟨let ⟨Y, h⟩ := lc.sides'.2.2.2.2.2.2.1; ⟨_, h Y le_rfl⟩, lc.sides'.2.2.2.2.1⟩
      (fun z hz h => ((hlog z).1 h).2 hz) ?_
    rw [show frontier c.above = _ from (frontier_down lc).2]
    exact disjoint_compl_right_iff_subset.2 hc'
  · rw [hme, hψ.start, h0, ← N48_4Fin.stp_zero (fun _ => 0)]; exact N48_4Fin.estp_zero _
  · rw [hme, hψ.finish, h1, ← N48_4Fin.stp_one (fun _ => 0)]; exact N48_4Fin.estp_one _
  · rw [hme, Set.disjoint_left]
    intro y hy
    obtain ⟨r, hr, rfl⟩ := hψ.openTrace hy
    obtain ⟨z, h⟩ := hin r hr
    beta_reduce
    rw [h, N34_5FinPrj.expPacked_pk]
    rintro (h | h)
    · exact Complex.exp_ne_zero _ (OnePoint.coe_injective h)
    · exact OnePoint.coe_ne_infty _ h

end IGBlueprint.Lib.N53_5Fin
