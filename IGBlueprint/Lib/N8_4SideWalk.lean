import IGBlueprint.Lib.N8_4Follows

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_4
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem N8_1StageAlign
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont N42_1RootCode

/-- `b` is obtained from `a` by merging equal force points away from the walked side. -/
def SideRefine (s : Side) (a b : CodedCursor) : Prop :=
  Merged a.2.1 b.2.1 ∧ a.2.1.atSide s = b.2.1.atSide s ∧ (a.1, b.2.1, a.2.2) = b

theorem follows_map (l : Marks) (g : ℕ → ℝ → ℝ)
    (h : ∀ p ∈ l, Tracks (p, fun n => (g n p.1, p.2))) :
    MarksFollow l (fun n => l.map fun p => (g n p.1, p.2)) := by
  refine ⟨l.map fun p => (p, fun n => (g n p.1, p.2)), fun t ht => ?_, ?_,
    Eventually.of_forall fun n => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
    exact h p hp
  · rw [List.map_map]
    exact (List.map_id _).symm
  · rw [List.map_map]
    rfl

theorem sign_lt_iff {S : Set ℝ} {g : ℝ → ℝ} (h : StrictMonoOn g S) (s : Side) {a b : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) : s.sign * g a < s.sign * g b ↔ s.sign * a < s.sign * b := by
  cases s
  · simp only [Side.sign, neg_one_mul, neg_lt_neg_iff]
    exact h.lt_iff_lt hb ha
  · simp only [Side.sign, one_mul]
    exact h.lt_iff_lt ha hb

/-- The listed side behind follows along a sequence moving off the other side freely. -/
theorem follows_behind {s : Side} {w : Word} {v : ℕ → Word} (hw : w.ordered)
    (hm : SideMoving s w v) {f : ℕ → ℝ → ℝ} (h0 : ∀ n, f n 0 = 0)
    (ht : ∀ y, Tendsto (fun n => f n y) atTop (𝓝 y))
    (he : ∀ n, (v n).atSide s = (w.atSide s).map (fun p => (f n p.1, p.2)))
    (ho : ∀ᶠ n in atTop, StrictMonoOn (f n) (↑w.breaks : Set ℝ)) {x : ℝ}
    (hx : 0 < s.sign * x) (hxb : x ∈ w.breaks) {X : ℕ → ℝ} (hX : Tendsto X atTop (𝓝 x))
    (hXf : ∀ᶠ n in atTop, X n = f n x) :
    MarksFollow (behind w s x) (fun n => behind (v n) s (X n)) := by
  have hside : ∀ d : Side, MarksFollow (w.atSide d) (fun n => (v n).atSide d) := fun d =>
    follows_of_getD (fun n => hm.1 n d) (fun n i => hm.2.1 n d i) (fun i => hm.2.2.1 d i)
  have h00 : (0 : ℝ) ∈ (↑w.breaks : Set ℝ) := Finset.mem_coe.2 (Finset.mem_insert_self 0 _)
  have hmem : ∀ p ∈ w.atSide s, p.1 ∈ (↑w.breaks : Set ℝ) := fun p hp =>
    Finset.mem_coe.2 (mem_breaks (d := s) hp)
  have hxb' : x ∈ (↑w.breaks : Set ℝ) := Finset.mem_coe.2 hxb
  -- the walked points passed
  set F := (w.atSide s).filter
    (fun p => decide (0 < s.sign * p.1 ∧ s.sign * p.1 < s.sign * x)) with hF
  have hFmem : ∀ p ∈ F, p ∈ w.atSide s ∧ 0 < s.sign * p.1 ∧ s.sign * p.1 < s.sign * x := by
    intro p hp
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hp
    exact ⟨h1, of_decide_eq_true h2⟩
  have hcond : ∀ᶠ n in atTop, ∀ p ∈ w.atSide s,
      (0 < s.sign * f n p.1 ↔ 0 < s.sign * p.1) ∧
        (s.sign * f n p.1 < s.sign * X n ↔ s.sign * p.1 < s.sign * x) := by
    filter_upwards [ho, hXf] with n hn hn' p hp
    refine ⟨?_, ?_⟩
    · have := sign_lt_iff hn s h00 (hmem p hp)
      rwa [h0, mul_zero] at this
    · rw [hn']
      exact sign_lt_iff hn s (hmem p hp) hxb'
  have hfilt : ∀ᶠ n in atTop, ((v n).atSide s).filter
      (fun p => decide (0 < s.sign * p.1 ∧ s.sign * p.1 < s.sign * X n)) =
        F.map (fun p => (f n p.1, p.2)) := by
    filter_upwards [hcond] with n hn
    rw [he, List.filter_map, hF]
    refine congrArg _ (List.filter_congr fun p hp => ?_)
    simp only [Function.comp_apply, (hn p hp).1, (hn p hp).2]
  have hFF : MarksFollow F (fun n => ((v n).atSide s).filter
      (fun p => decide (0 < s.sign * p.1 ∧ s.sign * p.1 < s.sign * X n))) := by
    refine (follows_map F f fun p hp => ?_).congr hfilt
    obtain ⟨hp1, hp2, -⟩ := hFmem p hp
    have hp0 : p.1 ≠ 0 := by
      intro e
      rw [e, mul_zero] at hp2
      exact lt_irrefl _ hp2
    refine ⟨ht p.1, ?_⟩
    filter_upwards [ho] with n hn
    refine ⟨rfl, iff_of_false (fun e => hp0 ?_) hp0⟩
    exact hn.injOn (hmem p hp1) h00 (e.trans (h0 n).symm)
  have hFs := hFF.reverse.shift hX (fun p hp => by
    obtain ⟨-, -, h⟩ := hFmem p (List.mem_reverse.1 hp)
    intro e
    rw [sub_eq_zero.1 e] at h
    exact lt_irrefl _ h)
  -- the other side
  have hOs := (hside s.opp).filter_ne.shift hX (fun p hp => by
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hp
    have h3 := (sign_marks hw s).2 p h1
    intro e
    rw [sub_eq_zero.1 e] at h3
    linarith)
  -- the zeros
  have hZ : ∀ᶠ n in atTop, ∀ d : Side,
      (((v n).atSide d).map fun m => if m.1 = 0 then m.2 else 0).sum =
        ((w.atSide d).map fun m => if m.1 = 0 then m.2 else 0).sum := by
    filter_upwards [(hside s).sum_zero, (hside s.opp).sum_zero] with n h1 h2 d
    have : d = s ∨ d = s.opp := by cases s <;> cases d <;> simp [Side.opp]
    rcases this with rfl | rfl
    exacts [h1, h2]
  have htip : Tracks ((0, tipWeight w s x), fun n => (0, tipWeight (v n) s (X n))) := by
    refine ⟨tendsto_const_nhds, ?_⟩
    filter_upwards [hcond] with n hn
    refine ⟨?_, Iff.rfl⟩
    change tipWeight (v n) s (X n) = tipWeight w s x
    unfold tipWeight
    rw [he, List.map_map]
    refine congrArg _ (congrArg _ (List.map_congr_left fun p hp => ?_))
    simp only [Function.comp_apply, (hn p hp).2]
  have horigin : Tracks ((-x, 2 + ((w.atSide s).map fun m => if m.1 = 0 then m.2 else 0).sum +
        ((w.atSide s.opp).map fun m => if m.1 = 0 then m.2 else 0).sum),
      fun n => (-(X n), 2 + (((v n).atSide s).map fun m => if m.1 = 0 then m.2 else 0).sum +
        (((v n).atSide s.opp).map fun m => if m.1 = 0 then m.2 else 0).sum)) := by
    have hx0 : x ≠ 0 := by
      intro e
      rw [e, mul_zero] at hx
      exact lt_irrefl _ hx
    refine ⟨hX.neg, ?_⟩
    filter_upwards [hZ, hX.eventually_ne hx0] with n hn hn'
    refine ⟨?_, iff_of_false (neg_ne_zero.2 hn') (neg_ne_zero.2 hx0)⟩
    change 2 + _ + _ = 2 + _ + _
    rw [hn s, hn s.opp]
  exact MarksFollow.cons htip (MarksFollow.append hFs (MarksFollow.cons horigin hOs))

set_option maxHeartbeats 1000000 in
attribute [local irreducible] compCode mapCurve root translateCode rawLine in
/-- One walk keeps the one-sided relation, up to merging points away from the walked side. -/
theorem side_walkLine {k : ℝ} {s : Side} {p : CodedCursor} {q : ℕ → CodedCursor}
    (h : SideTravels k s p q) (hk : ordinary k) (hn : ¬p.2.1.ready)
    (hne : (p.2.1.sites s ∩ s.ray).Nonempty) :
    ∃ (M : ℕ) (p' : CodedCursor) (q' : ℕ → CodedCursor), SideTravels k s p' q' ∧
      SideRefine s p' (afterWalk k s p) ∧ ∀ n, SideRefine s (q' n) (afterWalk k s (q (n+M))) := by
  obtain ⟨hrd, hsi, -⟩ := side_pass_cases hk h.good h.goods h.moving
  have hne' : ∀ n, ((q n).2.1.sites s ∩ s.ray).Nonempty := fun n =>
    Set.nonempty_iff_ne_empty.2 fun e => hne.ne_empty ((hsi n).1 e)
  set u : ℕ → Word := fun n => sideJoin s (q n).2.1 p.2.1 with hu_def
  have hu : PassMoving p.2.1 u := sideJoin_moving h.moving
  have hug : ∀ n, PassWordOK k s (u n) := fun n => sideJoin_ok (h.goods n) h.good
  have huX : ∀ n, N7_3Geometry.connectX s (u n) = N7_3Geometry.connectX s (q n).2.1 := by
    intro n
    unfold N7_3Geometry.connectX
    rw [hu_def]
    simp only [sideJoin_sites]
  have hur : ∀ n, ¬(u n).ready := fun n r =>
    hn (((side_pass_cases hk h.good hug (side_of_pass hu)).1 n).1 r)
  obtain ⟨f, h0f, htf, hef, hof⟩ := pass_sites h.good.1 hu
  obtain ⟨hxm, hev, htx⟩ := connect_site h.good.1 h0f htf hef hof hne
  obtain ⟨M1, hM1⟩ := connect_moving h.good hug hu hne
  set x := N7_3Geometry.connectX s p.2.1 with hxd
  set X : ℕ → ℝ := fun n => N7_3Geometry.connectX s (q n).2.1 with hXd
  have hX : Tendsto X atTop (𝓝 x) := htx.congr huX
  have hXf : ∀ᶠ n in atTop, X n = f n x := hev.mono fun n hn => (huX n).symm.trans hn
  have hx : 0 < s.sign * x := hxm.2
  have hxb : x ∈ p.2.1.breaks := by
    obtain ⟨b, hb⟩ := hxm.1
    exact mem_breaks (d := s) hb
  have he : ∀ n, (q n).2.1.atSide s = (p.2.1.atSide s).map (fun p => (f n p.1, p.2)) := by
    intro n
    rw [← hef n s, hu_def]
    exact (sideJoin_side _ _ _).symm
  have hXpos : ∀ᶠ n in atTop, 0 < s.sign * X n :=
    (hX.const_mul s.sign).eventually_const_lt hx
  have hB := follows_behind h.good.1 h.moving h0f htf he hof hx hxb hX hXf
  obtain ⟨hBw, hBt⟩ := hB.moving
  obtain ⟨M2, hM2⟩ := eventually_atTop.1 (hXpos.and hBw)
  refine ⟨M1 + M2, ?_⟩
  have hsh : Tendsto (fun n : ℕ => n + (M1 + M2)) atTop atTop := tendsto_add_atTop_nat _
  have hk0 : 0 < k := hk.1
  have hok : ∀ w : Word, PassWordOK k s w → ¬w.ready → (w.sites s ∩ s.ray).Nonempty →
      PassWordOK k s (root k w (N7_3Geometry.connectX s w)) := by
    intro w hw hr hE
    rw [N7_3Pocket.root_eq hw.1]
    exact (connect_ok hk hw hr hE).1
  have hrootp : PassWordOK k s (root k p.2.1 x) := hok _ h.good hn hne
  have hrootq : ∀ n, PassWordOK k s (root k (q n).2.1 (X n)) := fun n =>
    hok _ (h.goods _) (fun r => hn ((hrd _).1 r)) (hne' _)
  have hrootu : ∀ n, PassWordOK k s (root k (u n) (X n)) := by
    intro n
    have := hok _ (hug n) (hur n) (by rw [hu_def, sideJoin_sites]; exact hne' n)
    rwa [huX n] at this
  -- refinement and admissibility of the listed words
  have hraw : ∀ (v v' : Word) (y : ℝ), v.ordered → v'.ordered →
      v'.atSide s = v.atSide s → 0 < s.sign * y → PassWordOK k s (root k v y) →
      PassWordOK k s (root k v' y) →
      Merged (rawWord k v v' s y) (root k v y) ∧
        (rawWord k v v' s y).atSide s = (root k v y).atSide s ∧
        PassWordOK k s (rawWord k v v' s y) := by
    intro v v' y hv hv' e hy hc hc'
    have ha := root_ahead_congr hv hv' k s e hy
    have hm := merged_rawWord hk0 hv hy (rawWord_ordered hv hy hc'.1) hc.1 ha
    refine ⟨hm, (rawWord_side _ _ _ _ _).trans ha, hm.fine, fun r hr => ?_⟩
    rw [hm.cum_eq]
    exact hc.2 r hr
  have hwalk : ∀ c : CodedCursor, (c.2.1.sites s ∩ s.ray).Nonempty →
      afterWalk k s c = (compCode (c.1, translateCode (N7_3Geometry.connectX s c.2.1)),
        root k c.2.1 (N7_3Geometry.connectX s c.2.1), false,
        c.2.2.2.join (mapCurve c.1
          (Curve.ofRaw (rawLine (N7_3Geometry.connectX s c.2.1))))) := by
    intro c hc
    unfold afterWalk
    rw [if_neg hc.ne_empty]
  have hp := hraw p.2.1 p.2.1 x h.good.1 h.good.1 rfl hx hrootp hrootp
  have hq : ∀ n, _ := fun n =>
    hraw (q (n + (M1 + M2))).2.1 (u (n + (M1 + M2))) (X (n + (M1 + M2))) (h.goods _).1
      (hug _).1 (by rw [hu_def]; exact sideJoin_side _ _ _) (hM2 _ (by omega)).1 (hrootq _)
      (hrootu _)
  refine ⟨((afterWalk k s p).1, rawWord k p.2.1 p.2.1 s x, (afterWalk k s p).2.2),
    fun n => ((afterWalk k s (q (n + (M1 + M2)))).1,
      rawWord k (q (n + (M1 + M2))).2.1 (u (n + (M1 + M2))) s (X (n + (M1 + M2))),
      (afterWalk k s (q (n + (M1 + M2)))).2.2), ?_, ?_, fun n => ?_⟩
  rotate_left
  · have e : (afterWalk k s p).2.1 = root k p.2.1 x := by rw [hwalk p hne]
    refine ⟨?_, ?_, rfl⟩
    · change Merged _ (afterWalk k s p).2.1
      rw [e]
      exact hp.1
    · change _ = (afterWalk k s p).2.1.atSide s
      rw [e]
      exact hp.2.1
  · have e : (afterWalk k s (q (n + (M1 + M2)))).2.1 =
        root k (q (n + (M1 + M2))).2.1 (X (n + (M1 + M2))) := by rw [hwalk _ (hne' _)]
    refine ⟨?_, ?_, rfl⟩
    · change Merged _ (afterWalk k s (q (n + (M1 + M2)))).2.1
      rw [e]
      exact (hq n).1
    · change _ = (afterWalk k s (q (n + (M1 + M2)))).2.1.atSide s
      rw [e]
      exact (hq n).2.1
  -- the relation
  have h0 : Travels k s p (fun n => ((q n).1, p.2.1, (q n).2.2)) :=
    { live := h.live
      lives := h.lives
      tip := h.tip
      tips := fun n => h.tips n
      good := h.good
      goods := fun _ => h.good
      moving := ⟨fun _ _ => rfl, fun _ _ _ => Iff.rfl, fun _ _ => tendsto_const_nhds,
        fun _ _ _ _ he _ => he⟩
      charts := h.charts
      pasts := h.pasts }
  have H := TravelSub h0 hsh
  set y : ℕ → ℝ := fun n => X (n + (M1 + M2)) with hyd
  have hy : Tendsto y atTop (𝓝 x) := hX.comp hsh
  have hA := AffineLimits hy
  have hline : ∀ d : ℝ, (Curve.ofRaw (rawLine d)).trace ⊆ closure half ∧
      (Curve.ofRaw (rawLine d)).start = pt 0 ∧ (Curve.ofRaw (rawLine d)).finish = realPt d := by
    intro d
    refine ⟨?_,?_,?_⟩
    · rw [linePiece_eq, N42_1RawRecords.line_trace]
      rintro _ ⟨r, -, rfl⟩
      exact N4_5J.realPt_mem_closure r
    · rw [N4_3Rep.start_ofRaw]
      unfold rawLine
      change realPt (((0 : unitInterval) : ℝ) * d) = pt 0
      simp [realPt]
    · rw [N4_3Rep.finish_ofRaw]
      unfold rawLine
      change realPt (((1 : unitInterval) : ℝ) * d) = realPt d
      simp
  have htip : ∀ (c : CodedCursor) (d : ℝ) (w : Word), AtTip c →
      AtTip (compCode (c.1,translateCode d), w, false,
        c.2.2.2.join (mapCurve c.1 (Curve.ofRaw (rawLine d)))) := by
    intro c d w hc
    refine AttachTip hc (hline d).1 (hline d).2.1 (translateCode_maps d) ?_ w
    rw [(hline d).2.2]
    have h00 : pt 0 ∈ closure half := N1_1.pt_mem_cl le_rfl
    unfold foldChart
    rw [Function.comp_apply, foldS_eqOn h00]
    have e : N42_1ChartRead.eval (translateCode d) (id (pt 0)) = translateCode d ⟨pt 0,h00⟩ := by
      simp [N42_1ChartRead.eval, h00]
    rw [e]
    unfold translateCode
    change pt (0 + (d:ℂ)) = realPt d
    rw [zero_add]
    rfl
  have hfst : ∀ c : CodedCursor, (c.2.1.sites s ∩ s.ray).Nonempty →
      (afterWalk k s c).1 = compCode (c.1, translateCode (N7_3Geometry.connectX s c.2.1)) ∧
      (afterWalk k s c).2.2 = (false, c.2.2.2.join (mapCurve c.1
          (Curve.ofRaw (rawLine (N7_3Geometry.connectX s c.2.1))))) := by
    intro c hc
    rw [hwalk c hc]
    exact ⟨rfl, rfl⟩
  have htipw : ∀ (c : CodedCursor) (w : Word), AtTip c → (c.2.1.sites s ∩ s.ray).Nonempty →
      AtTip ((afterWalk k s c).1, w, (afterWalk k s c).2.2) := by
    intro c w hc hE
    rw [(hfst c hE).1, (hfst c hE).2]
    exact htip c _ w hc
  refine
    { live := congrArg Prod.fst (hfst p hne).2
      lives := fun n => congrArg Prod.fst (hfst _ (hne' _)).2
      tip := htipw p _ h.tip hne
      tips := fun n => htipw _ _ (h.tips _) (hne' _)
      good := hp.2.2
      goods := fun n => (hq n).2.2
      moving := ?_
      charts := ?_
      pasts := ?_ }
  · have hcur : ∀ d : Side, d = s ∨ d = s.opp := fun d => by
      cases s <;> cases d <;> simp [Side.opp]
    have hahead : ∀ n, (rawWord k (q (n + (M1 + M2))).2.1 (u (n + (M1 + M2))) s
        (X (n + (M1 + M2)))).atSide s =
        (root k (u (n + M2 + M1)) (N7_3Geometry.connectX s (u (n + M2 + M1)))).atSide s := by
      intro n
      rw [rawWord_side, huX, show n + M2 + M1 = n + (M1 + M2) by omega]
    have hahead0 : (rawWord k p.2.1 p.2.1 s x).atSide s = (root k p.2.1 x).atSide s :=
      rawWord_side _ _ _ _ _
    have hsub : Tendsto (fun n : ℕ => n + M2) atTop atTop := tendsto_add_atTop_nat _
    refine ⟨fun n d => ?_, fun n d i => ?_, fun d i => ?_, fun i j hi hij n => ?_⟩
    · rcases hcur d with hd | hd <;> subst d
      · change ((rawWord k _ _ s _).atSide s).map Prod.snd =
          ((rawWord k _ _ s _).atSide s).map Prod.snd
        rw [hahead, hahead0]
        exact hM1.1 (n + M2) s
      · change ((rawWord k _ _ s _).atSide s.opp).map Prod.snd =
          ((rawWord k _ _ s _).atSide s.opp).map Prod.snd
        rw [rawWord_opp, rawWord_opp]
        exact (hM2 (n + (M1 + M2)) (by omega)).2.1
    · rcases hcur d with hd | hd <;> subst d
      · change (((rawWord k _ _ s _).atSide s).getD i (0, 0)).1 = 0 ↔
          (((rawWord k _ _ s _).atSide s).getD i (0, 0)).1 = 0
        rw [hahead, hahead0]
        exact hM1.2.1 (n + M2) s i
      · change (((rawWord k _ _ s _).atSide s.opp).getD i (0, 0)).1 = 0 ↔
          (((rawWord k _ _ s _).atSide s.opp).getD i (0, 0)).1 = 0
        rw [rawWord_opp, rawWord_opp]
        exact (hM2 (n + (M1 + M2)) (by omega)).2.2 i
    · rcases hcur d with hd | hd <;> subst d
      · change Tendsto (fun n => (((rawWord k (q (n + (M1 + M2))).2.1 (u (n + (M1 + M2))) s
            (X (n + (M1 + M2)))).atSide s).getD i (0, 0)).1) atTop
          (𝓝 (((rawWord k p.2.1 p.2.1 s x).atSide s).getD i (0, 0)).1)
        simp only [hahead, hahead0]
        exact (hM1.2.2.1 s i).comp hsub
      · change Tendsto (fun n => (((rawWord k (q (n + (M1 + M2))).2.1 (u (n + (M1 + M2))) s
            (X (n + (M1 + M2)))).atSide s.opp).getD i (0, 0)).1) atTop
          (𝓝 (((rawWord k p.2.1 p.2.1 s x).atSide s.opp).getD i (0, 0)).1)
        simp only [rawWord_opp]
        exact (hBt i).comp hsh
    · have e0 : ∀ i, N8_2PassPrem.pos (rawWord k p.2.1 p.2.1 s x) s i =
          N8_2PassPrem.pos (root k p.2.1 x) s i := fun i => by
        unfold N8_2PassPrem.pos
        rw [hahead0]
      have e1 : ∀ i, N8_2PassPrem.pos (rawWord k (q (n + (M1 + M2))).2.1 (u (n + (M1 + M2))) s
          (X (n + (M1 + M2)))) s i =
          N8_2PassPrem.pos (root k (u (n + M2 + M1))
            (N7_3Geometry.connectX s (u (n + M2 + M1)))) s i := fun i => by
        unfold N8_2PassPrem.pos
        rw [hahead]
      change N8_2PassPrem.pos (rawWord k _ _ s _) s i = N8_2PassPrem.pos (rawWord k _ _ s _) s j
      rw [e1, e1]
      change N8_2PassPrem.pos (rawWord k _ _ s _) s i ≠ 0 at hi
      change N8_2PassPrem.pos (rawWord k _ _ s _) s i =
        N8_2PassPrem.pos (rawWord k _ _ s _) s j at hij
      rw [e0] at hi
      rw [e0, e0] at hij
      exact hM1.2.2.2 s i j hi hij (n + M2)
  · have := CodeCompLimit H.charts hA.1 (translateCode_maps x)
      (fun n => translateCode_maps (y n))
    change Tendsto (fun n => (afterWalk k s (q (n + (M1 + M2)))).1) atTop
      (𝓝 (afterWalk k s p).1)
    rw [(hfst p hne).1]
    exact this.congr fun n => ((hfst _ (hne' _)).1).symm
  · have := PieceLimit H hA.2.1 (hline x).1 (fun n => (hline (y n)).1) (hline x).2.1
      (fun n => (hline (y n)).2.1)
    change Tendsto (fun n => (afterWalk k s (q (n + (M1 + M2)))).2.2.2) atTop
      (𝓝 (afterWalk k s p).2.2.2)
    rw [(hfst p hne).2]
    exact this.congr fun n => (congrArg Prod.snd (hfst _ (hne' _)).2).symm

end IGBlueprint.Lib.N8_4
