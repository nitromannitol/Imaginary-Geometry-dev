import IGBlueprint.Lib.N8_4SideWalk

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_4
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem N8_1StageAlign
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont N42_1RootCode

/-- A rooted word whose side behind is listed differently. -/
theorem merged_listed {k : ℝ} (hk : 0 < k) {v v' : Word} {B : Marks} (hv : v.ordered) {x : ℝ}
    (hx : 0 < Side.left.sign * x) (e : v'.left = v.left) (hc : (root k v x).ordered)
    (hc' : (root k v' x).ordered) (hB : (⟨[], B⟩ : Word).ordered) (hv' : v'.ordered)
    (hs : ∀ F : ℝ → ℝ, (B.map fun m => m.2 * F m.1).sum =
      ((behind v .left x).map fun m => m.2 * F m.1).sum)
    (hm : ∀ m ∈ behind v .left x, ∃ m' ∈ B, m'.1 = m.1) :
    Merged ⟨(root k v' x).left, B⟩ (root k v x) := by
  have hl : (root k v' x).left = (root k v x).left := root_ahead_congr hv hv' k .left e hx
  have hfine : (⟨(root k v' x).left, B⟩ : Word).ordered :=
    sideJoin_ordered .left (v := root k v' x) (w := ⟨[], B⟩) hc' hB
  have hmem : ∀ m ∈ (root k v x).right, ∃ m' ∈ B, m'.1 = m.1 := by
    intro m h
    obtain ⟨m1, h1, e1⟩ := root_behind_mem hv k .left hx m h
    obtain ⟨m2, h2, e2⟩ := hm m1 h1
    exact ⟨m2, h2, e2.trans e1⟩
  refine ⟨hfine, hc, fun j => ?_, fun j => ?_, fun F => ?_, fun F => ?_⟩
  · exact rep_of_mem (l := (root k v x).left) (l' := (root k v' x).left)
      (fun m h => ⟨m, hl.symm ▸ h, rfl⟩) j
  · exact rep_of_mem (l := (root k v x).right) (l' := B) hmem j
  · exact (sum_marks _ F).trans ((congrArg (fun l : Marks => (l.map fun p => p.2 * F p.1).sum)
      hl).trans (sum_marks _ F).symm)
  · exact (sum_marks _ F).trans (((hs F).trans (root_behind hv hk .left hx F).symm).trans
      (sum_marks _ F).symm)

set_option maxHeartbeats 1000000 in
attribute [local irreducible] compCode mapCurve root translateCode rawLine in
/-- One walk on the left, with the side behind listed by hand. -/
theorem walk_gen {k : ℝ} (hk : ordinary k) {p : CodedCursor} {q : ℕ → CodedCursor}
    {u : ℕ → Word} {B : Marks} {Bq : ℕ → Marks}
    (h0 : Travels k .left p (fun n => ((q n).1, p.2.1, (q n).2.2)))
    (goods : ∀ n, PassWordOK k .left (q n).2.1)
    (hn : ¬p.2.1.ready) (hqn : ∀ n, ¬(q n).2.1.ready)
    (hne : (p.2.1.sites .left ∩ Side.left.ray).Nonempty)
    (hne' : ∀ n, ((q n).2.1.sites .left ∩ Side.left.ray).Nonempty)
    (hug : ∀ n, PassWordOK k .left (u n)) (hur : ∀ n, ¬(u n).ready)
    (hu : PassMoving p.2.1 u) (huq : ∀ n, (u n).left = (q n).2.1.left)
    (hBF : MarksFollow B Bq) (hBo : (⟨[], B⟩ : Word).ordered)
    (hBqo : ∀ n, (⟨[], Bq n⟩ : Word).ordered)
    (hBs : ∀ F : ℝ → ℝ, (B.map fun m => m.2 * F m.1).sum =
      ((behind p.2.1 .left (connectX .left p.2.1)).map fun m => m.2 * F m.1).sum)
    (hBm : ∀ m ∈ behind p.2.1 .left (connectX .left p.2.1), ∃ m' ∈ B, m'.1 = m.1)
    (hBqs : ∀ n, ∀ F : ℝ → ℝ, ((Bq n).map fun m => m.2 * F m.1).sum =
      ((behind (q n).2.1 .left (connectX .left (q n).2.1)).map fun m => m.2 * F m.1).sum)
    (hBqm : ∀ n, ∀ m ∈ behind (q n).2.1 .left (connectX .left (q n).2.1),
      ∃ m' ∈ Bq n, m'.1 = m.1) :
    ∃ (M : ℕ) (p' : CodedCursor) (q' : ℕ → CodedCursor), SideTravels k .left p' q' ∧
      SideRefine .left p' (afterWalk k .left p) ∧
      ∀ n, SideRefine .left (q' n) (afterWalk k .left (q (n+M))) := by
  have hgood : PassWordOK k .left p.2.1 := h0.good
  have huX : ∀ n, connectX .left (u n) = connectX .left (q n).2.1 := by
    intro n
    have : (u n).sites .left = (q n).2.1.sites .left := by
      unfold Word.sites
      change {x | ∃ b, (x,b) ∈ (u n).left} = {x | ∃ b, (x,b) ∈ (q n).2.1.left}
      rw [huq n]
    unfold N7_3Geometry.connectX
    rw [this]
  obtain ⟨f, h0f, htf, hef, hof⟩ := pass_sites hgood.1 hu
  obtain ⟨hxm, -, htx⟩ := connect_site hgood.1 h0f htf hef hof hne
  obtain ⟨M1, hM1⟩ := connect_moving hgood hug hu hne
  set x := connectX .left p.2.1 with hxd
  set X : ℕ → ℝ := fun n => connectX .left (q n).2.1 with hXd
  have hX : Tendsto X atTop (𝓝 x) := htx.congr huX
  have hx : 0 < Side.left.sign * x := hxm.2
  have hXpos : ∀ᶠ n in atTop, 0 < Side.left.sign * X n :=
    (hX.const_mul _).eventually_const_lt hx
  obtain ⟨hBw, hBt⟩ := hBF.moving
  obtain ⟨M2, hM2⟩ := eventually_atTop.1 (hXpos.and hBw)
  refine ⟨M1 + M2, ?_⟩
  have hsh : Tendsto (fun n : ℕ => n + (M1 + M2)) atTop atTop := tendsto_add_atTop_nat _
  have hk0 : 0 < k := hk.1
  have hok : ∀ w : Word, PassWordOK k .left w → ¬w.ready →
      (w.sites .left ∩ Side.left.ray).Nonempty →
      PassWordOK k .left (root k w (connectX .left w)) := by
    intro w hw hr hE
    rw [N7_3Pocket.root_eq hw.1]
    exact (connect_ok hk hw hr hE).1
  have hrootp : PassWordOK k .left (root k p.2.1 x) := hok _ hgood hn hne
  have hrootq : ∀ n, PassWordOK k .left (root k (q n).2.1 (X n)) := fun n =>
    hok _ (goods n) (hqn n) (hne' n)
  have hrootu : ∀ n, PassWordOK k .left (root k (u n) (X n)) := by
    intro n
    have hne'' : ((u n).sites .left ∩ Side.left.ray).Nonempty := by
      have : (u n).sites .left = (q n).2.1.sites .left := by
        unfold Word.sites
        change {x | ∃ b, (x,b) ∈ (u n).left} = {x | ∃ b, (x,b) ∈ (q n).2.1.left}
        rw [huq n]
      rw [this]; exact hne' n
    have := hok _ (hug n) (hur n) hne''
    rwa [huX n] at this
  have hraw : ∀ (v v' : Word) (B' : Marks) (y : ℝ), v.ordered → v'.ordered →
      v'.left = v.left → 0 < Side.left.sign * y → PassWordOK k .left (root k v y) →
      PassWordOK k .left (root k v' y) → (⟨[], B'⟩ : Word).ordered →
      (∀ F : ℝ → ℝ, (B'.map fun m => m.2 * F m.1).sum =
        ((behind v .left y).map fun m => m.2 * F m.1).sum) →
      (∀ m ∈ behind v .left y, ∃ m' ∈ B', m'.1 = m.1) →
      Merged ⟨(root k v' y).left, B'⟩ (root k v y) ∧
        (root k v' y).left = (root k v y).left ∧
        PassWordOK k .left ⟨(root k v' y).left, B'⟩ := by
    intro v v' B' y hv hv' e hy hc hc' hB' hs hm
    have ha : (root k v' y).left = (root k v y).left := root_ahead_congr hv hv' k .left e hy
    have h := merged_listed hk0 hv hy e hc.1 hc'.1 hB' hv' hs hm
    refine ⟨h, ha, h.fine, fun r hr => ?_⟩
    rw [h.cum_eq]
    exact hc.2 r hr
  have hwalk : ∀ c : CodedCursor, (c.2.1.sites .left ∩ Side.left.ray).Nonempty →
      afterWalk k .left c = (compCode (c.1, translateCode (connectX .left c.2.1)),
        root k c.2.1 (connectX .left c.2.1), false,
        c.2.2.2.join (mapCurve c.1
          (Curve.ofRaw (rawLine (connectX .left c.2.1))))) := by
    intro c hc
    unfold afterWalk
    rw [if_neg hc.ne_empty]
  have hp := hraw p.2.1 p.2.1 B x hgood.1 hgood.1 rfl hx hrootp hrootp hBo hBs hBm
  have hq : ∀ n, _ := fun n =>
    hraw (q (n + (M1 + M2))).2.1 (u (n + (M1 + M2))) (Bq (n + (M1 + M2))) (X (n + (M1 + M2)))
      (goods _).1 (hug _).1 (huq _) (hM2 _ (by omega)).1 (hrootq _) (hrootu _) (hBqo _)
      (hBqs _) (hBqm _)
  refine ⟨((afterWalk k .left p).1, ⟨(root k p.2.1 x).left, B⟩, (afterWalk k .left p).2.2),
    fun n => ((afterWalk k .left (q (n + (M1 + M2)))).1,
      ⟨(root k (u (n + (M1 + M2))) (X (n + (M1 + M2)))).left, Bq (n + (M1 + M2))⟩,
      (afterWalk k .left (q (n + (M1 + M2)))).2.2), ?_, ?_, fun n => ?_⟩
  rotate_left
  · have e : (afterWalk k .left p).2.1 = root k p.2.1 x := by rw [hwalk p hne]
    refine ⟨?_, ?_, rfl⟩
    · change Merged _ (afterWalk k .left p).2.1
      rw [e]
      exact hp.1
    · change _ = (afterWalk k .left p).2.1.atSide .left
      rw [e]
      exact hp.2.1
  · have e : (afterWalk k .left (q (n + (M1 + M2)))).2.1 =
        root k (q (n + (M1 + M2))).2.1 (X (n + (M1 + M2))) := by rw [hwalk _ (hne' _)]
    refine ⟨?_, ?_, rfl⟩
    · change Merged _ (afterWalk k .left (q (n + (M1 + M2)))).2.1
      rw [e]
      exact (hq n).1
    · change _ = (afterWalk k .left (q (n + (M1 + M2)))).2.1.atSide .left
      rw [e]
      exact (hq n).2.1
  -- the relation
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
  have hfst : ∀ c : CodedCursor, (c.2.1.sites .left ∩ Side.left.ray).Nonempty →
      (afterWalk k .left c).1 = compCode (c.1, translateCode (connectX .left c.2.1)) ∧
      (afterWalk k .left c).2.2 = (false, c.2.2.2.join (mapCurve c.1
          (Curve.ofRaw (rawLine (connectX .left c.2.1))))) := by
    intro c hc
    rw [hwalk c hc]
    exact ⟨rfl, rfl⟩
  have htipw : ∀ (c : CodedCursor) (w : Word), AtTip c → (c.2.1.sites .left ∩ Side.left.ray).Nonempty →
      AtTip ((afterWalk k .left c).1, w, (afterWalk k .left c).2.2) := by
    intro c w hc hE
    rw [(hfst c hE).1, (hfst c hE).2]
    exact htip c _ w hc
  refine
    { live := congrArg Prod.fst (hfst p hne).2
      lives := fun n => congrArg Prod.fst (hfst _ (hne' _)).2
      tip := htipw p _ h0.tip hne
      tips := fun n => htipw _ _ (h0.tips _) (hne' _)
      good := hp.2.2
      goods := fun n => (hq n).2.2
      moving := ?_
      charts := ?_
      pasts := ?_ }
  · have hcur : ∀ d : Side, d = .left ∨ d = .right := fun d => by cases d <;> simp
    have hahead : ∀ n, (root k (u (n + (M1 + M2))) (X (n + (M1 + M2)))).left =
        (root k (u (n + M2 + M1)) (connectX .left (u (n + M2 + M1)))).left := by
      intro n
      rw [huX, show n + M2 + M1 = n + (M1 + M2) by omega]
    have hsub : Tendsto (fun n : ℕ => n + M2) atTop atTop := tendsto_add_atTop_nat _
    refine ⟨fun n d => ?_, fun n d i => ?_, fun d i => ?_, fun i j hi hij n => ?_⟩
    · rcases hcur d with hd | hd <;> subst d
      · change (root k (u (n + (M1 + M2))) (X (n + (M1 + M2)))).left.map Prod.snd =
          (root k p.2.1 x).left.map Prod.snd
        rw [hahead]
        exact hM1.1 (n + M2) .left
      · exact (hM2 (n + (M1 + M2)) (by omega)).2.1
    · rcases hcur d with hd | hd <;> subst d
      · change ((root k p.2.1 x).left.getD i (0, 0)).1 = 0 ↔
          ((root k (u (n + (M1 + M2))) (X (n + (M1 + M2)))).left.getD i (0, 0)).1 = 0
        rw [hahead]
        exact hM1.2.1 (n + M2) .left i
      · exact (hM2 (n + (M1 + M2)) (by omega)).2.2 i
    · rcases hcur d with hd | hd <;> subst d
      · change Tendsto (fun n => ((root k (u (n + (M1 + M2))) (X (n + (M1 + M2)))).left.getD i
            (0, 0)).1) atTop (𝓝 ((root k p.2.1 x).left.getD i (0, 0)).1)
        simp only [hahead]
        exact (hM1.2.2.1 .left i).comp hsub
      · exact (hBt i).comp hsh
    · have e1 : ∀ i, N8_2PassPrem.pos ⟨(root k (u (n + (M1 + M2))) (X (n + (M1 + M2)))).left,
            Bq (n + (M1 + M2))⟩ .left i =
          N8_2PassPrem.pos (root k (u (n + M2 + M1))
            (connectX .left (u (n + M2 + M1)))) .left i := fun i => by
        unfold N8_2PassPrem.pos
        change ((root k (u (n + (M1 + M2))) (X (n + (M1 + M2)))).left.getD i (0, 0)).1 = _
        rw [hahead]
        rfl
      change N8_2PassPrem.pos ⟨_, _⟩ .left i = N8_2PassPrem.pos ⟨_, _⟩ .left j
      rw [e1, e1]
      change N8_2PassPrem.pos (root k p.2.1 x) .left i ≠ 0 at hi
      change N8_2PassPrem.pos (root k p.2.1 x) .left i =
        N8_2PassPrem.pos (root k p.2.1 x) .left j at hij
      exact hM1.2.2.2 .left i j hi hij (n + M2)
  · have := CodeCompLimit H.charts hA.1 (translateCode_maps x)
      (fun n => translateCode_maps (y n))
    change Tendsto (fun n => (afterWalk k .left (q (n + (M1 + M2)))).1) atTop
      (𝓝 (afterWalk k .left p).1)
    rw [(hfst p hne).1]
    exact this.congr fun n => ((hfst _ (hne' _)).1).symm
  · have := PieceLimit H hA.2.1 (hline x).1 (fun n => (hline (y n)).1) (hline x).2.1
      (fun n => (hline (y n)).2.1)
    change Tendsto (fun n => (afterWalk k .left (q (n + (M1 + M2)))).2.2.2) atTop
      (𝓝 (afterWalk k .left p).2.2.2)
    rw [(hfst p hne).2]
    exact this.congr fun n => (congrArg Prod.snd (hfst _ (hne' _)).2).symm

end IGBlueprint.Lib.N8_4
