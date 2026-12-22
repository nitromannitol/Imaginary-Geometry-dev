import IGBlueprint.Lib.N8_4FirstWords
import IGBlueprint.Lib.N8_4PassEnd
import IGBlueprint.Lib.N37_3ME

/-! 8.4: the pass values along a sequence of small first stages. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_4
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem N8_1StageAlign
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont N42_1RootCode
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
local instance : CompactSpace N42_1ChartRead.K :=
  isCompact_iff_compactSpace.1 isClosed_closure.isCompact

/-- A small curve which starts at zero is close to the constant curve. -/
theorem small_path {c : Stage} (hg : c.generated) (hfin : c.life < ⊤) (hW0 : c.W 0 = 0)
    (hstart : c.η 0 = 0) {ε : ℝ} (hε : 0 < ε)
    (hsmall : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ c.life → ‖c.η t‖ < ε) :
    c.path = Curve.ofRaw (PathMeasurable.raw c) ∧
      dist (PathMeasurable.raw c) (ContinuousMap.const _ (pt 0)) ≤ 2 * ε := by
  have hgood := PathMeasurable.good_of_generated hg
  refine ⟨PathMeasurable.path_eq_raw hgood, ?_⟩
  rw [ContinuousMap.dist_le (by positivity)]
  intro u
  have hall : ∀ t : ℝ≥0, ‖c.η t‖ < ε := by
    intro t
    by_cases ht : (t : ℝ≥0∞) ≤ c.life
    · exact hsmall t ht
    · have hlt := not_le.1 ht
      rw [hg.2.2.1 t hlt.le]
      exact hsmall _ (by rw [ENNReal.coe_toNNReal hfin.ne])
  have key : ∀ t : ℝ≥0, dist (pt (c.η t)) (pt 0) ≤ 2 * ε := by
    intro t
    refine (N37_3.dist_pt_le _ _).trans ?_
    rw [sub_zero]
    exact mul_le_mul_of_nonneg_left (hall t).le zero_le_two
  rw [PathMeasurable.raw_apply, if_pos hgood, ContinuousMap.const_apply]
  unfold Stage.fromTime
  split_ifs with h
  · exact key _
  · unfold Stage.endPoint
    rw [if_neg hfin.ne]
    exact key _

theorem const_eq_ofRaw (z : Sph) :
    Curve.const z = Curve.ofRaw (ContinuousMap.const _ z) := by
  unfold Curve.const Curve.ofFun
  congr 1
  refine ContinuousMap.ext fun u => ?_
  exact Classical.epsilon_spec (p := fun q : RawCurve => ∀ u, q u = z)
    ⟨ContinuousMap.const _ z, fun _ => rfl⟩ u

private theorem compCode_idCode' {E : Chart8} (hE : ∀ z, E z ∈ closure half) :
    compCode (idCode, E) = E := by
  refine ContinuousMap.ext fun z => ?_
  rw [N42_1RecordOperations.compCode_eq hE]
  rfl

private theorem mapCurve_idCode' {c : Curve} (hc : c.trace ⊆ closure half) :
    mapCurve idCode c = c := by
  rw [N42_1RecordOperations.mapCurve_eq (f := id) continuousOn_id (fun _ => rfl) hc]
  exact N7_3Base.curve_map_id c

private theorem cum0_tail {l : Marks} (h : ∀ m ∈ l, m.1 ≠ 0) :
    (l.map fun m => m.2 * (if |m.1| ≤ (0 : ℝ) then (1 : ℝ) else 0)).sum = 0 := by
  refine List.sum_eq_zero fun z hz => ?_
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hz
  rw [if_neg (not_le.2 (abs_pos.2 (h m hm))), mul_zero]

private theorem not_ready_tip {b av δ : ℝ} {l : Marks} (hb : b < 0) (hl : ∀ m ∈ l, m.1 ≠ 0)
    (ho : (⟨(0, -2 - b) :: (0, 2 * b) :: l, [(δ, av)]⟩ : Word).ordered) :
    ¬(⟨(0, -2 - b) :: (0, 2 * b) :: l, [(δ, av)]⟩ : Word).ready := by
  rw [← N42_1EventRead.ready_eq ho]
  rintro ⟨h, -⟩
  have e : (⟨(0, -2 - b) :: (0, 2 * b) :: l, [(δ, av)]⟩ : Word).cum .left 0 = -2 + b := by
    rw [cum_left]
    show (∑ i : Fin ((0, -2 - b) :: (0, 2 * b) :: l).length,
      (((0, -2 - b) :: (0, 2 * b) :: l).get i).2 *
        (if |(((0, -2 - b) :: (0, 2 * b) :: l).get i).1| ≤ (0 : ℝ) then (1 : ℝ) else 0)) = _
    rw [sum_marks ((0, -2 - b) :: (0, 2 * b) :: l)
      (fun x => if |x| ≤ (0 : ℝ) then (1 : ℝ) else 0)]
    simp only [List.map_cons, List.sum_cons, cum0_tail hl, abs_zero, le_refl, if_true]
    ring
  rw [e] at h
  linarith

private theorem tracks_const (m : ℝ × ℝ) : Tracks (m, fun _ => m) :=
  ⟨tendsto_const_nhds, Eventually.of_forall fun _ => ⟨rfl, Iff.rfl⟩⟩

set_option maxHeartbeats 1000000 in
/-- Along a sequence of small first stages the pass values tend to the value of the wall which
opens at the bottom. -/
theorem first_seq {k : ℝ} (hk : ordinary k) {w : Wall} (hw : w.valid) (hb : w.bottom < 0)
    (hne : w.steps ≠ []) {a : ℕ → ℝ} (ha : ∀ n, 0 < a n ∧ ∀ i, a n < w.pos i)
    (ha0 : Tendsto a atTop (𝓝 0)) {c : ℕ → Stage} {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hgap : ∀ n, (∀ i, a n + 29 * ε n < w.pos i) ∧
      ∀ i j, i < j → w.pos i + 29 * ε n < w.pos j)
    (hc : ∀ n, FireOK k .left (passWord k .left (w.changeBottom (a n))) (c n))
    (hlife : ∀ n, 0 < (c n).life) (hfin : ∀ n, (c n).life < ⊤)
    (hsmall : ∀ n, ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ (c n).life → ‖(c n).η t‖ < ε n)
    (hsrc : ∀ n, Source8 k .left (w.changeBottom (a n))
      (start8 (passWord k .left (w.changeBottom (a n)))) (c n))
    (hreal : ∀ n, Realized k .left (w.changeBottom (a n))
      (afterFire (start8 (passWord k .left (w.changeBottom (a n)))) (c n)))
    (g : ℕ → Curve → ℝ) (f : Curve → ℝ) (hf : Measurable f) (hg : ∀ n, Measurable (g n))
    {C : ℝ} (hC : 0 ≤ C) (hfb : ∀ x, |f x| ≤ C) (hgb : ∀ n x, |g n x| ≤ C)
    (Hend : EndLimit .left w (fun n => w.changeBottom (a n)) g f) :
    Tendsto (fun n => passValue k .left (w.steps.length + 1) (arcTest (g n))
        (afterFire (start8 (passWord k .left (w.changeBottom (a n)))) (c n))) atTop
      (𝓝 (passValue k .left (w.steps.length + 1) (arcTest f) (start8 (passWord k .left w)))) := by
  set V : ℕ → Word := fun n => passWord k .left (w.changeBottom (a n)) with hVdef
  set T : ℕ → ℝ≥0 := fun n => (c n).life.toNNReal with hTdef
  set q : ℕ → CodedCursor := fun n => afterFire (start8 (V n)) (c n) with hqdef
  set qw : ℕ → Word := fun n => (c n).reword (V n) (T n) with hqwdef
  have hVv : ∀ n, (w.changeBottom (a n)).valid := fun n => changeBottom_valid hw (ha n).1 (ha n).2
  have hVok : ∀ n, PassWordOK k .left (V n) := fun n => passWord_ok hk .left (hVv n)
  have hT : ∀ n, (c n).life = (T n : ℝ≥0∞) := fun n => (ENNReal.coe_toNNReal (hfin n).ne).symm
  have hT0 : ∀ n, 0 < T n := by
    intro n
    have := hlife n
    rw [hT n] at this
    exact_mod_cast this
  have hwf := fun n => (hc n).2.2.2.2.2.2.1 (T n) (hT n).symm
  have hZ := fun n => ZCodeTip (hc n) (hfin n).ne
  have hstart : ∀ n, (c n).path.start = pt 0 := fun n => by
    rw [N4_3Start.path_start (hc n).1]
    simp [realPt]
  have hη0 : ∀ n, (c n).η 0 = 0 := by
    intro n
    exact (hc n).1.1.1
  have hsp := fun n => small_path (hc n).1 (hfin n) (hc n).2.2.1 (hη0 n) (hε n) (hsmall n)
  have hpath : Tendsto (fun n => (c n).path) atTop (𝓝 (Curve.const (pt 0))) := by
    have h1 : Tendsto (fun n => PathMeasurable.raw (c n)) atTop
        (𝓝 (ContinuousMap.const _ (pt 0))) := by
      refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
        (fun n => (hsp n).2) ?_)
      simpa using hε0.const_mul 2
    rw [const_eq_ofRaw]
    exact ((CurveBorel.continuous_ofRaw.tendsto _).comp h1).congr fun n => (hsp n).1.symm
  have hcl : ∀ n, (c n).path.trace ⊆ closure half := fun n => path_in_closure_half (hc n).1
  have hq : ∀ n, q n = (zCode (c n), qw n, false, (c n).path) := by
    intro n
    show afterFire (start8 (V n)) (c n) = _
    unfold afterFire start8
    have e : Curve.ofRaw (PathMeasurable.raw (c n)) = (c n).path := (hsp n).1.symm
    simp only [if_neg (hfin n).ne, e, mapCurve_idCode' (hcl n),
      N7_3Geometry.const_join_eq (hstart n)]
    rw [N42_1WordReads.rewordC_eq (hc n).2.2.2.2.2.2.2.2]
    exact Prod.ext (compCode_idCode' (hZ n).2.1) rfl
  have hcharts : Tendsto (fun n => zCode (c n)) atTop (𝓝 idCode) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (g := fun n => 320 * ε n) (fun n => ?_) (by simpa using hε0.const_mul 320))
    have := hε n
    rw [ContinuousMap.dist_le (by positivity)]
    intro z
    exact small_chartCode (hc n).1 (hc n).2.1 (hc n).2.2.1 (hT0 n) (hT n) (hε n) (hsmall n) z
  -- the words
  have hform := fun n => small_form hk hw (ha n).1 (ha n).2 (hc n) (hT0 n) (hT n) (hε n)
    (hsmall n) (hgap n).1 (hgap n).2
  choose l δ hqw hlsnd hlclose hδ0 hδ1 using hform
  have hqwl : ∀ n, qw n = ⟨(0, -2 - w.bottom) :: (0, 2 * w.bottom) :: l n, [(δ n, avoid k)]⟩ :=
    hqw
  have hqwok : ∀ n, PassWordOK k .left (qw n) := fun n => (hwf n).1
  have hpos : ∀ i, 0 < w.pos i := hw.2
  have hfarlen : (farOf w).length = w.steps.length := by simp [farOf]
  have hlen : ∀ n, (l n).length = w.steps.length := by
    intro n
    have := congrArg List.length (hlsnd n)
    simpa [farOf] using this
  have hfar : ∀ i : Fin w.steps.length, (farOf w).getD i.1 (0, 0) = (-w.pos i, w.diff i) := by
    intro i
    have hi : i.1 < (farOf w).length := by rw [hfarlen]; exact i.2
    rw [List.getD_eq_getElem _ _ hi]
    simp [farOf, Wall.pos, Wall.diff]
  have hlp : ∀ n (i : Fin w.steps.length), |((l n).getD i.1 (0, 0)).1 + w.pos i| ≤ 14 * ε n := by
    intro n i
    have h := hlclose n i.1
    rw [hfar i] at h
    simpa using h
  have hlneg : ∀ n (i : Fin w.steps.length), ((l n).getD i.1 (0, 0)).1 < 0 := by
    intro n i
    have h := (abs_le.1 (hlp n i)).2
    have := (hgap n).1 i
    have := (ha n).1
    have := hε n
    linarith
  have hlmem : ∀ n, ∀ m ∈ l n, ∃ i : Fin w.steps.length, m = (l n).getD i.1 (0, 0) := by
    intro n m hm
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hm
    exact ⟨⟨j, hlen n ▸ hj⟩, (List.getD_eq_getElem _ _ hj).symm⟩
  have hfarmem : ∀ m ∈ farOf w, ∃ i : Fin w.steps.length, m = (-w.pos i, w.diff i) := by
    intro m hm
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hm
    refine ⟨⟨j, hfarlen ▸ hj⟩, ?_⟩
    rw [← hfar, List.getD_eq_getElem]
  have hfarne : farOf w ≠ [] := by simpa [farOf] using hne
  have hlne : ∀ n, l n ≠ [] := by
    intro n h
    have := hlen n
    rw [h] at this
    exact hne (List.length_eq_zero_iff.1 this.symm)
  have hn0 : 0 < w.steps.length := List.length_pos_iff.2 hne
  set i0 : Fin w.steps.length := ⟨0, hn0⟩ with hi0
  set x0 : ℝ := -w.pos i0 with hx0def
  set x : ℕ → ℝ := fun n => ((l n).getD 0 (0, 0)).1 with hxdef
  have hfhead : ((farOf w).head hfarne).1 = x0 := by
    rw [List.head_eq_getElem, ← List.getD_eq_getElem (farOf w) (0, 0), hfar i0]
  have hlhead : ∀ n, ((l n).head (hlne n)).1 = x n := by
    intro n
    rw [List.head_eq_getElem, ← List.getD_eq_getElem (l n) (0, 0)]
  have hfarle : ∀ m ∈ farOf w, m.1 < 0 ∧ m.1 ≤ x0 := by
    intro m hm
    obtain ⟨i, rfl⟩ := hfarmem m hm
    refine ⟨neg_neg_of_pos (hpos i), neg_le_neg ?_⟩
    exact hw.1.monotone (show i0 ≤ i from Fin.mk_le_mk.2 (Nat.zero_le _))
  have hlle : ∀ n, ∀ m ∈ l n, m.1 < 0 ∧ m.1 ≤ x n := by
    intro n m hm
    obtain ⟨i, rfl⟩ := hlmem n m hm
    refine ⟨hlneg n i, ?_⟩
    rcases eq_or_lt_of_le (show i0 ≤ i from Fin.mk_le_mk.2 (Nat.zero_le _)) with h | h
    · rw [← h]
    · have h1 := (abs_le.1 (hlp n i)).2
      have h2 : -(14 * ε n) ≤ x n + w.pos i0 := (abs_le.1 (hlp n i0)).1
      have h3 := (hgap n).2 i0 i h
      have := hε n
      linarith
  have hxneg : ∀ n, x n < 0 := fun n => hlneg n i0
  have hx0neg : x0 < 0 := neg_neg_of_pos (hpos i0)
  have hxlim : Tendsto x atTop (𝓝 x0) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (g := fun n => 14 * ε n) (fun n => ?_) (by simpa using hε0.const_mul 14))
    rw [Real.dist_eq, hx0def, sub_neg_eq_add]
    exact hlp n i0
  have hδlim : Tendsto δ atTop (𝓝 0) :=
    squeeze_zero hδ0 hδ1 (by simpa using hε0.const_mul 14)
  -- the word with the new bottom step at the tip
  set W : Word := passWord k .left w with hWdef
  set Wt : Word := tildeWord k w with hWtdef
  have hWok : PassWordOK k .left W := passWord_ok hk .left hw
  have hWtok : PassWordOK k .left Wt := tildeWord_ok hk hw
  have hmer : Merged Wt W := merged_tilde hk hw
  have hWtne : ∀ m ∈ farOf w, m.1 ≠ 0 := fun m hm => ne_of_lt (hfarle m hm).1
  have hWtnr : ¬Wt.ready := not_ready_tip hb hWtne hWtok.1
  have hqwnr : ∀ n, ¬(qw n).ready := by
    intro n
    have h := (hqwok n).1
    rw [hqwl n] at h ⊢
    exact not_ready_tip hb (fun m hm => ne_of_lt (hlle n m hm).1) h
  have hWtc := connect_far (r0 := -2 - w.bottom) (r1 := 2 * w.bottom) (R := [(0, avoid k)])
    hfarne (fun m hm => (hfarle m hm).1)
    (fun m hm => le_of_le_of_eq (hfarle m hm).2 hfhead.symm)
  have hWtne' : (Wt.sites .left ∩ Side.left.ray).Nonempty := hWtc.1
  have hWtx : connectX .left Wt = x0 := hWtc.2.trans hfhead
  have hqc := fun n => connect_far (r0 := -2 - w.bottom) (r1 := 2 * w.bottom)
    (R := [(δ n, avoid k)]) (hlne n) (fun m hm => (hlle n m hm).1)
    (fun m hm => le_of_le_of_eq (hlle n m hm).2 (hlhead n).symm)
  have hqne : ∀ n, ((qw n).sites .left ∩ Side.left.ray).Nonempty := fun n => by
    rw [hqwl n]; exact (hqc n).1
  have hqx : ∀ n, connectX .left (qw n) = x n := fun n => by
    rw [hqwl n]; exact (hqc n).2.trans (hlhead n)
  have hsites : Wt.sites .left = W.sites .left := by
    have e : W = ⟨(0, -2 + w.bottom) :: farOf w, [(0, avoid k)]⟩ := passWord_left k hw
    ext z
    change (∃ r, (z, r) ∈ (0, -2 - w.bottom) :: (0, 2 * w.bottom) :: farOf w) ↔
      ∃ r, (z, r) ∈ W.left
    rw [e]
    simp only [List.mem_cons, Prod.mk.injEq]
    constructor
    · rintro ⟨r, ⟨h, -⟩ | ⟨h, -⟩ | h⟩
      · exact ⟨_, Or.inl ⟨h, rfl⟩⟩
      · exact ⟨_, Or.inl ⟨h, rfl⟩⟩
      · exact ⟨r, Or.inr h⟩
    · rintro ⟨r, ⟨h, -⟩ | h⟩
      · exact ⟨_, Or.inl ⟨h, rfl⟩⟩
      · exact ⟨r, Or.inr (Or.inr h)⟩
  -- the cursors
  set p : CodedCursor := (idCode, Wt, false, Curve.const (pt 0)) with hpdef
  have hWne : (W.sites .left ∩ Side.left.ray).Nonempty := hsites ▸ hWtne'
  have hWx : connectX .left W = x0 := by
    rw [← hWtx]
    unfold N7_3Geometry.connectX
    rw [hsites]
  have hsame : afterWalk k .left p = afterWalk k .left (start8 W) := by
    have hr : ∀ y, root k Wt y = root k W y := fun y => hmer.root_eq k y
    unfold afterWalk start8
    simp only [hpdef]
    rw [if_neg (Set.nonempty_iff_ne_empty.1 hWtne'), if_neg (Set.nonempty_iff_ne_empty.1 hWne),
      hWtx, hWx, hr]
  have hWnr : ¬W.ready := fun h => hWtnr (hmer.ready_iff.2 h)
  set u : ℕ → Word := fun n => sideJoin .left (qw n) Wt with hudef
  have hul : ∀ n, u n = ⟨(0, -2 - w.bottom) :: (0, 2 * w.bottom) :: l n, [(0, avoid k)]⟩ := by
    intro n
    show (⟨(qw n).left, Wt.right⟩ : Word) = _
    rw [hqwl n]
    rfl
  have huok : ∀ n, PassWordOK k .left (u n) := fun n => sideJoin_ok (hqwok n) hWtok
  have hunr : ∀ n, ¬(u n).ready := by
    intro n
    have h := (huok n).1
    rw [hul n] at h ⊢
    exact not_ready_tip hb (fun m hm => ne_of_lt (hlle n m hm).1) h
  have hmove : PassMoving Wt u := by
    have hposW : ∀ i, pos Wt .left (i + 2) = ((farOf w).getD i (0, 0)).1 := fun i => rfl
    have hposu : ∀ n i, pos (u n) .left (i + 2) = ((l n).getD i (0, 0)).1 := by
      intro n i
      rw [hul n]
      rfl
    have hR : ∀ n i, pos (u n) .right i = pos Wt .right i := by
      intro n i
      rw [hul n]
      rfl
    have h01 : ∀ n i, i < 2 → pos Wt .left i = 0 ∧ pos (u n) .left i = 0 := by
      intro n i hi
      rw [hul n]
      interval_cases i <;> exact ⟨rfl, rfl⟩
    have hout : ∀ i, w.steps.length ≤ i → ((farOf w).getD i (0, 0)).1 = 0 ∧
        ∀ n, ((l n).getD i (0, 0)).1 = 0 := by
      intro i hi
      refine ⟨?_, fun n => ?_⟩
      · rw [List.getD_eq_default _ _ (hfarlen ▸ hi)]
      · rw [List.getD_eq_default _ _ ((hlen n).symm ▸ hi)]
    have hin : ∀ i (hi : i < w.steps.length), ((farOf w).getD i (0, 0)).1 = -w.pos ⟨i, hi⟩ :=
      fun i hi => congrArg Prod.fst (hfar ⟨i, hi⟩)
    refine ⟨fun n s => ?_, fun n s i => ?_, fun s i => ?_, fun s i j hi hij n => ?_⟩
    · rw [hul n]
      cases s
      · show (-2 - w.bottom) :: (2 * w.bottom) :: (l n).map Prod.snd =
          (-2 - w.bottom) :: (2 * w.bottom) :: (farOf w).map Prod.snd
        rw [hlsnd n]
      · rfl
    · cases s
      · by_cases hi : i < 2
        · simp [h01 n i hi]
        · obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
          rw [hposW, hposu]
          by_cases hj : j < w.steps.length
          · rw [hin j hj]
            exact iff_of_false (neg_ne_zero.2 (hpos _).ne') (hlneg n ⟨j, hj⟩).ne
          · obtain ⟨h1, h2⟩ := hout j (not_lt.1 hj)
            exact iff_of_true h1 (h2 n)
      · rw [hR]
    · cases s
      · by_cases hi : i < 2
        · rw [(h01 0 i hi).1]
          exact tendsto_const_nhds.congr fun n => (h01 n i hi).2.symm
        · obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
          simp only [hposu]
          rw [hposW]
          refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
            (g := fun n => 14 * ε n) (fun n => ?_) (by simpa using hε0.const_mul 14))
          exact hlclose n j
      · simp only [hR]
        exact tendsto_const_nhds
    · cases s
      · have hi2 : ¬i < 2 := fun h => hi (h01 0 i h).1
        have hj2 : ¬j < 2 := fun h => hi (hij.trans (h01 0 j h).1)
        obtain ⟨i', rfl⟩ : ∃ t, i = t + 2 := ⟨i - 2, by omega⟩
        obtain ⟨j', rfl⟩ : ∃ t, j = t + 2 := ⟨j - 2, by omega⟩
        rw [hposW] at hi hij
        rw [hposW] at hij
        have hi' : i' < w.steps.length := by
          by_contra h
          exact hi (hout i' (not_lt.1 h)).1
        have hj' : j' < w.steps.length := by
          by_contra h
          exact hi (hij.trans (hout j' (not_lt.1 h)).1)
        rw [hin i' hi', hin j' hj'] at hij
        have := hw.1.injective (neg_injective hij)
        rw [Fin.mk.injEq] at this
        rw [this]
      · refine absurd ?_ hi
        cases i <;> rfl
  -- the marks left behind
  set B : Marks := behindFar w.bottom (avoid k) x0 0 with hBdef
  set Bq : ℕ → Marks := fun n => behindFar w.bottom (avoid k) (x n) (δ n) with hBqdef
  have hBf := behind_far (b := w.bottom) (av := avoid k) (δ := 0) (l := farOf w) hx0neg le_rfl
    hfarle
  have hBqf := fun n => behind_far (b := w.bottom) (av := avoid k) (δ := δ n) (l := l n) (hxneg n)
    (hδ0 n) (hlle n)
  have hBF : MarksFollow B Bq := by
    refine MarksFollow.cons (a := (0, -w.bottom)) (b := fun _ => (0, -w.bottom)) (tracks_const _)
      (MarksFollow.cons (a := (-x0, w.bottom)) (b := fun n => (-x n, w.bottom)) ?_
        (MarksFollow.cons (a := (0 - x0, avoid k)) (b := fun n => (δ n - x n, avoid k)) ?_
          MarksFollow.nil))
    · refine ⟨hxlim.neg, Eventually.of_forall fun n => ⟨rfl, ?_⟩⟩
      exact iff_of_false (neg_ne_zero.2 (hxneg n).ne) (neg_ne_zero.2 hx0neg.ne)
    · refine ⟨hδlim.sub hxlim, Eventually.of_forall fun n => ⟨rfl, ?_⟩⟩
      refine iff_of_false (ne_of_gt ?_) (ne_of_gt ?_)
      · have := hδ0 n
        have := hxneg n
        show 0 < δ n - x n
        linarith
      · show 0 < 0 - x0
        linarith
  have htrav : Travels k .left p (fun n => ((q n).1, p.2.1, (q n).2.2)) := by
    have e : ∀ n, ((q n).1, p.2.1, (q n).2.2) = (zCode (c n), Wt, false, (c n).path) := by
      intro n
      rw [hq n]
    rw [funext e]
    refine ⟨rfl, fun _ => rfl, ?_, fun n => ?_, hWtok, fun _ => hWtok, ?_, hcharts, hpath⟩
    · show (Curve.const (pt 0)).finish = foldChart idCode (pt 0)
      exact (StartTravel (k := k) (s := .left) (w := Wt) (v := fun _ => Wt) hWtok (fun _ => hWtok)
        ⟨fun _ _ => rfl, fun _ _ _ => Iff.rfl, fun _ _ => tendsto_const_nhds,
          fun _ _ _ _ h _ => h⟩).tip
    · exact (hZ n).2.2.1.symm
    · exact ⟨fun _ _ => rfl, fun _ _ _ => Iff.rfl, fun _ _ => tendsto_const_nhds,
        fun _ _ _ _ h _ => h⟩
  have hq1 : ∀ n, (q n).2.1 = qw n := fun n => by rw [hq n]
  have hq3 : ∀ n, (q n).2.2.1 = false := fun n => by rw [hq n]
  have hq4 : ∀ n, (q n).2.2.2 = (c n).path := fun n => by rw [hq n]
  obtain ⟨M, p', q', htr, hpref, hqref⟩ := walk_gen hk (p := p) (q := q) (u := u) (B := B) (Bq := Bq)
    htrav (fun n => hq1 n ▸ hqwok n) hWtnr (fun n => hq1 n ▸ hqwnr n) hWtne'
    (fun n => hq1 n ▸ hqne n) huok hunr hmove
    (fun n => by rw [hq1 n, hul n, hqwl n]) hBF hBf.2.2 (fun n => (hBqf n).2.2)
    (fun F => by
      show _ = ((behind Wt .left (connectX .left Wt)).map _).sum
      rw [hWtx]
      exact hBf.1 F)
    (by
      show ∀ m ∈ behind Wt .left (connectX .left Wt), _
      rw [hWtx]
      exact hBf.2.1)
    (fun n F => by
      rw [hq1 n, hqx n, hqwl n]
      exact (hBqf n).1 F)
    (fun n => by
      rw [hq1 n, hqx n, hqwl n]
      exact (hBqf n).2.1)
  rw [hsame] at hpref
  -- the passes after the walk
  set P : CodedCursor := afterWalk k .left (start8 W) with hPdef
  set Q : ℕ → CodedCursor := fun n => afterWalk k .left (q (n + M)) with hQdef
  have hbegin : Realized k .left w (start8 W) := BeginRealized hk .left hw
  have hrealW : ∀ n, Realized k .left (w.changeBottom (a n)) (q n) := hreal
  have hPreal : Realized k .left w P := WalkRealized hk hWok hbegin hWnr hWne
  have hqok : ∀ n, PassWordOK k .left (q n).2.1 := fun n => hq1 n ▸ hqwok n
  have hQreal : ∀ n, Realized k .left (w.changeBottom (a (n + M))) (Q n) := fun n =>
    WalkRealized hk (hqok _) (hrealW _) (hq1 _ ▸ hqwnr _) (hq1 _ ▸ hqne _)
  have hPgood : PassWordOK k .left P.2.1 := hpref.1.passWordOK (htr.good)
  have hQgood : ∀ n, PassWordOK k .left (Q n).2.1 := fun n =>
    (hqref n).1.passWordOK (htr.goods n)
  -- the cut points
  obtain ⟨B1, hB1, hB1P⟩ := WalkJoin (s := .left) (u := w) (p := start8 W) hk hWok hbegin
  have hB1s : B1.start = pt 0 := by
    have h := hB1P.2.1
    have h1 : (Curve.const (pt 0)).finish = pt 0 := N7_3Base.curve_const_run _ _
    exact h.symm.trans h1
  have hPpast : P.2.2.2 = B1 := hB1.trans (N7_3Geometry.const_join_eq hB1s)
  have hWcum : W.cum .left 0 + 2 = w.bottom := by
    have h := passWord_cum_self k .left hw (le_refl (0 : ℝ))
    have hv : w.val 0 = w.bottom := by
      unfold Wall.val
      rw [Finset.sum_eq_zero, add_zero]
      intro i _
      exact if_neg (not_le.2 (hpos i))
    rw [← hWdef] at h
    rw [h, hv]
    ring
  have hqcum : ∀ n, (q n).2.1.cum .left 0 + 2 = w.bottom := by
    intro n
    rw [hq1 n, hqwl n, cum_left]
    show (∑ i : Fin ((0, -2 - w.bottom) :: (0, 2 * w.bottom) :: l n).length,
      (((0, -2 - w.bottom) :: (0, 2 * w.bottom) :: l n).get i).2 *
        (if |(((0, -2 - w.bottom) :: (0, 2 * w.bottom) :: l n).get i).1| ≤ (0 : ℝ)
          then (1 : ℝ) else 0)) + 2 = _
    rw [sum_marks ((0, -2 - w.bottom) :: (0, 2 * w.bottom) :: l n)
      (fun x => if |x| ≤ (0 : ℝ) then (1 : ℝ) else 0)]
    simp only [List.map_cons, List.sum_cons, cum0_tail (fun m hm => ne_of_lt (hlle n m hm).1),
      abs_zero, le_refl, if_true]
    ring
  have hsync : SyncPre .left w (fun n => w.changeBottom (a (n + M))) P.2.2.2
      (fun n => (Q n).2.2.2) := by
    have hA : Cuts8 .left w B1 (fun _ : Fin 1 => w.bottom) Fin.elim0 := by
      refine ⟨hB1P.1, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
        fun t htt _ _ => ?_⟩
      exact (hB1P.2.2.2 t htt).trans hWcum
    have hD : ∀ n, ∃ D : Curve, (q n).2.2.2 = (Curve.const (pt 0)).join D ∧
        Piece8 .left (w.changeBottom (a n)) (Curve.const (pt 0)) D 0 := fun n =>
      FireJoin (p := start8 (V n)) (hc n) (hsrc n)
    choose D hD hDP using hD
    have hDs : ∀ n, (D n).start = pt 0 := by
      intro n
      have h1 : (Curve.const (pt 0)).finish = pt 0 := N7_3Base.curve_const_run _ _
      exact (hDP n).2.1.symm.trans h1
    have hDc : ∀ n, D n = (c n).path := fun n => by
      rw [← hq4 n, hD n, N7_3Geometry.const_join_eq (hDs n)]
    have hE := fun n => WalkJoin (s := .left) (u := w.changeBottom (a (n + M))) (p := q (n + M))
      hk (hqok _) (hrealW _)
    choose E hE hEP using hE
    have hqD : ∀ n, (q n).2.2.2 = D n := fun n => (hq4 n).trans (hDc n).symm
    refine ⟨0, fun _ => w.bottom, Fin.elim0, fun n => (D (n + M)).finish, fun _ => Fin.elim0,
      ?_, fun n => ?_, rfl, ?_, fun j => j.elim0⟩
    · rw [hPpast]
      exact hA
    · have h0 : Cuts8 .left (w.changeBottom (a (n + M))) (D (n + M)) (fun _ : Fin 1 => (0 : ℝ))
          Fin.elim0 := by
        refine ⟨(hDP _).1, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
          fun t htt _ _ => ?_⟩
        exact (hDP _).2.2.2 t htt
      have h1 : Piece8 .left (w.changeBottom (a (n + M))) (D (n + M)) (E n) w.bottom := by
        have h := hEP n
        rw [hqD (n + M), hqcum (n + M)] at h
        exact h
      have h2 := AppendCuts h0 h1
      have eD : (Q n).2.2.2 = (D (n + M)).join (E n) := by
        rw [← hqD (n + M)]
        exact hE n
      have eL : (Fin.cons (0 : ℝ) (fun _ : Fin 1 => w.bottom) : Fin 2 → ℝ) =
          Fin.snoc (fun _ : Fin 1 => (0 : ℝ)) w.bottom := by
        funext i
        fin_cases i <;> rfl
      have eZ : (Fin.cons (D (n + M)).finish Fin.elim0 : Fin 1 → Sph) =
          Fin.snoc Fin.elim0 (D (n + M)).finish := by
        funext i
        fin_cases i
        rfl
      show Cuts8 .left (w.changeBottom (a (n + M))) (Q n).2.2.2
        (Fin.cons (0 : ℝ) (fun _ : Fin 1 => w.bottom)) (Fin.cons (D (n + M)).finish Fin.elim0)
      rw [eD, eL, eZ]
      exact h2
    · have h : Tendsto (fun n => (c n).path.finish) atTop (𝓝 (pt 0)) := by
        refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
          (g := fun n => 2 * ε n) (fun n => ?_) (by simpa using hε0.const_mul 2))
        rw [(hZ n).2.2.2]
        refine (N37_3.dist_pt_le _ _).trans ?_
        rw [sub_zero]
        exact mul_le_mul_of_nonneg_left
          (hsmall n _ (by rw [ENNReal.coe_toNNReal (hfin n).ne])).le zero_le_two
      exact (h.comp (tendsto_add_atTop_nat M)).congr fun n => by
        show (c (n + M)).path.finish = (D (n + M)).finish
        rw [hDc]
  have hF : Follow k .left w (fun n => w.changeBottom (a (n + M))) P Q :=
    ⟨hPreal, hQreal, hPgood, hQgood, ⟨p', q', htr, hpref, hqref⟩, hsync⟩
  have hcount : sepSiteCount .left P.2.1 < w.steps.length := by
    have hok := connect_ok hk hWok hWnr hWne
    have hP1 : P.2.1 = W.atNewRoot k (connectX .left W) := by
      rw [hPdef]
      unfold afterWalk start8
      rw [if_neg (Set.nonempty_iff_ne_empty.1 hWne)]
      exact N42_1UpdateExact.root_eq hWok.1 k _
    rw [hP1]
    refine lt_of_lt_of_le hok.2 ?_
    have hsub : W.sites .left ∩ Side.left.ray ⊆
        (Finset.univ.image fun i => -w.pos i : Set ℝ) := by
      rw [← hsites]
      rintro z ⟨⟨r, hr⟩, hz⟩
      have hz' : z < 0 := by
        have : 0 < Side.left.sign * z := hz
        simpa [Side.sign] using this
      change (z, r) ∈ (0, -2 - w.bottom) :: (0, 2 * w.bottom) :: farOf w at hr
      rcases List.mem_cons.1 hr with h | hr
      · exact absurd (congrArg Prod.fst h) (ne_of_lt hz')
      rcases List.mem_cons.1 hr with h | hr
      · exact absurd (congrArg Prod.fst h) (ne_of_lt hz')
      obtain ⟨i, hi⟩ := hfarmem _ hr
      rw [Finset.coe_image]
      exact ⟨i, Finset.mem_coe.2 (Finset.mem_univ _), (congrArg Prod.fst hi).symm⟩
    refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]
    exact Finset.card_image_le.trans (by simp)
  have hfm : ∀ h : Curve → ℝ, Measurable h → Measurable (arcTest h) := by
    intro h hh
    unfold arcTest
    exact hh.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hlim := passValue_follow hk .left hw w.steps.length
    (fun n => w.changeBottom (a (n + M))) (fun n => g (n + M)) f (fun n => hVv _) hf
    (fun n => hg _) C hC hfb (fun n => hgb _)
    (endLimit_sub Hend (tendsto_add_atTop_nat M)) P Q hF hcount
  have eW : passValue k .left (w.steps.length + 1) (arcTest f) (start8 W) =
      passValue k .left w.steps.length (arcTest f) P :=
    WalkValue hk hWok rfl hWnr _ (hfm f hf) hC (fun _ => hfb _)
  have eq : ∀ n, passValue k .left (w.steps.length + 1) (arcTest (g n)) (q n) =
      passValue k .left w.steps.length (arcTest (g n)) (afterWalk k .left (q n)) := fun n =>
    WalkValue hk (hqok n) (hq3 n) (hq1 n ▸ hqwnr n) _ (hfm _ (hg n)) hC (fun _ => hgb _ _)
  rw [eW, ← tendsto_add_atTop_iff_nat M]
  exact hlim.congr fun n => (eq (n + M)).symm

set_option maxHeartbeats 1000000 in
/-- The same limit for a wall without jumps: both passes then end after one walk along the ray. -/
theorem first_ray {k : ℝ} (hk : ordinary k) {w : Wall} (hw : w.valid) (hb : w.bottom < 0)
    (hne : w.steps = []) {a : ℕ → ℝ} (ha : ∀ n, 0 < a n ∧ ∀ i, a n < w.pos i)
    {c : ℕ → Stage} {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hε0 : Tendsto ε atTop (𝓝 0))
    (hc : ∀ n, FireOK k .left (passWord k .left (w.changeBottom (a n))) (c n))
    (hlife : ∀ n, 0 < (c n).life) (hfin : ∀ n, (c n).life < ⊤)
    (hsmall : ∀ n, ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ (c n).life → ‖(c n).η t‖ < ε n)
    (hsrc : ∀ n, Source8 k .left (w.changeBottom (a n))
      (start8 (passWord k .left (w.changeBottom (a n)))) (c n))
    (hreal : ∀ n, Realized k .left (w.changeBottom (a n))
      (afterFire (start8 (passWord k .left (w.changeBottom (a n)))) (c n)))
    (g : ℕ → Curve → ℝ) (f : Curve → ℝ) (hf : Measurable f) (hg : ∀ n, Measurable (g n))
    {C : ℝ} (hC : 0 ≤ C) (hfb : ∀ x, |f x| ≤ C) (hgb : ∀ n x, |g n x| ≤ C)
    (Hend : EndLimit .left w (fun n => w.changeBottom (a n)) g f) :
    Tendsto (fun n => passValue k .left (w.steps.length + 1) (arcTest (g n))
        (afterFire (start8 (passWord k .left (w.changeBottom (a n)))) (c n))) atTop
      (𝓝 (passValue k .left (w.steps.length + 1) (arcTest f) (start8 (passWord k .left w)))) := by
  set V : ℕ → Word := fun n => passWord k .left (w.changeBottom (a n)) with hVdef
  set T : ℕ → ℝ≥0 := fun n => (c n).life.toNNReal with hTdef
  set q : ℕ → CodedCursor := fun n => afterFire (start8 (V n)) (c n) with hqdef
  set qw : ℕ → Word := fun n => (c n).reword (V n) (T n) with hqwdef
  have hVv : ∀ n, (w.changeBottom (a n)).valid := fun n => changeBottom_valid hw (ha n).1 (ha n).2
  have hVok : ∀ n, PassWordOK k .left (V n) := fun n => passWord_ok hk .left (hVv n)
  have hT : ∀ n, (c n).life = (T n : ℝ≥0∞) := fun n => (ENNReal.coe_toNNReal (hfin n).ne).symm
  have hT0 : ∀ n, 0 < T n := by
    intro n
    have := hlife n
    rw [hT n] at this
    exact_mod_cast this
  have hwf := fun n => (hc n).2.2.2.2.2.2.1 (T n) (hT n).symm
  have hZ := fun n => ZCodeTip (hc n) (hfin n).ne
  have hstart : ∀ n, (c n).path.start = pt 0 := fun n => by
    rw [N4_3Start.path_start (hc n).1]
    simp [realPt]
  have hη0 : ∀ n, (c n).η 0 = 0 := fun n => (hc n).1.1.1
  have hsp := fun n => small_path (hc n).1 (hfin n) (hc n).2.2.1 (hη0 n) (hε n) (hsmall n)
  have hpath : Tendsto (fun n => (c n).path) atTop (𝓝 (Curve.const (pt 0))) := by
    have h1 : Tendsto (fun n => PathMeasurable.raw (c n)) atTop
        (𝓝 (ContinuousMap.const _ (pt 0))) := by
      refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
        (fun n => (hsp n).2) ?_)
      simpa using hε0.const_mul 2
    rw [const_eq_ofRaw]
    exact ((CurveBorel.continuous_ofRaw.tendsto _).comp h1).congr fun n => (hsp n).1.symm
  have hcl : ∀ n, (c n).path.trace ⊆ closure half := fun n => path_in_closure_half (hc n).1
  have hq : ∀ n, q n = (zCode (c n), qw n, false, (c n).path) := by
    intro n
    show afterFire (start8 (V n)) (c n) = _
    unfold afterFire start8
    have e : Curve.ofRaw (PathMeasurable.raw (c n)) = (c n).path := (hsp n).1.symm
    simp only [if_neg (hfin n).ne, e, mapCurve_idCode' (hcl n),
      N7_3Geometry.const_join_eq (hstart n)]
    rw [N42_1WordReads.rewordC_eq (hc n).2.2.2.2.2.2.2.2]
    exact Prod.ext (compCode_idCode' (hZ n).2.1) rfl
  have hcharts : Tendsto (fun n => zCode (c n)) atTop (𝓝 idCode) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (g := fun n => 320 * ε n) (fun n => ?_) (by simpa using hε0.const_mul 320))
    have := hε n
    rw [ContinuousMap.dist_le (by positivity)]
    intro z
    exact small_chartCode (hc n).1 (hc n).2.1 (hc n).2.2.1 (hT0 n) (hT n) (hε n) (hsmall n) z
  have hidx : ∀ i : w.Idx, False := fun i => by
    have h : i.1 < w.steps.length := i.2
    have h0 : w.steps.length = 0 := by rw [hne]; rfl
    omega
  have hform := fun n => small_form hk hw (ha n).1 (ha n).2 (hc n) (hT0 n) (hT n) (hε n)
    (hsmall n) (fun i => (hidx i).elim) (fun i => (hidx i).elim)
  choose l δ hqw hlsnd _ _ _ using hform
  have hfar0 : farOf w = [] := by simp [farOf, hne]
  have hl : ∀ n, l n = [] := by
    intro n
    have h := congrArg List.length (hlsnd n)
    rw [hfar0] at h
    exact List.length_eq_zero_iff.1 (by simpa using h)
  have hqwl : ∀ n, qw n = ⟨[(0, -2 - w.bottom), (0, 2 * w.bottom)], [(δ n, avoid k)]⟩ := by
    intro n
    have h : qw n = ⟨(0, -2 - w.bottom) :: (0, 2 * w.bottom) :: l n, [(δ n, avoid k)]⟩ := hqw n
    rw [h, hl n]
  have hqwok : ∀ n, PassWordOK k .left (qw n) := fun n => (hwf n).1
  set W : Word := passWord k .left w with hWdef
  have hWok : PassWordOK k .left W := passWord_ok hk .left hw
  have hWl : W = ⟨[(0, -2 + w.bottom)], [(0, avoid k)]⟩ := by
    rw [hWdef, passWord_left k hw, hfar0]
  have hWcum : W.cum .left 0 = -2 + w.bottom := by
    rw [cum_left, hWl]
    show (∑ i : Fin ([(0, -2 + w.bottom)] : Marks).length,
      (([(0, -2 + w.bottom)] : Marks).get i).2 *
        (if |(([(0, -2 + w.bottom)] : Marks).get i).1| ≤ (0 : ℝ) then (1 : ℝ) else 0)) = _
    rw [sum_marks [(0, -2 + w.bottom)] (fun x => if |x| ≤ (0 : ℝ) then (1 : ℝ) else 0)]
    simp
  have hWnr : ¬W.ready := by
    rw [← N42_1EventRead.ready_eq hWok.1]
    rintro ⟨h, -⟩
    rw [hWcum] at h
    linarith
  have hqcum : ∀ n, (qw n).cum .left 0 = -2 + w.bottom := by
    intro n
    rw [cum_left, hqwl n]
    show (∑ i : Fin ([(0, -2 - w.bottom), (0, 2 * w.bottom)] : Marks).length,
      (([(0, -2 - w.bottom), (0, 2 * w.bottom)] : Marks).get i).2 *
        (if |(([(0, -2 - w.bottom), (0, 2 * w.bottom)] : Marks).get i).1| ≤ (0 : ℝ)
          then (1 : ℝ) else 0)) = _
    rw [sum_marks [(0, -2 - w.bottom), (0, 2 * w.bottom)]
      (fun x => if |x| ≤ (0 : ℝ) then (1 : ℝ) else 0)]
    simp
    ring
  have hqwnr : ∀ n, ¬(qw n).ready := by
    intro n
    rw [← N42_1EventRead.ready_eq (hqwok n).1]
    rintro ⟨h, -⟩
    rw [hqcum n] at h
    linarith
  have heW : W.sites .left ∩ Side.left.ray = ∅ := by
    refine eq_empty_iff_forall_notMem.2 ?_
    rintro x ⟨⟨b, hxb⟩, hx⟩
    rw [hWl] at hxb
    have e : x = 0 := by
      have : (x, b) ∈ ([(0, -2 + w.bottom)] : Marks) := hxb
      simp at this
      exact this.1
    have h0 : 0 < Side.left.sign * x := hx
    rw [e, mul_zero] at h0
    exact lt_irrefl _ h0
  have heq : ∀ n, (qw n).sites .left ∩ Side.left.ray = ∅ := by
    intro n
    refine eq_empty_iff_forall_notMem.2 ?_
    rintro x ⟨⟨b, hxb⟩, hx⟩
    rw [hqwl n] at hxb
    have e : x = 0 := by
      have : (x, b) ∈ ([(0, -2 - w.bottom), (0, 2 * w.bottom)] : Marks) := hxb
      simp at this
      rcases this with h | h
      · exact h.1
      · exact h.1
    have h0 : 0 < Side.left.sign * x := hx
    rw [e, mul_zero] at h0
    exact lt_irrefl _ h0
  have hq1 : ∀ n, (q n).2.1 = qw n := fun n => by rw [hq n]
  have hq3 : ∀ n, (q n).2.2.1 = false := fun n => by rw [hq n]
  have hq4 : ∀ n, (q n).2.2.2 = (c n).path := fun n => by rw [hq n]
  have hq5 : ∀ n, (q n).1 = zCode (c n) := fun n => by rw [hq n]
  have hwalk : ∀ x : CodedCursor, x.2.1.sites .left ∩ Side.left.ray = ∅ →
      (afterWalk k .left x).2.2.2 = x.2.2.2.join (mapCurve x.1 (alongRay .left)) := by
    intro x hx
    unfold afterWalk
    rw [if_pos hx]
  have hfm : ∀ h : Curve → ℝ, Measurable h → Measurable (arcTest h) := by
    intro h hh
    unfold arcTest
    exact hh.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hval : ∀ h : Curve → ℝ, Measurable h → (∀ x, |h x| ≤ C) → ∀ x : CodedCursor,
      PassWordOK k .left x.2.1 → x.2.2.1 = false → ¬x.2.1.ready →
      passValue k .left (w.steps.length + 1) (arcTest h) x = h (afterWalk k .left x).2.2.2 := by
    intro h hh hhb x hx hlive hnr
    have e : w.steps.length + 1 = 0 + 1 := by rw [hne]; rfl
    rw [e, WalkValue hk hx hlive hnr 0 (hfm h hh) hC (fun _ => hhb _)]
    exact (PassValueMeas hk .left 0 (hfm h hh) hC (fun _ => hhb _)).2.2.2.2 _
  have eP : passValue k .left (w.steps.length + 1) (arcTest f) (start8 W) =
      f (afterWalk k .left (start8 W)).2.2.2 := hval f hf hfb (start8 W) hWok rfl hWnr
  have eQ : (fun n => passValue k .left (w.steps.length + 1) (arcTest (g n)) (q n)) =
      fun n => g n (afterWalk k .left (q n)).2.2.2 := funext fun n =>
    hval (g n) (hg n) (hgb n) (q n) (hq1 n ▸ hqwok n) (hq3 n) (hq1 n ▸ hqwnr n)
  rw [eP, eQ]
  have hPreal : Realized k .left w (start8 W) := BeginRealized hk .left hw
  have hA := RayAffine (p := start8 W) hk hw hWok hPreal hWnr heW
  have hAq := fun n => RayAffine (p := q n) hk (hVv n) (hq1 n ▸ hqwok n) (hreal n)
    (hq1 n ▸ hqwnr n) (hq1 n ▸ heq n)
  have free : ∀ (u : Wall) (A : Curve), ArcGood8 .left u A → Free8 .left A := by
    rintro u A ⟨Pa, hs, -, hP, rfl⟩
    exact ⟨hP.2.2.1, hP.2.1, hs ▸ hP.2.2.2.1⟩
  have hcP : Tendsto (fun n => (q n).1) atTop (𝓝 (start8 W).1) :=
    hcharts.congr fun n => (hq5 n).symm
  have hpast : Tendsto (fun n => (afterWalk k .left (q n)).2.2.2) atTop
      (𝓝 (afterWalk k .left (start8 W)).2.2.2) := by
    have h0 : (start8 W).2.2.2.finish = N8_2CodeCont.foldChart idCode (pt 0) :=
      (StartTravel (k := k) (s := .left) (w := W) (v := fun _ => W) hWok (fun _ => hWok)
        ⟨fun _ _ => rfl, fun _ _ _ => Iff.rfl, fun _ _ => tendsto_const_nhds,
          fun _ _ _ _ h _ => h⟩).tip
    have hr := alongRay_trace_subset .left
    have hs := alongRay_start .left
    have e : (fun n => (afterWalk k .left (q n)).2.2.2) =
        fun n => (c n).path.join ((alongRay .left).map (N8_2CodeCont.foldChart (zCode (c n)))) := by
      funext n
      rw [hwalk (q n) (hq1 n ▸ heq n), hq4, hq5, mapCurve_eq_foldChart _ hr]
    have e' : (afterWalk k .left (start8 W)).2.2.2 = (Curve.const (pt 0)).join
        ((alongRay .left).map (N8_2CodeCont.foldChart idCode)) := by
      rw [hwalk (start8 W) heW, mapCurve_eq_foldChart _ hr]
      rfl
    rw [e, e']
    have hm := (N8_2FoldRead.continuous_foldRead.tendsto (idCode, alongRay .left)).comp
      (hcharts.prodMk_nhds tendsto_const_nhds)
    have j : (Curve.const (pt 0)).finish =
        ((alongRay .left).map (N8_2CodeCont.foldChart idCode)).start := by
      rw [(N7_3OnePass.map_ends (continuous_foldChart idCode).continuousOn hr).1, hs]
      exact h0
    have jn : ∀ n, (c n).path.finish =
        ((alongRay .left).map (N8_2CodeCont.foldChart (zCode (c n)))).start := by
      intro n
      rw [(N7_3OnePass.map_ends (continuous_foldChart _).continuousOn hr).1, hs]
      exact (hZ n).2.2.1.symm
    rw [Metric.tendsto_nhds]
    intro r hr0
    filter_upwards [Metric.tendsto_nhds.1 hm r hr0, Metric.tendsto_nhds.1 hpath r hr0]
      with n h2 h3
    exact lt_of_le_of_lt (CurveMeas.dist_join_le (jn n) j) (max_lt h3 h2)
  have hsync : SyncPre .left w (fun n => w.changeBottom (a n))
      (afterWalk k .left (start8 W)).2.2.2 (fun n => (afterWalk k .left (q n)).2.2.2) := by
    obtain ⟨B, hB, hBP⟩ := WalkJoin (s := .left) (u := w) (p := start8 W) hk hWok hPreal
    have hBs : B.start = pt 0 := by
      have h1 : (Curve.const (pt 0)).finish = pt 0 := N7_3Base.curve_const_run _ _
      exact hBP.2.1.symm.trans h1
    have hPB : (afterWalk k .left (start8 W)).2.2.2 = B :=
      hB.trans (N7_3Geometry.const_join_eq hBs)
    have hcumW : W.cum .left 0 + 2 = w.bottom := by rw [hWcum]; ring
    have hAc : Cuts8 .left w B (fun _ : Fin 1 => w.bottom) Fin.elim0 := by
      refine ⟨hBP.1, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
        fun t htt _ _ => ?_⟩
      exact (hBP.2.2.2 t htt).trans hcumW
    have hD : ∀ n, ∃ D : Curve, (q n).2.2.2 = (Curve.const (pt 0)).join D ∧
        Piece8 .left (w.changeBottom (a n)) (Curve.const (pt 0)) D 0 := fun n =>
      FireJoin (p := start8 (V n)) (hc n) (hsrc n)
    choose D hD hDP using hD
    have hDs : ∀ n, (D n).start = pt 0 := by
      intro n
      have h1 : (Curve.const (pt 0)).finish = pt 0 := N7_3Base.curve_const_run _ _
      exact (hDP n).2.1.symm.trans h1
    have hDc : ∀ n, D n = (c n).path := fun n => by
      rw [← hq4 n, hD n, N7_3Geometry.const_join_eq (hDs n)]
    have hqD : ∀ n, (q n).2.2.2 = D n := fun n => (hq4 n).trans (hDc n).symm
    have hE := fun n => WalkJoin (s := .left) (u := w.changeBottom (a n)) (p := q n)
      hk (hq1 n ▸ hqwok n) (hreal n)
    choose E hE hEP using hE
    refine ⟨0, fun _ => w.bottom, Fin.elim0, fun n => (D n).finish, fun _ => Fin.elim0,
      ?_, fun n => ?_, rfl, ?_, fun j => j.elim0⟩
    · rw [hPB]
      exact hAc
    · have h0 : Cuts8 .left (w.changeBottom (a n)) (D n) (fun _ : Fin 1 => (0 : ℝ))
          Fin.elim0 := by
        refine ⟨(hDP _).1, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
          fun t htt _ _ => ?_⟩
        exact (hDP _).2.2.2 t htt
      have h1 : Piece8 .left (w.changeBottom (a n)) (D n) (E n) w.bottom := by
        have h := hEP n
        rw [hqD n, hq1 n, hqcum n] at h
        have e2 : -2 + w.bottom + 2 = w.bottom := by ring
        rwa [e2] at h
      have h2 := AppendCuts h0 h1
      have eD : (afterWalk k .left (q n)).2.2.2 = (D n).join (E n) := by
        rw [← hqD n]
        exact hE n
      have eL : (Fin.cons (0 : ℝ) (fun _ : Fin 1 => w.bottom) : Fin 2 → ℝ) =
          Fin.snoc (fun _ : Fin 1 => (0 : ℝ)) w.bottom := by
        funext i
        fin_cases i <;> rfl
      have eZ : (Fin.cons (D n).finish Fin.elim0 : Fin 1 → Sph) =
          Fin.snoc Fin.elim0 (D n).finish := by
        funext i
        fin_cases i
        rfl
      show Cuts8 .left (w.changeBottom (a n)) (afterWalk k .left (q n)).2.2.2
        (Fin.cons (0 : ℝ) (fun _ : Fin 1 => w.bottom)) (Fin.cons (D n).finish Fin.elim0)
      rw [eD, eL, eZ]
      exact h2
    · have h : Tendsto (fun n => (c n).path.finish) atTop (𝓝 (pt 0)) := by
        refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
          (g := fun n => 2 * ε n) (fun n => ?_) (by simpa using hε0.const_mul 2))
        rw [(hZ n).2.2.2]
        refine (N37_3.dist_pt_le _ _).trans ?_
        rw [sub_zero]
        exact mul_le_mul_of_nonneg_left
          (hsmall n _ (by rw [ENNReal.coe_toNNReal (hfin n).ne])).le zero_le_two
      exact h.congr fun n => by rw [hDc]
  exact Hend id tendsto_id _ _ hA.1 (fun n => (hAq n).1) hsync
    (NormalLimit (free _ _ hA.1) (fun n => free _ _ (hAq n).1) hA.2 (fun n => (hAq n).2)
      (FoldUniform hcP)) hpast

end IGBlueprint.Lib.N8_4
