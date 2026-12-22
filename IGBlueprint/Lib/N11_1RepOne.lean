import IGBlueprint.Lib.N11_1RepDefs
import IGBlueprint.Lib.N8_2FinRst
import IGBlueprint.Lib.N42_1FinFine
import IGBlueprint.Lib.N4_1FieldHull
import InteractingSLE.Spec.Exist.StagedLaw3Kern
import InteractingSLE.Spec.Exist.StagedLaw2Flow
import InteractingSLE.Spec.Supplement.SB2CfHull

/-! # Node 11.1 with bank means: the record determines the stage, the mean and the covariance -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N11_1Rep

open IGBlueprint
open IGBlueprint.Lib.N11_1FinDefs (Fine)
open IGBlueprint.Lib.N11_1FinRec (Late offCov_anti offCov_nonneg)
open IGBlueprint.Lib.N11_1FinCur (cutE cutE_coe cutE_life)
open IGBlueprint.Lib.N11_1FinKer (offCov)
open IGBlueprint.Lib.N4_1Diff (activeMean continuousOn_activeMean exists_gt_notMem_hull hull_mono)

variable {k : ℝ} {w : Word} {a b : Stage} {T S : ℝ≥0∞} {m m' : ℂ → ℝ}

theorem Fine.pre (h : Fine w a) : N8_2Fin.Pre a :=
  ⟨h.traced.generated, h.simple.1, h.traced.frozen.1, h.traced.zero,
    fun t ht => (h.traced.frozen.2.2.2 t ht).1⟩

/-- The stage up to the time `T`. -/
def upS (a : Stage) (T : ℝ≥0∞) : Stage := if T < a.life then RootData.stopped a T.toNNReal else a

theorem upS_spec (h : Fine w a) (hT : T ≤ a.life) : N8_2Fin.Pre (upS a T) ∧ (upS a T).path = cutE a T ∧
    (upS a T).life = T ∧ ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ T → (upS a T).η t = a.η t ∧ (upS a T).W t = a.W t := by
  have hp := Fine.pre h
  rcases hT.lt_or_eq with hl | rfl
  · lift T to ℝ≥0 using hl.ne_top
    have e : upS a T = RootData.stopped a T := by rw [upS, ite_eq_left hl, ENNReal.toNNReal_coe]
    rw [e]
    refine ⟨⟨N37_3Kl.generated_stopped hp.gen hp.cont hl.le, ?_, ?_, ?_, ?_⟩, ?_, rfl, fun t ht => ?_⟩
    · intro u hu v hv huv
      have hu' : u ≤ T := (ENNReal.coe_lt_coe.1 hu).le
      have hv' : v ≤ T := (ENNReal.coe_lt_coe.1 hv).le
      have h1 : a.η (min T u) = a.η (min T v) := huv
      rw [min_eq_right hu', min_eq_right hv'] at h1
      exact hp.inj ((ENNReal.coe_le_coe.2 hu').trans_lt hl) ((ENNReal.coe_le_coe.2 hv').trans_lt hl) h1
    · exact hp.cont.comp (continuous_const.min continuous_id)
    · show a.W (min T 0) = 0
      rw [min_eq_right zero_le]; exact hp.zero
    · intro t ht
      have ht' : T ≤ t := ENNReal.coe_le_coe.1 ht
      show a.W (min T t) = a.W (min T (T : ℝ≥0∞).toNNReal)
      rw [ENNReal.toNNReal_coe, min_self, min_eq_left ht']
    · rw [cutE_coe]
      exact N4_1Cut.path_congr rfl rfl
    · have ht' : t ≤ T := ENNReal.coe_le_coe.1 ht
      show a.η (min T t) = _ ∧ a.W (min T t) = _
      rw [min_eq_right ht']; exact ⟨rfl, rfl⟩
  · have e : upS a a.life = a := by rw [upS, ite_eq_right (lt_irrefl _)]
    rw [e]
    exact ⟨hp, (cutE_life hp.gen).symm, rfl, fun _ _ => ⟨rfl, rfl⟩⟩

/-- **The record determines the time, the trace and the driver up to it.** -/
theorem same_cut (ha : Fine w a) (hb : Fine w b) (hT : T ≤ a.life) (hS : S ≤ b.life)
    (h : cutE a T = cutE b S) : T = S ∧ ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ T → a.η t = b.η t ∧ a.W t = b.W t := by
  obtain ⟨p1, p2, p3, p4⟩ := upS_spec ha hT
  obtain ⟨q1, q2, q3, q4⟩ := upS_spec hb hS
  obtain ⟨s1, s2, s3⟩ := p1.same q1 (p2.trans (h.trans q2.symm))
  have e : T = S := p3.symm.trans (s1.trans q3)
  refine ⟨e, fun t ht => ?_⟩
  rw [← (p4 t ht).1, ← (p4 t ht).2, ← (q4 t (e ▸ ht)).1, ← (q4 t (e ▸ ht)).2, s2, s3]
  exact ⟨rfl, rfl⟩

section Same

variable (ha : Fine w a) (hb : Fine w b) (hT : T ≤ a.life) (hS : T ≤ b.life)
  (h : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ T → a.η t = b.η t ∧ a.W t = b.W t)

include h in
theorem drv_eq {t : ℝ≥0} (ht : (t : ℝ≥0∞) ≤ T) : EqOn a.toDrive.realDriver b.toDrive.realDriver (Icc 0 t) :=
  fun r hr => (h r.toNNReal ((ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hr.2)).trans ht)).2

include h in
theorem hull_eq {t : ℝ≥0} (ht : (t : ℝ≥0∞) < T) : a.toDrive.hull t = b.toDrive.hull t := by
  obtain ⟨u, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ht
  exact InteractingSLE.Theorem14.SB.Cf.fwdHull_congr t.2 (NNReal.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 h1))
    fun s hs => drv_eq h h2.le hs

include ha hb hT hS h in
theorem active_eq (k : ℝ) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < T) (z : ℂ) :
    activeMean k w a t z = activeMean k w b t z := by
  have pa := Fine.pre ha
  have pb := Fine.pre hb
  have hd := drv_eq h ht.le
  have e1 : a.reword w t = b.reword w t := by
    unfold Stage.reword
    congr 2
    · funext i
      rw [N42_1Fin.left_img pa.cont ha.traced.transports (ht.trans_le hT) i,
        N42_1Fin.left_img pb.cont hb.traced.transports (ht.trans_le hS) i, (h t ht.le).2]
      congr 3
      exact InteractingSLE.Sec7.Lemma71B.rightImg_congr (pb.cont.comp continuous_real_toNNReal).neg
        t.coe_nonneg (fun r hr => congrArg (fun x : ℝ => -x) (show a.W r.toNNReal = b.W r.toNNReal from hd hr)) _
    · funext i
      rw [N42_1Fin.right_img pa.cont pa.zero ha.traced.transports (ht.trans_le hT) i,
        N42_1Fin.right_img pb.cont pb.zero hb.traced.transports (ht.trans_le hS) i, (h t ht.le).2]
      congr 2
      exact InteractingSLE.Sec7.Lemma71B.rightImg_congr (pb.cont.comp continuous_real_toNNReal)
        t.coe_nonneg (fun r hr => (show a.W r.toNNReal = b.W r.toNNReal from hd hr)) _
  unfold activeMean
  rw [e1]
  exact InteractingSLE.Exist.StagedLaw.couplingMean_congr t.2 hd k _ z

include h in
theorem cov_eq (φ : HTest) : (⨅ j : ℕ, offCov a (min T (j : ℝ≥0∞)).toNNReal φ) =
    ⨅ j : ℕ, offCov b (min T (j : ℝ≥0∞)).toNNReal φ := by
  refine iInf_congr fun j => ?_
  have hj : (((min T (j : ℝ≥0∞)).toNNReal : ℝ≥0) : ℝ≥0∞) ≤ T :=
    ENNReal.coe_toNNReal_le_self.trans (min_le_left _ _)
  unfold offCov
  congr 1
  have : a.track (min T (j : ℝ≥0∞)).toNNReal = b.track (min T (j : ℝ≥0∞)).toNNReal :=
    image_congr fun s hs => (h s ((ENNReal.coe_le_coe.2 hs.2).trans hj)).1
  rw [this]

end Same

/-- Times before `T` which approach the last time at which `z` is not swallowed. -/
structure Up (z : ℂ) (a : Stage) (T : ℝ≥0∞) (s : ℕ → ℝ≥0) : Prop where
  lt : ∀ j, (s j : ℝ≥0∞) < T
  off : ∀ j, z ∉ a.toDrive.hull (s j)
  late : ∀ t : ℝ≥0, (t : ℝ≥0∞) < T → z ∉ a.toDrive.hull t → ∀ᶠ j in atTop, t ≤ s j

theorem reword_zero (h : Fine w a) : a.reword w 0 = w := by
  have hL : ∀ i, a.toDrive.left w i 0 - a.W 0 = w.xL i := fun i => by
    rw [h.traced.zero, sub_zero, h.traced.left i]
  have hR : ∀ i, a.toDrive.right w i 0 - a.W 0 = w.xR i := fun i => by
    rw [h.traced.zero, sub_zero, h.traced.right i]
  unfold Stage.reword
  simp only [hL, hR]
  cases w with
  | mk l r => exact congrArg₂ Word.mk (List.ofFn_getElem (xs := l)) (List.ofFn_getElem (xs := r))

theorem active_zero (k : ℝ) (ha : Fine w a) (z : ℂ) : activeMean k w a 0 z = w.mean k z := by
  have h0 : a.toDrive.realDriver 0 = 0 := by
    show a.W (Real.toNNReal 0) = 0
    rw [Real.toNNReal_zero, ha.traced.zero]
  unfold activeMean InteractingSLE.couplingMean
  rw [reword_zero ha, NNReal.coe_zero, InteractingSLE.Exist.StagedLaw.fwdMap_zero_time h0]
  simp [QuantumZipper.logDerivFwd]

/-- At the time zero the mean is the mean of the word. -/
theorem Mean.at_zero (h : Mean k w a 0 m) (ha : Fine w a) : EqOn m (w.mean k) (off (cutE a 0)) := by
  intro z hz
  have h1 := (h.conv {z} isCompact_singleton isPreconnected_singleton (singleton_nonempty z)
    (singleton_subset_iff.2 hz) (fun _ => 0) ⟨fun _ => le_rfl, fun _ => ha.reg.pos, fun _ => ?_,
      fun t ht _ _ => Eventually.of_forall fun _ => ENNReal.coe_le_coe.1 ht⟩).tendsto_at (mem_singleton z)
  · simp only [active_zero k ha] at h1
    exact (tendsto_nhds_unique tendsto_const_nhds h1).symm
  · rw [N4_1Field.hull_zero ha.traced.frozen.1]
    exact disjoint_empty _

theorem hull_zero (ha : Fine w a) (z : ℂ) : z ∉ a.toDrive.hull 0 := by
  rw [N4_1Field.hull_zero ha.traced.frozen.1]
  exact notMem_empty _

theorem exists_up (ha : Fine w a) (hT0 : 0 < T) {z : ℂ} (hz : z ∈ IGBlueprint.H) :
    ∃ s, Up z a T s := by
  let A : Set ℝ≥0∞ := {x | ∃ t : ℝ≥0, x = t ∧ (t : ℝ≥0∞) < T ∧ z ∉ a.toDrive.hull t}
  have hA : A.Nonempty := ⟨0, 0, rfl, by simpa using hT0, hull_zero ha z⟩
  obtain ⟨u, -, h2, h3⟩ := exists_seq_tendsto_sSup hA (OrderTop.bddAbove A)
  choose s h4 h5 h6 using h3
  refine ⟨s, h5, h6, fun t ht hzt => ?_⟩
  obtain ⟨r, r1, r2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ht
  obtain ⟨v, v1, v2, v3⟩ := exists_gt_notMem_hull (ENNReal.coe_lt_coe.1 r1) hz hzt
  have h7 : (t : ℝ≥0∞) < sSup A := (ENNReal.coe_lt_coe.2 v1).trans_le
    (le_sSup ⟨v, rfl, (ENNReal.coe_lt_coe.2 v2).trans r2, v3⟩)
  filter_upwards [h2.eventually_const_lt h7] with j hj
  rw [h4 j] at hj
  exact (ENNReal.coe_lt_coe.1 hj).le

theorem Mean.at_up (h : Mean k w a T m) (ha : Fine w a) (hT : T ≤ a.life) {z : ℂ}
    (hz : z ∈ off (cutE a T)) {s : ℕ → ℝ≥0} (hs : Up z a T s) :
    Tendsto (fun j => activeMean k w a (s j) z) atTop (𝓝 (m z)) := by
  have key : ∀ u, Late {z} a T u → Tendsto (fun j => activeMean k w a (u j) z) atTop (𝓝 (m z)) :=
    fun u hu => (h.conv {z} isCompact_singleton isPreconnected_singleton (singleton_nonempty z)
      (singleton_subset_iff.2 hz) u hu).tendsto_at (mem_singleton z)
  by_cases hc : T < a.life ∧ z ∉ a.toDrive.hull T.toNNReal
  · obtain ⟨h1, h2⟩ := hc
    lift T to ℝ≥0 using h1.ne_top
    rw [ENNReal.toNNReal_coe] at h2
    have h3 := key (fun _ => T) ⟨fun _ => le_rfl, fun _ => h1, fun _ => disjoint_singleton_left.2 h2,
      fun t ht _ _ => Eventually.of_forall fun _ => ENNReal.coe_le_coe.1 ht⟩
    have h4 : activeMean k w a T z = m z := tendsto_nhds_unique tendsto_const_nhds h3
    rw [← h4]
    have h5 := (continuousOn_activeMean ha.traced.frozen.1 ha.traced.frozen.2.1 k w hz.1 h2) T self_mem_Iic
    refine h5.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun j =>
      (ENNReal.coe_lt_coe.1 (hs.lt j)).le⟩)
    refine tendsto_order.2 ⟨fun t ht => ?_, fun t ht => Eventually.of_forall fun j =>
      (ENNReal.coe_lt_coe.1 (hs.lt j)).trans ht⟩
    obtain ⟨t', h6, h7⟩ := exists_between ht
    filter_upwards [hs.late t' (ENNReal.coe_lt_coe.2 h7) fun hh => h2 (hull_mono h7.le hh)] with j hj
    exact h6.trans_le hj
  · refine key s ⟨fun j => (hs.lt j).le, fun j => (hs.lt j).trans_le hT,
      fun j => disjoint_singleton_left.2 (hs.off j), fun t ht htl hzt => hs.late t ?_
        (disjoint_singleton_left.1 hzt)⟩
    refine ht.lt_of_ne fun e => hc ?_
    rw [← e, ENNReal.toNNReal_coe]
    exact ⟨htl, disjoint_singleton_left.1 hzt⟩

/-- **The mean is determined by the record.** -/
theorem Mean.unique (h : Mean k w a T m) (h' : Mean k w b S m') (ha : Fine w a) (hb : Fine w b)
    (hT : T ≤ a.life) (hS : S ≤ b.life) (e : cutE a T = cutE b S) : EqOn m m' (off (cutE a T)) := by
  obtain ⟨rfl, h1⟩ := same_cut ha hb hT hS e
  intro z hz
  rcases eq_zero_or_pos T with rfl | h0
  · exact (h.at_zero ha hz).trans (h'.at_zero hb (e ▸ hz)).symm
  · obtain ⟨s, hs⟩ := exists_up ha h0 hz.1
    have hs' : Up z b T s := ⟨hs.lt, fun j => by rw [← hull_eq h1 (hs.lt j)]; exact hs.off j,
      fun t ht hzt => hs.late t ht (by rw [hull_eq h1 ht]; exact hzt)⟩
    refine tendsto_nhds_unique (h.at_up ha hT hz hs) ((h'.at_up hb hS (e ▸ hz) hs').congr fun j => ?_)
    exact (active_eq ha hb hT hS h1 k (hs.lt j) z).symm

end IGBlueprint.Lib.N11_1Rep
