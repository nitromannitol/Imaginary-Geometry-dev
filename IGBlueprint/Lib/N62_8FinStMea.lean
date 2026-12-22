import IGBlueprint.Lib.N62_8FinStDet
import IGBlueprint.Lib.N4_5FrozenObserve
import IGBlueprint.Lib.N2_8Transfer
import IGBlueprint.Lib.N40_1FinLaw
import IGBlueprint.Lib.N42_1FinMWord
import IGBlueprint.Lib.N42_1FinNull
import InteractingSLE.Spec.Supplement.GW2BnStop

/-!
# Node 62.8: the regular stages form a Borel set, jointly with the word

`CoreSet` : the pairs of a ready word and a regular simple stage of positive life. It is Borel in both, it has full measure
for every ready word, and `core_facts` reads off what is used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N62_8Fin

open IGBlueprint IGBlueprint.Lib.N62_4 IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N4_6Gen IGBlueprint.Lib.N2_3
open InteractingSLE.LawUnique (dyadicTime upperDyadic tendsto_dyadicTime_upperDyadic)
open InteractingSLE.Certify2426 InteractingSLE.Theorem14.GW2Bh
open InteractingSLE.MartChar.RealFlow

/-- A word of the given lengths. -/
def blank (n : ℕ × ℕ) : Word := ⟨List.replicate n.1 (0, 0), List.replicate n.2 (0, 0)⟩

theorem frozen_len {a : Drive} {w v : Word} (h : ∀ s, (w.atSide s).length = (v.atSide s).length) (hf : a.frozen w) :
    a.frozen v :=
  ⟨hf.1, hf.2.1, fun s i hi => hf.2.2.1 s i ((h s).le.trans hi), hf.2.2.2⟩

theorem measurableSet_frozenJ : MeasurableSet {p : Word × Stage | p.2.toDrive.frozen p.1} := by
  have h1 : ∀ w : Word, ∀ s, (w.atSide s).length = ((blank (w.left.length, w.right.length)).atSide s).length := fun w s => by
    cases s <;> simp [blank, Word.atSide, Side.select]
  have e : {p : Word × Stage | p.2.toDrive.frozen p.1} =
      ⋃ n : ℕ × ℕ, {p | (p.1.left.length, p.1.right.length) = n} ∩ {p | p.2.toDrive.frozen (blank n)} := by
    ext p
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h => ⟨_, rfl, frozen_len (h1 p.1) h⟩, fun ⟨n, hn, h⟩ => frozen_len (fun s => (hn ▸ h1 p.1 s).symm) h⟩
  rw [e]
  refine MeasurableSet.iUnion fun n => MeasurableSet.inter ?_ ?_
  · exact (N42_1WordReads.measurable_lengths.comp measurable_fst) (measurableSet_singleton n)
  · exact ((N4_5FrozenObserve.measurableSet_frozen (blank n)).preimage measurable_toDrive).preimage measurable_snd

/-- The marks are moved by the flow, read at the dyadic times. -/
def ReadTr (p : Word × Stage) : Prop :=
  ∀ q : ℕ × ℕ, (dyadicTime q : ℝ≥0∞) < p.2.life → ∀ i : ℕ,
    (i < p.1.left.length → p.2.V .left i (dyadicTime q) =
      -rightImgRead (dyadicTime q) (-((p.1.atSide .left).getD i (0, 0)).1) (fun t => -p.2.W t)) ∧
    (i < p.1.right.length → p.2.V .right i (dyadicTime q) =
      rightImgRead (dyadicTime q) (((p.1.atSide .right).getD i (0, 0)).1) p.2.W)

theorem measurableSet_readTr : MeasurableSet {p | ReadTr p} := by
  have hs : Measurable fun p : Word × Stage => p.2.toDrive := measurable_toDrive.comp measurable_snd
  have hW : Measurable fun p : Word × Stage => p.2.W := measurable_pi_iff.2 fun t => (measurable_drive_W_at t).comp hs
  have hN : Measurable fun p : Word × Stage => fun t => -p.2.W t := measurable_pi_iff.2 fun t =>
    ((measurable_drive_W_at t).comp hs).neg
  have hl : Measurable fun p : Word × Stage => (p.1.left.length, p.1.right.length) :=
    N42_1WordReads.measurable_lengths.comp measurable_fst
  refine measurableSet_setOfPred.2 (Measurable.forall fun q => ?_)
  refine (measurableSet_setOfPred.1 (measurableSet_lt measurable_const (measurable_drive_life.comp hs))).imp ?_
  refine Measurable.forall fun i => Measurable.and ?_ ?_
  · refine (measurableSet_setOfPred.1 (measurableSet_lt measurable_const (measurable_fst.comp hl))).imp ?_
    exact measurableSet_setOfPred.1 (measurableSet_eq_fun ((measurable_drive_V_at .left i (dyadicTime q)).comp hs)
      ((measurable_rightImgRead_joint (dyadicTime q)).comp
        ((((N42_1WordReads.measurable_getD .left i).comp measurable_fst).fst.neg).prodMk hN)).neg)
  · refine (measurableSet_setOfPred.1 (measurableSet_lt measurable_const (measurable_snd.comp hl))).imp ?_
    exact measurableSet_setOfPred.1 (measurableSet_eq_fun ((measurable_drive_V_at .right i (dyadicTime q)).comp hs)
      ((measurable_rightImgRead_joint (dyadicTime q)).comp
        ((((N42_1WordReads.measurable_getD .right i).comp measurable_fst).fst).prodMk hW)))

theorem imgRead_eq {W : ℝ≥0 → ℝ} (hW : Continuous W) (t : ℝ≥0) (x : ℝ) :
    rightImgRead t x W = rightImg (fun r : ℝ => W r.toNNReal) x t := by
  rw [rightImgRead_eq x hW.continuousOn]
  refine InteractingSLE.Sec7.Lemma71B.rightImg_congr (hW.comp continuous_real_toNNReal)
    t.coe_nonneg (fun r hr => ?_) x
  simp [InteractingSLE.frozenDrive, min_eq_left hr.2]

variable {w : Word} {X : Stage}

theorem getD_left (i : Fin w.left.length) : ((w.atSide .left).getD i (0, 0)).1 = w.xL i := by
  show (w.left.getD i (0, 0)).1 = _
  rw [List.getD_eq_getElem _ _ i.2]; rfl

theorem getD_right (i : Fin w.right.length) : ((w.atSide .right).getD i (0, 0)).1 = w.xR i := by
  show (w.right.getD i (0, 0)).1 = _
  rw [List.getD_eq_getElem _ _ i.2]; rfl

theorem readTr_of (hW : Continuous X.W) (htr : X.toDrive.transports w) : ReadTr (w, X) := by
  intro q hq i
  obtain ⟨h1, h2⟩ := force_real hW htr hq
  refine ⟨fun hi => ?_, fun hi => ?_⟩
  · have h3 := h2 ⟨i, hi⟩
    refine h3.trans (congrArg Neg.neg ?_)
    rw [show (fun t => -(w, X).2.W t) = -X.W from rfl, imgRead_eq hW.neg, getD_left ⟨i, hi⟩]; rfl
  · have h3 := h1 ⟨i, hi⟩
    rw [imgRead_eq hW, getD_right ⟨i, hi⟩]
    exact h3

theorem eq_before {f g : ℝ≥0 → ℝ} (hf : Continuous f) (hg : Continuous g)
    {T : ℝ≥0∞} (h : ∀ q : ℕ × ℕ, (dyadicTime q : ℝ≥0∞) < T → f (dyadicTime q) = g (dyadicTime q))
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < T) : f t = g t := by
  have hT := tendsto_dyadicTime_upperDyadic t
  have he : ∀ᶠ n in atTop, (dyadicTime (upperDyadic t n) : ℝ≥0∞) < T :=
    ((ENNReal.continuous_coe.tendsto t).comp hT).eventually (Iio_mem_nhds ht)
  exact tendsto_nhds_unique ((hf.tendsto t).comp hT) (((hg.tendsto t).comp hT).congr' (by
    filter_upwards [he] with n hn
    exact (h _ hn).symm))

theorem transports_of (hw : w.ordered) (hW : Continuous X.W) (hV : ∀ s i, Continuous (X.V s i)) (hW0 : X.W 0 = 0)
    (hread : ReadTr (w, X)) : X.toDrive.transports w := by
  have hcW : Continuous X.toDrive.realDriver := hW.comp continuous_real_toNNReal
  have hc (x : ℝ) : Continuous (fun t : ℝ≥0 => rightImg X.toDrive.realDriver x t) :=
    (continuousOn_rightImg hcW x).comp_continuous NNReal.continuous_coe fun t => t.coe_nonneg
  have hc' (x : ℝ) : Continuous (fun t : ℝ≥0 => -rightImg (-X.toDrive.realDriver) x t) :=
    ((continuousOn_rightImg hcW.neg x).comp_continuous NNReal.continuous_coe fun t => t.coe_nonneg).neg
  have hR (j : Fin w.right.length) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < X.life) :
      X.toDrive.right w j t = rightImg X.toDrive.realDriver (w.xR j) t :=
    eq_before (hV .right j) (hc _) (fun q hq => ((hread q hq j).2 j.2).trans (by
      rw [imgRead_eq hW, getD_right]; rfl)) ht
  have hL (i : Fin w.left.length) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < X.life) :
      X.toDrive.left w i t = -rightImg (-X.toDrive.realDriver) (-w.xL i) t :=
    eq_before (hV .left i) (hc' _) (fun q hq => ((hread q hq i).1 i.2).trans (by
      rw [show (fun t => -(w, X).2.W t) = -X.W from rfl, imgRead_eq hW.neg, getD_left]; rfl)) ht
  have hag : ∀ {t r : ℝ≥0}, r ≤ t → EqOn (fun s : ℝ => X.stopW t s.toNNReal) X.toDrive.realDriver
      (Icc 0 (r : ℝ)) := fun {t r} hr s hs => by
    show X.W (min t s.toNNReal) = X.W s.toNNReal
    rw [min_eq_right ((Real.toNNReal_le_iff_le_coe.2 hs.2).trans hr)]
  intro t ht
  have hstop : Continuous (X.stopW t) := hW.comp (continuous_const.min continuous_id)
  have hzero : X.stopW t 0 = 0 := by simp [Drive.stopW, hW0]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · obtain ⟨v, hv, -⟩ := existsUnique_isLeftForceImage hstop hzero (hw.2.1 i)
    refine ⟨v, hv, fun r hr => ?_⟩
    rw [hL i ((ENNReal.coe_le_coe.2 hr.2).trans_lt ht), (isLeftForceImage_iff.1 hv).2.2.2]
    refine congrArg Neg.neg (InteractingSLE.Sec7.Lemma71B.rightImg_congr hcW.neg r.coe_nonneg
      (fun s hs => congrArg Neg.neg (hag hr.2 hs)) _).symm
  · obtain ⟨v, hv, -⟩ := existsUnique_isRightForceImage hstop hzero (hw.2.2.2 j)
    refine ⟨v, hv, fun r hr => ?_⟩
    rw [hR j ((ENNReal.coe_le_coe.2 hr.2).trans_lt ht), (isRightForceImage_iff.1 hv).2.2.2]
    exact (InteractingSLE.Sec7.Lemma71B.rightImg_congr hcW r.coe_nonneg (hag hr.2) _).symm

/-- The regular stages of a ready word. -/
def CoreSet : Set (Word × Stage) :=
  {p | p.1.ready ∧ p.2 ∈ Gen ∧ p.2 ∈ N2_8Transfer.G8 ∧ 0 < p.2.life ∧ p.2.toDrive.frozen p.1 ∧ ReadTr p}

theorem measurableSet_coreSet : MeasurableSet CoreSet :=
  (N42_1Fin.measurableSet_ready measurable_fst).inter ((measurable_snd measurableSet_gen).inter
    ((measurable_snd N2_8Transfer.measurableSet_G8).inter
      ((measurableSet_lt measurable_const (PathMeasurable.measurable_life.comp measurable_snd)).inter
        (measurableSet_frozenJ.inter measurableSet_readTr))))

theorem core_facts (h : (w, X) ∈ CoreSet) :
    w.ready ∧ Reg w X ∧ N2_8.SimpleStage X ∧ 0 < X.life := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have h0 : X.W 0 = 0 := h3.2.1
  exact ⟨h1, ⟨h5, generated_of_mem h2, h0, transports_of h1.1 h5.1 h5.2.1 h0 h6,
    N2_8Transfer.injOn_of_injCond (of_decide_eq_true h3.2.2.1) h3.2.2.2.2.2.2⟩, N2_8Transfer.simpleStage_of_mem h3, h4⟩

theorem ae_coreSet {k : ℝ} (hk : flowing k) (hw : w.ready) : ∀ᵐ a ∂stageLaw k w, (w, a) ∈ CoreSet := by
  filter_upwards [N40_1Fin.ae_reg hk hw] with a ha
  obtain ⟨h1, h2⟩ := ha
  exact ⟨hw, mem_gen_of_regular (N42_1Fin.regular_of h1 h2), N2_8Transfer.mem_G8 h1.fr h1.gen h1.zero h1.inj, h2, h1.fr,
    readTr_of h1.fr.1 h1.tr⟩

end IGBlueprint.Lib.N62_8Fin
