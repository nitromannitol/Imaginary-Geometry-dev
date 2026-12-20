import IGBlueprint.Lib.N4_5FrozenObserve
import IGBlueprint.Lib.N4_5EndChord
import InteractingSLE.Spec.Sec7.Lemma71BStop

/-! The regularity and transport facts of a ready coupling pass to the stage law through
measurable good sets. The dyadic transport tests suffice by continuity of the real images. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N4_5StageFacts

open IGBlueprint IGBlueprint.Lib.N2_3
open InteractingSLE.LawUnique (dyadicTime upperDyadic tendsto_dyadicTime_upperDyadic)
open InteractingSLE.Certify2426 InteractingSLE.Theorem14.GW2Bh
open InteractingSLE.MartChar.RealFlow

private def Base : Set Stage :=
  {a | Good a ∧ a ∈ PathMeasurable.good ∧ a.W 0 = 0}

private theorem measurableSet_base : MeasurableSet Base :=
  measurableSet_good.inter (PathMeasurable.measurableSet_good.inter
    (measurableSet_eq_fun ((measurable_drive_W_at 0).comp measurable_toDrive) measurable_const))

private def Gen : Set Stage := {a | a ∈ Base ∧ a.generated}

private theorem generated_of_base {a : Stage} (ha : a ∈ Base)
    (hgen : InteractingSLE.IsGeneratingTrace a.W a.life a.η) : a.generated := by
  have hg := StageLaw.generated_ctrace hgen ha.1.1.1 ha.2.2 fun htop => by
    have h := PathMeasurable.tendsto_of_good ha.2.1
    rw [Stage.endPoint, if_pos htop] at h
    exact N2_8Transfer.tendsto_norm_of_pole h
  have hη : a.η = StageLaw.ctrace a.toDrive :=
    ceq_of_dyad ha.1.2.1 (StageLaw.continuous_creg _) ha.1.2.2
  obtain ⟨d, η⟩ := a
  change η = StageLaw.ctrace d at hη
  subst η
  exact hg

/-- The generating condition is Borel on the regular continuous-stage locus. -/
private theorem measurableSet_gen : MeasurableSet Gen := by
  let E := {a : Base | InteractingSLE.IsGeneratingTrace a.1.W a.1.life a.1.η}
  have hE : MeasurableSet E := InteractingSLE.Restart.RetLeaf.measurableSet_isGeneratingTrace
    (fun t => ((measurable_drive_W_at t).comp measurable_toDrive).comp measurable_subtype_coe)
    (fun a => a.2.1.1.1) (fun a => a.2.2.2)
    ((measurable_drive_life.comp measurable_toDrive).comp measurable_subtype_coe)
    (fun t => (PathMeasurable.measurable_eta_at t).comp measurable_subtype_coe)
    (fun a => a.2.1.2.1)
  have e : Gen = (Subtype.val : Base → Stage) '' E := by
    ext a
    constructor
    · rintro ⟨ha, hg⟩
      exact ⟨⟨a, ha⟩, hg.1, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨b.2, generated_of_base b.2 hb⟩
  rw [e]
  exact (MeasurableEmbedding.subtype_coe measurableSet_base).measurableSet_image.2 hE

private theorem rightImgRead_eq_global {a : Stage} (hW : Continuous a.W) (t : ℝ≥0) (x : ℝ) :
    rightImgRead t x a.W = rightImg (fun r : ℝ => a.W r.toNNReal) x t := by
  rw [rightImgRead_eq x hW.continuousOn]
  refine InteractingSLE.Sec7.Lemma71B.rightImg_congr (hW.comp continuous_real_toNNReal)
    t.coe_nonneg (fun r hr => ?_) x
  simp [InteractingSLE.frozenDrive, min_eq_left hr.2]

private theorem leftImgRead_eq_global {a : Stage} (hW : Continuous a.W) (t : ℝ≥0) (x : ℝ) :
    rightImgRead t (-x) (fun u => -a.W u) = rightImg (fun r : ℝ => -a.W r.toNNReal) (-x) t := by
  rw [rightImgRead_eq (-x) (show ContinuousOn (fun u => -a.W u) (Iic t) from hW.neg.continuousOn)]
  refine InteractingSLE.Sec7.Lemma71B.rightImg_congr (hW.neg.comp continuous_real_toNNReal)
    t.coe_nonneg (fun r hr => ?_) (-x)
  simp [InteractingSLE.frozenDrive, min_eq_left hr.2]

private def ReadTransport (w : Word) (a : Stage) : Prop :=
  ∀ q : ℕ × ℕ, (dyadicTime q : ℝ≥0∞) < a.life →
    (∀ i, a.toDrive.left w i (dyadicTime q) =
      -rightImgRead (dyadicTime q) (-w.xL i) (fun t => -a.W t)) ∧
    (∀ j, a.toDrive.right w j (dyadicTime q) = rightImgRead (dyadicTime q) (w.xR j) a.W)

private theorem measurableSet_readTransport (w : Word) : MeasurableSet {a : Stage | ReadTransport w a} := by
  have hW : Measurable fun a : Stage => a.W := measurable_pi_iff.2 fun t =>
    (measurable_drive_W_at t).comp measurable_toDrive
  have hN : Measurable fun a : Stage => fun t => -a.W t := measurable_pi_iff.2 fun t =>
    ((measurable_drive_W_at t).comp measurable_toDrive).neg
  refine measurableSet_setOfPred.2 (Measurable.forall fun q => ?_)
  refine (measurableSet_setOfPred.1 (measurableSet_lt measurable_const
    (measurable_drive_life.comp measurable_toDrive))).imp ?_
  refine (Measurable.forall fun i => ?_).and (Measurable.forall fun j => ?_)
  · exact measurableSet_setOfPred.1 (measurableSet_eq_fun
      ((measurable_drive_V_at .left i (dyadicTime q)).comp measurable_toDrive)
      ((measurable_rightImgRead (dyadicTime q) (-w.xL i)).comp hN).neg)
  · exact measurableSet_setOfPred.1 (measurableSet_eq_fun
      ((measurable_drive_V_at .right j (dyadicTime q)).comp measurable_toDrive)
      ((measurable_rightImgRead (dyadicTime q) (w.xR j)).comp hW))

private theorem stop_real_agree (a : Stage) (t : ℝ≥0) {r : ℝ≥0} (hr : r ≤ t) :
    EqOn (fun s : ℝ => a.stopW t s.toNNReal) (fun s : ℝ => a.W s.toNNReal) (Icc 0 (r : ℝ)) := by
  intro s hs
  exact (N4_5ZH.stop_agree a t s ⟨hs.1, hs.2.trans (by exact_mod_cast hr)⟩).symm

private theorem readTransport_of_transports {a : Stage} {w : Word} (hW : Continuous a.W)
    (htr : a.toDrive.transports w) : ReadTransport w a := by
  intro q hq
  let t := dyadicTime q
  refine ⟨fun i => ?_, fun j => ?_⟩
  · obtain ⟨v, hv, he⟩ := (htr t hq).1 i
    rw [he ⟨zero_le, le_rfl⟩, (isLeftForceImage_iff.1 hv).2.2.2, leftImgRead_eq_global hW]
    congr 1
    exact InteractingSLE.Sec7.Lemma71B.rightImg_congr (hW.comp continuous_real_toNNReal).neg
      t.coe_nonneg (fun s hs => congrArg Neg.neg (stop_real_agree a t le_rfl hs)) _
  · obtain ⟨v, hv, he⟩ := (htr t hq).2 j
    rw [he ⟨zero_le, le_rfl⟩, (isRightForceImage_iff.1 hv).2.2.2, rightImgRead_eq_global hW]
    exact InteractingSLE.Sec7.Lemma71B.rightImg_congr (hW.comp continuous_real_toNNReal)
      t.coe_nonneg (stop_real_agree a t le_rfl) _

/-- Equality with a continuous function on the dyadics before the lifetime extends to
all strictly live times. -/
private theorem eq_before_of_dyadic {f g : ℝ≥0 → ℝ} (hf : Continuous f) (hg : Continuous g)
    {T : ℝ≥0∞} (h : ∀ q : ℕ × ℕ, (dyadicTime q : ℝ≥0∞) < T → f (dyadicTime q) = g (dyadicTime q))
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < T) : f t = g t := by
  have hT := tendsto_dyadicTime_upperDyadic t
  have he : ∀ᶠ n in atTop, (dyadicTime (upperDyadic t n) : ℝ≥0∞) < T :=
    ((ENNReal.continuous_coe.tendsto t).comp hT).eventually (Iio_mem_nhds ht)
  exact tendsto_nhds_unique ((hf.tendsto t).comp hT) (((hg.tendsto t).comp hT).congr' (by
    filter_upwards [he] with n hn
    exact (h _ hn).symm))

private theorem transports_of_readTransport {a : Stage} {w : Word} (hw : w.ordered)
    (hW : Continuous a.W) (hV : ∀ s i, Continuous (a.V s i)) (hW0 : a.W 0 = 0)
    (hread : ReadTransport w a) : a.toDrive.transports w := by
  have hcW := hW.comp continuous_real_toNNReal
  have hc (x : ℝ) : Continuous (fun t : ℝ≥0 => rightImg (fun r : ℝ => a.W r.toNNReal) x t) :=
    (continuousOn_rightImg hcW x).comp_continuous NNReal.continuous_coe fun t => t.coe_nonneg
  have hc' (x : ℝ) : Continuous (fun t : ℝ≥0 => -rightImg (fun r : ℝ => -a.W r.toNNReal) x t) :=
    ((continuousOn_rightImg hcW.neg x).comp_continuous NNReal.continuous_coe fun t => t.coe_nonneg).neg
  have hR (j : Fin w.right.length) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) :
      a.toDrive.right w j t = rightImg (fun r : ℝ => a.W r.toNNReal) (w.xR j) t :=
    eq_before_of_dyadic (hV .right j) (hc _) (fun q hq => (hread q hq).2 j |>.trans
      (rightImgRead_eq_global hW _ _)) ht
  have hL (i : Fin w.left.length) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) :
      a.toDrive.left w i t = -rightImg (fun r : ℝ => -a.W r.toNNReal) (-w.xL i) t :=
    eq_before_of_dyadic (hV .left i) (hc' _) (fun q hq => (hread q hq).1 i |>.trans
      (congrArg Neg.neg (leftImgRead_eq_global hW _ _))) ht
  intro t ht
  have hstop : Continuous (a.stopW t) := hW.comp (continuous_const.min continuous_id)
  have hzero : a.stopW t 0 = 0 := by simp [Drive.stopW, hW0]
  refine ⟨?_, ?_⟩
  · intro i
    obtain ⟨v, hv, -⟩ := existsUnique_isLeftForceImage hstop hzero (hw.2.1 i)
    refine ⟨v, hv, fun r hr => ?_⟩
    rw [hL i ((ENNReal.coe_le_coe.2 hr.2).trans_lt ht), (isLeftForceImage_iff.1 hv).2.2.2]
    congr 1
    exact (InteractingSLE.Sec7.Lemma71B.rightImg_congr hcW.neg r.coe_nonneg
      (fun s hs => congrArg Neg.neg (stop_real_agree a t hr.2 hs)) _).symm
  · intro j
    obtain ⟨v, hv, -⟩ := existsUnique_isRightForceImage hstop hzero (hw.2.2.2 j)
    refine ⟨v, hv, fun r hr => ?_⟩
    rw [hR j ((ENNReal.coe_le_coe.2 hr.2).trans_lt ht), (isRightForceImage_iff.1 hv).2.2.2]
    exact (InteractingSLE.Sec7.Lemma71B.rightImg_congr hcW r.coe_nonneg
      (stop_real_agree a t hr.2) _).symm

/-- The analytic stage facts needed by the eligible pocket closing theorem hold almost surely
under the stage law of an ordinary ready coupling. -/
theorem ae_stageFacts {Ω : Type} [mΩ : MeasurableSpace Ω] {w : Word} {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}
    {k : ℝ} (hk : ordinary k) (hw : w.ready) (hC : SignedCoupling k w P F X B h)
    (hXm : Measurable X) (hfg : ∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated) :
    ∀ᵐ a ∂stageLaw k w, a.toDrive.frozen w ∧ a.generated ∧ N2_8.SimpleStage a ∧ a.W 0 = 0 ∧
      a.toDrive.transports w ∧ (w.legal → a.life = ⊤) := by
  have hlaw := N4_5ZN.map_stageLaw hk.1 hw.1 hC hXm hfg
  have htr := N2_1.ae_reciprocal_transports (X := Stage.toDrive ∘ X) (F := F) (B := B) ⟨hC.1, hC.2.1.1⟩
  have hgood : ∀ᵐ a ∂stageLaw k w, a ∈ Gen ∧ a.toDrive.frozen w ∧ ReadTransport w a := by
    rw [← hlaw]
    have hm : MeasurableSet {a : Stage | a ∈ Gen ∧ a.toDrive.frozen w ∧ ReadTransport w a} :=
      measurableSet_gen.inter (((N4_5FrozenObserve.measurableSet_frozen w).preimage
        measurable_toDrive).inter (measurableSet_readTransport w))
    refine (ae_map_iff hXm.aemeasurable hm).2 ?_
    filter_upwards [hfg, htr, hC.2.1.1.2.2.2.2] with ω hf ht hinit
    have hr : Regular w (X ω) := ⟨hf.1, hf.2, hinit.1, hinit.2.1, hinit.2.2.1⟩
    exact ⟨⟨⟨good_of_regular hr, PathMeasurable.good_of_generated hf.2, hinit.1⟩, hf.2⟩, hf.1,
      readTransport_of_transports hf.1.1 ht.2⟩
  have hl : ∀ᵐ a ∂stageLaw k w, w.legal → a.life = ⊤ := by
    by_cases hl : w.legal
    · filter_upwards [N6_3.ae_life_legal hk.1 hl] with a ha _ using ha
    · exact ae_of_all _ fun _ h => absurd h hl
  filter_upwards [hgood, n2_8 k w hk hw, hl] with a ha hs hL
  obtain ⟨⟨hbase, hg⟩, hf, hr⟩ := ha
  exact ⟨hf, hg, hs, hbase.2.2, transports_of_readTransport hw.1 hf.1 hf.2.1 hbase.2.2 hr, hL⟩

end IGBlueprint.Lib.N4_5StageFacts
