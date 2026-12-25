import IGBlueprint.Lib.PrintedP4BdryTipDef
import IGBlueprint.Lib.PrintedP4UnionCont
import IGBlueprint.Lib.N4_6Lifted
import IGBlueprint.Lib.N4_6PrefixGeom
import IGBlueprint.Lib.N62_4RestartRead
import IGBlueprint.Lib.N15_3Restart
import IGBlueprint.Lib.N4_5DriverRead
import IGBlueprint.Lib.N37_3Kill
import IGBlueprint.Lib.N7_4RootMarks
import InteractingSLE.Spec.Supplement.BW1PropFrozen
import InteractingSLE.Spec.Sec7.ContinuityProb6Shift
import InteractingSLE.Spec.Supplement.GB7aCmpPath
import InteractingSLE.Spec.Restart.ClockTrace

/-!
# The line near its tip, read from its past

The rest of a generated line after a time `s` before its end is again generated, also when its
lifetime is finite, and near the tip it depends only on the line up to a later time `T`. Such a
stopped line is read measurably from the rational samples of its past.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.PrintedIV.BdryTip

open InteractingSLE IGBlueprint.Lib IGBlueprint.Lib.PathMeasurable
open LineLocal (dyad dyad_le tendsto_dyad)

/-! ### The rest of a generated line -/

/-- The rest of a generated line after a time before its end is generated. -/
theorem futureStage_generated {a : Stage} (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0)
    {s : ℝ≥0} (hs : (s : ℝ≥0∞) < a.life) : (N62_4.futureStage a s).generated := by
  have hbW : (N62_4.futureDrive a s).W = fun u => a.W (s + u) - a.W s := by
    simp only [N62_4.futureDrive, StageLaw.reg_eq hW]
  have hbc : Continuous (N62_4.futureDrive a s).W := by
    rw [hbW]; exact (hW.comp (continuous_const.add continuous_id)).sub continuous_const
  have hb0 : (N62_4.futureDrive a s).W 0 = 0 := by rw [hbW]; simp
  change Stage.generated ⟨N62_4.futureDrive a s, StageLaw.ctrace (N62_4.futureDrive a s)⟩
  by_cases htop : a.life = ⊤
  · obtain ⟨h1, h2⟩ := N15_3.gen_shift hW h0 hg htop s
    have hl : (N62_4.futureDrive a s).life = ⊤ := by
      show a.life - s = ⊤
      rw [htop]; exact ENNReal.top_sub_coe
    rw [← hbW, ← hl] at h1
    exact StageLaw.generated_ctrace h1 hbc hb0 fun _ => h2
  obtain ⟨T, hT⟩ : ∃ T : ℝ≥0, a.life = T := ⟨a.life.toNNReal, (ENNReal.coe_toNNReal htop).symm⟩
  have hsT : s < T := by rw [hT] at hs; exact ENNReal.coe_lt_coe.1 hs
  have hT0 : (0 : ℝ) < T := NNReal.coe_pos.2 (zero_le.trans_lt hsT)
  have hUc : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
  have hU0 : a.toDrive.realDriver 0 = 0 := by
    change a.W (Real.toNNReal 0) = 0
    rw [Real.toNNReal_zero, h0]
  have hLT : IsLoewnerTraceLT a.toDrive.realDriver (T : ℝ) (fun r : ℝ => a.η r.toNNReal) :=
    GB7a.isLoewnerTraceLT_of_agree hg.1 (le_of_eq hT.symm) fun r _ _ => rfl
  have hηc : ContinuousOn (fun r : ℝ => a.η r.toNNReal) (Icc 0 (T : ℝ)) :=
    hg.1.2.1.comp continuous_real_toNNReal.continuousOn fun r hr => by
      show ((r.toNNReal : ℝ≥0) : ℝ≥0∞) ≤ a.life
      rw [hT]
      exact ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hr.2)
  have hL := Theorem14.BW1Prop.isLoewnerTrace_ext_close hLT hUc hU0 hT0 hηc
  set v : ℝ≥0 → ℝ := fun u => a.W (min u T) with hv
  have hvc : Continuous v := hW.comp (continuous_id.min continuous_const)
  have hv0 : v 0 = 0 := by
    show a.W (min 0 T) = 0
    rw [min_eq_left (zero_le : (0 : ℝ≥0) ≤ T), h0]
  have hext : YuanCorollary13.extDrive a.toDrive.realDriver (T : ℝ) = fun r : ℝ => v r.toNNReal := by
    funext r
    show a.W (min r (T : ℝ)).toNNReal = a.W (min r.toNNReal T)
    congr 1
    rw [(show Monotone Real.toNNReal from fun _ _ h => Real.toNNReal_le_toNNReal h).map_min,
      Real.toNNReal_coe]
  rw [hext] at hL
  obtain ⟨η₂, hη₂⟩ := Sec7.Positive.exists_isGeneratingTrace_shiftNN_of_isGeneratingTrace hvc hv0
    (IsLoewnerTrace.isGeneratingTrace (w := v) hL) s
  have hl : (N62_4.futureDrive a s).life = ((T - s : ℝ≥0) : ℝ≥0∞) := by
    show a.life - s = _
    rw [hT, ENNReal.coe_sub]
  have h1 : IsGeneratingTrace (N62_4.futureDrive a s).W (N62_4.futureDrive a s).life η₂ := by
    rw [hl]
    refine Sec7.IsGeneratingTrace.congr_lt (hη₂.mono_horizon le_top) fun u hu => ?_
    have hu' : s + u ≤ T := by
      have := ENNReal.coe_lt_coe.1 hu
      rw [add_comm]
      exact (lt_tsub_iff_right.1 this).le
    rw [hbW]
    show a.W (s + u) - a.W s = v (s + u) - v s
    simp only [hv, min_eq_left hu', min_eq_left hsT.le]
  exact StageLaw.generated_ctrace h1 hbc hb0 fun h => by
    rw [hl] at h; exact absurd h ENNReal.coe_ne_top

/-- The lifted future of a generated line is the curve of its rest. -/
theorem liftedFuture_eq_path {a : Stage} (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0)
    {s : ℝ≥0} (hs0 : 0 < s) (hs : (s : ℝ≥0∞) < a.life) :
    a.liftedFuture s = (N62_4.futureStage a s).path := by
  have hbW : (N62_4.futureStage a s).W = fun u => a.W (s + u) - a.W s := by
    simp only [N62_4.futureStage, N62_4.futureDrive, StageLaw.reg_eq hW]
  refine N4_6Lifted.liftedFuture_eq hg (futureStage_generated hg hW h0 hs) hW ?_ h0 ?_ hs0 hs rfl
    fun u _ => congrFun hbW u
  · rw [hbW]; exact (hW.comp (continuous_const.add continuous_id)).sub continuous_const
  · rw [hbW]; simp

/-- Two generating traces of drivers which agree before `t` agree up to `t`. -/
theorem eta_eq_of_generated {w w' : ℝ≥0 → ℝ} {t : ℝ≥0} {η η' : ℝ≥0 → ℂ}
    (hη : IsGeneratingTrace w t η) (hη' : IsGeneratingTrace w' t η') (hw : Continuous w)
    (hw' : Continuous w') (h0 : w 0 = 0) (h0' : w' 0 = 0)
    (h : ∀ u : ℝ≥0, u < t → w' u = w u) : ∀ u ≤ t, η u = η' u := by
  have h1 := LP.drivingTrace_eq hη hw.continuousOn h0
    (w' := w') fun u hu => h u (ENNReal.coe_lt_coe.1 hu)
  have h2 := LP.drivingTrace_eq hη' hw'.continuousOn h0' (w' := w') fun u _ => rfl
  intro u hu
  have h3 := congrFun (congrArg Prod.snd (h1.symm.trans h2)) u
  simpa only [min_eq_left (ENNReal.coe_le_coe.2 hu), ENNReal.toNNReal_coe] using h3

/-- Near the tip at time `s` the lifted future does not see what the line does after time `T > s`. -/
theorem through_stopped {a : Stage} (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0)
    {s T : ℝ≥0} (hs0 : 0 < s) (hsT : s < T) (hT : (T : ℝ≥0∞) ≤ a.life) :
    ∃ r > (0 : ℝ), ∀ R < r, (a.liftedFuture s).through (outerCircle R) =
      ((RootData.stopped a T).liftedFuture s).through (outerCircle R) := by
  set c := RootData.stopped a T with hc
  have hcg : c.generated := N37_3Kl.generated_stopped hg hW hT
  have hcW : Continuous c.W := hW.comp (continuous_const.min continuous_id)
  have hc0 : c.W 0 = 0 := by
    show a.W (min T 0) = 0
    rw [min_eq_right (zero_le : (0 : ℝ≥0) ≤ T), h0]
  have hsa : (s : ℝ≥0∞) < a.life := (ENNReal.coe_lt_coe.2 hsT).trans_le hT
  have hsc : (s : ℝ≥0∞) < c.life := ENNReal.coe_lt_coe.2 hsT
  rw [liftedFuture_eq_path hg hW h0 hs0 hsa, liftedFuture_eq_path hcg hcW hc0 hs0 hsc]
  set b := N62_4.futureStage a s with hb
  set d := N62_4.futureStage c s with hd
  have hbg : b.generated := futureStage_generated hg hW h0 hsa
  have hdg : d.generated := futureStage_generated hcg hcW hc0 hsc
  have hbW : b.W = fun u => a.W (s + u) - a.W s := by
    simp only [hb, N62_4.futureStage, N62_4.futureDrive, StageLaw.reg_eq hW]
  have hdW : d.W = fun u => c.W (s + u) - c.W s := by
    simp only [hd, N62_4.futureStage, N62_4.futureDrive, StageLaw.reg_eq hcW]
  have hbc : Continuous b.W := by
    rw [hbW]; exact (hW.comp (continuous_const.add continuous_id)).sub continuous_const
  have hdc : Continuous d.W := by
    rw [hdW]; exact (hcW.comp (continuous_const.add continuous_id)).sub continuous_const
  have hb0 : b.W 0 = 0 := by rw [hbW]; simp
  have hd0 : d.W 0 = 0 := by rw [hdW]; simp
  set t : ℝ≥0 := T - s with ht
  have ht0 : 0 < t := tsub_pos_of_lt hsT
  have hdl : d.life = (t : ℝ≥0∞) := by
    show (T : ℝ≥0∞) - s = _
    rw [ht, ENNReal.coe_sub]
  have hbl : (t : ℝ≥0∞) ≤ b.life := by
    show _ ≤ a.life - s
    rw [ht, ENNReal.coe_sub]
    exact tsub_le_tsub_right hT _
  have hW' : ∀ u : ℝ≥0, u < t → d.W u = b.W u := by
    intro u hu
    have h1 : s + u ≤ T := by rw [add_comm]; exact (lt_tsub_iff_right.1 hu).le
    rw [hbW, hdW]
    show a.W (min T (s + u)) - a.W (min T s) = a.W (s + u) - a.W s
    rw [min_eq_right h1, min_eq_right hsT.le]
  have hbgen : IsGeneratingTrace b.W t b.η := hbg.1.mono_horizon hbl
  have hdgen : IsGeneratingTrace d.W t d.η := by rw [← hdl]; exact hdg.1
  have hη : ∀ u ≤ t, b.η u = d.η u :=
    eta_eq_of_generated hbgen hdgen hbc hdc hb0 hd0 hW'
  have hseg : b.segment t = d.segment t := by
    unfold Stage.segment
    refine N6_3.ofFun_congr fun u hu => ?_
    have h1 : ((t : ℝ) * u).toNNReal ≤ t :=
      Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right t.coe_nonneg hu.2)
    rw [hη _ h1]
  obtain ⟨u, hu, huH⟩ := Restart.IsGeneratingTrace.exists_mem_H hbgen hbc.continuousOn hb0 ht0 le_rfl
  have hne : b.η u ≠ 0 := fun h => by
    rw [h] at huH
    exact lt_irrefl (0 : ℝ) (by simpa [QuantumZipper.H] using huH)
  refine ⟨‖b.η u‖, norm_pos_iff.2 hne, fun R hR => ?_⟩
  have hE : IsClosed (outerCircle R) :=
    (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).isClosed_compl
  have key : ∀ e : Stage, e.generated → Continuous e.W → e.W 0 = 0 → 0 < e.life →
      (∃ v ≤ t, R < ‖e.η v‖) →
      e.path.through (outerCircle R) = (e.segment t).through (outerCircle R) := by
    intro e heg heW he0 hel ⟨v, hv, hRv⟩
    have hL := N4_6PrefixGeom.clock_raw_pos_alive heg heW he0 hel
    rw [N4_6PrefixGeom.segment_eq_part_alive heg hL t]
    refine (N7_4.through_part_eq_of_hits e.path hE (StrongMarkov.cl_mem e t).1
      (StrongMarkov.cl_mem e t).2 ?_).symm
    have hmem : pt (e.η v) ∈ (e.segment t).trace := by
      rw [N4_6PrefixGeom.trace_segment_generated heg t]
      exact ⟨e.η v, ⟨v, ⟨zero_le, hv⟩, rfl⟩, rfl⟩
    rw [N4_6PrefixGeom.segment_eq_part_alive heg hL t] at hmem
    obtain ⟨w, hw, hwv⟩ := hmem
    refine ⟨w, hw, hwv ▸ fun ⟨z, hz, hzv⟩ => ?_⟩
    rw [OnePoint.coe_injective hzv, Metric.mem_ball, dist_zero_right] at hz
    exact absurd (hz.trans hRv) (lt_irrefl _)
  rw [key b hbg hbc hb0 (lt_of_lt_of_le (ENNReal.coe_pos.2 ht0) hbl) ⟨u, hu.2.le, hR⟩,
    key d hdg hdc hd0 (by rw [hdl]; exact ENNReal.coe_pos.2 ht0)
      ⟨u, hu.2.le, by rw [← hη u hu.2.le]; exact hR⟩, hseg]

/-! ### The stopped line read from its past -/

/-- The trace up to `T`, read from rational samples, in the frame of the start `x`. -/
def recEta (x : ℝ) (p : ℚ≥0 → ℂ) (T : ℝ≥0) (u : ℝ≥0) : ℂ :=
  StageLaw.creg (fun v => limUnder atTop (fun n => p (dyad n (min v T))) - x) (min u T)

/-- The stopped trace with no driver yet. -/
def recHead (x : ℝ) (y : ℝ≥0∞ × (ℚ≥0 → ℂ)) (T : ℝ≥0) : Stage :=
  ⟨⟨fun _ => 0, fun _ _ _ => 0, T⟩, recEta x y.2 T⟩

/-- The driver of a simple stage as a function of its curve. -/
def driverOf : Curve → ℝ≥0∞ × (ℝ≥0 → ℝ) := Classical.choose N4_5DriverRead.exists_driver_read

/-- The stopped line read from its past. -/
def recStage (x : ℝ) (y : ℝ≥0∞ × (ℚ≥0 → ℂ)) (T : ℝ≥0) : Stage :=
  ⟨⟨fun t => StageLaw.reg (driverOf (recHead x y T).path).2 t -
      StageLaw.reg (driverOf (recHead x y T).path).2 0, fun _ _ _ => 0, T⟩, recEta x y.2 T⟩

theorem continuous_recStage_W (x : ℝ) (y : ℝ≥0∞ × (ℚ≥0 → ℂ)) (T : ℝ≥0) :
    Continuous (recStage x y T).W := (StageLaw.continuous_reg _).sub continuous_const

theorem recStage_W_zero (x : ℝ) (y : ℝ≥0∞ × (ℚ≥0 → ℂ)) (T : ℝ≥0) : (recStage x y T).W 0 = 0 :=
  sub_self _

theorem continuous_recEta (x : ℝ) (p : ℚ≥0 → ℂ) (T : ℝ≥0) : Continuous (recEta x p T) :=
  (StageLaw.continuous_creg _).comp (continuous_id.min continuous_const)

theorem measurable_creg_min {α : Type*} [MeasurableSpace α] {X : ℝ≥0 → α → ℂ}
    (hX : ∀ v, Measurable (X v)) {T : α → ℝ≥0} (hT : Measurable T) :
    Measurable fun a => fun u => StageLaw.creg (fun v => X v a) (min u (T a)) := by
  have hc := StageLaw.measurable_creg hX
  refine measurable_pi_iff.2 fun u => ?_
  have hu : Measurable (Function.uncurry fun (r : ℝ≥0) (a : α) =>
      StageLaw.creg (fun v => X v a) r) :=
    measurable_uncurry_of_continuous_of_measurable (fun a => StageLaw.continuous_creg _)
      (fun r => (measurable_pi_apply r).comp hc)
  exact hu.comp ((measurable_const.min hT).prodMk measurable_id)

theorem measurable_recEta (x : ℝ) : Measurable fun q : (ℝ≥0∞ × (ℚ≥0 → ℂ)) × ℝ≥0 =>
    recEta x q.1.2 q.2 := by
  have h1 : ∀ v : ℝ≥0, Measurable fun q : (ℝ≥0∞ × (ℚ≥0 → ℂ)) × ℝ≥0 =>
      limUnder atTop (fun n => q.1.2 (dyad n (min v q.2))) - (x : ℂ) := by
    intro v
    refine Measurable.sub_const ?_ _
    refine (StronglyMeasurable.limUnder (l := atTop) fun n =>
      Measurable.stronglyMeasurable ?_).measurable
    have h2 : Measurable fun p : (ℝ≥0∞ × (ℚ≥0 → ℂ)) × ℕ => p.1.2 ((p.2 : ℚ≥0) / 2 ^ n) :=
      measurable_from_prod_countable_left fun j => by
        show Measurable fun y : ℝ≥0∞ × (ℚ≥0 → ℂ) => y.2 ((j : ℚ≥0) / 2 ^ n)
        exact (measurable_pi_apply _).comp measurable_snd
    have h3 : Measurable fun q : (ℝ≥0∞ × (ℚ≥0 → ℂ)) × ℝ≥0 => ⌊min v q.2 * 2 ^ n⌋₊ :=
      Nat.measurable_floor.comp ((measurable_const.min measurable_snd).mul_const _)
    exact h2.comp (measurable_fst.prodMk h3)
  exact measurable_creg_min h1 measurable_snd

theorem measurable_stage {α : Type*} [MeasurableSpace α] {W : α → ℝ≥0 → ℝ} {T : α → ℝ≥0}
    {η : α → ℝ≥0 → ℂ} (hW : Measurable W) (hWc : ∀ a, Continuous (W a)) (hT : Measurable T)
    (hη : Measurable η) (hηc : ∀ a, Continuous (η a)) :
    Measurable fun a => (⟨⟨W a, fun _ _ _ => 0, T a⟩, η a⟩ : Stage) := by
  have hD : Measurable fun a => (⟨W a, fun _ _ _ => 0, T a⟩ : Drive) := by
    apply StageLaw.measurable_of_comap
    refine hW.prodMk (measurable_const.prodMk
      ((measurable_coe_nnreal_ennreal.comp hT).prodMk ?_))
    convert measurable_const (a := true) using 1
    funext a
    exact decide_eq_true ⟨hWc a, fun _ _ => continuous_const⟩
  apply StageLaw.measurable_of_comap
  refine hD.prodMk (hη.prodMk ?_)
  convert measurable_const (a := true) using 1
  funext a
  exact decide_eq_true (hηc a)

attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric in
theorem recHead_good (x : ℝ) (y : ℝ≥0∞ × (ℚ≥0 → ℂ)) (T : ℝ≥0) : recHead x y T ∈ good := by
  refine ⟨continuous_recEta x y.2 T, fun m => ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_ge (T : ℝ)
  refine ⟨N, fun q hq => ?_⟩
  have hTq : T ≤ (q : ℝ).toNNReal := by
    rw [← Real.toNNReal_coe (r := T)]
    exact Real.toNNReal_le_toNNReal (hN.trans hq)
  have he : endPt (recHead x y T) = pt ((recHead x y T).η (q : ℝ).toNNReal) := by
    rw [endPt_eq (show Continuous (recHead x y T).η from continuous_recEta x y.2 T)]
    unfold Stage.endPoint
    rw [if_neg (show (recHead x y T).life ≠ ⊤ from ENNReal.coe_ne_top)]
    show pt (recEta x y.2 T (T : ℝ≥0∞).toNNReal) = pt (recEta x y.2 T (q : ℝ).toNNReal)
    unfold recEta
    rw [ENNReal.toNNReal_coe, min_self, min_eq_right hTq]
  rw [he, dist_self]
  positivity

theorem measurable_driverOf : Measurable driverOf :=
  (Classical.choose_spec N4_5DriverRead.exists_driver_read).1

theorem measurable_recStage (x : ℝ) :
    Measurable fun q : (ℝ≥0∞ × (ℚ≥0 → ℂ)) × ℝ≥0 => recStage x q.1 q.2 := by
  have hη := measurable_recEta x
  have hH : Measurable fun q : (ℝ≥0∞ × (ℚ≥0 → ℂ)) × ℝ≥0 => recHead x q.1 q.2 :=
    measurable_stage measurable_const (fun _ => continuous_const) measurable_snd hη
      fun q => continuous_recEta x q.1.2 q.2
  have hp : Measurable fun q : (ℝ≥0∞ × (ℚ≥0 → ℂ)) × ℝ≥0 => (recHead x q.1 q.2).path := by
    have e : (fun q : (ℝ≥0∞ × (ℚ≥0 → ℂ)) × ℝ≥0 => (recHead x q.1 q.2).path) =
        fun q => Curve.ofRaw (PathMeasurable.raw (recHead x q.1 q.2)) :=
      funext fun q => path_eq_raw (recHead_good x q.1 q.2)
    rw [e]
    exact measurable_path'.comp hH
  refine measurable_stage ?_ (fun q => continuous_recStage_W x q.1 q.2) measurable_snd hη
    fun q => continuous_recEta x q.1.2 q.2
  have hr : Measurable fun q : (ℝ≥0∞ × (ℚ≥0 → ℂ)) × ℝ≥0 =>
      StageLaw.reg (driverOf (recHead x q.1 q.2).path).2 :=
    StageLaw.measurable_reg (X := fun u (q : (ℝ≥0∞ × (ℚ≥0 → ℂ)) × ℝ≥0) =>
      (driverOf (recHead x q.1 q.2).path).2 u)
      fun u => (measurable_pi_apply u).comp (measurable_snd.comp (measurable_driverOf.comp hp))
  exact measurable_pi_iff.2 fun t =>
    Measurable.sub (measurable_pi_iff.1 hr t) (measurable_pi_iff.1 hr 0)

/-- The stopped line is the one read from the rational samples of its past. -/
theorem recStage_eq {a : Stage} (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0)
    (hV : a.V = fun _ _ _ => 0) (hi : InjOn a.η {u : ℝ≥0 | (u : ℝ≥0∞) ≤ a.life})
    {T : ℝ≥0} (hT : (T : ℝ≥0∞) ≤ a.life) {x : ℝ} {y : ℝ≥0∞ × (ℚ≥0 → ℂ)}
    (hy : ∀ q : ℚ≥0, (q : ℝ≥0) ≤ T → y.2 q - x = a.η q) :
    recStage x y T = RootData.stopped a T := by
  set c := RootData.stopped a T with hc
  have hcg : c.generated := N37_3Kl.generated_stopped hg hW hT
  have hcW : Continuous c.W := hW.comp (continuous_const.min continuous_id)
  have hc0 : c.W 0 = 0 := by
    show a.W (min T 0) = 0
    rw [min_eq_right (zero_le : (0 : ℝ≥0) ≤ T), h0]
  have hηc : Continuous c.η := N2_5.continuous_eta_of_generated hcg
  have hηe : recEta x y.2 T = c.η := by
    have hlim : (fun v => limUnder atTop (fun n => y.2 (dyad n (min v T))) - (x : ℂ)) = c.η := by
      funext v
      have h1 : Tendsto (fun n => y.2 (dyad n (min v T))) atTop (𝓝 (a.η (min v T) + x)) := by
        have h2 : Tendsto (fun n => a.η (dyad n (min v T) : ℚ≥0)) atTop (𝓝 (a.η (min v T))) := by
          have h3 : ∀ n, a.η (dyad n (min v T) : ℚ≥0) = c.η (dyad n (min v T) : ℚ≥0) := fun n => by
            show _ = a.η (min T _)
            rw [min_eq_right ((dyad_le n _).trans (min_le_right _ _))]
          have h4 : c.η (min v T) = a.η (min v T) := by
            show a.η (min T (min v T)) = _
            rw [min_eq_right (min_le_right _ _)]
          rw [← h4]
          exact ((hηc.tendsto _).comp (tendsto_dyad (min v T))).congr fun n => (h3 n).symm
        refine (h2.add_const (x : ℂ)).congr fun n => ?_
        rw [← hy _ ((dyad_le n _).trans (min_le_right _ _)), sub_add_cancel]
      rw [h1.limUnder_eq, add_sub_cancel_right]
      show a.η (min v T) = a.η (min T v)
      rw [min_comm]
    funext u
    unfold recEta
    rw [hlim, StageLaw.creg_eq hηc]
    show a.η (min T (min u T)) = a.η (min T u)
    rw [min_comm u T, ← min_assoc, min_self]
  have hreg : N2_3.Regular Word.bare c := by
    refine ⟨?_, hcg, hc0, fun i => i.elim0, fun j => j.elim0⟩
    have hcV : c.V = fun _ _ _ => 0 := by
      funext e j u
      show a.V e j (min T u) = 0
      rw [hV]
    refine ⟨hcW, fun s i => by rw [hcV]; exact continuous_const,
      fun s i _ => by rw [hcV], fun u hu => ?_⟩
    have hl : c.life.toNNReal = T := ENNReal.toNNReal_coe T
    have hu' : T ≤ u := ENNReal.coe_le_coe.1 hu
    rw [hl]
    refine ⟨?_, fun s i => by rw [hcV]⟩
    show a.W (min T u) = a.W (min T T)
    rw [min_eq_left hu', min_self]
  have hsimple : N2_8.SimpleStage c := by
    refine N2_8.simpleStage_of hcg.1 hcW hc0 fun u hu v hv huv => ?_
    have hu' : u ≤ T := ENNReal.coe_le_coe.1 hu
    have hv' : v ≤ T := ENNReal.coe_le_coe.1 hv
    have h1 : a.η u = a.η v := by
      have : a.η (min T u) = a.η (min T v) := huv
      rwa [min_eq_right hu', min_eq_right hv'] at this
    exact hi ((ENNReal.coe_le_coe.2 hu').trans hT) ((ENNReal.coe_le_coe.2 hv').trans hT) h1
  have hR := (Classical.choose_spec N4_5DriverRead.exists_driver_read).2 Word.bare c hreg hsimple
  have hpath : (recHead x y T).path = c.path := by
    have : recHead x y T = ⟨⟨fun _ => 0, fun _ _ _ => 0, T⟩, c.η⟩ := by
      unfold recHead
      rw [hηe]
    rw [this]
    rfl
  have hD : (driverOf (recHead x y T).path).2 = c.W := by
    rw [hpath]
    exact congrArg Prod.snd hR
  have hcV : c.V = fun _ _ _ => 0 := by
    funext e j u
    show a.V e j (min T u) = 0
    rw [hV]
  have hW2 : (fun t => c.W t - c.W 0) = c.W := by
    funext t
    rw [hc0, sub_zero]
  unfold recStage
  rw [hD, StageLaw.reg_eq hcW, hW2, hηe, ← hcV]
  rfl

end IGBlueprint.PrintedIV.BdryTip
