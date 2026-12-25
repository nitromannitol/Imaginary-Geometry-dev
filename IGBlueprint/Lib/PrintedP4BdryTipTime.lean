import IGBlueprint.Lib.PrintedP4BdryTipRead
import IGBlueprint.Lib.N4_6Stop
import IGBlueprint.Lib.N6_3Fix
import IGBlueprint.Lib.N37_3Gm
import IGBlueprint.Lib.N2_8Transfer
import IGBlueprint.Lib.ExtBeffaraIndep
import InteractingSLE.Spec.Sec7.ContinuityProb2Join

/-!
# A first rational time of a line is a stopping time

The trace of a generated stage at a time before its end is a function of the past of the driver.
So the first rational time at which the past of the line passes a measurable test is a stopping
time of the driving filtration.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal NNRat Classical

namespace IGBlueprint.PrintedIV.BdryTip

open IGBlueprint InteractingSLE QuantumZipper IGBlueprint.Lib.StageMarkov IGBlueprint.Lib.N4_6
open IGBlueprint.Lib
open IGBlueprint.Lib.N2_3KK (stageOfC)

/-- The driver of a stage up to time `v`, made continuous, with no trace. -/
def lineDriver (v : ℝ≥0) (a : Stage) : Stage :=
  ⟨⟨fun u => StageLaw.reg (fun q => IGBlueprint.Lib.N6_3.kpath a (min q v)) u -
      StageLaw.reg (fun q => IGBlueprint.Lib.N6_3.kpath a (min q v)) 0,
    fun _ _ _ => 0, v⟩, fun _ => 0⟩

theorem continuous_lineDriver_W (v : ℝ≥0) (a : Stage) : Continuous (lineDriver v a).W :=
  (StageLaw.continuous_reg _).sub continuous_const

theorem lineDriver_W_zero (v : ℝ≥0) (a : Stage) : (lineDriver v a).W 0 = 0 := sub_self _

theorem measurable_lineDriver (w : Word) {v t : ℝ≥0} (hvt : v ≤ t) :
    Measurable[IGBlueprint.Lib.N6_3.pastσ w t] (lineDriver v) := by
  letI : MeasurableSpace Stage := IGBlueprint.Lib.N6_3.pastσ w t
  have hk : ∀ s : ℝ≥0, Measurable[IGBlueprint.Lib.N6_3.pastσ w t]
      fun a => IGBlueprint.Lib.N6_3.kpath a (min s v) := by
    intro s
    have hs : min s v ≤ t := (min_le_right _ _).trans hvt
    have h1 : Measurable[LP.ZeroOne.pathPast t] fun x : ℝ≥0 → ℝ => x (min s v) := by
      refine measurable_iff_comap_le.2 ?_
      exact le_iSup (fun r : {r : ℝ≥0 // r ≤ t} =>
        MeasurableSpace.comap (fun x : ℝ≥0 → ℝ => x r.1) inferInstance) ⟨min s v, hs⟩
    exact h1.comp (IGBlueprint.Lib.N6_3.measurable_kpath_past w t)
  have hr := @StageLaw.measurable_reg Stage (IGBlueprint.Lib.N6_3.pastσ w t)
    (fun s a => IGBlueprint.Lib.N6_3.kpath a (min s v)) hk
  have h0 : Measurable[IGBlueprint.Lib.N6_3.pastσ w t] fun a =>
      StageLaw.reg (fun q => IGBlueprint.Lib.N6_3.kpath a (min q v)) 0 :=
    measurable_pi_iff.1 hr 0
  have hT : Measurable[IGBlueprint.Lib.N6_3.pastσ w t] fun _ : Stage => v := measurable_const
  have hE : Measurable[IGBlueprint.Lib.N6_3.pastσ w t] fun _ : Stage => fun _ : ℝ≥0 => (0 : ℂ) :=
    measurable_const
  refine @measurable_stage Stage (IGBlueprint.Lib.N6_3.pastσ w t) _ _ _ ?_ ?_
    hT hE fun _ => continuous_const
  · refine measurable_pi_iff.2 fun u => ?_
    exact ((measurable_pi_apply u).comp hr).sub h0
  · exact fun a => continuous_lineDriver_W v a

/-- The trace at time `v` computed from the driver. -/
def etaP (v : ℝ≥0) (a : Stage) : ℂ :=
  limUnder atTop fun n : ℕ =>
    fwdMapInv (lineDriver v a).toDrive.realDriver v (Complex.I * (((n : ℝ) + 1)⁻¹ : ℝ))

theorem mem_H_seq (n : ℕ) : Complex.I * (((n : ℝ) + 1)⁻¹ : ℝ) ∈ H := by
  show 0 < (Complex.I * (((n : ℝ) + 1)⁻¹ : ℝ)).im
  rw [Complex.I_mul_im, Complex.ofReal_re]
  positivity

theorem measurable_etaP (w : Word) {v t : ℝ≥0} (hvt : v ≤ t) :
    Measurable[IGBlueprint.Lib.N6_3.pastσ w t] (etaP v) := by
  have h : ∀ n : ℕ, Measurable[IGBlueprint.Lib.N6_3.pastσ w t] fun a =>
      fwdMapInv (lineDriver v a).toDrive.realDriver v (Complex.I * (((n : ℝ) + 1)⁻¹ : ℝ)) :=
    fun n => @IGBlueprint.Lib.N37_3Gm.measurable_unzip_fixed Stage
      (IGBlueprint.Lib.N6_3.pastσ w t) (lineDriver v) (measurable_lineDriver w hvt)
      (continuous_lineDriver_W v) (lineDriver_W_zero v) v _ (mem_H_seq n)
  letI : MeasurableSpace Stage := IGBlueprint.Lib.N6_3.pastσ w t
  exact (StronglyMeasurable.limUnder (l := atTop) fun n => (h n).stronglyMeasurable).measurable

theorem etaP_eq {a : Stage} (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0) {v : ℝ≥0}
    (hv : (v : ℝ≥0∞) < a.life) : etaP v a = a.η v := by
  have hlt : ∀ q : ℝ≥0, ((min q v : ℝ≥0) : ℝ≥0∞) < a.life := fun q =>
    (ENNReal.coe_le_coe.2 (min_le_right q v)).trans_lt hv
  have hk : (fun q => IGBlueprint.Lib.N6_3.kpath a (min q v)) = fun q => a.W (min q v) :=
    funext fun q => if_pos (hlt q)
  have hc : Continuous fun q => a.W (min q v) := hW.comp (continuous_id.min continuous_const)
  have hd : (lineDriver v a).W = fun u => a.W (min u v) := by
    funext u
    show StageLaw.reg _ u - StageLaw.reg _ 0 = _
    rw [hk, StageLaw.reg_eq hc]
    simp [h0]
  have hr : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
  have hr0 : a.toDrive.realDriver 0 = 0 := by
    show a.W (Real.toNNReal 0) = 0
    rw [Real.toNNReal_zero, h0]
  have hl : Continuous (lineDriver v a).toDrive.realDriver :=
    (continuous_lineDriver_W v a).comp continuous_real_toNNReal
  have hl0 : (lineDriver v a).toDrive.realDriver 0 = 0 := by
    show (lineDriver v a).W (Real.toNNReal 0) = 0
    rw [Real.toNNReal_zero, lineDriver_W_zero]
  have heq : EqOn (lineDriver v a).toDrive.realDriver a.toDrive.realDriver (Icc 0 (v : ℝ)) := by
    intro s hs
    show (lineDriver v a).W s.toNNReal = a.W s.toNNReal
    rw [hd]
    show a.W (min s.toNNReal v) = a.W s.toNNReal
    rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hs.2)]
  have htip : Tendsto (fwdMapInv a.toDrive.realDriver v) (𝓝[H] 0) (𝓝 (a.η v)) :=
    hg.1.tendsto_fwdMapInv_tip hW.continuousOn h0 hv
  have hseq : Tendsto (fun n : ℕ => Complex.I * (((n : ℝ) + 1)⁻¹ : ℝ)) atTop (𝓝[H] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall mem_H_seq)
    have h1 : Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹ : ℝ)) atTop (𝓝 0) := by
      simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h2 := (Complex.continuous_ofReal.tendsto 0).comp h1
    have h3 := h2.const_mul Complex.I
    simpa using h3
  refine Tendsto.limUnder_eq ?_
  refine (htip.comp hseq).congr fun n => ?_
  exact (IGBlueprint.Lib.ExtBeffara.fwdMapInv_congr hl hl0 hr hr0 v.coe_nonneg heq
    (mem_H_seq n)).symm

/-! ### The first rational time -/

/-- The first rational time before the end at which the past of the line lies in `E`. -/
def hitTime (E : ℚ≥0 → Set (ℚ≥0 → ℂ)) (a : Stage) : ℝ≥0∞ :=
  ⨅ u : ℚ≥0, if ((u : ℝ≥0) : ℝ≥0∞) < a.life ∧
      (fun q : ℚ≥0 => a.η (min (q : ℝ≥0) (u : ℝ≥0))) ∈ E u
    then ((u : ℝ≥0) : ℝ≥0∞) else ⊤

theorem hitTime_lt_iff (E : ℚ≥0 → Set (ℚ≥0 → ℂ)) (a : Stage) (t : ℝ≥0) :
    hitTime E a < t ↔ ∃ u : ℚ≥0, (u : ℝ≥0) < t ∧ ((u : ℝ≥0) : ℝ≥0∞) < a.life ∧
      (fun q : ℚ≥0 => a.η (min (q : ℝ≥0) (u : ℝ≥0))) ∈ E u := by
  unfold hitTime
  rw [iInf_lt_iff]
  refine exists_congr fun u => ?_
  split_ifs with h
  · rw [ENNReal.coe_lt_coe]
    exact ⟨fun h' => ⟨h', h⟩, fun h' => h'.1⟩
  · exact iff_of_false not_top_lt fun h' => h h'.2

theorem measurable_hitTime {α : Type*} [MeasurableSpace α] {X : α → Stage}
    (hl : Measurable fun x => (X x).life) (he : ∀ v, Measurable fun x => (X x).η v)
    (E : ℚ≥0 → Set (ℚ≥0 → ℂ)) (hE : ∀ u, MeasurableSet (E u)) :
    Measurable fun x => hitTime E (X x) := by
  refine Measurable.iInf fun u => Measurable.ite ?_ measurable_const measurable_const
  refine (measurableSet_lt measurable_const hl).inter ?_
  exact measurable_pi_iff.2 (fun q => he _) (hE u)

theorem lifeSet_past (w : Word) {u t : ℝ≥0} (hu : u ≤ t) :
    MeasurableSet[IGBlueprint.Lib.N6_3.pastσ w t] {a : Stage | (u : ℝ≥0∞) < a.life} := by
  have hh : MeasurableSet[IGBlueprint.Lib.N6_3.pastσ w t] {a : Stage | (u : ℝ≥0∞) < a.life ∧
      (a.W u, fun i => a.toDrive.left w i u, fun j => a.toDrive.right w j u) ∈
        (univ : Set (ℝ × (Fin w.left.length → ℝ) × (Fin w.right.length → ℝ)))} := by
    unfold IGBlueprint.Lib.N6_3.pastσ InteractingSLE.killedDrivingSigma
    exact MeasurableSpace.measurableSet_generateFrom ⟨u, hu, univ, MeasurableSet.univ, rfl⟩
  simpa using hh

section Stop

variable {κ : ℝ} {w : Word} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
  {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ} {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ}
  {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {h : Ω → HField}

theorem isStoppingTime_hitTime (hκ : 0 < κ)
    (hC : IsOptionalHullCoupling κ w.xL w.xR w.ρL w.ρR P 𝓕 W VL VR B ζ h)
    (hX : IsMeasurableKilledDriving W VL VR ζ)
    (hgood : ∀ᵐ ω ∂P, (stageOfC w W VL VR ζ ω).generated ∧
      Continuous (stageOfC w W VL VR ζ ω).W ∧ (stageOfC w W VL VR ζ ω).W 0 = 0)
    (E : ℚ≥0 → Set (ℚ≥0 → ℂ)) (hE : ∀ u, MeasurableSet (E u)) (N : ℝ≥0) :
    IsStoppingTime (drivingFiltration P hX) fun ω =>
      (((min (hitTime E (stageOfC w W VL VR ζ ω)) N).toNNReal : ℝ≥0) : WithTop ℝ≥0) := by
  have hr : (drivingFiltration P hX).IsRightContinuous := by
    show (usualAugmentation (killedDrivingFiltration hX) P).IsRightContinuous
    rw [Ito.usualAugmentation_eq_rightCont]
    infer_instance
  refine isStoppingTime_of_measurableSet_lt_of_isRightContinuous (ι := ℝ≥0) fun t => ?_
  set X := stageOfC w W VL VR ζ with hXdef
  have hXm : Measurable X := measurable_stageOfC hC
  have hH : Measurable fun ω => hitTime E (X ω) :=
    measurable_hitTime (IGBlueprint.Lib.N2_8Transfer.measurable_life.comp hXm)
      (fun v => (IGBlueprint.Lib.N2_8Transfer.measurable_eta_at v).comp hXm) E hE
  have hfin : ∀ ω, min (hitTime E (X ω)) (N : ℝ≥0∞) ≠ ⊤ := fun ω =>
    ((min_le_right _ _).trans_lt ENNReal.coe_lt_top).ne
  have hset : {ω | ((((min (hitTime E (X ω)) N).toNNReal : ℝ≥0)) : WithTop ℝ≥0) < t} =
      {ω | hitTime E (X ω) < t ∨ (N : ℝ≥0∞) < t} := by
    ext ω
    have h1 : (((min (hitTime E (X ω)) N).toNNReal : ℝ≥0) : ℝ≥0∞) =
        min (hitTime E (X ω)) N := ENNReal.coe_toNNReal (hfin ω)
    simp only [mem_ofPred_eq]
    rw [WithTop.coe_lt_coe, ← ENNReal.coe_lt_coe, h1, min_lt_iff]
  set D : Set Stage := {a | (N : ℝ≥0∞) < t} ∪ ⋃ u : ℚ≥0, ⋃ _ : (u : ℝ≥0) < t,
    {a | ((u : ℝ≥0) : ℝ≥0∞) < a.life ∧
      (fun q : ℚ≥0 => etaP (min (q : ℝ≥0) (u : ℝ≥0)) a) ∈ E u} with hD
  have hDm : MeasurableSet[IGBlueprint.Lib.N6_3.pastσ w t] D := by
    refine MeasurableSet.union (MeasurableSet.const _) ?_
    refine MeasurableSet.iUnion fun u => MeasurableSet.iUnion fun hu => ?_
    refine (lifeSet_past w hu.le).inter ?_
    have h1 : Measurable[IGBlueprint.Lib.N6_3.pastσ w t] fun a => fun q : ℚ≥0 =>
        etaP (min (q : ℝ≥0) (u : ℝ≥0)) a := by
      letI : MeasurableSpace Stage := IGBlueprint.Lib.N6_3.pastσ w t
      exact measurable_pi_iff.2 fun q => measurable_etaP w ((min_le_right _ _).trans hu.le)
    exact h1 (hE u)
  obtain ⟨aW, aL, aR⟩ := adapted_stage hκ hC hX
  have h1 : MeasurableSet[drivingFiltration P hX t] (X ⁻¹' D) :=
    measurableSet_of_past aW aL aR hDm
  rw [hset]
  refine InteractingSLE.Restart.Aux54.measurableSet_usualAugmentation_of_ae_eq
    ((measurableSet_lt hH measurable_const).union (MeasurableSet.const _))
    ((drivingFiltration P hX).le t _ h1) h1 (hgood.mono fun ω hω => propext ?_)
  show (hitTime E (X ω) < t ∨ (N : ℝ≥0∞) < t) ↔ X ω ∈ D
  have key : ∀ u : ℚ≥0, ((u : ℝ≥0) : ℝ≥0∞) < (X ω).life →
      (fun q : ℚ≥0 => etaP (min (q : ℝ≥0) (u : ℝ≥0)) (X ω)) =
        fun q : ℚ≥0 => (X ω).η (min (q : ℝ≥0) (u : ℝ≥0)) := fun u hu =>
    funext fun q => etaP_eq hω.1 hω.2.1 hω.2.2
      ((ENNReal.coe_le_coe.2 (min_le_right _ _)).trans_lt hu)
  rw [hitTime_lt_iff, or_comm, hD]
  simp only [mem_union, mem_setOf_eq, mem_iUnion, exists_prop]
  refine or_congr_right (exists_congr fun u => and_congr_right fun _ =>
    and_congr_right fun hu => ?_)
  rw [key u hu]

end Stop

end IGBlueprint.PrintedIV.BdryTip
