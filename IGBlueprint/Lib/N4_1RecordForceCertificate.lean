import IGBlueprint.Lib.N4_1ProtectedRecord
import IGBlueprint.Lib.N4_1RecordForceGeometry
import IGBlueprint.Lib.N4_1OriginalStageRecord
import IGBlueprint.Lib.N4_1ClosedStageForce
import IGBlueprint.Lib.N4_1ClosedForcePath
import IGBlueprint.Lib.N21_1PairCodeIntegrals
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex QuantumZipper InteractingSLE IGBlueprint
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N4_1Cut N2_2Integrand N21_1Pair

/-- The closed primitive, collision and continuity data of a force
coordinate can be checked by countably many evaluations. -/
theorem closedForce_iff_countable {W V : ℝ → ℝ} {T : ℝ≥0} (hV : Continuous V) :
    ClosedForce W V T ↔
      IntervalIntegrable (fun u => 2/(V u-W u)) volume 0 T ∧
      (∀ r : ℚ, V (min (T:ℝ) (max 0 (r:ℝ))) =
        V 0+∫ u in (0:ℝ)..min (T:ℝ) (max 0 (r:ℝ)),2/(V u-W u)) ∧
      volume {t : ℝ | t∈Ioo 0 (T:ℝ) ∧ W t=V t}=0 := by
  let C := fun r : ℝ => min (T:ℝ) (max 0 r)
  have hC : Continuous C := continuous_const.min (continuous_const.max continuous_id)
  have hCI : MapsTo C univ (Icc 0 (T:ℝ)) :=
    fun r _ => ⟨le_min T.coe_nonneg (le_max_left _ _),min_le_left _ _⟩
  constructor
  · intro h
    refine ⟨h.integral,fun r => h.eq _ (hCI (mem_univ (r:ℝ))),?_⟩
    have h' : ∀ᵐ t : ℝ, ¬(t∈Ioo 0 (T:ℝ) ∧ W t=V t) := by
      filter_upwards [h.ode] with t ht
      rintro ⟨hti,he⟩
      exact (ht hti).1 he
    simpa only [not_not] using (ae_iff.1 h')
  · rintro ⟨hi,heq,hn⟩
    have hp := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
    rw [uIcc_of_le T.coe_nonneg] at hp
    have hpc : Continuous (fun t => V 0+∫ u in (0:ℝ)..C t,2/(V u-W u)) :=
      continuous_const.add (hp.comp_continuous hC (fun r => hCI (mem_univ r)))
    have hc := (hV.comp hC)
    have hEq : ∀ t∈Icc 0 (T:ℝ), V t=V 0+∫ u in (0:ℝ)..t,2/(V u-W u) := by
      intro t ht
      have h := Rat.denseRange_cast.induction_on (p:=fun r : ℝ =>
        V (C r)=V 0+∫ u in (0:ℝ)..C r,2/(V u-W u)) t (isClosed_eq hc hpc) heq
      simpa only [C,max_eq_right ht.1,min_eq_right ht.2] using h
    have hc₀ : AbsolutelyContinuousOnInterval (fun _ : ℝ => V 0) 0 T :=
      (show ContDiffOn ℝ 1 (fun _ : ℝ => V 0) (uIcc 0 (T:ℝ)) from contDiffOn_const).absolutelyContinuousOnInterval
    have hac : AbsolutelyContinuousOnInterval V 0 T := by
      apply (hc₀.add (hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)).congr
      rw [uIcc_of_le T.coe_nonneg]
      exact fun t ht => (hEq t ht).symm
    have hn' : ∀ᵐ t : ℝ, t∈Ioo 0 (T:ℝ) → W t≠V t := by
      have h : ∀ᵐ t : ℝ, ¬(t∈Ioo 0 (T:ℝ) ∧ W t=V t) := ae_iff.2 (by simpa only [not_not] using hn)
      filter_upwards [h] with t ht hti he
      exact ht ⟨hti,he⟩
    refine ⟨hi,hEq,hac,?_⟩
    filter_upwards [hi.ae_hasDerivAt_integral,hn'] with t ht hnt hti
    have hmem : t∈uIcc (0:ℝ) T := by rw [uIcc_of_le T.coe_nonneg]; exact Ioo_subset_Icc_self hti
    have hh := (ht hmem 0 left_mem_uIcc).const_add (V 0)
    refine ⟨hnt hti,hh.congr_of_eventuallyEq ?_⟩
    filter_upwards [Ioo_mem_nhds hti.1 hti.2] with u hu
    exact hEq u (Ioo_subset_Icc_self hu)

/-- Measurability of the full closed-force certificate for a family
with continuous force paths and jointly Borel driver and force reads. -/
theorem measurableSet_closedForce {Y : Type} [MeasurableSpace Y] {W V : Y → ℝ → ℝ}
    {T : Y → ℝ≥0} (hT : Measurable T)
    (hW : Measurable (fun p : Y × ℝ => W p.1 p.2))
    (hV : Measurable (fun p : Y × ℝ => V p.1 p.2)) (hVc : ∀ d, Continuous (V d)) :
    MeasurableSet {d | ClosedForce (W d) (V d) (T d)} := by
  let f := fun d u => 2/(V d u-W d u)
  have hf : Measurable (fun p : Y × ℝ => f p.1 p.2) := measurable_const.div (hV.sub hW)
  have he (r : ℚ) : MeasurableSet {d | V d (min (T d:ℝ) (max 0 (r:ℝ)))=
      V d 0+∫ u in (0:ℝ)..min (T d:ℝ) (max 0 (r:ℝ)),f d u} := by
    let s := fun d => min (T d) (Real.toNNReal (max 0 (r:ℝ)))
    have hs : Measurable s := hT.min measurable_const
    have hse (d : Y) : (s d:ℝ)=min (T d:ℝ) (max 0 (r:ℝ)) := by
      rw [NNReal.coe_min,Real.coe_toNNReal _ (le_max_left _ _)]
    have hsm : Measurable (fun d => (s d:ℝ)) := NNReal.continuous_coe.measurable.comp hs
    have h := measurableSet_eq_fun (hV.comp (measurable_id.prodMk hsm))
      ((hV.comp (measurable_id.prodMk (measurable_const (a:=(0:ℝ))))).add (measurable_intervalIntegral_at hf hs))
    convert h using 1
    ext d
    simp only [mem_setOf_eq,Function.comp_apply,Pi.add_apply,id_eq,hse]
  let C : Set (Y × ℝ) := {p | p.2∈Ioo 0 (T p.1:ℝ) ∧ W p.1 p.2=V p.1 p.2}
  have hC : MeasurableSet C :=
    ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (NNReal.continuous_coe.measurable.comp (hT.comp measurable_fst)))).inter
      (measurableSet_eq_fun hW hV)
  have hn : MeasurableSet {d | volume {t : ℝ | t∈Ioo 0 (T d:ℝ) ∧ W d t=V d t}=0} :=
    measurableSet_eq_fun (measurable_measure_prodMk_left (ν:=volume) hC) measurable_const
  have hI := measurableSet_setOfPred.2 (measurable_intervalIntegrable_at hf hT)
  have hAll : MeasurableSet {d | ∀ r : ℚ, V d (min (T d:ℝ) (max 0 (r:ℝ)))=
      V d 0+∫ u in (0:ℝ)..min (T d:ℝ) (max 0 (r:ℝ)),f d u} := by
    rw [setOf_forall]
    exact MeasurableSet.iInter he
  convert hI.inter (hAll.inter hn) using 1
  ext d
  exact closedForce_iff_countable (hVc d)



/-- A jointly continuous family of paths on the nonnegative axis has a
Borel closed-force certificate after extension by zero time. -/
theorem record_closed_measurable_aux {Y : Type} [MeasurableSpace Y]
    {W V : Y → ℝ≥0 → ℝ} {T : Y → ℝ≥0} (hT : Measurable T)
    (hW : ∀ t,Measurable (fun d => W d t)) (hWc : ∀ d,Continuous (W d))
    (hV : ∀ t,Measurable (fun d => V d t)) (hVc : ∀ d,Continuous (V d)) :
    MeasurableSet {d | ClosedForce (fun u : ℝ => W d u.toNNReal)
      (fun u => V d u.toNNReal) (T d)} := by
  have hjW : Measurable (fun p : Y × ℝ => W p.1 p.2.toNNReal) :=
    (measurable_uncurry_of_continuous_of_measurable hWc hW).comp
      ((continuous_real_toNNReal.measurable.comp measurable_snd).prodMk measurable_fst)
  have hjV : Measurable (fun p : Y × ℝ => V p.1 p.2.toNNReal) :=
    (measurable_uncurry_of_continuous_of_measurable hVc hV).comp
      ((continuous_real_toNNReal.measurable.comp measurable_snd).prodMk measurable_fst)
  exact measurableSet_closedForce (W:=fun d u=>W d u.toNNReal) (V:=fun d u=>V d u.toNNReal)
    hT hjW hjV (fun d => (hVc d).comp continuous_real_toNNReal)

set_option maxHeartbeats 2500000 in
/-- The closed force conditions of a canonical record stage are
Borel and depend only on the continuous driver and finite capacity. -/
theorem record_force_closed_measurable {Y : Type} [MeasurableSpace Y] (w : Word)
    {W : Y → ℝ≥0 → ℝ} {T : Y → ℝ≥0}
    (hT : Measurable T) (hW : ∀ t,Measurable (fun d => W d t)) (hWc : ∀ d,Continuous (W d)) :
    MeasurableSet {d | (∀ i, ClosedForce (fun u : ℝ => W d u.toNNReal)
      (fun u => recordLeft (w.xL i) (W d) u.toNNReal) (T d)) ∧
      (∀ i, ClosedForce (fun u : ℝ => W d u.toNNReal)
      (fun u => recordRight (w.xR i) (W d) u.toNNReal) (T d))} := by
  have hWa : Adapted (⊤ : Filtration ℝ≥0 ‹MeasurableSpace Y›) (fun t d => W d t) := hW
  have hl (i : Fin w.left.length) :
      MeasurableSet {d | ClosedForce (fun u : ℝ => W d u.toNNReal)
        (fun u => recordLeft (w.xL i) (W d) u.toNNReal) (T d)} :=
    record_closed_measurable_aux (W:=W) (V:=fun d => recordLeft (w.xL i) (W d)) hT hW hWc
      (adapted_recordLeft hWa hWc (w.xL i)) (fun d => recordLeft_continuous (hWc d) _)
  have hr (i : Fin w.right.length) :
      MeasurableSet {d | ClosedForce (fun u : ℝ => W d u.toNNReal)
        (fun u => recordRight (w.xR i) (W d) u.toNNReal) (T d)} :=
    record_closed_measurable_aux (W:=W) (V:=fun d => recordRight (w.xR i) (W d)) hT hW hWc
      (adapted_recordRight hWa hWc (w.xR i)) (fun d => recordRight_continuous (hWc d) _)
  have h := (MeasurableSet.iInter hl).inter (MeasurableSet.iInter hr)
  simpa only [← Set.ofPred_forall, ← Set.ofPred_and] using h

end IGBlueprint.Lib.N4_1
