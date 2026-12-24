import IGBlueprint.Lib.PrintedP5LineDefs
import IGBlueprint.Lib.N46_2FinLocC
import IGBlueprint.Lib.N35_3Cuts
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.N1_1Stop

/-!
# IG IV, Theorem 1.7: a line stopped at a smaller size

`exists_cut`: a line stopped at a smaller size is a measurable function of the line stopped at a larger size. Only the
continuity of the line is used: its size is continuous and grows, and it is the clock of the stopped line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin
open IGBlueprint.Lib.N27_3Fin (arcRaw)

/-- The time `t` as a part of the time `T`. -/
def frac (T t : ℝ) : unitInterval := projIcc 0 1 zero_le_one (t / T)

theorem frac_coe {T t : ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 T) : ((frac T t : unitInterval) : ℝ) = t / T := by
  unfold frac
  rw [projIcc_of_mem _ ⟨div_nonneg ht.1 hT.le, (div_le_one hT).2 ht.2⟩]

variable {a : OffRay}

/-- The size at a time is the clock of the path up to a later time. -/
theorem size_frame (ha : Continuous a.u) {T t : ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 T) :
    a.size t = Curve.clock (arcRaw a.u 0 T hT.le ha.continuousOn) (frac T t) := by
  have h1 : arcRaw a.u 0 t ht.1 ha.continuousOn =
      N1_1.scaleRaw (arcRaw a.u 0 T hT.le ha.continuousOn) (frac T t) := by
    refine ContinuousMap.ext fun x => ?_
    show pt (a.u (0 + (t - 0) * x)) = pt (a.u (0 + (T - 0) * (((frac T t : unitInterval) : ℝ) * x)))
    rw [frac_coe hT ht, zero_add, zero_add, sub_zero, sub_zero, ← mul_assoc, mul_div_cancel₀ _ hT.ne']
  have h2 : N1_1.scaleI (frac T t) 1 = frac T t := Subtype.ext (mul_one _)
  rw [N46_2Fin.size_eq ha ht.1, h1, N1_1.clock_scale, h2]

theorem size_start (ha : Continuous a.u) : a.size 0 = 0 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h : frac 1 0 = 0 := Subtype.ext ((frac_coe one_pos h0).trans (zero_div _))
  rw [size_frame ha one_pos h0, h, N4_3Rep.clock_zero]

theorem size_cont (ha : Continuous a.u) (T : ℝ) : ContinuousOn a.size (Icc 0 T) := by
  have hT : 0 < max T 1 := lt_max_of_lt_right one_pos
  have h : Continuous fun t => Curve.clock (arcRaw a.u 0 (max T 1) hT.le ha.continuousOn) (frac (max T 1) t) :=
    (N4_3Rep.continuous_clock _).comp (continuous_projIcc.comp (continuous_id.div_const _))
  exact (h.continuousOn.congr fun t ht => size_frame ha hT ht).mono (Icc_subset_Icc_right (le_max_left _ _))

/-- The time of a size which is reached is the first time with this size. -/
theorem offTime_least (ha : Continuous a.u) {s : ℝ} (hs : ∃ t : ℝ, 0 ≤ t ∧ a.size t = s) :
    IsLeast {t : ℝ | 0 ≤ t ∧ a.size t = s} (offTime a s) := by
  obtain ⟨T, hT, hsT⟩ := hs
  have hA : IsClosed (Icc 0 T ∩ a.size ⁻¹' {s}) :=
    (size_cont ha T).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hb : BddBelow (Icc 0 T ∩ a.size ⁻¹' {s}) := ⟨0, fun t ht => ht.1.1⟩
  have hm := hA.csInf_mem ⟨T, ⟨hT, le_rfl⟩, hsT⟩ hb
  have hl : IsLeast {t : ℝ | 0 ≤ t ∧ a.size t = s} (sInf (Icc 0 T ∩ a.size ⁻¹' {s})) :=
    ⟨⟨hm.1.1, hm.2⟩, fun t ht => (le_total t T).elim (fun h => csInf_le hb ⟨⟨ht.1, h⟩, ht.2⟩)
      fun h => hm.1.2.trans h⟩
  have e : offTime a s = sInf (Icc 0 T ∩ a.size ⁻¹' {s}) := hl.csInf_eq
  rw [e]
  exact hl

/-- The line up to a time is the part of the line up to a later time which is given by the two sizes. -/
theorem lifted_cut (ha : Continuous a.u) {T t : ℝ} (ht : t ∈ Icc 0 T) (h0 : 0 < a.size T) :
    a.liftedPart t = (a.liftedPart T).part 0 (a.size t / a.size T) := by
  have hT : 0 < T := (ht.1.trans ht.2).lt_of_ne fun h => by
    rw [← h, size_start ha] at h0
    exact lt_irrefl _ h0
  set p := arcRaw a.u 0 T hT.le ha.continuousOn with hp
  have hsz : a.size T = Curve.clock p 1 := N46_2Fin.size_eq ha hT.le
  have hL : 0 < Curve.clock p 1 := hsz ▸ h0
  have hF : ContinuousOn (fun r : ℝ => pt (a.u (T * r))) unitInterval :=
    (OnePoint.continuous_coe.comp (ha.comp (continuous_const.mul continuous_id))).continuousOn
  have hraw : Curve.ofFun (fun r : ℝ => pt (a.u (T * r))) = Curve.ofRaw p :=
    (N46_2Fin.lifted_eq a T).trans (arc_eq hT.le ha.continuousOn)
  have hrun : ∀ u : unitInterval, (Curve.ofFun fun r : ℝ => pt (a.u (T * r))).run (N4_3Rep.Phi p u) =
      pt (a.u (T * u)) := fun u => by
    rw [N1_2.run_eq_rep, hraw, N1_1.rep_ofRaw_Phi hL]
    show pt (a.u (0 + (T - 0) * u)) = _
    rw [zero_add, sub_zero]
  have h := N35_3.part_zero_ofFun35 hF (N4_3Rep.Phi_mono p) (N4_3Rep.Phi_surj p hL) hrun (frac T t)
  rw [N4_3Rep.Phi_coe p hL, hp, ← size_frame ha hT ht, ← hp, ← hsz] at h
  refine Eq.trans ?_ h.symm
  refine N5_2.ofFun_congr fun x _ => ?_
  show pt (a.u (t * x)) = pt (a.u (T * (((frac T t : unitInterval) : ℝ) * x)))
  rw [frac_coe hT ht, ← mul_assoc, mul_div_cancel₀ _ hT.ne']

/-- A line stopped at a smaller size is a measurable function of the line stopped at a larger size. -/
theorem exists_cut {q : ℝ} (hq : 0 ≤ q) : ∃ cut : Curve → Curve, Measurable cut ∧
    ∀ a : OffRay, Continuous a.u → ∀ s ≥ q, (∃ t : ℝ, 0 ≤ t ∧ a.size t = s) →
      offStopped a q = cut (offStopped a s) := by
  have hL : Measurable fun c : Curve => Curve.clock c.rep 1 :=
    (CurveRepMeasurable.measurable_clock 1).comp CurveRepMeasurable.measurable_rep
  refine ⟨fun c => if Curve.clock c.rep 1 = 0 then c else c.part 0 (q / Curve.clock c.rep 1),
    Measurable.ite (hL (measurableSet_singleton 0)) measurable_id
      (CurveMeas.measurable_part.comp (measurable_id.prodMk (measurable_const.prodMk (measurable_const.div hL)))),
    fun a ha s hqs hs => ?_⟩
  have hT := offTime_least ha hs
  obtain ⟨t, ht, htq⟩ := intermediate_value_Icc hT.1.1 (size_cont ha _)
    (show q ∈ Icc (a.size 0) (a.size (offTime a s)) from ⟨(size_start ha).trans_le hq, hqs.trans_eq hT.1.2.symm⟩)
  have hl := offTime_least ha ⟨t, ht.1, htq⟩
  show a.liftedPart (offTime a q) = if a.size (offTime a s) = 0 then a.liftedPart (offTime a s)
    else (a.liftedPart (offTime a s)).part 0 (q / a.size (offTime a s))
  split_ifs with h
  · have h1 : s = 0 := hT.1.2.symm.trans h
    have h2 : q = s := le_antisymm hqs (h1.trans_le hq)
    rw [h2]
  · have h1 : 0 ≤ a.size (offTime a s) := hq.trans (hqs.trans_eq hT.1.2.symm)
    rw [lifted_cut ha ⟨hl.1.1, (hl.2 ⟨ht.1, htq⟩).trans ht.2⟩ (h1.lt_of_ne (Ne.symm h)), hl.1.2]

end IGBlueprint.PrintedP5
