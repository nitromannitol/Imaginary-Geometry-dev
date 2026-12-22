import IGBlueprint.Lib.N32_3FinDefs
import IGBlueprint.Lib.N32_2FinLaw
import IGBlueprint.Lib.N4_5M
import IGBlueprint.Lib.N1_2Restart
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Lib.N17_2Ends

/-!
# Node 32.3: the sides are measurable functions of the contour

On the measurable set `Gd` of the proper contours which are onto, the first visit `fst z` of `z` is read from rational time
intervals, and the two arms of the contour from this time are raw curves whose values are measurable. Outside of `Gd` the arms are
constant. The open side is the interior of the closed finite trace, and an open set is inside this interior when its rational
points are in the trace. The mark at `z` may be visited many times, and the measure is arbitrary.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N32_3Fin

open IGBlueprint IGBlueprint.Lib.N32_2Fin

attribute [local instance] CurveBorel.sphMetric PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-- The proper contours which are onto. -/
def Gd : Set Contour := {c | c.proper ∧ Function.Surjective c.η}

theorem meas_gd : MeasurableSet Gd := by
  have hn : ∀ (t N : ℝ), Measurable fun c : Contour => N ≤ ‖c.η t‖ := fun t N =>
    measurableSet_setOfPred.1 (measurableSet_le measurable_const (meas_eval t).norm)
  have e : Gd = {c : Contour | Continuous c.η} ∩ {c | (Far (fun t => c.η (-t)) ∧ Far c.η) ∧
      ∀ k : ℕ, ∃ m : ℕ, Hit c.η (-(m + 1)) (m + 1) (TopologicalSpace.denseSeq ℂ k)} := by
    ext c
    constructor
    · rintro ⟨⟨hη, h1, h2⟩, h3⟩
      exact ⟨hη, ⟨(far_neg_iff hη).2 h1, (far_iff hη).2 h2⟩, (onto_iff hη h1 h2).2 h3⟩
    · rintro ⟨hη, ⟨h1, h2⟩, h3⟩
      have h1' := (far_neg_iff hη).1 h1
      have h2' := (far_iff hη).1 h2
      exact ⟨⟨hη, h1', h2'⟩, (onto_iff hη h1' h2').1 h3⟩
  rw [e]
  refine meas_cont.inter (measurableSet_setOfPred.2 (Measurable.and (Measurable.and ?_ ?_) ?_))
  · exact Measurable.forall fun N => Measurable.exists fun m => Measurable.forall fun s => measurable_const.imp (hn _ _)
  · exact Measurable.forall fun N => Measurable.exists fun m => Measurable.forall fun s => measurable_const.imp (hn _ _)
  · exact Measurable.forall fun k => Measurable.exists fun m => meas_hit_at _ _ _

/-- The first visit of `z`. -/
def fst (z : ℂ) (c : Contour) : ℝ := if c ∈ Gd then c.through z else 0

theorem through_lt {c : Contour} (hc : c ∈ Gd) (z : ℂ) (r : ℝ) :
    c.through z < r ↔ ∃ a b : ℚ, a < b ∧ (b : ℝ) < r ∧ Hit c.η a b z := by
  obtain ⟨⟨hη, h1, -⟩, h3⟩ := hc
  have hbd : BddBelow (c.η ⁻¹' {z}) := by
    have hev : ∀ᶠ t in atBot, c.η t ∈ ({z} : Set ℂ)ᶜ := (pole_iff.1 h1) isCompact_singleton.compl_mem_cocompact
    obtain ⟨a, ha⟩ := hev.exists_forall_of_atBot
    exact ⟨a, fun t ht => le_of_not_ge fun hta => ha t hta ht⟩
  constructor
  · intro h
    obtain ⟨t, ht, htr⟩ := (csInf_lt_iff hbd (h3 z)).1 h
    obtain ⟨b, hb, hb'⟩ := exists_rat_btwn htr
    obtain ⟨a, ha⟩ := exists_rat_lt t
    have hab : (a : ℝ) < b := ha.trans hb
    exact ⟨a, b, by exact_mod_cast hab, hb', (hit_iff hη hab z).2 ⟨t, ⟨ha.le, hb.le⟩, ht⟩⟩
  · rintro ⟨a, b, hab, hb, hit⟩
    obtain ⟨t, ht, h0⟩ := (hit_iff hη (by exact_mod_cast hab) z).1 hit
    exact ((csInf_le hbd h0).trans ht.2).trans_lt hb

theorem meas_fst (z : ℂ) : Measurable (fst z) := by
  refine measurable_of_Iio fun r => ?_
  have e : fst z ⁻¹' Iio r = (Gd ∩ {c | ∃ a b : ℚ, a < b ∧ (b : ℝ) < r ∧ Hit c.η a b z}) ∪ (Gdᶜ ∩ {_c | (0 : ℝ) < r}) := by
    ext c
    by_cases hc : c ∈ Gd
    · simp [fst, hc, through_lt hc]
    · simp [fst, hc]
  rw [e]
  refine (meas_gd.inter (measurableSet_setOfPred.2 ?_)).union (meas_gd.compl.inter (MeasurableSet.const _))
  exact Measurable.exists fun a => Measurable.exists fun b =>
    measurable_const.and (measurable_const.and (meas_hit_at _ _ _))

/-- The curve, changed to a constant outside of `Gd`. -/
def cur (t : ℝ) (c : Contour) : ℂ := if c ∈ Gd then c.η t else 0

theorem meas_cur : Measurable (Function.uncurry cur) := by
  refine measurable_uncurry_of_continuous_of_measurable (fun c => ?_) fun t =>
    Measurable.ite meas_gd (meas_eval t) measurable_const
  by_cases hc : c ∈ Gd
  · simpa only [cur, ite_eq_left hc] using hc.1.1
  · simpa only [cur, ite_eq_right hc] using continuous_const

/-- The arm of the contour from the first visit of `z`. -/
def arm (z : ℂ) (e : Side) (c : Contour) (u : ℝ) : Sph :=
  if u < 1 then pt (c.η (c.through z + e.sign * u / (1 - u))) else pole

theorem arm_cont {c : Contour} (hc : c ∈ Gd) (z : ℂ) (e : Side) : ContinuousOn (arm z e c) unitInterval := by
  obtain ⟨⟨hη, h1, h2⟩, -⟩ := hc
  have hp : Continuous (pt ∘ c.η) := OnePoint.continuous_coe.comp hη
  intro u hu
  rcases hu.2.lt_or_eq with h | h
  · have hev : arm z e c =ᶠ[𝓝 u] fun v => (pt ∘ c.η) (c.through z + e.sign * v / (1 - v)) := by
      filter_upwards [Iio_mem_nhds h] with v hv
      exact ite_eq_left hv
    refine (ContinuousAt.congr ?_ hev.symm).continuousWithinAt
    have hr : ContinuousAt (fun v : ℝ => c.through z + e.sign * v / (1 - v)) u :=
      continuousAt_const.add ((continuousAt_const.mul continuousAt_id).div (continuousAt_const.sub continuousAt_id)
        (sub_ne_zero.2 (ne_of_gt h)))
    exact ContinuousAt.comp (f := fun v : ℝ => c.through z + e.sign * v / (1 - v)) hp.continuousAt hr
  · subst h
    refine ContinuousWithinAt.mono ?_ (show unitInterval ⊆ Iic (1 : ℝ) from fun x hx => hx.2)
    rw [← continuousWithinAt_Iio_iff_Iic]
    show Tendsto (arm z e c) (𝓝[<] 1) (𝓝 (arm z e c 1))
    rw [show arm z e c 1 = pole from ite_eq_right (lt_irrefl _)]
    have hev : arm z e c =ᶠ[𝓝[<] 1] fun v => (pt ∘ c.η) (c.through z + e.sign * (v / (1 - v))) :=
      eventually_nhdsWithin_of_forall fun v hv => by
        show arm z e c v = pt (c.η (c.through z + e.sign * (v / (1 - v))))
        rw [← mul_div_assoc]; exact ite_eq_left hv
    refine Tendsto.congr' hev.symm ?_
    have hr : Tendsto (fun v : ℝ => v / (1 - v)) (𝓝[<] 1) atTop := N1_2.tendsto_ratio
    cases e
    · refine h1.comp (tendsto_atBot_add_const_left _ _ ?_)
      simpa only [Side.sign, neg_one_mul, Function.comp_def] using tendsto_neg_atTop_atBot.comp hr
    · refine h2.comp (tendsto_atTop_add_const_left _ _ ?_)
      simpa only [Side.sign, one_mul] using hr

/-- The arm as a raw curve, and a constant curve outside of `Gd`. -/
def rawArm (z : ℂ) (e : Side) (c : Contour) : RawCurve :=
  if h : c ∈ Gd then ⟨fun u => arm z e c u, (arm_cont h z e).comp_continuous continuous_subtype_val Subtype.prop⟩
  else ContinuousMap.const _ pole

theorem rawArm_apply (z : ℂ) (e : Side) (c : Contour) (u : unitInterval) :
    rawArm z e c u = if c ∈ Gd then arm z e c u else pole := by
  unfold rawArm
  split_ifs <;> rfl

theorem meas_rawArm (z : ℂ) (e : Side) : Measurable (rawArm z e) := by
  refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
  by_cases hu : (u : ℝ) < 1
  · have h : (fun c => rawArm z e c u) =
        fun c => if c ∈ Gd then pt (cur (fst z c + e.sign * u / (1 - u)) c) else pole := by
      funext c
      rw [rawArm_apply]
      by_cases hc : c ∈ Gd
      · simp only [ite_eq_left hc, arm, ite_eq_left hu, cur, fst]
      · simp only [ite_eq_right hc]
    rw [h]
    exact Measurable.ite meas_gd (PathMeasurable.measurable_pt.comp
      (meas_cur.comp (((meas_fst z).add_const _).prodMk measurable_id))) measurable_const
  · have h : (fun c => rawArm z e c u) = fun _ => pole := by
      funext c
      rw [rawArm_apply, arm, ite_eq_right hu, ite_self]
    rw [h]; exact measurable_const

/-- The side as a measurable function of the contour. -/
def sd' (z : ℂ) (e : Side) (c : Contour) : Curve :=
  e.select (Curve.ofRaw (rawArm z e c)).rev (Curve.ofRaw (rawArm z e c))

theorem meas_sd' (z : ℂ) (e : Side) : Measurable (sd' z e) := by
  have h : Measurable fun c => Curve.ofRaw (rawArm z e c) := CurveBorel.continuous_ofRaw.measurable.comp (meas_rawArm z e)
  cases e
  · exact N17_2Rev.continuous_rev.measurable.comp h
  · exact h

theorem side_eq {c : Contour} (hc : c ∈ Gd) (z : ℂ) (e : Side) : c.side z e = sd' z e c := by
  have h : Curve.ofFun (arm z e c) = Curve.ofRaw (rawArm z e c) :=
    N1_2.ofFun_eq_ofRaw fun u => by rw [rawArm_apply, ite_eq_left hc]
  show e.select (Curve.ofFun (arm z e c)).rev (Curve.ofFun (arm z e c)) = _
  rw [h]; rfl

/-- **The interior of the finite trace is a measurable function of the curve.** -/
theorem meas_winTrace : Measurable fun c : Curve => win c.finiteTrace := by
  refine measurable_generateFrom ?_
  rintro _ ⟨U, hU, rfl⟩
  have e : (fun c : Curve => win c.finiteTrace) ⁻¹' {V : Window | (U \ points V).Nonempty} =
      ⋃ k : ℕ, {c : Curve | TopologicalSpace.denseSeq ℂ k ∈ U ∧ pt (TopologicalSpace.denseSeq ℂ k) ∉ c.trace} := by
    ext c
    have hcl : IsClosed c.finiteTrace := N9_8.isClosed_finiteTrace c
    have h1 : (U \ points (win c.finiteTrace)).Nonempty ↔ (U \ c.finiteTrace).Nonempty := by
      rw [← not_iff_not, not_nonempty_iff_eq_empty, not_nonempty_iff_eq_empty, sdiff_eq_empty, sdiff_eq_empty]
      exact hU.subset_interior_iff
    simp only [mem_preimage, mem_ofPred_eq, mem_iUnion]
    rw [h1]
    constructor
    · intro h
      obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_mem_open (hU.sdiff hcl) h
      exact ⟨k, hk.1, hk.2⟩
    · rintro ⟨k, hk, hk'⟩
      exact ⟨_, hk, hk'⟩
  rw [e]
  refine MeasurableSet.iUnion fun k => (MeasurableSet.const _).inter ?_
  exact (N17_2Ends.isClosed_mem_trace _).measurableSet.compl

/-- **The sides are measurable functions of the contour.** -/
theorem measStep : MeasStep := by
  intro Ω _ P c z hc hA s
  have hG : ∀ᵐ x ∂P, (c x).side z s = sd' z s (c x) := hA.mono fun x hx => side_eq ⟨hx.1.1, hx.1.2.1⟩ z s
  have h1 : AEMeasurable (fun x => (c x).side z s) P :=
    ((meas_sd' z s).comp_aemeasurable hc).congr (hG.mono fun x hx => hx.symm)
  exact ⟨h1, meas_winTrace.comp_aemeasurable h1⟩

end IGBlueprint.Lib.N32_3Fin
