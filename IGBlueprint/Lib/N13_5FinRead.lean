import IGBlueprint.Lib.N13_5FinDefs
import IGBlueprint.Lib.N13_4FinTwo
import IGBlueprint.Lib.N24_5I
import IGBlueprint.Lib.N6_3Stub

/-!
# Node 13.5: small end pieces determine the end segments

`thr_thr`: a cut at a closed set is not changed by an earlier cut at a set that is visited later. `read`: for a low level
the end segments of a middle path are functions of its stubs of radius `r`, with one bound on the level for all paths.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N13_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N13_1Fin
open IGBlueprint.Lib.N6_3 (outside outside_eq isClosed_outside)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-- Low points are close to the origin, high points are close to infinity. -/
theorem near_ends {r : ℝ} (hr : 0 < r) : ∀ᶠ n : ℝ in atTop, ∀ q : Sph,
    (low (-n) q → q ∉ outside (pt 0) r) ∧ (high n q → q ∉ outside pole r) := by
  have h1 : ∀ᶠ n : ℝ in atTop, Real.pi * Real.exp (-n) < r := by
    have h : Tendsto (fun n : ℝ => Real.pi * Real.exp (-n)) atTop (𝓝 (Real.pi * 0)) :=
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul _
    rw [mul_zero] at h
    exact h.eventually (gt_mem_nhds hr)
  have hO : IsOpen (outside pole r)ᶜ := (isClosed_outside _ _).isOpen_compl
  have hm : pole ∈ (outside pole r)ᶜ := by
    rw [mem_compl_iff, outside_eq]
    show ¬ r ≤ sdist pole pole
    rw [CurveBorel.sdist_self]; exact not_le.2 hr
  have h2 : ∀ᶠ z : ℂ in Bornology.cobounded ℂ, pt z ∈ (outside pole r)ᶜ := by
    have h := OnePoint.tendsto_coe_infty (X := ℂ)
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] at h
    exact h.eventually (hO.mem_nhds hm)
  obtain ⟨R, -, hR⟩ := (hasBasis_cobounded_norm (E := ℂ)).eventually_iff.1 h2
  filter_upwards [h1, Real.tendsto_exp_atTop.eventually_ge_atTop R] with n hn hnR q
  refine ⟨fun hl => ?_, fun hh => ?_⟩
  · have hq : q ≠ pole := by
      rintro rfl
      rcases hl with h | h
      · exact OnePoint.infty_ne_coe _ h
      · exact h.1 rfl
    have h3 := _root_.IGBlueprint.Lib.N24_5.sdist_pt_le 0 (value q)
    rw [N17_2Chart.pt_value hq, zero_sub, norm_neg] at h3
    rw [outside_eq]
    refine not_le.2 (h3.trans_lt (lt_of_le_of_lt ?_ hn))
    exact mul_le_mul_of_nonneg_left (N13_4Fin.low_norm hl) Real.pi_pos.le
  · by_cases hq : q = pole
    · rw [hq]; exact hm
    · have h3 := hR (hnR.trans (N13_4Fin.high_norm hh hq))
      rw [N17_2Chart.pt_value hq] at h3
      exact h3

/-- The cut at `A` after a cut at `U`, if `A` is visited first. -/
theorem thr_thr {c : Curve} (hs : c.Simple) {A U : Set Sph} (hA : IsClosed A) (h0 : c.start ∉ A) (h1 : c.finish ∉ A)
    (hm : (c.trace ∩ A).Nonempty) (hle : c.firstTime A ≤ c.firstTime U) :
    (c.through U).through A = c.through A := by
  obtain ⟨-, a2, a3, a4, -⟩ := first_gen hs hA h0 h1 hm
  have τI : c.firstTime A ∈ unitInterval := ⟨N2_9.firstTime_nonneg _ _, N2_9.firstTime_le_one _ _⟩
  have TI : c.firstTime U ∈ unitInterval := ⟨N2_9.firstTime_nonneg _ _, N2_9.firstTime_le_one _ _⟩
  have t0 : 0 < c.firstTime A := τI.1.lt_of_ne fun h => h0 (by
    have e : (c.through A).finish = c.run (c.firstTime A) := N31_6.finish_part c 0 _
    rw [e, ← h] at a3; exact a3)
  have T0 := t0.trans_le hle
  have hv : c.firstTime A / c.firstTime U ∈ unitInterval := ⟨div_nonneg t0.le T0.le, (div_le_one T0).2 hle⟩
  refine through_of hv (N4_5B.simple_part hs le_rfl T0 TI.2) (div_pos t0 T0) ?_ a3 a4
  show (c.part 0 (c.firstTime U)).part 0 _ = c.part 0 (c.firstTime A)
  rw [N1_1.part_part c TI hv, mul_div_cancel₀ _ T0.ne']

/-- A path that stays in the good set `G` until it visits `A`, where `G` misses `U`. -/
theorem first_le {c : Curve} {A U : Set Sph} (hU : IsClosed U)
    (hG : ∀ v ∈ unitInterval, (∀ u ∈ Icc 0 v, c.run u ∉ A) → c.run v ∉ U) : c.firstTime A ≤ c.firstTime U := by
  by_contra hlt
  rw [not_le] at hlt
  have TI : c.firstTime U ∈ unitInterval := ⟨N2_9.firstTime_nonneg _ _, N2_9.firstTime_le_one _ _⟩
  have hex : ∃ u : unitInterval, c.rep u ∈ U := by
    by_contra h
    have h2 := N2_9.firstTime_eq_one (c := c) (U := U) fun u hu => h ⟨u, hu⟩
    rw [h2] at hlt
    exact absurd hlt (not_lt.2 (N2_9.firstTime_le_one _ _))
  have h2 := N15_4Fin.rep_ft hU hex
  rw [← N1_2.run_eq_rep] at h2
  exact hG _ TI (fun u hu huA => absurd (csInf_le (N2_9.bdd_first c A) (.inr ⟨⟨hu.1, hu.2.trans TI.2⟩, huA⟩))
    (not_le.2 (hu.2.trans_lt hlt))) h2

/-- **Step 3.** -/
theorem read : Read := by
  intro r hr
  filter_upwards [near_ends hr] with n hn x hx
  have lz : ∀ h, pt 0 ∉ atLevel h := fun h h' => h'.2 (.inl rfl)
  have lp : ∀ h, pole ∉ atLevel h := fun h h' => h'.1 (.inl rfl)
  have r0 : x.rev.start = pole := (N31_6.start_rev x).trans hx.1.2.1
  have r1 : x.rev.finish = pt 0 := (N31_6.finish_rev x).trans hx.1.1
  refine Prod.ext ?_ ?_
  · refine (thr_thr hx.2.1 (N14_1.isClosed_atLevel (-n)) (by rw [hx.1.1]; exact lz _) (by rw [hx.1.2.1]; exact lp _)
      (N14_1.trace_meets_level hx.1.1 hx.1.2.1 (-n)) (first_le (isClosed_outside x.start r) fun v hv h => ?_)).symm
    rw [hx.1.1]
    refine (hn _).1 ((stay hv.1 (N17_2Window.continuous_run x).continuousOn h).1 ?_)
    rw [show x.run 0 = pt 0 from hx.1.1]; exact .inl rfl
  · refine (thr_thr (N14_1.simple_rev hx.2.1) (N14_1.isClosed_atLevel n) (by rw [r0]; exact lp _) (by rw [r1]; exact lz _)
      (by rw [N10_7Fin.rev_trace]; exact N14_1.trace_meets_level hx.1.1 hx.1.2.1 n)
      (first_le (isClosed_outside x.rev.start r) fun v hv h => ?_)).symm
    rw [r0]
    refine (hn _).2 ((stay hv.1 (N17_2Window.continuous_run x.rev).continuousOn h).2 ?_)
    rw [show x.rev.run 0 = pole from r0]; exact .inl rfl

end IGBlueprint.Lib.N13_5Fin
