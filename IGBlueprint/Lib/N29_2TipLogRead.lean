import IGBlueprint.Lib.N29_2AnalyticRead
import IGBlueprint.Lib.N29_2ExteriorRead
import Mathlib.MeasureTheory.Function.FactorsThrough

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Metric Set Topology

namespace IGBlueprint.Lib.N29_2

open IGBlueprint N29_1

/-- A Borel observation of the actual logarithmic tip at a fixed capacity time. It respects
the normalization in `PlaneRay.tipLog` and takes the interior radial boundary limit. -/
theorem exists_measurable_tipLog_at (t : ℝ) :
    ∃ M : PlaneRay → ℂ, Measurable M ∧
      ∀ e, e.generated → e.η t ≠ 0 → M e = e.tipLog t := by
  obtain ⟨F, hF, hf⟩ := exists_measurable_recip_atCut t
  let E := {e : PlaneRay // e.generated}
  let B := fun (e : E) (z : ℂ) => diskB t (e.1.inv t) z
  have hB_value (z : D) : Measurable fun e : E => B e z := by
    by_cases h0 : (z : ℂ) = 0
    · simp [B, diskB, h0]
    · have he (e : E) : B e z = (Real.exp (-t) : ℂ) * (z : ℂ) * (F e.1 z)⁻¹ := by
        simp only [B, diskB, if_neg h0, hf e.1 e.2 z z.2]
        rw [show N21_3.recipChart (e.1.inv t) z = (localCoord (e.1.inv t) z)⁻¹ from
          N24_5Ray.recip_apply _ _, inv_inv]
      simp_rw [he]
      exact (((measurable_pi_apply (z : ℂ)).comp hF).comp measurable_subtype_coe).inv.const_mul _
  have hB : Measurable fun p : E × D => B p.1 p.2 := by
    have hm : Measurable (Function.uncurry fun (z : D) (e : E) => B e z) :=
      measurable_uncurry_of_continuous_of_measurable
        (fun e => continuousOn_iff_continuous_domRestrict.1
          (diskB_diffOn (N24_5Ray.atTip_of_generated e.2 t).1 (N24_5Ray.zero_mem_trace e.1 t)).continuousOn)
        hB_value
    exact hm.comp measurable_swap
  let ξ (e : E) := cis (-e.1.U t)
  have hξ (e : E) : ‖ξ e‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hξm : Measurable ξ := N21_2.continuous_cis.measurable.comp
    (((N24_5.measurable_rayU t).comp measurable_subtype_coe).neg)
  let r := fun n : ℕ => 1 - 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : r n ∈ Ico 0 1 := by
    have hpos : 0 < (n : ℝ) + 1 := by positivity
    exact ⟨sub_nonneg.2 ((div_le_one hpos).2 (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])),
      sub_lt_self _ (one_div_pos.2 hpos)⟩
  let z (n : ℕ) (e : E) : D := ⟨r n • ξ e, by
    change r n • ξ e ∈ ball (0 : ℂ) 1
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (hr n).1, hξ, mul_one]
    exact (hr n).2⟩
  let K (e : E) := (t : ℂ) + limUnder atTop (fun n => normalizedLogRead (B e) (z n e)) + e.1.U t * Complex.I
  have hK : Measurable K := by
    have hm (n : ℕ) : Measurable fun e : E => normalizedLogRead (B e) (z n e) :=
      measurable_normalizedLogRead_of_family hB ((hξm.const_smul (r n)).subtype_mk)
    have hlim : Measurable (fun e : E => limUnder (atTop : Filter ℕ)
        (fun n => normalizedLogRead (B e) (z n e))) :=
      (StronglyMeasurable.limUnder fun n : ℕ => (hm n).stronglyMeasurable).measurable
    exact (hlim.const_add _).add ((Complex.continuous_ofReal.measurable.comp
      ((N24_5.measurable_rayU t).comp measurable_subtype_coe)).mul_const _)
  obtain ⟨M, hM, hext⟩ := hK.exists_eq_measurable_comp (f := (Subtype.val : E → PlaneRay))
  refine ⟨M, hM, fun e he hne => ?_⟩
  let e' : E := ⟨e, he⟩
  have hfin := N24_5Ray.atTip_of_generated he t
  have htrace := N24_5Ray.zero_mem_trace e t
  have hlog := logAt_diskB hfin.1 htrace
  have heq (n : ℕ) : normalizedLogRead (B e') (z n e') = logAt D (B e') 0 0 (z n e') :=
    normalizedLogRead_eq (z n e').2 hlog.1.continuousOn hlog.2.1 hlog.2.2
  have hξcl : ξ e' ∈ closure D := by
    change ξ e' ∈ closure (ball (0 : ℂ) 1)
    rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff, hξ]
  have hptcl : pt (ξ e') ∈ closure disc :=
    image_closure_subset_closure_image OnePoint.continuous_coe ⟨ξ e', hξcl, rfl⟩
  have hpoint : e.inv t (pt (ξ e')) = pt (e.η t) := by
    have ha := hfin.2
    rw [cpt, PlaneRay.w, cis_neg_fracTurn] at ha
    exact ha
  obtain ⟨W, hW, -⟩ := tendsto_logAt_diskB hfin.1 htrace (hξ e') hne hpoint (hfin.1.1.2 _ hptcl)
  haveI : (𝓝[D] ξ e').NeBot := mem_closure_iff_nhdsWithin_neBot.1 hξcl
  have hrLim : Tendsto r atTop (𝓝 1) := by
    simpa only [r, sub_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_sub (1 : ℝ)
  have hzLim : Tendsto (fun n : ℕ => (z n e' : ℂ)) atTop (𝓝[D] ξ e') := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => (z n e').2⟩
    have hc : Tendsto (fun _ : ℕ => ξ e') atTop (𝓝 (ξ e')) := tendsto_const_nhds
    simpa only [z, one_smul] using hrLim.smul hc
  have hrw : (fun n => normalizedLogRead (B e') (z n e')) =
      fun n => logAt D (B e') 0 0 (z n e') := funext heq
  have hreadlim : (limUnder atTop fun n => logAt D (B e') 0 0 (z n e')) = W :=
    (hW.comp hzLim).limUnder_eq
  have hK_eq := congrFun hext e'
  change K e' = M e at hK_eq
  rw [← hK_eq]
  change (t : ℂ) + limUnder atTop (fun n => normalizedLogRead (B e') (z n e')) + e.U t * Complex.I = _
  rw [hrw, hreadlim, tipLog_eq, hW.limUnder_eq]

end IGBlueprint.Lib.N29_2
