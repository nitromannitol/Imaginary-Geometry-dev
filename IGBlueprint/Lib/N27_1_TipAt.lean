import IGBlueprint.Lib.N27_1Pieces
import IGBlueprint.Lib.N29_2TipLogRead

/-! # Piece 5a of node 27.1: a Borel reader of the logarithmic tip -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_2

open IGBlueprint N29_1

attribute [local instance] N21_3.ncSigma N21_3.ncBorel

open TopologicalSpace (NonemptyCompacts) in
/-- The reciprocal exterior chart at a fixed capacity cut has a Borel readout on continuous
rays which are at their tip at the cut. The compact hull is decoded directly from the rational tip observations. -/
theorem exists_measurable_recip_of_good (s : ℝ) :
    ∃ F : (ℝ → ℂ) → ℂ → ℂ, Measurable F ∧
      (∀ η η' : ℝ → ℂ, EqOn η η' (Iic s) → F η = F η') ∧
      ∀ e : PlaneRay, Continuous e.η → Tendsto e.η atBot (𝓝 0) → e.atTip s → ∀ z ∈ D, F e.η z = N21_3.recipChart (e.inv s) z := by
  let grid (η : ℝ → ℂ) (n : ℕ) := N21_3.finNC fun i : Fin (n+1) => η (N21_3.tq s i)
  let hull (η : ℝ → ℂ) : NonemptyCompacts ℂ := limUnder atTop (grid η)
  have hgrid (n : ℕ) : Measurable fun η : ℝ → ℂ => grid η n :=
    (N21_3.continuous_finNC _).measurable.comp
      (measurable_pi_iff.2 fun i => measurable_pi_apply (N21_3.tq s i))
  have hHullMeas : Measurable hull :=
    (StronglyMeasurable.limUnder fun n => (hgrid n).stronglyMeasurable).measurable
  have hHull {e : PlaneRay} (hc : Continuous e.η) (h0 : Tendsto e.η atBot (𝓝 0)) :
      (hull e.η : Set ℂ) = e.trace s := by
    have hgood : N21_3.GoodRay e := ⟨hc, h0⟩
    have hclosed := N21_3.isClosed_trace e s hgood.2 hgood.1.continuousOn
    rw [show hull e.η = N21_3.hullNC e s from (N21_3.tendsto_gridNC hgood s).limUnder_eq,
      N21_3.coe_hullNC hgood s, hclosed.closure_eq]
  have hex (z : ℂ) : ∃ ψ : NonemptyCompacts ℂ → ℂ, Measurable ψ ∧
      ∀ K ∈ N21_3.chartSet s, z ∈ D → ψ K = N21_3.chartFn s z K := by
    by_cases hz : z ∈ D
    · obtain ⟨ψ, hm, he⟩ := N21_3.exists_measurable_chartFn s hz
      exact ⟨ψ, hm, fun K hK _ => he K hK⟩
    · exact ⟨fun _ => 0, measurable_const, fun _ _ h => (hz h).elim⟩
  choose ψ hm he using hex
  refine ⟨fun η z => ψ z (hull η), Measurable.of_eval (fun z => (hm z).comp hHullMeas), ?_, ?_⟩
  · intro η η' heq
    have hg : grid η = grid η' := by
      funext n
      apply congrArg N21_3.finNC
      funext i
      exact heq (N21_3.tq_le s i)
    have hh : hull η = hull η' := congrArg (fun g => limUnder atTop g) hg
    simp only [hh]
  · intro e hc h0 htip z hz
    have hmem : hull e.η ∈ N21_3.chartSet s := by
      change (0 : ℂ) ∈ (hull e.η : Set ℂ) ∧ reciprocalDisk (hull e.η : Set ℂ) s (exteriorInverse (hull e.η : Set ℂ) s)
      rw [hHull hc h0]
      exact ⟨N24_5Ray.zero_mem_trace e s, htip.1⟩
    change ψ z (hull e.η) = _
    rw [he z (hull e.η) hmem hz, N21_3.chartFn, hHull hc h0]
    rfl

end IGBlueprint.Lib.N29_2

namespace IGBlueprint.Lib.N27_1.Q025

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open TipCut
open N22_1 InteractingSLE.GFF
open RefLaw RefScale RefSucc
open InteractingSLE.Chart (pullField)
open N25_2
open N29_1 IGBlueprint.Lib.N29_2

namespace Items

section
namespace WallReadout

-- 5a
theorem tipAt (t : ℝ) :
    ∃ M : PlaneRay → ℂ, Measurable M ∧
      ∀ b : PlaneRay, Continuous b.η → Tendsto b.η atBot (𝓝 0) →
        b.atTip t → b.η t ≠ 0 → M b = b.tipLog t := by
  obtain ⟨F, hF, -, hf⟩ := IGBlueprint.Lib.N29_2.exists_measurable_recip_of_good t
  let E := {e : PlaneRay // Continuous e.η ∧ Tendsto e.η atBot (𝓝 0) ∧ e.atTip t}
  let B := fun (e : E) (z : ℂ) => diskB t (e.1.inv t) z
  have hB_value (z : D) : Measurable fun e : E => B e z := by
    by_cases h0 : (z : ℂ) = 0
    · simp [B, diskB, h0]
    · have he (e : E) : B e z = (Real.exp (-t) : ℂ) * (z : ℂ) * (F e.1.η z)⁻¹ := by
        simp only [B, diskB, if_neg h0, hf e.1 e.2.1 e.2.2.1 e.2.2.2 z z.2]
        rw [show N21_3.recipChart (e.1.inv t) z = (localCoord (e.1.inv t) z)⁻¹ from
          N24_5Ray.recip_apply _ _, inv_inv]
      simp_rw [he]
      exact (((measurable_pi_apply (z : ℂ)).comp hF).comp
        (N20_0.measurable_planeη.comp measurable_subtype_coe)).inv.const_mul _
  have hB : Measurable fun p : E × D => B p.1 p.2 := by
    have hm : Measurable (Function.uncurry fun (z : D) (e : E) => B e z) :=
      measurable_uncurry_of_continuous_of_measurable
        (fun e => continuousOn_iff_continuous_domRestrict.1
          (diskB_diffOn e.2.2.2.1 (N24_5Ray.zero_mem_trace e.1 t)).continuousOn)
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
  refine ⟨M, hM, fun e hc h0 hfin hne => ?_⟩
  let e' : E := ⟨e, hc, h0, hfin⟩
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

end WallReadout
end
end Items
end IGBlueprint.Lib.N27_1.Q025
