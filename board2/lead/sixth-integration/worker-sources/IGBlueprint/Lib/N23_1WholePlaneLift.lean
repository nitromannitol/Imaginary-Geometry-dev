import IGBlueprint.Lib.N23_1CoverContinuity
import IGBlueprint.Lib.N23_1SimpleLift
import IGBlueprint.Lib.N23_1DyadicFrontier
import IGBlueprint.Lib.N21_3ExtLog
import IGBlueprint.Lib.N20_0View
import IGBlueprint.Lib.ArcNonconstancy

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib N21_3 SphereTopology N20_0

/-- A point farther from the origin than an entire past hull belongs to
the unbounded component, by the outward reciprocal radial segment. -/
theorem outside_small_hull {K : Set ℂ} {z : ℂ} (hz : z ≠ 0)
    (hK : ∀ w ∈ K, ‖w‖ < ‖z‖) : pt z ∈ unboundedComp K := by
  let F : ℝ → Sph := fun r => invert (pt ((r : ℂ)*z⁻¹))
  have hFc : Continuous F := continuous_invert.comp (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.mul continuous_const))
  have hF0 : F 0 = pole := by simp [F,invert_pt_zero]
  have hF1 : F 1 = pt z := by
    change invert (pt ((1 : ℂ)*z⁻¹)) = _
    rw [one_mul,invert_pt_of_ne (inv_ne_zero hz),inv_inv]
  have hpole : pole ∈ F '' Icc 0 1 := ⟨0,by norm_num,hF0⟩
  have hsub : F '' Icc 0 1 ⊆ (pt '' K)ᶜ := by
    rintro _ ⟨r,hr,rfl⟩ ⟨w,hw,he⟩
    rcases eq_or_lt_of_le hr.1 with h0 | hp
    · rw [←h0,hF0] at he
      exact pt_ne_pole w he
    · have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hp.ne'
      change pt w = invert (pt ((r : ℂ)*z⁻¹)) at he
      rw [invert_pt_of_ne (mul_ne_zero hr0 (inv_ne_zero hz))] at he
      have he' := pt_injective he
      have hn := congrArg norm he'
      rw [norm_inv,norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.le,norm_inv] at hn
      have hle : ‖z‖ ≤ ‖w‖ := by
        rw [hn,←div_eq_mul_inv,inv_div]
        exact (le_div_iff₀ hp).2 (by nlinarith [mul_nonneg (norm_nonneg z) (sub_nonneg.2 hr.2)])
      exact (not_le_of_gt (hK w hw)) hle
  exact (isPreconnected_Icc.image F hFc.continuousOn).subset_connectedComponentIn hpole hsub ⟨1,by norm_num,hF1⟩

/-- Inward restart tips are interior whenever the corresponding plane tip
is already in the unbounded component of the old hull. -/
theorem inward_tip_mem_D_of_exterior {e : PlaneRay} (he : e.generated) (a : ℝ) (r : ℝ≥0)
    (h : pt (e.η (a+r)) ∈ e.domain a) : (e.inward a).tip r ∈ D := by
  have hstep := ((he (a+r)).2.2.2 a (le_add_of_nonneg_right r.2)).2.2.2 r le_rfl
  have hcl := RadSew.tip_mem_closure (W := (e.inward a).W)
    (continuous_const.sub (((N24_5.continuous_U_of_generated he).comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const)) hstep.1
  by_contra hn
  have hcircle : (e.inward a).tip r ∈ circle := by
    change radialTip (e.inward a).W r ∈ circle
    rw [D,closure_ball _ one_ne_zero,mem_closedBall_zero_iff] at hcl
    refine mem_sphere_zero_iff_norm.2 (le_antisymm hcl ?_)
    by_contra! hh
    exact hn (mem_ball_zero_iff.2 hh)
  have hf := (N24_5Ray.atTip_of_generated he a).1
  have hb := ArcNonconstancy.mapsTo_frontier hf.1 (show pt ((e.inward a).tip r) ∈ unitCircle from ⟨_,hcircle,rfl⟩)
  rw [hstep.2.1] at hb
  have ho : IsOpen (e.domain a) := hf.1.1.2.1.1
  change pt (e.η (a+r)) ∈ frontier (e.domain a) at hb
  exact (by rw [frontier,ho.interior_eq] at hb; exact hb.2 h : False)

/-- The actual inward driver of a generated plane ray has a continuous
normalized lifted tip on the entire nonnegative capacity clock. -/
theorem continuous_inward_coverTip {e : PlaneRay} (he : e.generated) (a : ℝ) :
    Continuous (radialCoverTip (e.inward a).W) := by
  let W := (e.inward a).W
  have hW : Continuous W := continuous_const.sub (((N24_5.continuous_U_of_generated he).comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const)
  have hgen (r : ℝ≥0) : diskGenerated W r := (((he (a+r)).2.2.2 a (le_add_of_nonneg_right r.2)).2.2.2 r le_rfl).1
  have hcis (s r : ℝ≥0) : cis (RadSew.shiftW W s r) = cis (exteriorDriver e.U (a+s) r) := by
    rw [show exteriorDriver e.U (a+s) r = exteriorDriver e.U a (s+r) by dsimp [exteriorDriver]; push_cast; ring]
    exact inward_cis_exteriorDriver e a (s+r)
  have hE := exteriorGenerated_of_generated he
  apply continuous_radialCoverTip_of_restarts hW hgen
  · exact fun s r => (diskGenerated_of_cis (hcis s) r).2 ((hE (a+s)).2 r)
  · intro s
    rw [(radial_geometry_of_cis (hcis s)).2.2.2]
    exact (hE (a+s)).1

/-- When every restarted strand is simple on its logarithmic cover, the
plane logarithmic lift is injective. An early reciprocal chart contains
any given finite nonzero portion in its punctured interior. -/
theorem simple_logLift_of_periodic_frontiers {e : PlaneRay} (he : e.generated)
    (hne : ∀ t, e.η t ≠ 0)
    (hfront : ∀ (a : ℚ) (N : ℕ), InjOn (radialCoverTip (e.inward a).W) (Icc 0 (N : ℝ≥0))) :
    ∃ l : ℝ → ℂ, Continuous l ∧ Function.Injective l ∧ ∀ t, Complex.exp (l t) = e.η t := by
  have hc := N24_5.continuous_η_of_generated he
  obtain ⟨l,hl,hexp⟩ := exists_logLift hc hne
  refine ⟨l,hl,?_,hexp⟩
  have hsep (s t : ℝ) (hst : s < t) : l s ≠ l t := by
    intro heq
    obtain ⟨v,hv,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hst.le) hc.norm.continuousOn
    let ε := ‖e.η v‖
    have hε : 0 < ε := norm_pos_iff.2 (hne v)
    have hsmall : ∀ᶠ r in atBot, ‖e.η r‖ < ε := ((he t).1.norm).eventually (gt_mem_nhds (by simpa using hε))
    obtain ⟨b,hb⟩ := eventually_atBot.1 hsmall
    obtain ⟨a,ha⟩ := exists_rat_lt (min b s)
    have has : (a : ℝ) < s := ha.trans_le (min_le_right ..)
    have hab : (a : ℝ) ≤ b := ha.le.trans (min_le_left ..)
    have hK (w : ℂ) (hw : w ∈ e.trace a) : ‖w‖ < ε := by
      rcases hw with h0 | ⟨r,hr,rfl⟩
      · rw [h0,norm_zero]; exact hε
      · exact hb r (hr.trans hab)
    let W := (e.inward a).W
    let τ (r : ℝ) : ℝ≥0 := (r-(a : ℝ)).toNNReal
    let z (r : ℝ) := radialTip W (τ r)
    have hτ (r : ℝ) (hr : r ∈ Icc s t) : (a : ℝ)+(τ r : ℝ) = r := by
      change (a : ℝ)+((r-(a : ℝ)).toNNReal : ℝ) = r
      rw [Real.coe_toNNReal _ (sub_nonneg.2 (has.le.trans hr.1))]; ring
    have hgen (r : ℝ≥0) : diskGenerated W r := (((he ((a : ℝ)+r)).2.2.2 a (le_add_of_nonneg_right r.2)).2.2.2 r le_rfl).1
    have hW : Continuous W := continuous_const.sub (((N24_5.continuous_U_of_generated he).comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const)
    have hread (r : ℝ) (hr : r ∈ Icc s t) : e.inv a (pt (z r)) = pt (e.η r) := by
      have hh := (((he ((a : ℝ)+(τ r : ℝ))).2.2.2 a (le_add_of_nonneg_right (τ r).2)).2.2.2 (τ r) le_rfl).2.1
      rwa [hτ r hr] at hh
    have hzD (r : ℝ) (hr : r ∈ Icc s t) : z r ∈ D := by
      have hm := outside_small_hull (hne r) (fun w hw => (hK w hw).trans_le (hmin hr))
      have hh := inward_tip_mem_D_of_exterior he (a : ℝ) (τ r)
      rw [hτ r hr] at hh
      exact hh hm
    have hf := (N24_5Ray.atTip_of_generated he a).1
    have hz0 (r : ℝ) (hr : r ∈ Icc s t) : z r ≠ 0 := by
      intro h0
      have hh := hread r hr
      rw [h0,hf.2.1] at hh
      exact pt_ne_pole _ hh.symm
    obtain ⟨Q,hQd,-,hQexp⟩ := exists_log_ball (denQ_props hf).1 (denQ_props hf).2.1 (denQ_props hf).2.2
    let M (r : ℝ) := ((a : ℝ) : ℂ)-Q (z r)-Complex.I*radialCoverTip W (τ r)
    have hzC : ContinuousOn z (Icc s t) := by
      have hc' : Continuous (radialTip W) := by
        rw [(radial_geometry_of_cis (inward_cis_exteriorDriver e a)).2.2.2]
        exact (exteriorGenerated_of_generated he a).1
      exact (hc'.comp (continuous_real_toNNReal.comp (continuous_id.sub continuous_const))).continuousOn
    have hMc : ContinuousOn M (Icc s t) := by
      exact (continuousOn_const.sub (hQd.continuousOn.comp hzC hzD)).sub
        (continuousOn_const.mul ((continuous_inward_coverTip he a).comp (continuous_real_toNNReal.comp (continuous_id.sub continuous_const))).continuousOn)
    have hMexp (r : ℝ) (hr : r ∈ Icc s t) : Complex.exp (M r) = e.η r := by
      have hw : z r ∈ (puncDisc : Set ℂ) := ⟨hzD r hr,hz0 r hr⟩
      have hchart : chart (e.inv a) (z r) = e.η r := pt_injective ((chart_spec hf hw).symm.trans (hread r hr))
      have hden : denQ e a (z r) = ((Real.exp (a : ℝ) : ℝ) : ℂ)*((e.η r)⁻¹/z r) := by
        unfold denQ
        rw [dslope_of_ne _ (hz0 r hr),slope_def_field,recipChart_zero hf,sub_zero,recipChart_eq hf hw,hchart,sub_zero]
      change Complex.exp (((a : ℝ) : ℂ)-Q (z r)-Complex.I*radialCoverTip W (τ r)) = e.η r
      rw [Complex.exp_sub,Complex.exp_sub,←Complex.ofReal_exp,hQexp _ (hzD r hr),hden,radialCoverTip_exp hW (hgen (τ r))]
      change _ / z r = _
      field_simp [hz0 r hr,hne r,(Real.exp_pos (a : ℝ)).ne']
    let k := l s-M s
    have hk : Complex.exp k = 1 := by
      rw [show k = l s-M s from rfl,Complex.exp_sub,hexp,hMexp s ⟨le_rfl,hst.le⟩,div_self (hne s)]
    letI : PreconnectedSpace (Icc s t) := Subtype.preconnectedSpace (s := Icc s t) isPreconnected_Icc
    have hM' : ContinuousOn (fun r => k+M r) (Icc s t) := continuousOn_const.add hMc
    have huniq := Complex.isCoveringMap_exp.eq_of_comp_eq (continuousOn_iff_continuous_restrict.1 hl.continuousOn)
      (continuousOn_iff_continuous_restrict.1 hM') (funext fun r => Subtype.ext (by
        change Complex.exp (l r) = Complex.exp (k+M r)
        rw [Complex.exp_add,hk,one_mul,hMexp r r.2,hexp])) ⟨s,le_rfl,hst.le⟩ (by dsimp [k]; ring)
    have hsM : l s = k+M s := congrFun huniq ⟨s,le_rfl,hst.le⟩
    have htM : l t = k+M t := congrFun huniq ⟨t,hst.le,le_rfl⟩
    have hMeq : M s = M t := add_left_cancel (hsM.symm.trans (heq.trans htM))
    have hηeq : e.η s = e.η t := by rw [←hexp,←hexp,heq]
    have hsI : s ∈ Icc s t := ⟨le_rfl,hst.le⟩
    have htI : t ∈ Icc s t := ⟨hst.le,le_rfl⟩
    have hzeq : z s = z t := pt_injective (hf.1.1.2.2.1.injOn (mem_image_of_mem pt (hzD s hsI))
      (mem_image_of_mem pt (hzD t htI)) (by rw [hread s hsI,hread t htI,hηeq]))
    have hLeq : radialCoverTip W (τ s) = radialCoverTip W (τ t) := by
      dsimp [M] at hMeq
      rw [hzeq] at hMeq
      exact mul_left_cancel₀ Complex.I_ne_zero (by linear_combination -hMeq)
    obtain ⟨N,hN⟩ := exists_nat_ge ((τ t : ℝ≥0) : ℝ)
    have hstτ : τ s < τ t := by
      rw [←NNReal.coe_lt_coe]
      change ((s-(a : ℝ)).toNNReal : ℝ) < ((t-(a : ℝ)).toNNReal : ℝ)
      rw [Real.coe_toNNReal _ (sub_nonneg.2 has.le),Real.coe_toNNReal _ (sub_nonneg.2 (has.le.trans hst.le))]
      linarith
    have heτ := hfront a N ⟨zero_le,hstτ.le.trans (NNReal.coe_le_coe.1 hN)⟩ ⟨zero_le,NNReal.coe_le_coe.1 hN⟩ hLeq
    exact hstτ.ne heτ
  intro s t hst
  rcases lt_trichotomy s t with h | h | h
  · exact (hsep s t h hst).elim
  · exact h
  · exact (hsep t s h hst.symm).elim

end IGBlueprint.Lib.N23_1
