import IGBlueprint.Lib.N28_1_LaunchRead
import IGBlueprint.Lib.N20_1ForceFlow
import IGBlueprint.Lib.N23_1DyadicFrontier

/-! The actual one-force radial path never returns to its launch.
Condition at countably many deterministic positive simple cut times,
use the finite-access polar law, and sew the actual restarted sample. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N28_1NoLaunchReturn
open N23_1 N28_1LaunchRead N28_1LaunchFiber RadSew

/-- Exact simple-cut no-return under the original radial measure. -/
theorem ae_no_return_after_simple {q ρ μ w x : ℝ} (hq : flowing q) (hρ : -2<ρ)
    (hx : x∈Icc 0 (2*π)) {s : ℝ≥0} (hs : 0 < s) :
    ∀ᵐ r∂OneRadial q ρ μ w x,InjOn r.tip (Icc 0 s)→∀ t≥s,r.tip t≠cis (r.W 0) := by
  let P := OneRadial q ρ μ w x
  let a := CircleWord.one w (w+x) ρ
  let R (r : Radial) := r.record a s
  let Y (r : Radial) := r.rest s
  letI : IsProbabilityMeasure P := N20_1G.prob hρ hx
  have hGood := N20_1G.good (w:=w) (μ:=μ) hq.1 hρ hx
  have hτ : RecordStop P Radial.past (fun _=>s) :=
    ⟨aemeasurable_const,fun t=>⟨{r | s≤t},MeasurableSet.const _,ae_of_all _ fun _=>Iff.rfl⟩⟩
  have hMk := RMk.markov_given (μ:=μ) (w:=w) hq.1 hρ hx (fun _=>s) hτ
  have hfull : P.restrict {r | (s:ℝ≥0∞)<r.life}=P :=
    Measure.restrict_eq_self_of_ae_mem (hGood.mono fun r hr=>show (s:ℝ≥0∞)<r.life by rw [hr.1];exact ENNReal.coe_lt_top)
  change Given (P.restrict {r | (s:ℝ≥0∞)<r.life}) R Y (fun z=>radial q μ z.2.2) at hMk
  rw [hfull] at hMk
  have hpref (r v : Radial) : EqOn (drivePrefix (R r,v)) r.W (Iic s) := by
    intro u hu
    change r.W (min s u)=r.W u
    rw [min_eq_right hu]
  have hprefc (r v : Radial) (hc : Continuous r.W) : Continuous (drivePrefix (R r,v)) :=
    hc.comp (continuous_const.min continuous_id)
  have hcond : ∀ᵐ r∂P,∀ᵐ v∂radial q μ (R r).2.2,(R r,v)∈goodNoReturn s := by
    filter_upwards [hGood] with r hr
    have hgen (t : ℝ≥0) := hr.2.1.2 t (by rw [hr.1];exact ENNReal.coe_lt_top)
    have hc : Continuous r.tip := continuousOn_univ.1 (hr.2.1.1.mono (fun t _=>by rw [hr.1];exact ENNReal.coe_lt_top))
    have he : radial q μ (R r).2.2=OneRadial q ρ μ (r.W s) (r.oneGap s) := by
      change radial q μ (r.atCut a s)=_
      rw [N20_1Z.atCut_one];rfl
    rw [he]
    by_cases hI : InjOn r.tip (Icc 0 s)
    · filter_upwards [ae_no_launch_through_simple hs hr.2.2.1 (fun t _=>hgen t) hc.continuousOn hI hq hρ (hr.2.2.2 s),
        N20_1G.good (μ:=μ) hq.1 hρ (hr.2.2.2 s)] with v hav hv
      intro _ t
      rw [distanceCode_eq hr.2.2.1 (hpref r v) (hprefc r v hr.2.2.1) (hgen s) hv.2.2.1 hv.2.1 hv.1]
      exact dist_ne_zero.2 (hav t)
    · exact ae_of_all _ fun v h=> (hI ((injective_pastSegment hs (hprefc r v hr.2.2.1) hr.2.2.1 (hpref r v)
          (fun t _=>hgen t) hc).1 h)).elim
  have hE := ae_of_given_on_samples hMk (measurableSet_goodNoReturn s) hcond
  have hresume := RMk.markov_resume (μ:=μ) (w:=w) hq.1 hρ hx (fun _=>s) hτ
  change ∀ᵐ r∂P.restrict {r | (s:ℝ≥0∞)<r.life},r.resume s at hresume
  rw [hfull] at hresume
  have hrest := N20_1.ae_valid_rest_at_recordStop (w:=w) (μ:=μ) hq.1 hρ hx hτ
  filter_upwards [hGood,hE,hresume,hrest] with r hr hE hres hrv
  intro hI t ht
  have hgen (t : ℝ≥0) := hr.2.1.2 t (by rw [hr.1];exact ENNReal.coe_lt_top)
  have hc : Continuous r.tip := continuousOn_univ.1 (hr.2.1.1.mono (fun t _=>by rw [hr.1];exact ENNReal.coe_lt_top))
  have hS := (injective_pastSegment hs (hprefc r (Y r) hr.2.2.1) hr.2.2.1 (hpref r (Y r))
    (fun t _=>hgen t) hc).2 hI
  have hread := hE hS (t-s)
  have hYc : Continuous (Y r).W := hr.2.2.1.comp (continuous_const.add continuous_id)
  have hYl : (Y r).life=⊤ := by simp [Y,Radial.rest,hr.1]
  rw [distanceCode_eq hr.2.2.1 (hpref r (Y r)) (hprefc r (Y r) hr.2.2.1) (hgen s) hYc hrv hYl] at hread
  have htip := (hres (t-s) (by rw [hr.1];exact ENNReal.coe_lt_top)).1
  rw [add_tsub_cancel_of_le ht] at htip
  exact (by rw [htip];exact dist_ne_zero.1 hread)

/-- Every continuous path with the actual local-window geometry has
an arbitrarily short positive rational simple initial segment. -/
theorem exists_simple_rational {W g : Angle} (hW : Continuous W) (hwin : LocalWindowFull W g)
    {t : ℝ≥0} (ht : 0<t) : ∃ r : ℚ,0<r∧(r:ℝ).toNNReal<t∧
      InjOn (radialTip W) (Icc 0 (r:ℝ).toNNReal) := by
  obtain ⟨δ,hδ,hδW⟩ := Metric.continuousAt_iff.1 (hW.continuousAt (x:=0)) (1/4) (by norm_num)
  let C := max 1 |Real.cot (1/8)|
  have hC : 0<C := one_pos.trans_le (le_max_left ..)
  let T := min (min (δ/2) ((t:ℝ)/2)) (min (1/2) (1/(4*C)))
  have hT : 0<T := by dsimp [T];positivity
  have hT1 : T<1 := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by norm_num))
  have hTδ : T<δ := (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hTt : T<t := (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith [show (0:ℝ)<t from NNReal.coe_pos.2 ht]))
  have hTc : Real.cot (1/8)*T≤1/4 := by
    have hle : T≤1/(4*C) := (min_le_right _ _).trans (min_le_right _ _)
    have hprod : C*T≤1/4 := by
      calc C*T≤C*(1/(4*C)) := mul_le_mul_of_nonneg_left hle hC.le
           _=1/4 := by field_simp
    exact (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_max_right ..)) hT.le).trans hprod
  have h0 := hwin 0 le_rfl
  have hW0 : shiftW W 0=W := by funext r;simp [shiftW]
  have hg0 : shiftW g 0=g := by funext r;simp [shiftW]
  simp only [Rat.cast_zero,Real.toNNReal_zero,zero_add,hW0,hg0] at h0
  obtain ⟨pole,y,hy,hpole,hgeo,hread,hc⟩ := h0 T hT hT1 hTc (fun u hu=>by
    have hud : dist u.toNNReal 0<δ := by rw [NNReal.dist_eq,NNReal.coe_zero,Real.coe_toNNReal _ hu.1,sub_zero,abs_of_nonneg hu.1];exact hu.2.trans_lt hTδ
    simpa [Real.dist_eq] using (hδW hud).le)
  obtain ⟨r,hr0,hrT⟩ := exists_rat_btwn hT
  have hr : 0<r := by exact_mod_cast hr0
  have hr' : ((r:ℝ).toNNReal:ℝ)=r := Real.coe_toNNReal _ hr0.le
  refine ⟨r,hr,NNReal.coe_lt_coe.1 (by rw [hr'];exact hrT.trans hTt),hgeo.2.1.mono ?_⟩
  intro u hu
  exact (NNReal.coe_le_coe.2 hu.2).trans (by rw [hr'];exact hrT.le)

/-- Countably many positive rational cut laws suffice for simultaneous
avoidance of the original launch at all positive times. -/
theorem ae_no_launch_return {q ρ μ w x : ℝ} (hq : flowing q) (hρ : -2<ρ)
    (hx : x∈Icc 0 (2*π)) : ∀ᵐ r∂OneRadial q ρ μ w x,∀ t>0,r.tip t≠cis (r.W 0) := by
  have hcuts : ∀ a : ℚ,∀ᵐ r∂OneRadial q ρ μ w x,0<a→
      InjOn r.tip (Icc 0 (a:ℝ).toNNReal)→∀ t≥(a:ℝ).toNNReal,r.tip t≠cis (r.W 0) := by
    intro a
    by_cases ha : 0<a
    · have ha' : (0:ℝ)<a := by exact_mod_cast ha
      exact (ae_no_return_after_simple (w:=w) (μ:=μ) hq hρ hx (Real.toNNReal_pos.2 ha')).mono fun r hr _=>hr
    · exact ae_of_all _ fun r h=>(ha h).elim
  filter_upwards [ae_all_iff.2 hcuts,N20_1G.good (w:=w) (μ:=μ) hq.1 hρ hx,
    ae_radial_window_geometry_full (w:=w) (μ:=μ) hq hρ hx] with r hr hg hwin
  have hfull : RationalWindowFull r.W r.oneGap := by
    have e : ∀ (r : Radial) (s : ℝ≥0),shiftW r.oneGap s=fun t=>r.V 0 (s+t)-r.W (s+t) := fun _ _=>rfl
    have e' : ∀ (r : Radial) (s : ℝ≥0),r.W s+r.oneGap s=r.V 0 s := fun _ _=>add_sub_cancel _ _
    simp only [RationalWindowFull,e,e']
    exact hwin
  intro t ht
  obtain ⟨s,hs,hst,hSimple⟩ := exists_simple_rational hg.2.2.1 (hfull.local hg.2.2.1) ht
  exact hr s hs hSimple t hst.le

end IGBlueprint.Lib.N28_1NoLaunchReturn
