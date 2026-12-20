import IGBlueprint.Lib.N35_2Coincident
import IGBlueprint.Lib.N35_2FusionStop
import IGBlueprint.Lib.N35_2SubcriticalHit
import IGBlueprint.Lib.N21_1PairMarkov

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_2
open IGBlueprint IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N20_1P

theorem cut_total (r : Radial) (a : CircleWord) (t : ℝ≥0) :
    (r.atCut a t).total = a.total := by
  unfold CircleWord.total
  rw [←Equiv.sum_comp (cutLabel r a t)]
  simp

theorem cut_full_fusion {a : CircleWord} {r : Radial} {t : ℝ≥0}
    (h : ∀ i : a.Idx, r.gap a i t = 0) :
    ∀ i : (r.atCut a t).Idx, (r.atCut a t).gap i = 0 := by
  intro i
  obtain ⟨j,rfl⟩ := (cutLabel r a t).surjective i
  rw [cutLabel_gap,h j]

theorem zero_gap_legal {a : CircleWord} (h : ∀ i : a.Idx, a.gap i = 0)
    (hc : -2 < a.total) : a.legal := by
  refine ⟨⟨fun i j _ => by rw [h i,h j],fun i => by rw [h i]; exact ⟨le_rfl,by positivity⟩⟩,?_⟩
  intro x hx
  simp only [h,if_pos hx.1]
  constructor
  · exact hc
  · by_cases he : x ≤ 0
    · simpa [he,CircleWord.total] using hc
    · simp [he]

theorem fused_cut_ev_null {q μ : ℝ} (hq : 0 < q) {a : CircleWord} (hc : -2 < a.total)
    {r : Radial} {t : ℝ≥0} (hf : ∀ i : a.Idx, r.gap a i t = 0) :
    radial q μ (r.atCut a t) {z | z.W ∉ EvAll} = 0 := by
  let b := r.atCut a t
  have h0 : ∀ i : b.Idx, b.gap i = 0 := cut_full_fusion hf
  have hc' : -2 < b.total := by rw [show b.total = a.total from cut_total r a t]; exact hc
  have hlegal := zero_gap_legal h0 hc'
  have htip := coincident_tip_convergence (μ := μ) hq hlegal h0 hc' ⟨le_rfl,by positivity⟩
  have hg := legal_radial_global (μ := μ) hq hlegal
  have hcontinuous := ae_radial_live_cuts (μ := μ) hq hlegal.1 (legal_not_killed hlegal)
  have hA : ∀ᵐ z ∂radial q μ b, z.W ∈ EvAll := by
    filter_upwards [htip,hg,hcontinuous] with z ht hz hz'
    exact mem_EvAll hz'.1.1 hz.2 hz.1 ht
  exact ae_iff.1 hA

/-- On a legal word the live restriction at any finite record stop is
the full radial law. -/
theorem legal_restrict_live {q μ : ℝ} (hq : 0 < q) {a : CircleWord}
    (ha : a.legal) (τ : Radial → ℝ≥0) :
    (radial q μ a).restrict {r | (τ r:ℝ≥0∞)<r.life} = radial q μ a :=
  Measure.restrict_eq_self_of_ae_mem ((legal_radial_global (μ := μ) hq ha).mono fun r hr => by simp [hr.1])

theorem legal_restart_given {q μ : ℝ} (hq : 0 < q) {a : CircleWord}
    (ha : a.legal) {τ : Radial → ℝ≥0} (hτ : RecordStop (radial q μ a) Radial.past τ) :
    (∀ᵐ r ∂radial q μ a, r.resume (τ r)) ∧
      Given (radial q μ a) (fun r => r.record a (τ r)) (fun r => r.rest (τ r)) (fun z => radial q μ z.2.2) := by
  have h : (∀ᵐ r ∂(radial q μ a).restrict {r | (τ r:ℝ≥0∞)<r.life}, r.resume (τ r)) ∧
      Given ((radial q μ a).restrict {r | (τ r:ℝ≥0∞)<r.life})
        (fun r => r.record a (τ r)) (fun r => r.rest (τ r)) (fun z => radial q μ z.2.2) :=
    radialMarkov_all (μ := μ) hq ha.1 τ hτ
  rwa [legal_restrict_live hq ha τ] at h

theorem legal_restart_valid {q μ : ℝ} (hq : 0 < q) {a : CircleWord}
    (ha : a.legal) {τ : Radial → ℝ≥0} (hτ : RecordStop (radial q μ a) Radial.past τ) :
    ∀ᵐ r ∂radial q μ a, (r.rest (τ r)).valid := by
  have hv := ae_event_at_recordStop (μ := μ) hq ha.1 (legal_not_killed ha) hτ
    (p := radialValidityEvent) (measurable_radialValidityEvent _) (fun b hb => ae_radialValidityEvent hq hb)
  rw [legal_restrict_live hq ha τ] at hv
  filter_upwards [hv,ae_radial_live_cuts (μ := μ) hq ha.1 (legal_not_killed ha)] with r hr hcon
  exact radialValidityEvent_valid ⟨hcon.1.1.comp (continuous_const.add continuous_id),
    fun i => (hcon.1.2 i).comp (continuous_const.add continuous_id)⟩ hr

theorem ae_fusion_stop_first {q μ : ℝ} (hq : 0 < q) {a : CircleWord}
    (ha : a.legal) (hc : -2 < a.total) (hsub : a.total < q/2-2) :
    RecordStop (radial q μ a) Radial.past (fusionStop a) ∧
    ∀ᵐ r ∂radial q μ a, IsLeast {t | ∀ i : a.Idx, r.gap a i t = 0} (fusionStop a r) := by
  have hcont := ae_radial_live_cuts (μ := μ) hq ha.1 (legal_not_killed ha)
  have hhit := ae_subcritical_full_fusion (μ := μ) hq ha hc hsub
  refine ⟨recordStop_fusionStop a (hcont.mono fun _ h => h.1) hhit,?_⟩
  filter_upwards [hcont,hhit] with r hcon hh
  exact first_fusion a hcon.1 hh

theorem ae_fusion_rest_EvAll {q μ : ℝ} (hq : 0 < q) {a : CircleWord}
    (ha : a.legal) (hc : -2 < a.total) (hsub : a.total < q/2-2) :
    ∀ᵐ r ∂radial q μ a, (r.rest (fusionStop a r)).W ∈ EvAll := by
  let τ := fusionStop a
  obtain ⟨hstop,hfirst⟩ := ae_fusion_stop_first (μ := μ) hq ha hc hsub
  have hGiven := (legal_restart_given hq ha hstop).2
  let E := {r : Radial | r.W ∉ EvAll}
  have hE : MeasurableSet E := (IGBlueprint.Lib.N20_1R.measurable_W measurableSet_EvAll).compl
  have hgood : ∀ᵐ r ∂radial q μ a, radial q μ (r.atCut a (τ r)) E = 0 :=
    hfirst.mono fun r hr => fused_cut_ev_null (μ := μ) hq hc hr.1
  have he := hGiven.2.2.2.2 univ E MeasurableSet.univ hE
  simp only [Set.mem_univ,true_and,Set.preimage_univ,Measure.restrict_univ,Radial.record] at he
  rw [ae_iff]
  change radial q μ a {r | r.rest (τ r) ∈ E} = 0
  rw [he,lintegral_congr_ae hgood,lintegral_zero]

/-- A first-fusion stop has a zero-gap legal residual word with the
original total charge, and its conditional rest converges to the target. -/
theorem ae_subcritical_fusion_rest {q μ : ℝ} (hq : 0 < q) {a : CircleWord}
    (ha : a.legal) (hc : -2 < a.total) (hsub : a.total < q/2-2) :
    RecordStop (radial q μ a) Radial.past (fusionStop a) ∧
      ∀ᵐ r ∂radial q μ a, IsLeast {t | ∀ i : a.Idx, r.gap a i t = 0} (fusionStop a r) ∧
        (r.rest (fusionStop a r)).valid ∧ Tendsto (r.rest (fusionStop a r)).tip atTop (𝓝 0) ∧ r.resume (fusionStop a r) := by
  obtain ⟨hstop,hfirst⟩ := ae_fusion_stop_first (μ := μ) hq ha hc hsub
  refine ⟨hstop,?_⟩
  have hvalid := legal_restart_valid hq ha hstop
  have hresume := (legal_restart_given hq ha hstop).1
  filter_upwards [hfirst,hvalid,ae_radial_live_cuts (μ := μ) hq ha.1 (legal_not_killed ha),
    legal_radial_global (μ := μ) hq ha,ae_fusion_rest_EvAll (μ := μ) hq ha hc hsub,hresume] with r hf hv hcon hg he hres
  have hrc : Continuous (r.rest (fusionStop a r)).W := hcon.1.1.comp (continuous_const.add continuous_id)
  have hrl : (r.rest (fusionStop a r)).life = ⊤ := by simp [Radial.rest,hg.1]
  exact ⟨hf,hv,tendsto_of_mem_EvAll hrc hv hrl he,hres⟩

/-- Convergence after the finite fusion stop implies convergence of the
original radial path, using the exact geometric restart map. -/
theorem ae_subcritical_tip_convergence {q μ : ℝ} (hq : 0 < q) {a : CircleWord}
    (ha : a.legal) (hc : -2 < a.total) (hsub : a.total < q/2-2) :
    ∀ᵐ r ∂radial q μ a, Tendsto r.tip atTop (𝓝 0) := by
  have h := (ae_subcritical_fusion_rest (μ := μ) hq ha hc hsub).2
  filter_upwards [h,legal_radial_global (μ := μ) hq ha,
    ae_radial_live_cuts (μ := μ) hq ha.1 (legal_not_killed ha)] with r hr hg hcont
  let s := fusionStop a r
  have hinv := (radialInv_differentiableOn (RadSew.contW hcont.1.1 s)).continuousOn
  have hzero : r.inv s 0 = 0 := radialInv_zero (RadSew.contW hcont.1.1 s)
  have hcn : ContinuousAt (r.inv s) 0 := hinv.continuousAt (by apply Metric.isOpen_ball.mem_nhds; exact Metric.mem_ball_self zero_lt_one)
  have hlim := hcn.tendsto.comp hr.2.2.1
  rw [hzero] at hlim
  have he : (fun t => r.tip (s+t)) = r.inv s ∘ (r.rest s).tip := funext fun t =>
    (hr.2.2.2 t (by rw [hg.1]; exact ENNReal.coe_lt_top)).1
  rw [←he] at hlim
  have ht : Tendsto (fun t : ℝ≥0 => t-s) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (b+s)] with t ht
    exact le_tsub_of_add_le_right ht
  have h' := hlim.comp ht
  apply h'.congr'
  filter_upwards [eventually_ge_atTop s] with t ht
  simp [Function.comp_apply,add_tsub_cancel_of_le ht]

end IGBlueprint.Lib.N35_2
