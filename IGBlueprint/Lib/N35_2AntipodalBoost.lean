import IGBlueprint.Lib.N35_2AntipodalStop
import IGBlueprint.Lib.N35_2FusedConvergence

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_2
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N20_1Z IGBlueprint.Lib.N20_1P

theorem tip_convergence_of_resume {r : Radial} {s : ℝ≥0} (hc : Continuous r.W)
    (hl : r.life = ⊤) (hres : r.resume s) (htip : Tendsto (r.rest s).tip atTop (𝓝 0)) :
    Tendsto r.tip atTop (𝓝 0) := by
  have hinv := (radialInv_differentiableOn (RadSew.contW hc s)).continuousOn
  have hzero : r.inv s 0 = 0 := radialInv_zero (RadSew.contW hc s)
  have hcn : ContinuousAt (r.inv s) 0 := hinv.continuousAt (by apply Metric.isOpen_ball.mem_nhds; exact Metric.mem_ball_self zero_lt_one)
  have hlim := hcn.tendsto.comp htip
  rw [hzero] at hlim
  have he : (fun t => r.tip (s+t)) = r.inv s ∘ (r.rest s).tip := funext fun t =>
    (hres t (by rw [hl]; exact ENNReal.coe_lt_top)).1
  rw [←he] at hlim
  have ht : Tendsto (fun t : ℝ≥0 => t-s) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (b+s)] with t ht
    exact le_tsub_of_add_le_right ht
  have h' := hlim.comp ht
  apply h'.congr'
  filter_upwards [eventually_ge_atTop s] with t ht
  simp [Function.comp_apply,add_tsub_cancel_of_le ht]

theorem cut_abs_total (r : Radial) (a : CircleWord) (t : ℝ≥0) :
    (∑ i : (r.atCut a t).Idx, |(r.atCut a t).ρ i|) = ∑ i : a.Idx, |a.ρ i| := by
  rw [←Equiv.sum_comp (cutLabel r a t)]
  simp

theorem ae_cut_cluster {q μ : ℝ} (hq : 0<q) {a : CircleWord} (ha : a.legal)
    (hc : -2<a.total) (hn : 0<a.data.length) (n : ℕ) :
    let τ := antipodalStop a (lastLabel a hn) n
    ∀ᵐ r ∂radial q μ a, (r.atCut a (τ r)).legal ∧
      (∃ j : (r.atCut a (τ r)).Idx, (r.atCut a (τ r)).gap j = π) ∧
      ∀ i : (r.atCut a (τ r)).Idx, (r.atCut a (τ r)).gap i ∈ Icc (π-2*π*Real.exp (-(n:ℝ)/2)) π := by
  intro τ
  have h := (actual_antipodalStop (μ := μ) hq ha hc hn n).2
  obtain ⟨P,hP,F,X,hX,hXc,hLaw⟩ := exists_radialCode_experiment (μ := μ) hq ha.1 (legal_not_killed ha)
  letI := hP
  rw [←hLaw] at h ⊢
  apply ae_radial_of_experiment hX.2.1 hXc
  filter_upwards [ae_of_ae_map hX.2.1.aemeasurable h,hX.2.2.2.2] with x hx hs
  let r := X x
  let t := τ r
  let j := lastLabel a hn
  have hl := life_top_of_legal ha hs
  have hcut := legal_atCut ha hs (t := t) (by simp [hl])
  refine ⟨hcut,⟨cutLabel r a t j,by rw [cutLabel_gap]; exact hx.2⟩,?_⟩
  intro i
  obtain ⟨k,rfl⟩ := (cutLabel r a t).surjective i
  rw [cutLabel_gap]
  have horder := (ordered_cut_iff a r t).1 (hs.2 t (by simp [hl])).1
  have hkj := horder.1 (le_lastLabel a hn k)
  have hdiff := gap_contraction_of_global hs hl j k (s := 0) (t := t) zero_le
  have h0 := (ordered_cut_iff a r 0).1 (hs.2 0 (by simp)).1
  have h0' : |r.gap a j 0-r.gap a k 0| ≤ 2*π := by
    rw [abs_of_nonneg (sub_nonneg.2 (h0.1 (le_lastLabel a hn k)))]
    linarith [(h0.2 j).2,(h0.2 k).1]
  have ht : (n:ℝ) ≤ (t:ℝ) := by exact_mod_cast hx.1
  have he : Real.exp (-((t:ℝ)-0)/2) ≤ Real.exp (-(n:ℝ)/2) := Real.exp_le_exp.2 (by linarith)
  rw [abs_of_nonneg (sub_nonneg.2 hkj)] at hdiff
  have hb := hdiff.trans (mul_le_mul he h0' (abs_nonneg _) (Real.exp_pos _).le)
  change r.gap a k t ≤ r.gap a j t at hkj
  change r.gap a j t-r.gap a k t ≤ Real.exp (-(n:ℝ)/2)*(2*π) at hb
  rw [show r.gap a j t=π from hx.2] at hkj hb
  exact ⟨by linarith,hkj⟩

/-- A uniform positive probability of convergence for almost-coincident
antipodal configurations forces convergence for every legal word,
by the record Markov property and late antipodal returns. -/
theorem ae_tip_of_cluster_positive {q μ : ℝ} (hq : 0<q) {a : CircleWord} (ha : a.legal)
    (hc : -2<a.total) (hn : 0<a.data.length) {δ : ℝ} (hδ : 0<δ) {p : ℝ≥0∞} (hp : 0<p)
    (hpos : ∀ c : CircleWord, c.legal → c.total=a.total →
      (∑ i : c.Idx, |c.ρ i|) = (∑ i : a.Idx, |a.ρ i|) →
      (∃ j : c.Idx, c.gap j=π) → (∀ i, c.gap i∈Icc (π-δ) π) →
      p ≤ radial q μ c {r | r.W∈EvAll}) :
    ∀ᵐ r ∂radial q μ a, Tendsto r.tip atTop (𝓝 0) := by
  let P := radial q μ a
  obtain ⟨Q,hQ,F,X,hX,hXc,hLaw⟩ := exists_radialCode_experiment (μ := μ) hq ha.1 (legal_not_killed ha)
  letI := hQ
  haveI : IsProbabilityMeasure P := by
    change IsProbabilityMeasure (radial q μ a)
    rw [←hLaw]
    exact (Measure.isProbabilityMeasure_map_iff hX.2.1.aemeasurable).2 hQ
  let E := {r : Radial | r.W∈EvAll}
  have hE : MeasurableSet[⨆ n, filt n] E := by
    have he : E = ⋂ k : ℕ, Ev (1/((k:ℝ)+1)) := by ext r; simp [E,EvAll,Ev]
    rw [he]
    exact MeasurableSet.iInter fun k => measurableSet_Ev _
  have hEm : MeasurableSet E := N20_1R.measurable_W measurableSet_EvAll
  have hδlim : Tendsto (fun n : ℕ => 2*π*Real.exp (-(n:ℝ)/2)) atTop (𝓝 0) := by
    have hn' : Tendsto (fun n : ℕ => (n:ℝ)/2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
    simpa [neg_div] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hn').const_mul (2*π)
  have hEae : ∀ᵐ r ∂P, r∈E := by
    apply ae_mem_of_lower filt hE hp
    filter_upwards [hδlim.eventually (Iic_mem_nhds hδ)] with n hδn S hSm
    let τ := antipodalStop a (lastLabel a hn) n
    obtain ⟨hτ,hτa⟩ := actual_antipodalStop (μ := μ) hq ha hc hn n
    have hr := legal_restart_given hq ha hτ
    have hk := ae_cut_cluster (μ := μ) hq ha hc hn n
    have hLower : ∀ᵐ r ∂P, p ≤ radial q μ (r.atCut a (τ r)) E := by
      filter_upwards [hk] with r hc'
      exact hpos _ hc'.1 (cut_total _ _ _) (cut_abs_total _ _ _) hc'.2.1
        (fun i => ⟨by linarith [(hc'.2.2 i).1],(hc'.2.2 i).2⟩)
    obtain ⟨S',hS',rfl⟩ := hSm
    let R : Set IGBlueprint.Lib.RMk.Rec := Set.univ ×ˢ ((cut n ⁻¹' S') ×ˢ Set.univ)
    have hRm : MeasurableSet R := MeasurableSet.univ.prod (((measurable_cut n) hS').prod MeasurableSet.univ)
    have he : (fun r : Radial => r.record a (τ r)) ⁻¹' R =ᵐ[P] (fun r => r.past (n:ℝ≥0)) ⁻¹' S' :=
      hτa.mono fun r h => by change (r.record a (τ r) ∈ R) = (r.past n ∈ S'); simp [R,Radial.record,cut_past (show (n:ℝ≥0)≤τ r from h.1) r]
    have key := hr.2.2.2.2.2 R E hRm hEm
    have hL : p*P ((fun r : Radial => r.past (n:ℝ≥0)) ⁻¹' S') ≤
        P {r | r.record a (τ r)∈ R ∧ r.rest (τ r)∈E} := by
      rw [key,Measure.restrict_congr_set he,←setLIntegral_const]
      apply lintegral_mono_ae (ae_restrict_of_ae hLower)
    refine hL.trans (measure_mono_ae ?_)
    filter_upwards [he,hr.1,legal_restart_valid hq ha hτ,legal_radial_global (μ := μ) hq ha,
      ae_radial_live_cuts (μ := μ) hq ha.1 (legal_not_killed ha)] with r hR hres hv hg hcon
    rintro ⟨hm,ht⟩
    have hrW : Continuous (r.rest (τ r)).W := hcon.1.1.comp (continuous_const.add continuous_id)
    have hrL : (r.rest (τ r)).life=⊤ := by simp [Radial.rest,hg.1]
    have ht' := tendsto_of_mem_EvAll hrW hv hrL ht
    exact ⟨hR ▸ hm,mem_EvAll hcon.1.1 hg.2 hg.1 (tip_convergence_of_resume hcon.1.1 hg.1 hres ht')⟩
  filter_upwards [hEae,legal_radial_global (μ := μ) hq ha,
    ae_radial_live_cuts (μ := μ) hq ha.1 (legal_not_killed ha)] with r hr hg hcon
  exact tendsto_of_mem_EvAll hcon.1.1 hg.2 hg.1 hr

end IGBlueprint.Lib.N35_2
