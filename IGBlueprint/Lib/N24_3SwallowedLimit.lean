import IGBlueprint.Lib.N24_3TransitionLimit

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib

/-- Before a physical loss time, the reciprocal coordinates of a
point that is absent from the limiting exterior must approach
the circle. Kernel convergence on genuine interior subdisks
rules out any interior cluster value. -/
theorem reciprocal_coordinates_approach_circle {f : ℕ→ℂ→ℂ} {f₀ : ℂ→ℂ}
    (hlim : TendstoLocallyUniformlyOn f f₀ atTop D)
    (hc : ContinuousOn f₀ D) {z : ℕ→ℂ} (hz : ∀ n,z n∈D)
    {w : ℂ} (hw : Tendsto (fun n=>f n (z n)) atTop (𝓝 w))
    (hout : w∉f₀ '' D) :
    Tendsto (fun n=>‖z n‖) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  by_contra hnot
  have hfreq : ∃ᶠ n in atTop,‖z n‖≤1-ε := by
    have h : ∃ᶠ n in atTop,ε≤ dist ‖z n‖ 1 := by exact (Filter.not_eventually.1 hnot).mono fun n hn=>not_lt.1 hn
    apply h.mono
    intro n hn
    have hnorm := mem_ball_zero_iff.1 (hz n)
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.2 hnorm.le)] at hn
    linarith
  obtain ⟨φ,hφ,hφ'⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨q,hq,ψ,hψ,hq'⟩ := (isCompact_closedBall (0:ℂ) (1-ε)).tendsto_subseq
    (fun n=>mem_closedBall_zero_iff.2 (hφ' n))
  have hqD : q∈D := mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hq).trans_lt
    (by linarith))
  have hφψ := (hφ.comp hψ).tendsto_atTop
  have hF : TendstoLocallyUniformlyOn (fun n=>f (φ (ψ n))) f₀ atTop D := by
    intro u hu x hx
    obtain ⟨t,ht,h⟩ := hlim u hu x hx
    exact ⟨t,ht,hφψ.eventually h⟩
  have hqDlim : Tendsto (fun n=>z (φ (ψ n))) atTop (𝓝[D] q) :=
    tendsto_nhdsWithin_iff.2 ⟨hq',Eventually.of_forall fun n=>hz _⟩
  have h := hF.tendsto_comp (hc q hqD) hqD hqDlim
  exact hout ⟨q,hqD,tendsto_nhds_unique h (hw.comp hφψ)⟩

/-- A jointly continuous corrected regular mean difference with
zero trace on the unit circle tends to zero along approaching
loss coordinates. The circle point itself need not converge. -/
theorem vanishing_collar_at_loss {f : ℕ→ℂ→ℝ} {f₀ : ℂ→ℝ} {r : ℝ}
    (hr : r<1) (hlim : TendstoUniformlyOn f f₀ atTop
      {z : ℂ|r≤‖z‖ ∧ ‖z‖≤1})
    (hc : ContinuousOn f₀ {z : ℂ|r≤‖z‖ ∧ ‖z‖≤1})
    (hzero : ∀ z,‖z‖=1→ f₀ z=0)
    {z : ℕ→ℂ} (hz : ∀ n,z n∈D)
    (hn : Tendsto (fun n=>‖z n‖) atTop (𝓝 1)) :
    Tendsto (fun n=>f n (z n)) atTop (𝓝 0) := by
  have hmem : ∀ᶠ n in atTop,z n∈{z : ℂ|r≤‖z‖ ∧ ‖z‖≤1} := by
    filter_upwards [hn.eventually (Ioi_mem_nhds hr)] with n h
    exact ⟨h.le,(mem_ball_zero_iff.1 (hz n)).le⟩
  have hpoint : Tendsto (fun n=>f₀ (z n)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    by_contra hnot
    have hfreq : ∃ᶠ n in atTop,ε≤ dist (f₀ (z n)) 0 := by
      exact (Filter.not_eventually.1 hnot).mono fun n hn=>not_lt.1 hn
    obtain ⟨φ,hφ,hbad⟩ := extraction_of_frequently_atTop hfreq
    obtain ⟨q,hq,ψ,hψ,hq'⟩ := (isCompact_closedBall (0:ℂ) 1).tendsto_subseq
      (fun n=>ball_subset_closedBall (hz (φ n)))
    have hφψ := (hφ.comp hψ).tendsto_atTop
    have hqnorm : ‖q‖=1 := tendsto_nhds_unique
      (continuous_norm.continuousAt.tendsto.comp hq') (hn.comp hφψ)
    have hqS : q∈{z : ℂ|r≤‖z‖ ∧ ‖z‖≤1} := by rw [Set.mem_setOf_eq,show ‖q‖=1 from hqnorm];exact ⟨hr.le,le_rfl⟩
    have hl := (hc q hqS).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hq',hφψ.eventually hmem⟩)
    rw [hzero _ hqnorm] at hl
    have hb := ge_of_tendsto ((continuous_id.dist continuous_const).continuousAt.tendsto.comp hl)
      (Eventually.of_forall fun n=>hbad (ψ n))
    simp only [id_eq,dist_self] at hb
    linarith
  have hdiff : Tendsto (fun n=>f n (z n)-f₀ (z n)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [hmem,Metric.tendstoUniformlyOn_iff.1 hlim ε hε] with n hn h
    rw [Real.dist_eq,sub_zero,abs_sub_comm]
    simpa only [Real.dist_eq] using h (z n) hn
  have h := hdiff.add hpoint
  simpa only [sub_add_cancel,zero_add] using h

end IGBlueprint.Lib.N24_3
