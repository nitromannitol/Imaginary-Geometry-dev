import IGBlueprint.Lib.N24_4Nested

/-! The fixed vector converges as the cut increases. Approximate its limit
first, so the inner disk can remain fixed during the dilation limit. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology QuantumZipper QuantumZipper.K3
open scoped RealInnerProductSpace ENNReal
namespace IGBlueprint.Lib.N24_4

theorem dual_via_gradient {U : Set ℂ} {μ ν : Measure ℂ}
    (hμ : IsAdmissibleDual univ (zeroSpace U) μ)
    (hν : IsAdmissibleDual univ (zeroSpace U) ν)
    {F : GradSpace univ → ℝ} (hc : Continuous F) (h₀ : 0 ≤ F 0)
    (hb : ∀ f ∈ zeroSpace U, |∫ z, f z ∂ν| ≤ F (gradFeat univ f)) :
    |dualCov U (zeroSpace U) μ ν| ≤ F (rieszVec univ (zeroSpace U) μ) := by
  rw [ground_cov hμ hν,real_inner_comm]
  by_cases hp : ∃ f ∈ zeroSpace U, 0 < dirichletEnergyOn univ f
  · let w := rieszVec univ (zeroSpace U) ν
    have hclosed : IsClosed {x : GradSpace univ | |⟪w,x⟫| ≤ F x} :=
      isClosed_le (continuous_const.inner continuous_id).abs hc
    refine closure_minimal ?_ hclosed (ground_dense (V := U) (rieszVec_mem (μ := μ)))
    rintro _ ⟨f,hf,rfl⟩
    change |⟪rieszVec univ (zeroSpace U) ν,gradFeat univ f⟫| ≤ _
    rw [pair_rieszVec (ground_space U) hν hp f hf]
    exact hb f hf
  · rw [eq_zero_of_mem_gradClosure_of_nopos (ground_space U) hp
      (rieszVec_mem (μ := μ)),inner_zero_right,abs_zero]
    exact h₀

theorem split_limit {U : ℕ → Set ℂ} (hU : Antitone U) {μ : Measure ℂ}
    (hμ : IsAdmissibleDual univ (zeroSpace (U 0)) μ)
    {ν : ℕ → Measure ℂ} {C : ℝ} (hc : 0 < C)
    (hb : ∀ g ∈ zeroSpace univ, ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ᶠ m in atTop, IsAdmissibleDual univ (zeroSpace (U m)) (ν n) ∧
      ∀ f ∈ zeroSpace (U m), |∫ z, f z ∂ν n| ≤ a n * ‖gradFeat univ f‖ +
        C * ‖gradFeat univ f - gradFeat univ g‖)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ᶠ m in atTop, |dualCov (U m) (zeroSpace (U m)) μ (ν n)| < ε := by
  obtain ⟨x,hx,ht⟩ := ground_limit hU hμ
  obtain ⟨_,⟨g,hg,rfl⟩,hg'⟩ := Metric.mem_closure_iff.mp (ground_dense hx) (ε/C) (by positivity)
  rw [dist_eq_norm,lt_div_iff₀ hc,mul_comm] at hg'
  obtain ⟨a,ha,hb'⟩ := hb g ⟨hg.1,hg.2.1,subset_univ _⟩
  let F (n : ℕ) (y : GradSpace univ) := a n * ‖y‖ + C * ‖y - gradFeat univ g‖
  have hF (n : ℕ) : Continuous (F n) := by unfold F; fun_prop
  have hlim : Tendsto (fun n => F n x) atTop (𝓝 (C * ‖x - gradFeat univ g‖)) := by
    simpa only [zero_mul,zero_add] using
      ((ha.mul_const ‖x‖).add_const (C * ‖x - gradFeat univ g‖))
  filter_upwards [hb',hlim.eventually (gt_mem_nhds hg')] with n hn hne
  have h0 : 0 ≤ F n 0 := by simp only [F,norm_zero,mul_zero,zero_add]; positivity
  filter_upwards [hn,((hF n).continuousAt.tendsto.comp ht).eventually (gt_mem_nhds hne)]
    with m hm hm'
  exact lt_of_le_of_lt (dual_via_gradient (ground_bound (hU (Nat.zero_le m)) hμ)
    hm.1 (hF n) h0 hm.2) hm'

end IGBlueprint.Lib.N24_4
