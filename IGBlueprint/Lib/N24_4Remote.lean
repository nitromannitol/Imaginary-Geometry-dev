import IGBlueprint.Lib.N24_4Nested

/-! A bound in the distant annulus paired with a compact approximation to
the limiting vector makes the mixed covariance uniformly small at late cuts. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology QuantumZipper QuantumZipper.K3
open scoped RealInnerProductSpace ENNReal
namespace IGBlueprint.Lib.N24_4

theorem dual_far_le {U : Set ℂ} {μ ν : Measure ℂ} {C : ℝ} (hc : 0 ≤ C)
    (hμ : IsAdmissibleDual univ (zeroSpace U) μ)
    (hν : IsAdmissibleDual univ (zeroSpace U) ν)
    (v : GradSpace univ)
    (hb : ∀ f ∈ zeroSpace U, |∫ z, f z ∂ν| ≤ C * ‖gradFeat univ f - v‖) :
    |dualCov U (zeroSpace U) μ ν| ≤ C * ‖rieszVec univ (zeroSpace U) μ - v‖ := by
  rw [ground_cov hμ hν,real_inner_comm]
  by_cases hp : ∃ f ∈ zeroSpace U, 0 < dirichletEnergyOn univ f
  · let w := rieszVec univ (zeroSpace U) ν
    have hclosed : IsClosed {x : GradSpace univ | |⟪w,x⟫| ≤ C * ‖x - v‖} :=
      isClosed_le (continuous_const.inner continuous_id).abs
        (continuous_const.mul (continuous_id.sub continuous_const).norm)
    refine closure_minimal ?_ hclosed (ground_dense (V := U) (rieszVec_mem (μ := μ)))
    rintro _ ⟨f,hf,rfl⟩
    change |⟪rieszVec univ (zeroSpace U) ν,gradFeat univ f⟫| ≤ _
    rw [pair_rieszVec (ground_space U) hν hp f hf]
    exact hb f hf
  · rw [eq_zero_of_mem_gradClosure_of_nopos (ground_space U) hp
      (rieszVec_mem (μ := ν)),inner_zero_left,abs_zero]
    positivity

theorem dual_far {U : ℕ → Set ℂ} (hU : Antitone U) {μ : Measure ℂ}
    (hμ : IsAdmissibleDual univ (zeroSpace (U 0)) μ)
    {ν : ℕ → Measure ℂ} {C : ℝ} (hc : 0 < C)
    (hb : ∀ g ∈ zeroSpace univ, ∀ᶠ n in atTop, ∀ᶠ m in atTop,
      IsAdmissibleDual univ (zeroSpace (U m)) (ν n) ∧
      ∀ f ∈ zeroSpace (U m), |∫ z, f z ∂ν n| ≤ C * ‖gradFeat univ f - gradFeat univ g‖)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ᶠ m in atTop, |dualCov (U m) (zeroSpace (U m)) μ (ν n)| < ε := by
  obtain ⟨x,hx,ht⟩ := ground_limit hU hμ
  have hδ : 0 < ε/C/2 := by positivity
  obtain ⟨_,⟨g,hg,rfl⟩,hg'⟩ := Metric.mem_closure_iff.mp (ground_dense hx) _ hδ
  filter_upwards [hb g ⟨hg.1,hg.2.1,subset_univ _⟩] with n hn
  filter_upwards [hn,Metric.tendsto_nhds.mp ht _ hδ] with m hm hm'
  refine (dual_far_le hc.le (ground_bound (hU (Nat.zero_le m)) hμ) hm.1 _ hm.2).trans_lt ?_
  rw [mul_comm,← lt_div_iff₀ hc,← dist_eq_norm]
  exact (dist_triangle _ x _).trans_lt (by linarith)

end IGBlueprint.Lib.N24_4
