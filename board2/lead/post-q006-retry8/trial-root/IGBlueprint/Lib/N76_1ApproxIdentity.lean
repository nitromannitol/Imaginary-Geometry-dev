import IGBlueprint.Lib.N76_1ConvolutionJets
import IGBlueprint.Lib.N76_1TestContinuity

/-! The approximate identity converges in every fixed-support test
seminorm as the probability displacement support shrinks to zero. -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology Metric TopologicalSpace
open scoped Distributions Classical

namespace IGBlueprint.Lib.N76_1ApproxIdentity

open N76_1ConvolutionJets N76_1TestContinuity

/-- Uniform convergence of each derivative under convolution with
probability measures supported in shrinking disks. -/
theorem uniform_jet {A : Type*} {l : Filter A} (ν : A→Measure ℂ) [∀ a,IsProbabilityMeasure (ν a)]
    {δ : A→ℝ} (hδ : Tendsto δ l (𝓝 0)) (hν : ∀ a,∀ᵐ y∂ν a,‖y‖≤δ a)
    {F : ℂ→ℝ} (hF : ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) F) (hFc : HasCompactSupport F)
    (n : ℕ) {ε : ℝ} (hε : 0<ε) : ∀ᶠ a in l,∀ z : ℂ,
      dist (iteratedFDeriv ℝ n (fun x=>∫ y,F (x-y)∂ν a) z) (iteratedFDeriv ℝ n F z)≤ε := by
  let G := iteratedFDeriv ℝ n F
  have hGc : Continuous G := (hF.iteratedFDeriv_right (m:=0) (by simp)).continuous
  have hGcompact : HasCompactSupport G := hFc.iteratedFDeriv n
  have huc := Metric.uniformContinuous_iff.1 (hGcompact.uniformContinuous_of_continuous hGc)
  obtain ⟨r,hr,hu⟩ := huc ε hε
  obtain ⟨C,hC⟩ := hGc.bounded_above_of_compact_support hGcompact
  filter_upwards [hδ.eventually (Iio_mem_nhds hr)] with a ha
  intro z
  have hi : Integrable (fun y=>G (z-y)) (ν a) :=
    (integrable_const C).mono' (hGc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable (ae_of_all _ fun y=>hC _)
  have hjet := convolution_jet (ν a) continuous_id hF hFc n z
  simp only [id_eq] at hjet
  rw [hjet]
  change dist (∫ y,G (z-y)∂ν a) (G z)≤ε
  rw [dist_eq_norm,←show (∫ _ : ℂ,G z∂ν a)=G z by simp,←integral_sub hi (integrable_const _)]
  have hb : ∀ᵐ y∂ν a,‖G (z-y)-G z‖≤ε := by
    filter_upwards [hν a] with y hy
    rw [←dist_eq_norm]
    apply (hu ?_).le
    rw [dist_eq_norm,show z-y-z = -y by abel,norm_neg]
    exact hy.trans_lt ha
  simpa using norm_integral_le_of_norm_le_const hb

/-- When each smoothed function is a test on the same compact, its actual
pairing tends to the original pairing for every distribution. -/
theorem pairing_limit {A : Type*} {l : Filter A} {U : Window} {K : Compacts ℂ}
    (hK : (K:Set ℂ)⊆U) (g : Fld U) (ν : A→Measure ℂ) [∀ a,IsProbabilityMeasure (ν a)]
    {δ : A→ℝ} (hδ : Tendsto δ l (𝓝 0)) (hν : ∀ a,∀ᵐ y∂ν a,‖y‖≤δ a)
    (φ : 𝓓^{⊤}_{K}(ℂ,ℝ)) (ψ : A→𝓓^{⊤}_{K}(ℂ,ℝ))
    (hψ : ∀ a z,ψ a z=∫ y,φ (z-y)∂ν a) :
    Tendsto (fun a=>g (TestFunction.ofSupportedIn hK (ψ a))) l (𝓝 (g (TestFunction.ofSupportedIn hK φ))) := by
  apply tendsto_pairing_of_uniform_jets hK g
  intro i ε hε
  filter_upwards [uniform_jet ν hδ hν φ.contDiff φ.hasCompactSupport i hε] with a ha
  intro z hz
  rw [show (ψ a : ℂ→ℝ)=(fun z=>∫ y,φ (z-y)∂ν a) from funext (hψ a)]
  exact ha z

end IGBlueprint.Lib.N76_1ApproxIdentity

#print axioms IGBlueprint.Lib.N76_1ApproxIdentity.uniform_jet
#print axioms IGBlueprint.Lib.N76_1ApproxIdentity.pairing_limit
