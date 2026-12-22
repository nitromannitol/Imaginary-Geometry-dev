import IGBlueprint.Lib.N24_3IncrementCollar
import IGBlueprint.Lib.N24_3GeneratorDerivative

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib

/-- Uniform free-arc reflection of shrinking hulls gives vanishing
boundary real part for their logarithmic generators outside any
fixed neighborhood of the limiting access. -/
theorem increment_support {h : ℕ→ℝ} (hh : ∀ n,0< h n)
    {F g Q : ℕ→ℂ→ℂ} {A : ℕ→ Set ℂ} {p : ℂ}
    (hF : ∀ n z,z∈D→ F n z=z*Complex.exp (-(h n:ℂ)*Q n z))
    (hfg : ∀ n,LeftInvOn (F n) (g n) (A n))
    (hfree : ∀ q : ℂ,‖q‖=1→ q≠p→
      ∃ r>0,∃ G : ℕ→ℂ→ℂ,
        (∀ᶠ n in atTop,D∩closedBall q r⊆A n ∧
          EqOn (G n) (g n) (D∩closedBall q r) ∧
          DifferentiableOn ℂ (G n) (ball q (2*r)) ∧
          (∀ z∈closedBall q r,(‖G n z‖<1→‖z‖<1) ∧
            (‖G n z‖=1→‖z‖=1))) ∧
        TendstoUniformlyOn G id atTop (closedBall q r) ∧
        TendstoUniformlyOn (fun n=>deriv (G n)) (fun _=>1) atTop (closedBall q r)) :
    ∀ δ>0,∀ᶠ n in atTop,∀ η>0,∃ r₀<1,∀ z∈D,
      r₀<‖z‖→δ≤‖z-p‖→(Q n z).re<η := by
  intro δ hδ
  have hb : ∀ᶠ n in atTop,∀ q : ℂ,‖q‖=1→δ/2≤‖q-p‖→
      Tendsto (fun z=>(Q n z).re) (𝓝[D] q) (𝓝 0) := by
    by_contra h
    have hfreq : ∃ᶠ n in atTop,∃ q : ℂ,‖q‖=1 ∧ δ/2≤‖q-p‖ ∧
        ¬ Tendsto (fun z=>(Q n z).re) (𝓝[D] q) (𝓝 0) := by
      rw [Filter.Frequently]
      push Not at h
      exact h
    obtain ⟨φ,hφ,hbad⟩ := extraction_of_frequently_atTop hfreq
    choose q hqn hqd hqbad using hbad
    obtain ⟨c,hc,ψ,hψ,hlim⟩ := (isCompact_sphere (0:ℂ) 1).tendsto_subseq
      (fun n=>mem_sphere_zero_iff_norm.2 (hqn n))
    have hc1 := mem_sphere_zero_iff_norm.1 hc
    have hcp : δ/2≤‖c-p‖ :=
      ge_of_tendsto (continuous_norm.continuousAt.tendsto.comp (hlim.sub tendsto_const_nhds))
        (Eventually.of_forall fun n=>hqd (ψ n))
    have hcp' : c≠p := by intro he;rw [he,sub_self,norm_zero] at hcp;linarith
    obtain ⟨r,hr,G,hG,hGc,hGd⟩ := hfree c hc1 hcp'
    have hφψ := (hφ.comp hψ).tendsto_atTop
    have hval := hφψ.eventually (Metric.tendstoUniformlyOn_iff.1 hGc (r/4) (by positivity))
    have hder := hφψ.eventually (Metric.tendstoUniformlyOn_iff.1 hGd (1/2) (by norm_num))
    have hev := (hφψ.eventually hG).and (hval.and (hder.and
      (hlim.eventually (ball_mem_nhds c (half_pos hr)))))
    obtain ⟨k,hk⟩ := hev.exists
    obtain ⟨⟨hA,hEq,hd,hs⟩,hv,hd',hqc⟩ := hk
    have hmod := inverse_free_arc_modulus hr hA hEq hd
      (fun z hz=>by rw [norm_sub_rev];simpa only [dist_eq_norm,id_eq] using (hv z hz).le)
      (fun z hz=>by rw [norm_sub_rev];simpa only [dist_eq_norm] using (hd' z hz).le)
      hs (hfg (φ (ψ k))) (hqn (ψ k)) hqc
    exact hqbad (ψ k) (generator_real_boundary (hh (φ (ψ k))) (hF (φ (ψ k)))
      (hqn (ψ k)) hmod)
  exact hb.mono fun n hn=>generator_decay_from_boundary hn hδ

end IGBlueprint.Lib.N24_3
