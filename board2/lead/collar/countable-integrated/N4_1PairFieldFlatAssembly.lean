import IGBlueprint.Lib.N4_1PairFieldGeometry
import IGBlueprint.Lib.N4_1ActiveFieldFlat

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Complex LQGMetric
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
namespace IGBlueprint.Lib.N4_1

/-- Both absolute continuity directions follow from the common sealed
covariance and the actual flat active charts with a harmonic mean shift. -/
theorem equivalent_of_record_cut_flat_observations {O U D S Ob V₁ V₂ E₁ E₂ DA₁ DA₂ : Window}
    {f₁ f₂ g₁ g₂ g j₁ j₂ : ℂ → ℂ}
    (hf₁ : IsConformalBijection f₁ U V₁) (hf₂ : IsConformalBijection f₂ U V₂)
    (hfD₁ : IsConformalBijection f₁ D E₁) (hfD₂ : IsConformalBijection f₂ D E₂)
    (hE₁ : E₁ ≤ DA₁) (hE₂ : E₂ ≤ DA₂)
    (hDA₁ : points DA₁ ⊆ H) (hDA₂ : points DA₂ ⊆ H)
    (hg₁ : IsConformalBijection g₁ DA₁ hWin) (hg₂ : IsConformalBijection g₂ DA₂ hWin)
    (hg : IsConformalBijection g D S) (hS : S ≤ Ob)
    (p₁ p₂ : Test U →ₗ[ℝ] HTest)
    (hp₁ : ∀ u φ, against u (p₁ φ) = against (u ∘ f₁) φ)
    (hp₂ : ∀ u φ, against u (p₂ φ) = against (u ∘ f₂) φ)
    (hOH : points O⊆H) (hObO : points Ob⊆points O)
    (hObc : IsCompact (closure (points Ob))) (hclO : closure (points Ob)∩H⊆points O)
    (hne : (points Ob).Nonempty)
    (hd₁ : DifferentiableOn ℂ j₁ (points O)) (hi₁ : InjOn j₁ (points O))
    (hm₁ : MapsTo j₁ (points O) H) (hfl₁ : FlatAt O Ob j₁)
    (hd₂ : DifferentiableOn ℂ j₂ (points O)) (hi₂ : InjOn j₂ (points O))
    (hm₂ : MapsTo j₂ (points O) H) (hfl₂ : FlatAt O Ob j₂)
    (hcomm₁ : ∀ z ∈ points D, g₁ (f₁ z) = j₁ (g z))
    (hcomm₂ : ∀ z ∈ points D, g₂ (f₂ z) = j₂ (g z))
    (hact₁ : ∀ z ∈ points U, f₁ z ∈ points DA₁ → z ∈ points D)
    (hact₂ : ∀ z ∈ points U, f₂ z ∈ points DA₂ → z ∈ points D)
    {μ ν : Measure (Fld U)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (M N : Fld U) (d : ℂ → ℝ)
    (hd : InnerProductSpace.HarmonicOnNhd d (points O))
    (hlim : ∀ x : ℝ, (x:ℂ)∈closure (points Ob) → ∃ r>0,
      ∀ t∈Ioo (x-r) (x+r), Tendsto d (𝓝[H] (t:ℂ)) (𝓝 0))
    (hInt : ∀ j : CoordJ, Integrable (fun z => (points D).indicator (d ∘ g) z * comb U j z))
    (hmean : ∀ j : CoordJ, N (comb U j) - M (comb U j) = ∫ z, (points D).indicator (d ∘ g) z * comb U j z)
    {K : Set ℂ} (hK : IsOpen K) (hKH : K ⊆ H) (ψ : CoordJ → HTest)
    (Cμ Cν : CoordJ → CoordJ → ℝ)
    (hCμ : ∀ i j, Cμ i j = greenCov (points DA₁) (p₁ (comb U i)) (p₁ (comb U j)) + greenCov K (ψ i) (ψ j))
    (hCν : ∀ i j, Cν i j = greenCov (points DA₂) (p₂ (comb U i)) (p₂ (comb U j)) + greenCov K (ψ i) (ψ j))
    (hμ : ∀ (J : Finset CoordJ) (v : J → ℝ),
      (∫ T, cexp (I * ((∑ j : J, v j * T (comb U j) : ℝ) : ℂ)) ∂μ) =
        charGaussian (∑ j : J, v j * N (comb U j)) (∑ i : J, ∑ j : J, v i * v j * Cμ i j))
    (hν : ∀ (J : Finset CoordJ) (v : J → ℝ),
      (∫ T, cexp (I * ((∑ j : J, v j * T (comb U j) : ℝ) : ℂ)) ∂ν) =
        charGaussian (∑ j : J, v j * M (comb U j)) (∑ i : J, ∑ j : J, v i * v j * Cν i j)) : Equivalent μ ν := by
  obtain ⟨q₁,q₂,hα,hβ,hab,hq₁,hq₂,hχA,hχB,hMom⟩ :=
    actual_active_read_pair_of_flat hOH hObO hObc hclO hne hd₁ hi₁ hm₁ hfl₁ hd₂ hi₂ hm₂ hfl₂ hd hlim
  letI := hα
  letI := hβ
  refine ⟨ac_of_record_cut_observations hf₁ hf₂ hfD₁ hfD₂ hE₁ hE₂ hDA₁ hDA₂ hg₁ hg₂ hg hS
    p₁ p₂ hp₁ hp₂ q₁ q₂ hq₁ hq₂ hcomm₁ hcomm₂ hact₁ hact₂ hab.1
    M N d hInt hmean hχA hχB hMom hK hKH ψ Cμ Cν hCμ hCν hμ hν,?_⟩
  let e := fun z => -d z
  have he : InnerProductSpace.HarmonicOnNhd e (points O) := by
    change InnerProductSpace.HarmonicOnNhd (-d) (points O)
    simpa only [neg_one_smul] using hd.const_smul (c := (-1:ℝ))
  have hlim' : ∀ x : ℝ, (x:ℂ)∈closure (points Ob) → ∃ r>0,
      ∀ t∈Ioo (x-r) (x+r), Tendsto e (𝓝[H] (t:ℂ)) (𝓝 0) := by
    intro x hx
    obtain ⟨r,hr,h⟩ := hlim x hx
    exact ⟨r,hr,fun t ht => by simpa only [e,neg_zero] using (h t ht).neg⟩
  have heI (φ : Test U) : (fun z => (points D).indicator (e ∘ g) z * φ z) =
      fun z => -((points D).indicator (d ∘ g) z * φ z) := by
    funext z
    by_cases hz : z∈points D <;> simp [e,hz,indicator_of_mem,indicator_of_notMem]
  have hInt' (j : CoordJ) : Integrable (fun z => (points D).indicator (e ∘ g) z * comb U j z) := by
    rw [heI]; exact (hInt j).neg
  have hmean' (j : CoordJ) : M (comb U j) - N (comb U j) = ∫ z, (points D).indicator (e ∘ g) z * comb U j z := by
    rw [heI,integral_neg,←hmean]; ring
  obtain ⟨q₂',q₁',hα',hβ',hab',hq₂',hq₁',hχB',hχA',hMom'⟩ :=
    actual_active_read_pair_of_flat hOH hObO hObc hclO hne hd₂ hi₂ hm₂ hfl₂ hd₁ hi₁ hm₁ hfl₁ he hlim'
  letI := hα'
  letI := hβ'
  exact ac_of_record_cut_observations hf₂ hf₁ hfD₂ hfD₁ hE₂ hE₁ hDA₂ hDA₁ hg₂ hg₁ hg hS
    p₂ p₁ hp₂ hp₁ q₂' q₁' hq₂' hq₁' hcomm₂ hcomm₁ hact₂ hact₁ hab'.1
    N M e hInt' hmean' hχB' hχA' hMom' hK hKH ψ Cν Cμ hCν hCμ hν hμ

/-- The testwise form follows from the countable observation-coordinate comparison. -/
theorem equivalent_of_record_cut_flat {O U D S Ob V₁ V₂ E₁ E₂ DA₁ DA₂ : Window}
    {f₁ f₂ g₁ g₂ g j₁ j₂ : ℂ → ℂ}
    (hf₁ : IsConformalBijection f₁ U V₁) (hf₂ : IsConformalBijection f₂ U V₂)
    (hfD₁ : IsConformalBijection f₁ D E₁) (hfD₂ : IsConformalBijection f₂ D E₂)
    (hE₁ : E₁ ≤ DA₁) (hE₂ : E₂ ≤ DA₂)
    (hDA₁ : points DA₁ ⊆ H) (hDA₂ : points DA₂ ⊆ H)
    (hg₁ : IsConformalBijection g₁ DA₁ hWin) (hg₂ : IsConformalBijection g₂ DA₂ hWin)
    (hg : IsConformalBijection g D S) (hS : S ≤ Ob)
    (p₁ p₂ : Test U →ₗ[ℝ] HTest)
    (hp₁ : ∀ u φ, against u (p₁ φ) = against (u ∘ f₁) φ)
    (hp₂ : ∀ u φ, against u (p₂ φ) = against (u ∘ f₂) φ)
    (hOH : points O⊆H) (hObO : points Ob⊆points O)
    (hObc : IsCompact (closure (points Ob))) (hclO : closure (points Ob)∩H⊆points O)
    (hne : (points Ob).Nonempty)
    (hd₁ : DifferentiableOn ℂ j₁ (points O)) (hi₁ : InjOn j₁ (points O))
    (hm₁ : MapsTo j₁ (points O) H) (hfl₁ : FlatAt O Ob j₁)
    (hd₂ : DifferentiableOn ℂ j₂ (points O)) (hi₂ : InjOn j₂ (points O))
    (hm₂ : MapsTo j₂ (points O) H) (hfl₂ : FlatAt O Ob j₂)
    (hcomm₁ : ∀ z ∈ points D, g₁ (f₁ z) = j₁ (g z))
    (hcomm₂ : ∀ z ∈ points D, g₂ (f₂ z) = j₂ (g z))
    (hact₁ : ∀ z ∈ points U, f₁ z ∈ points DA₁ → z ∈ points D)
    (hact₂ : ∀ z ∈ points U, f₂ z ∈ points DA₂ → z ∈ points D)
    {μ ν : Measure (Fld U)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (M N : Fld U) (d : ℂ → ℝ)
    (hd : InnerProductSpace.HarmonicOnNhd d (points O))
    (hlim : ∀ x : ℝ, (x:ℂ)∈closure (points Ob) → ∃ r>0,
      ∀ t∈Ioo (x-r) (x+r), Tendsto d (𝓝[H] (t:ℂ)) (𝓝 0))
    (hInt : ∀ φ : Test U, Integrable (fun z => (points D).indicator (d ∘ g) z * φ z))
    (hmean : ∀ φ : Test U, N φ - M φ = ∫ z, (points D).indicator (d ∘ g) z * φ z)
    {K : Set ℂ} (hK : IsOpen K) (hKH : K ⊆ H) (ψ : CoordJ → HTest)
    (Cμ Cν : CoordJ → CoordJ → ℝ)
    (hCμ : ∀ i j, Cμ i j = greenCov (points DA₁) (p₁ (comb U i)) (p₁ (comb U j)) + greenCov K (ψ i) (ψ j))
    (hCν : ∀ i j, Cν i j = greenCov (points DA₂) (p₂ (comb U i)) (p₂ (comb U j)) + greenCov K (ψ i) (ψ j))
    (hμ : ∀ (J : Finset CoordJ) (v : J → ℝ),
      (∫ T, cexp (I * ((∑ j : J, v j * T (comb U j) : ℝ) : ℂ)) ∂μ) =
        charGaussian (∑ j : J, v j * N (comb U j)) (∑ i : J, ∑ j : J, v i * v j * Cμ i j))
    (hν : ∀ (J : Finset CoordJ) (v : J → ℝ),
      (∫ T, cexp (I * ((∑ j : J, v j * T (comb U j) : ℝ) : ℂ)) ∂ν) =
        charGaussian (∑ j : J, v j * M (comb U j)) (∑ i : J, ∑ j : J, v i * v j * Cν i j)) : Equivalent μ ν := by
  exact equivalent_of_record_cut_flat_observations hf₁ hf₂ hfD₁ hfD₂ hE₁ hE₂ hDA₁ hDA₂ hg₁ hg₂ hg hS
    p₁ p₂ hp₁ hp₂ hOH hObO hObc hclO hne hd₁ hi₁ hm₁ hfl₁ hd₂ hi₂ hm₂ hfl₂ hcomm₁ hcomm₂ hact₁ hact₂
    M N d hd hlim (fun j => hInt (comb U j)) (fun j => hmean (comb U j)) hK hKH ψ Cμ Cν hCμ hCν hμ hν

end IGBlueprint.Lib.N4_1
