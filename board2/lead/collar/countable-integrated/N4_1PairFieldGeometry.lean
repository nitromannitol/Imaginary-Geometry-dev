import IGBlueprint.Lib.N4_1PairFieldCutVariance
import IGBlueprint.Lib.N4_1AmbientMeanCut

/-! Assemble the fixed-record field comparison with actual full active
Green covariance, common sealed covariance and the active mean profile. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Complex LQGMetric
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
namespace IGBlueprint.Lib.N4_1

/-- A full ambient launch covariance splits into its original active
component and the common initial sealed Green covariance. -/
theorem common_record_covariance {U V DA : Window} {f : ℂ → ℂ}
    (hf : IsConformalBijection f U V) (hUH : U ≤ hWin)
    (hDAH : points DA ⊆ H) {D E : Set ℂ} (hD : IsOpen D) (hE : IsOpen E)
    (hDU : D ⊆ points U) (hEH : E ⊆ H) (hDE : f '' D = E) (hdis : Disjoint (points DA) E)
    (p : Test U → HTest) (hread : ∀ u φ, against u (p φ) = against (u ∘ f) φ)
    (φ ψ : Test U) :
    greenCov (points DA ∪ E) (p φ) (p ψ) =
      greenCov (points DA) (p φ) (p ψ) + greenCov D (N2_3R.incl U hWin φ) (N2_3R.incl U hWin ψ) := by
  rw [greenCov_split_ambient (D := points DA) DA.isOpen hE hdis hDAH hEH (p φ) (p ψ),greenCov_launch_sealed hf p hread hDU hD hE hDE φ ψ]
  have e (ξ : Test U) : (N2_3R.incl U hWin ξ : ℂ → ℝ) = ξ := by
    funext z
    simp [N2_3R.incl,TestFunction.monoCLM_apply,hUH]
  rw [e φ,e ψ]

/-- Common active test cut geometry and the actual conditional Gaussian
characters give absolute continuity of the full ambient conditional fields. -/
theorem observation_profile_mean {U : Window} (M N : Fld U) (d : ℂ → ℝ)
    (hInt : ∀ j : CoordJ, Integrable (fun z => d z*comb U j z))
    (hmean : ∀ j : CoordJ, N (comb U j)-M (comb U j)=∫ z,d z*comb U j z)
    (J : Finset CoordJ) (u : CoordJ → ℝ) :
    Integrable (fun z => d z*observationTest U J u z) ∧
      N (observationTest U J u)-M (observationTest U J u)=∫ z,d z*observationTest U J u z := by
  have he (z : ℂ) : d z*observationTest U J u z=∑ j ∈ J,u j*(d z*comb U j z) := by
    unfold observationTest
    induction J using Finset.induction_on with
    | empty => simp
    | @insert j J hj ih =>
      rw [Finset.sum_insert hj,Finset.sum_insert hj,TestFunction.coe_add,Pi.add_apply,
        TestFunction.coe_smul,Pi.smul_apply,smul_eq_mul,mul_add,ih]
      ring
  have he' : (fun z => d z*observationTest U J u z)=
      (fun z => ∑ j ∈ J, u j*(d z*comb U j z)) := funext he
  refine ⟨he'.symm ▸ integrable_finset_sum _ (fun j _ => (hInt j).const_mul _),?_⟩
  rw [he',integral_finset_sum _ (fun j _ => (hInt j).const_mul _)]
  simp_rw [integral_const_mul,←hmean]
  simp only [observationTest,map_sum,map_smul,smul_eq_mul,mul_sub,Finset.sum_sub_distrib]

theorem ac_of_record_cut_observations {U D S Ob V₁ V₂ E₁ E₂ DA₁ DA₂ : Window}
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
    (q₁ q₂ : Test Ob → HTest)
    (hq₁ : ∀ u φ, against u (q₁ φ) = against (u ∘ j₁) φ)
    (hq₂ : ∀ u φ, against u (q₂ φ) = against (u ∘ j₂) φ)
    (hcomm₁ : ∀ z ∈ points D, g₁ (f₁ z) = j₁ (g z))
    (hcomm₂ : ∀ z ∈ points D, g₂ (f₂ z) = j₂ (g z))
    (hact₁ : ∀ z ∈ points U, f₁ z ∈ points DA₁ → z ∈ points D)
    (hact₂ : ∀ z ∈ points U, f₂ z ∈ points DA₂ → z ∈ points D)
    {μ ν : Measure (Fld U)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α β : Measure (Fld Ob)} [IsProbabilityMeasure α] [IsProbabilityMeasure β] (hab : α ≪ β)
    (M N : Fld U) (d : ℂ → ℝ)
    (hInt : ∀ j : CoordJ, Integrable (fun z => (points D).indicator (d ∘ g) z * comb U j z))
    (hmean : ∀ j : CoordJ, N (comb U j) - M (comb U j) = ∫ z, (points D).indicator (d ∘ g) z * comb U j z)
    (hχA : ∀ φ, ∫ T, cis (T φ) ∂α = charGaussian (against d φ) (greenCov H (q₁ φ) (q₁ φ)))
    (hχB : ∀ φ, ∫ T, cis (T φ) ∂β = charGaussian 0 (greenCov H (q₂ φ) (q₂ φ)))
    (hMom : ∀ φ, MemLp (fun T => T φ) 2 β ∧ (∫ T, (T φ)^2 ∂β) = greenCov H (q₂ φ) (q₂ φ))
    {K : Set ℂ} (hK : IsOpen K) (hKH : K ⊆ H) (ψ : CoordJ → HTest)
    (Cμ Cν : CoordJ → CoordJ → ℝ)
    (hCμ : ∀ i j, Cμ i j = greenCov (points DA₁) (p₁ (comb U i)) (p₁ (comb U j)) + greenCov K (ψ i) (ψ j))
    (hCν : ∀ i j, Cν i j = greenCov (points DA₂) (p₂ (comb U i)) (p₂ (comb U j)) + greenCov K (ψ i) (ψ j))
    (hμ : ∀ (J : Finset CoordJ) (v : J → ℝ),
      (∫ T, cexp (I * ((∑ j : J, v j * T (comb U j) : ℝ) : ℂ)) ∂μ) =
        charGaussian (∑ j : J, v j * N (comb U j)) (∑ i : J, ∑ j : J, v i * v j * Cμ i j))
    (hν : ∀ (J : Finset CoordJ) (v : J → ℝ),
      (∫ T, cexp (I * ((∑ j : J, v j * T (comb U j) : ℝ) : ℂ)) ∂ν) =
        charGaussian (∑ j : J, v j * M (comb U j)) (∑ i : J, ∑ j : J, v i * v j * Cν i j)) : μ ≪ ν := by
  obtain ⟨χ,h01,hlim⟩ := exists_active_cutoffs D
  let r := activeCutRead (U := U) hg hS ∘ χ
  let v₁ := fun φ : Test Ob => greenCov H (q₁ φ) (q₁ φ)
  let v₂ := fun φ : Test Ob => greenCov H (q₂ φ) (q₂ φ)
  let A₁ := fun i j => greenCov (points DA₁) (p₁ (comb U i)) (p₁ (comb U j))
  let A₂ := fun i j => greenCov (points DA₂) (p₂ (comb U i)) (p₂ (comb U j))
  have h₁ := active_cut_variance_limits hfD₁ hf₁ hE₁ hDA₁ hg₁ hg hS p₁ hp₁ q₁ hq₁ hcomm₁ χ h01
    (fun z hz ha => hlim z (hact₁ z hz ha))
  have h₂ := active_cut_variance_limits hfD₂ hf₂ hE₂ hDA₂ hg₂ hg hS p₂ hp₂ q₂ hq₂ hcomm₂ χ h01
    (fun z hz ha => hlim z (hact₂ z hz ha))
  refine ac_of_record_active_observations hab M N hK hKH ψ Cμ Cν A₁ A₂ hCμ hCν hμ hν
    r (fun φ => against d φ) v₁ v₂ hχA hχB hMom (fun J u => ?_) (fun J u => ?_) (fun J u => ?_) h₂.2
  · let φ := observationTest U J u
    obtain ⟨hφI,hφM⟩ := observation_profile_mean M N ((points D).indicator (d ∘ g)) hInt hmean J u
    have hm := active_mean_cut_limit hg hS M N d φ (fun n => activeCut_support (χ n) φ)
      (fun n => (χ n).continuous.measurable) h01 (fun _ _ => rfl) hlim hφI hφM
    refine hm.congr fun n => ?_
    change against d (common_active_test hg hS (activeCut (χ n) φ) (activeCut_support (χ n) φ)) =
      against d (activeCutRead hg hS (χ n) φ)
    rw [activeCutRead_eq]
  · have h := h₁.1 (observationTest U J u)
    change Tendsto (fun n => v₁ (r n (observationTest U J u))) atTop
      (𝓝 (greenCov (points DA₁) (p₁ (observationTest U J u)) (p₁ (observationTest U J u)))) at h
    unfold observationTest at h
    simp only [map_sum,map_smul] at h
    rw [greenCov_ambient_sum (D := points DA₁) DA₁.isOpen hDA₁] at h
    simpa only [observationTest,map_sum,map_smul,A₁] using h
  · have h := h₂.1 (observationTest U J u)
    change Tendsto (fun n => v₂ (r n (observationTest U J u))) atTop
      (𝓝 (greenCov (points DA₂) (p₂ (observationTest U J u)) (p₂ (observationTest U J u)))) at h
    unfold observationTest at h
    simp only [map_sum,map_smul] at h
    rw [greenCov_ambient_sum (D := points DA₂) DA₂.isOpen hDA₂] at h
    simpa only [observationTest,map_sum,map_smul,A₂] using h

/-- The testwise form follows from the countable observation-coordinate comparison. -/
theorem ac_of_record_cut_geometry {U D S Ob V₁ V₂ E₁ E₂ DA₁ DA₂ : Window}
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
    (q₁ q₂ : Test Ob → HTest)
    (hq₁ : ∀ u φ, against u (q₁ φ) = against (u ∘ j₁) φ)
    (hq₂ : ∀ u φ, against u (q₂ φ) = against (u ∘ j₂) φ)
    (hcomm₁ : ∀ z ∈ points D, g₁ (f₁ z) = j₁ (g z))
    (hcomm₂ : ∀ z ∈ points D, g₂ (f₂ z) = j₂ (g z))
    (hact₁ : ∀ z ∈ points U, f₁ z ∈ points DA₁ → z ∈ points D)
    (hact₂ : ∀ z ∈ points U, f₂ z ∈ points DA₂ → z ∈ points D)
    {μ ν : Measure (Fld U)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α β : Measure (Fld Ob)} [IsProbabilityMeasure α] [IsProbabilityMeasure β] (hab : α ≪ β)
    (M N : Fld U) (d : ℂ → ℝ)
    (hInt : ∀ φ : Test U, Integrable (fun z => (points D).indicator (d ∘ g) z * φ z))
    (hmean : ∀ φ : Test U, N φ - M φ = ∫ z, (points D).indicator (d ∘ g) z * φ z)
    (hχA : ∀ φ, ∫ T, cis (T φ) ∂α = charGaussian (against d φ) (greenCov H (q₁ φ) (q₁ φ)))
    (hχB : ∀ φ, ∫ T, cis (T φ) ∂β = charGaussian 0 (greenCov H (q₂ φ) (q₂ φ)))
    (hMom : ∀ φ, MemLp (fun T => T φ) 2 β ∧ (∫ T, (T φ)^2 ∂β) = greenCov H (q₂ φ) (q₂ φ))
    {K : Set ℂ} (hK : IsOpen K) (hKH : K ⊆ H) (ψ : CoordJ → HTest)
    (Cμ Cν : CoordJ → CoordJ → ℝ)
    (hCμ : ∀ i j, Cμ i j = greenCov (points DA₁) (p₁ (comb U i)) (p₁ (comb U j)) + greenCov K (ψ i) (ψ j))
    (hCν : ∀ i j, Cν i j = greenCov (points DA₂) (p₂ (comb U i)) (p₂ (comb U j)) + greenCov K (ψ i) (ψ j))
    (hμ : ∀ (J : Finset CoordJ) (v : J → ℝ),
      (∫ T, cexp (I * ((∑ j : J, v j * T (comb U j) : ℝ) : ℂ)) ∂μ) =
        charGaussian (∑ j : J, v j * N (comb U j)) (∑ i : J, ∑ j : J, v i * v j * Cμ i j))
    (hν : ∀ (J : Finset CoordJ) (v : J → ℝ),
      (∫ T, cexp (I * ((∑ j : J, v j * T (comb U j) : ℝ) : ℂ)) ∂ν) =
        charGaussian (∑ j : J, v j * M (comb U j)) (∑ i : J, ∑ j : J, v i * v j * Cν i j)) : μ ≪ ν := by
  exact ac_of_record_cut_observations hf₁ hf₂ hfD₁ hfD₂ hE₁ hE₂ hDA₁ hDA₂ hg₁ hg₂ hg hS
    p₁ p₂ hp₁ hp₂ q₁ q₂ hq₁ hq₂ hcomm₁ hcomm₂ hact₁ hact₂ hab M N d
    (fun j => hInt (comb U j)) (fun j => hmean (comb U j)) hχA hχB hMom hK hKH ψ Cμ Cν hCμ hCν hμ hν

end IGBlueprint.Lib.N4_1
