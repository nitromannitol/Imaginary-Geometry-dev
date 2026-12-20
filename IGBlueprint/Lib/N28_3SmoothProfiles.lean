import IGBlueprint.Lib.N28_3ProfileSobolev

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff SchwartzMap ENNReal
open InteractingSLE.Sobolev

namespace IGBlueprint.Lib.N28_3

/-- A smooth family of profiles, in one compact parameter set and with
one compact spatial support, has a uniform positive H² bound. The
uniformity follows from the full derivatives on the compact product. -/
theorem sobolevSq_two_bounded_of_smooth_family (F : ℝ × ℂ → ℝ) (hF : ContDiff ℝ ∞ F)
    {I : Set ℝ} (hI : IsCompact I) {K : Set ℂ} (hK : IsCompact K)
    (hS : ∀ t ∈ I, Function.support (fun z => F (t,z)) ⊆ K)
    (τ : ℕ → ℝ) (hτ : ∀ n, τ n ∈ I) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ n, sobolevSq 2 (fun z => F (τ n,z)) ≤ B := by
  let ψ := fun n z => F (τ n,z)
  have hs (n : ℕ) : ContDiff ℝ ∞ (ψ n) := hF.comp (contDiff_const.prodMk contDiff_id)
  have hsupport (n : ℕ) : tsupport (ψ n) ⊆ K := closure_minimal (hS _ (hτ n)) hK.isClosed
  have hc (n : ℕ) : HasCompactSupport (ψ n) := hK.of_isClosed_subset isClosed_closure (hsupport n)
  refine sobolevSq_two_bounded_of_uniform_schwartz ψ hs hc ?_
  intro k i
  let G := Complex.ofRealCLM ∘ F
  have hG : ContDiff ℝ ∞ G := Complex.ofRealCLM.contDiff.comp hF
  obtain ⟨R,hR⟩ := hK.isBounded.exists_norm_le
  have hcont : Continuous (fun z : ℝ × ℂ => iteratedFDeriv ℝ i G z) :=
    hG.continuous_iteratedFDeriv (by exact_mod_cast le_top)
  obtain ⟨M,hM⟩ := ((hI.prod hK).image hcont).isBounded.exists_norm_le
  let A := max R 1
  let D := max M 0
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hD : 0 ≤ D := le_max_right _ _
  refine ⟨A^k*D,by positivity,fun n => ?_⟩
  let S := schwartzCplx (hs n) (hc n)
  refine SchwartzMap.seminorm_le_bound ℝ k i S (by positivity) fun z => ?_
  change ‖z‖^k * ‖iteratedFDeriv ℝ i (fun w => G (τ n,w)) z‖ ≤ A^k*D
  by_cases hz : z ∈ K
  · have hR' : ‖z‖ ≤ A := (hR z hz).trans (le_max_left _ _)
    let J := ContinuousLinearMap.inr ℝ ℝ ℂ
    have hshift : ContDiff ℝ ∞ (fun x : ℝ × ℂ => G (x+(τ n,0))) :=
      hG.comp (contDiff_id.add contDiff_const)
    have he : (fun w => G (τ n,w)) = (fun x : ℝ × ℂ => G (x+(τ n,0))) ∘ J := by
      funext w
      simp [J]
    have hderiv : iteratedFDeriv ℝ i (fun w => G (τ n,w)) z =
        (iteratedFDeriv ℝ i G (τ n,z)).compContinuousLinearMap (fun _ => J) := by
      rw [he,J.iteratedFDeriv_comp_right hshift z (by exact_mod_cast le_top),iteratedFDeriv_comp_add_right]
      simp [J]
    rw [hderiv]
    have hnorm := (iteratedFDeriv ℝ i G (τ n,z)).norm_compContinuousLinearMap_le (fun _ => J)
    have hJ : ‖J‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one ℝ ℝ ℂ
    have hm : ‖iteratedFDeriv ℝ i G (τ n,z)‖ ≤ D :=
      (hM _ (mem_image_of_mem _ ⟨hτ n,hz⟩)).trans (le_max_left _ _)
    have hprod : (∏ _ : Fin i, ‖J‖) ≤ 1 := by
      rw [Finset.prod_const,Finset.card_fin]
      exact pow_le_one₀ (norm_nonneg _) hJ
    have hb : ‖(iteratedFDeriv ℝ i G (τ n,z)).compContinuousLinearMap (fun _ => J)‖ ≤ D := by
      calc _ ≤ ‖iteratedFDeriv ℝ i G (τ n,z)‖ * (∏ _ : Fin i, ‖J‖) := hnorm
        _ ≤ D*1 := mul_le_mul hm hprod (by positivity) hD
        _ = D := mul_one _
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hR' _) hb (by positivity) (by positivity)
  · have hsup : tsupport (fun w => G (τ n,w)) ⊆ K := by
      refine closure_minimal ?_ hK.isClosed
      intro w hw
      apply hS _ (hτ n)
      intro he
      apply hw
      simp [G,he,Function.comp_def]
    have he : iteratedFDeriv ℝ i (fun w => G (τ n,w)) z = 0 := by
      by_contra hn
      exact hz (hsup (support_iteratedFDeriv_subset i hn))
    rw [he,norm_zero,mul_zero]
    positivity

end IGBlueprint.Lib.N28_3
