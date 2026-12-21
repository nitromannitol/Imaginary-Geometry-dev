import IGBlueprint.Lib.N4_1PairFieldCutLinear
import IGBlueprint.Lib.N4_1NoiseCutTransport
import IGBlueprint.Lib.N4_1PairFieldActiveLimit

/-! Exact active variance limits and Cauchy bounds for common linear
cutoff readings, in the original full launch component. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
namespace IGBlueprint.Lib.N4_1
open InteractingSLE.LocalSets InteractingSLE.LocalExt QuantumZipper.Thm11Asm

theorem active_cut_variance_limits {U V D E DA S Ob : Window} {fA gA g fI : ℂ → ℂ}
    (hFA : IsConformalBijection fA D E) (hFV : IsConformalBijection fA U V)
    (hED : E ≤ DA) (hDAH : points DA ⊆ H)
    (hGA : IsConformalBijection gA DA hWin) (hG : IsConformalBijection g D S) (hS : S ≤ Ob)
    (pA : Test U →ₗ[ℝ] HTest) (hAread : ∀ u φ, against u (pA φ) = against (u ∘ fA) φ)
    (pI : Test Ob → HTest) (hIread : ∀ u φ, against u (pI φ) = against (u ∘ fI) φ)
    (hcomm : ∀ z ∈ points D, gA (fA z) = fI (g z))
    (χ : ℕ → Test D) (h01 : ∀ n z, χ n z ∈ Icc 0 1)
    (hlim : ∀ z ∈ points U, fA z ∈ points DA → ∀ᶠ n in atTop, χ n z = 1) :
    let r := activeCutRead (U := U) hG hS ∘ χ
    let v := fun φ : Test Ob => greenCov H (pI φ) (pI φ)
    (∀ φ, Tendsto (fun n => v (r n φ)) atTop (𝓝 (greenCov (points DA) (pA φ) (pA φ)))) ∧
    (∀ φ, ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ n ≥ K, ∀ k ≥ K, v (r n φ-r k φ) ≤ ε^2) := by
  let r := activeCutRead (U := U) hG hS ∘ χ
  let v := fun φ : Test Ob => greenCov H (pI φ) (pI φ)
  have hv (φ : Test U) (n : ℕ) :
      v (r n φ) = greenCov (points DA) (pA (activeCut (χ n) φ)) (pA (activeCut (χ n) φ)) := by
    change greenCov H (pI (activeCutRead hG hS (χ n) φ)) (pI (activeCutRead hG hS (χ n) φ)) = _
    rw [activeCutRead_eq]
    exact (active_cut_covariance hFA hED hGA hG hS pA hAread pI hIread hcomm
      (activeCut (χ n) φ) (activeCut_support (χ n) φ)).symm
  have hconv (φ : Test U) : Tendsto (fun n => covVec (points DA) (pA (activeCut (χ n) φ))) atTop
      (𝓝 (covVec (points DA) (pA φ))) :=
    active_pushed_cut_tendsto hFV DA.isOpen hDAH pA hAread φ (fun _ _ => rfl) h01 hlim
  refine ⟨fun φ => ?_,fun φ ε hε => ?_⟩
  · change Tendsto (fun n => v (r n φ)) atTop (𝓝 (greenCov (points DA) (pA φ) (pA φ)))
    simp_rw [hv]
    unfold greenCov
    simp_rw [zeroGFFTestCov_self_eq_norm_sq (U := points DA) DA.isOpen hDAH]
    exact ((hconv φ).norm).pow 2
  · obtain ⟨K,hK⟩ := Metric.tendsto_atTop.1 (hconv φ) (ε/2) (by positivity)
    refine ⟨K,fun n hn k hk => ?_⟩
    let ξ := activeCut (χ n) φ - activeCut (χ k) φ
    have hs : tsupport (ξ : ℂ → ℝ) ⊆ points D :=
      (tsupport_sub _ _).trans (union_subset (activeCut_support (χ n) φ) (activeCut_support (χ k) φ))
    have hread : r n φ-r k φ = common_active_test hG hS ξ hs := by
      change (N2_3R.incl S Ob) (confPushTest hG (activeCutTo (χ n) φ)) -
        (N2_3R.incl S Ob) (confPushTest hG (activeCutTo (χ k) φ)) = _
      unfold common_active_test
      rw [N2_3R.asTest_eq hS,← map_sub,← map_sub]
      congr 1
    change v (r n φ-r k φ) ≤ ε^2
    rw [hread]
    change greenCov H (pI (common_active_test hG hS ξ hs)) (pI (common_active_test hG hS ξ hs)) ≤ _
    rw [← active_cut_covariance hFA hED hGA hG hS pA hAread pI hIread hcomm ξ hs]
    unfold greenCov
    rw [zeroGFFTestCov_self_eq_norm_sq (U := points DA) DA.isOpen hDAH]
    unfold ξ
    rw [map_sub,covVec_sub (V := points DA) DA.isOpen hDAH]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    rw [← dist_eq_norm]
    exact le_of_lt ((dist_triangle _ (covVec (points DA) (pA φ)) _).trans_lt
      (by rw [dist_comm (covVec (points DA) (pA φ))]; linarith [hK n hn,hK k hk]))

end IGBlueprint.Lib.N4_1
