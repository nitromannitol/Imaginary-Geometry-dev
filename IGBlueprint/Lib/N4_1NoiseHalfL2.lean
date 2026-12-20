import IGBlueprint.Lib.N4_1NoiseCutoff
import QuantumZipper.Proofs.GFF.K3.BubbleCutoff

/-! A uniform local Dirichlet L² bound on every surviving subdomain of
H, by the actual vertical Poincaré inequality. Holes and a trace of
positive area cause no difficulty. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory Set Filter Topology Metric QuantumZipper QuantumZipper.K3
namespace IGBlueprint.Lib.N4_1
open InteractingSLE.LocalSets

/-- A compact observation has one local L² bound for all its surviving
open subdomains. -/
theorem exists_halfplane_local_L2 (K : Set ℂ) (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ D : Set ℂ, D ⊆ H → ∀ f ∈ zeroSpace D,
      ∫ z in K ∩ D, f z ^ 2 ≤ C * dirichletEnergyOn D f := by
  obtain ⟨R,hR,hKR⟩ := hK.isBounded.subset_ball_lt 0 (0 : ℂ)
  refine ⟨4*Real.pi*R^2,by positivity,fun D hDH f hf => ?_⟩
  have hzero : ∀ z : ℂ, z.im ≤ 0 → f z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h => not_lt_of_ge hz (hDH (hf.2.2 h))
  have hint : Integrable (fun z => f z ^ 2) := (hf.1.continuous.pow 2).integrable_of_hasCompactSupport
    (show HasCompactSupport (fun z => f z ^ 2) from by
      simp only [pow_two]
      change HasCompactSupport (f*f)
      exact hf.2.1.mul_left)
  have hsub : K ∩ D ⊆ ball (0 : ℂ) R := inter_subset_left.trans hKR
  have hle : (∫ z in K ∩ D, f z ^ 2) ≤ ∫ z in ball (0 : ℂ) R, f z ^ 2 :=
    setIntegral_mono_set (μ := volume) (f := fun z => f z^2) hint.integrableOn
      (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ hsub)
  have hball := integral_sq_ball_le (hf.1.of_le (by simp)) hf.2.1 hzero 0 hR
  refine hle.trans (hball.trans_eq ?_)
  rw [energy_eq_of_tsupport_subset hf.2.2]
  simp only [Complex.zero_im, abs_zero, zero_add]
  field_simp [Real.pi_ne_zero]
  ring

/-- The actual half-plane Green variance of a dominated smooth discrepancy
vanishes as soon as it vanishes pointwise on the surviving subdomain. -/
theorem greenCov_halfplane_cutoff_limit {D K : Set ℂ} (hD : IsOpen D) (hDH : D ⊆ H)
    (hK : IsCompact K) {L : ℝ} {φ : ℕ → HTest}
    (hφ : ∀ n, tsupport (φ n : ℂ → ℝ) ⊆ K)
    (hb : ∀ n z, z ∈ K ∩ D → |φ n z| ≤ L)
    (hlim : ∀ z ∈ K ∩ D, Tendsto (fun n => φ n z) atTop (𝓝 0)) :
    Tendsto (fun n => greenCov D (φ n) (φ n)) atTop (𝓝 0) := by
  obtain ⟨C,hC,hL2⟩ := exists_halfplane_local_L2 K hK
  exact greenCov_cutoff_limit hD hDH hK hC (hL2 D hDH) hφ hb hlim

end IGBlueprint.Lib.N4_1
