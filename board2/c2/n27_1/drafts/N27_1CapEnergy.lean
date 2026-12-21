import IGBlueprint.Lib.N27_1CapTV
import IGBlueprint.Lib.N25_2Dual

/-! Node 27.1 (board draft, igc-c2): combining the two Cameron–Martin shifts of a cap.

`exists_cut_seq` leaves the cap field as a regular shift `f m` plus a constant `gh m z`. The
constant is the shift `gh m z • φ` for one fixed cutoff `φ ∈ zsSub W` equal to `1` near the cap
(`const_shift_smul`). The energy is subadditive up to a factor 2 (`energy_add_le`) and quadratic
under scaling (Lib `N25_2.energy_smul`). So the combined shift `f m + gh m z • φ` has energy
tending to 0 as soon as `gh m z → 0` (`tendsto_energy_combined`), and the TV bound
`eventually_half_le_of_shift` applies to the full cap correction. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace CapEnergy

theorem contDiff_one_of_mem {U : Set ℂ} {f : ℂ → ℝ} (hf : f ∈ QuantumZipper.zeroSpace U) :
    ContDiff ℝ 1 f :=
  hf.1.of_le (by exact_mod_cast le_top)

/-- **Energy is subadditive up to a factor 2.** -/
theorem energy_add_le {U D : Set ℂ} {f g : ℂ → ℝ} (hf : f ∈ QuantumZipper.zeroSpace U)
    (hg : g ∈ QuantumZipper.zeroSpace U) :
    QuantumZipper.dirichletEnergyOn D (f + g) ≤
      2 * (QuantumZipper.dirichletEnergyOn D f + QuantumZipper.dirichletEnergyOn D g) := by
  have hf1 := contDiff_one_of_mem hf
  have hg1 := contDiff_one_of_mem hg
  have hfi := (N25_2.integrable_norm_fderiv_sq hf1 hf.2.1).integrableOn (s := D)
  have hgi := (N25_2.integrable_norm_fderiv_sq hg1 hg.2.1).integrableOn (s := D)
  have hpt : ∀ x, ‖fderiv ℝ (f + g) x‖ ^ 2 ≤
      2 * ‖fderiv ℝ f x‖ ^ 2 + 2 * ‖fderiv ℝ g x‖ ^ 2 := fun x => by
    rw [fderiv_add ((hf1.differentiable one_ne_zero) x) ((hg1.differentiable one_ne_zero) x)]
    have h1 := norm_add_le (fderiv ℝ f x) (fderiv ℝ g x)
    have h2 := norm_nonneg (fderiv ℝ f x + fderiv ℝ g x)
    nlinarith [sq_nonneg (‖fderiv ℝ f x‖ - ‖fderiv ℝ g x‖), norm_nonneg (fderiv ℝ f x),
      norm_nonneg (fderiv ℝ g x)]
  have hint : ∫ z in D, ‖fderiv ℝ (f + g) z‖ ^ 2 ≤
      ∫ z in D, (2 * ‖fderiv ℝ f z‖ ^ 2 + 2 * ‖fderiv ℝ g z‖ ^ 2) :=
    integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
      ((hfi.const_mul 2).add (hgi.const_mul 2)) (Eventually.of_forall hpt)
  rw [integral_add (hfi.const_mul 2) (hgi.const_mul 2), integral_const_mul,
    integral_const_mul] at hint
  unfold QuantumZipper.dirichletEnergyOn
  have hπ : 0 ≤ (2 * Real.pi)⁻¹ := inv_nonneg.2 (by positivity)
  calc (2 * Real.pi)⁻¹ * ∫ z in D, ‖fderiv ℝ (f + g) z‖ ^ 2
      ≤ (2 * Real.pi)⁻¹ * (2 * (∫ z in D, ‖fderiv ℝ f z‖ ^ 2) +
          2 * ∫ z in D, ‖fderiv ℝ g z‖ ^ 2) := mul_le_mul_of_nonneg_left hint hπ
    _ = _ := by ring

/-- **The combined cap shift has energy tending to 0.** -/
theorem tendsto_energy_combined {W : Set ℂ} {D : Set ℂ}
    (f : ℕ → LQGMetric.MarkovZB.zsSub W) (φ : LQGMetric.MarkovZB.zsSub W) {c : ℕ → ℝ}
    (hf : Tendsto (fun m => QuantumZipper.dirichletEnergyOn D (f m : ℂ → ℝ)) atTop (𝓝 0))
    (hc : Tendsto c atTop (𝓝 0)) :
    Tendsto (fun m => QuantumZipper.dirichletEnergyOn D ((f m : ℂ → ℝ) + c m • (φ : ℂ → ℝ)))
      atTop (𝓝 0) := by
  have hφ1 : ContDiff ℝ 1 (φ : ℂ → ℝ) := contDiff_one_of_mem (U := W) φ.2
  have hbound (m : ℕ) :
      QuantumZipper.dirichletEnergyOn D ((f m : ℂ → ℝ) + c m • (φ : ℂ → ℝ)) ≤
        2 * (QuantumZipper.dirichletEnergyOn D (f m : ℂ → ℝ) +
          c m ^ 2 * QuantumZipper.dirichletEnergyOn D (φ : ℂ → ℝ)) := by
    rw [← N25_2.energy_smul hφ1 (c m)]
    exact energy_add_le (U := W) (f m).2 ((LQGMetric.MarkovZB.zsSub W).smul_mem (c m) φ.2)
  have hlim : Tendsto (fun m => 2 * (QuantumZipper.dirichletEnergyOn D (f m : ℂ → ℝ) +
      c m ^ 2 * QuantumZipper.dirichletEnergyOn D (φ : ℂ → ℝ))) atTop
      (𝓝 (2 * (0 + 0 ^ 2 * QuantumZipper.dirichletEnergyOn D (φ : ℂ → ℝ)))) :=
    (hf.add ((hc.pow 2).mul_const _)).const_mul 2
  rw [zero_pow two_ne_zero, zero_mul, add_zero, mul_zero] at hlim
  exact squeeze_zero (fun m => dirichletEnergyOn_nonneg D _) hbound hlim

/-- The combined shift as an element of `zsSub W`. -/
theorem combined_mem {W : Set ℂ} (f φ : LQGMetric.MarkovZB.zsSub W) (c : ℝ) :
    (f : ℂ → ℝ) + c • (φ : ℂ → ℝ) ∈ LQGMetric.MarkovZB.zsSub W :=
  (LQGMetric.MarkovZB.zsSub W).add_mem f.2 ((LQGMetric.MarkovZB.zsSub W).smul_mem c φ.2)

end CapEnergy

end IGBlueprint.Lib.N27_1
