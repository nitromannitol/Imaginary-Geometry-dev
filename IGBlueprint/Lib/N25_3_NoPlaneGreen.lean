import IGBlueprint.Lib.N25_2Pin
import LQGMetric.Field.MarkovGermVer3A
import LQGMetric.Field.ZeroBoundaryLaw
import QuantumZipper.Proofs.GFF.K3.DualNorm
import QuantumZipper.Proofs.GFF.K3.MixedM7D2

/-! 25.3: the plane has no zero-boundary Green function. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open TopologicalSpace
namespace IGBlueprint.Lib.N25_3

open LQGMetric LQGMetric.MarkovGermVer QuantumZipper QuantumZipper.K3
open scoped RealInnerProductSpace

set_option maxHeartbeats 800000 in
theorem NoPlaneGreen : ¬ LQGMetric.ZBAdmissible (⊤ : Window) := by
  intro hadm
  obtain ⟨φ, hφ⟩ : ∃ φ : TestOn (⊤ : Window), IGBlueprint.mass φ = 1 :=
    ⟨IGBlueprint.unitTest ⊤, N25_2Pin.mass_unitTest ⟨0, trivial⟩⟩
  have hK : IsCompact (tsupport (φ : ℂ → ℝ)) := φ.hasCompactSupport
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  set n₀ := ⌈R⌉₊ with hn₀
  set lam : ℕ → ℂ → ℝ := fun n => logInf ((n : ℝ) + 4) (((n : ℝ) + 4) ^ 2) with hlamdef
  have hr4 : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 4 := fun n => by positivity
  have h2r : ∀ n : ℕ, 2 * ((n : ℝ) + 4) < ((n : ℝ) + 4) ^ 2 := fun n => by
    have : (4 : ℝ) ≤ (n : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith
  have hlam : ∀ n, lam n ∈ zeroSpace ((⊤ : Opens ℂ) : Set ℂ) := fun n =>
    logInf_mem_zeroSpace (hr4 n) (h2r n)
  have hpos : ∃ g ∈ zeroSpace ((⊤ : Opens ℂ) : Set ℂ),
      0 < dirichletEnergyOn ((⊤ : Opens ℂ) : Set ℂ) g :=
    exists_pos_energy_zeroSpace_m7d isOpen_univ univ_nonempty
  have hpair : ∀ n, n₀ ≤ n →
      ⟪zbRiesz (⊤ : Opens ℂ) φ, gradFeat ((⊤ : Opens ℂ) : Set ℂ) (lam n)⟫ = 1 := by
    intro n hn
    rw [inner_zbRiesz_gradFeat hadm hpos φ (hlam n), ← hφ]
    unfold IGBlueprint.mass
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : φ x = 0
    · simp [hx]
    · have h1 : ‖x‖ ≤ (n₀ : ℝ) := (hR x (subset_tsupport _ hx)).trans (Nat.le_ceil R)
      have h2 : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
      have h3 : lam n x = 1 :=
        logInf_eq_one (hr4 n) (h2r n) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      simp [h3]
  have hsq : ∀ n, ‖gradFeat ((⊤ : Opens ℂ) : Set ℂ) (lam n)‖ ^ 2 ≤
      logCutoffConst ^ 2 * (Real.log (((n : ℝ) + 4) / 2))⁻¹ := by
    intro n
    have hc : ContDiff ℝ 1 (lam n) := (hlam n).1.of_le (by exact_mod_cast le_top)
    have hcs : HasCompactSupport fun z => ‖fderiv ℝ (lam n) z‖ ^ 2 :=
      HasCompactSupport.comp_left (g := fun y : ℝ => y ^ 2)
        (f := fun z => ‖fderiv ℝ (lam n) z‖) (((hlam n).2.1.fderiv ℝ).norm) (by simp)
    have hcont : Continuous fun z => ‖fderiv ℝ (lam n) z‖ ^ 2 :=
      (hc.continuous_fderiv (by norm_num)).norm.pow 2
    have hi : Integrable (fun z => ‖fderiv ℝ (lam n) z‖ ^ 2) :=
      hcont.integrable_of_hasCompactSupport hcs
    rw [norm_gradFeat_sq hc hi.integrableOn]
    unfold dirichletEnergyOn
    simp only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]
    have hb := integral_norm_fderiv_logInf_sq_le (hr4 n) (h2r n)
    have e : ((n : ℝ) + 4) ^ 2 / (2 * ((n : ℝ) + 4)) = ((n : ℝ) + 4) / 2 := by
      have := (hr4 n).ne'
      field_simp
    rw [e] at hb
    have hpi := Real.pi_pos
    calc (2 * Real.pi)⁻¹ * ∫ z, ‖fderiv ℝ (lam n) z‖ ^ 2
        ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * logCutoffConst ^ 2 /
          Real.log (((n : ℝ) + 4) / 2)) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = _ := by field_simp
  have hlog : Tendsto (fun n : ℕ => Real.log (((n : ℝ) + 4) / 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Tendsto.atTop_div_const two_pos
      (tendsto_atTop_add_const_right _ 4 tendsto_natCast_atTop_atTop))
  have h0 : Tendsto (fun n : ℕ => ‖zbRiesz (⊤ : Opens ℂ) φ‖ ^ 2 *
      (logCutoffConst ^ 2 * (Real.log (((n : ℝ) + 4) / 2))⁻¹)) atTop (𝓝 0) := by
    simpa using (hlog.inv_tendsto_atTop.const_mul (logCutoffConst ^ 2)).const_mul
      (‖zbRiesz (⊤ : Opens ℂ) φ‖ ^ 2)
  obtain ⟨n, hn1, hn2⟩ := ((h0.eventually_lt_const zero_lt_one).and (eventually_ge_atTop n₀)).exists
  have h1 := real_inner_le_norm (zbRiesz (⊤ : Opens ℂ) φ)
    (gradFeat ((⊤ : Opens ℂ) : Set ℂ) (lam n))
  rw [hpair n hn2] at h1
  have h2 : (1 : ℝ) ≤ ‖zbRiesz (⊤ : Opens ℂ) φ‖ ^ 2 *
      ‖gradFeat ((⊤ : Opens ℂ) : Set ℂ) (lam n)‖ ^ 2 := by
    rw [← mul_pow]
    exact one_le_pow₀ h1
  exact absurd (h2.trans (mul_le_mul_of_nonneg_left (hsq n) (sq_nonneg _))) (not_le.2 hn1)

end IGBlueprint.Lib.N25_3
