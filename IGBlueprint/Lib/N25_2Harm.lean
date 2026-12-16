import IGBlueprint.Lib.N25_2Osc
import IGBlueprint.Lib.N25_2Dual
import LQGMetric.Papers.MQ.Cutoff

/-!
# Node 25.2, (R5): cutting off the harmonic part

`exists_cut`: if `k` is represented on `W ⊇ B(z, 4r)` by a harmonic `g` with
`|g − g(z)| ≤ s` on `B(z, 2r)`, then on `B(z, r)` the distribution `k` is `f + g(z)` for some
`f ∈ C_c^∞(W)` of energy at most `K₀ s²` (Leo's `MQ.exists_cutoff_harm`, rescaled).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped ENNReal

namespace IGBlueprint.Lib.N25_2

open IGBlueprint LQGMetric InteractingSLE.GFF QuantumZipper QuantumZipper.K3

theorem points_ballWin (z : ℂ) (r : ℝ) : points (win (ball z r)) = ball z r := by
  show interior (ball z r) = ball z r
  exact isOpen_ball.interior_eq

theorem energy_smul {D : Set ℂ} {F : ℂ → ℝ} (hF : ContDiff ℝ 1 F) (s : ℝ) :
    dirichletEnergyOn D (s • F) = s ^ 2 * dirichletEnergyOn D F := by
  unfold dirichletEnergyOn
  have e : ∀ x, ‖fderiv ℝ (s • F) x‖ ^ 2 = s ^ 2 * ‖fderiv ℝ F x‖ ^ 2 := fun x => by
    rw [fderiv_const_smul ((hF.differentiable one_ne_zero) x), norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
  simp_rw [e]
  rw [integral_const_mul]
  ring

/-- **Cut-off of the harmonic part.** -/
theorem exists_cut {r : ℝ} (hr : 0 < r) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ (W : Window) (z : ℂ), ball z (4 * r) ⊆ points W →
      ∀ (k : Fld W) (gh : ℂ → ℝ), Harmonic (points W) gh → Represents k (points W) gh →
      ∀ s : ℝ, 0 < s → (∀ w ∈ ball z (2 * r), |gh w - gh z| ≤ s) →
      ∃ f : MarkovZB.zsSub (W : Set ℂ),
        restrictDist (win (ball z r)) k = shift (restrictDist (win (ball z r)) (regular W f.1)) (gh z) ∧
        dirichletEnergyOn (W : Set ℂ) f.1 ≤ K₀ * s ^ 2 := by
  obtain ⟨K₀, hK₀⟩ := MQ.exists_cutoff_harm (ρ₁ := 1 / 4) (ρ₂ := 1 / 2) (by norm_num)
    (by norm_num) (by norm_num) one_pos
  refine ⟨max K₀ 0, le_max_right _ _, ?_⟩
  intro W z hzW k gh hgh hrep s hs hosc
  have h4r : (0 : ℝ) < 4 * r := by positivity
  have hg' : InnerProductSpace.HarmonicOnNhd (s⁻¹ • gh) (ball z (4 * r)) :=
    (hgh.mono hzW).const_smul
  obtain ⟨F, hF, hFeq, hFE⟩ := hK₀ z (4 * r) h4r (s⁻¹ • gh) hg' (s⁻¹ * gh z) (by
    intro w hw
    have hw' : w ∈ ball z (2 * r) := by
      rw [mem_ball] at hw ⊢; linarith
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hs)]
    calc s⁻¹ * |gh w - gh z| ≤ s⁻¹ * s := by gcongr; exact hosc w hw'
      _ = 1 := inv_mul_cancel₀ hs.ne')
  have hFW : tsupport F ⊆ (W : Set ℂ) := hF.2.2.trans hzW
  have hfmem : s • F ∈ zeroSpace (W : Set ℂ) :=
    ⟨hF.1.const_smul s, hF.2.1.smul_left, by
      exact (tsupport_smul_subset_right (fun _ : ℂ => s) F).trans hFW⟩
  refine ⟨⟨s • F, hfmem⟩, ?_, ?_⟩
  · -- the restriction
    have hfc : Continuous (s • F) := hfmem.1.continuous
    have hloc : LocallyIntegrableOn (s • F) (points W) :=
      hfc.continuousOn.locallyIntegrableOn W.isOpen.measurableSet
    refine N25_2Pin.fld_ext fun φ => ?_
    rw [N25_2Pin.shift_apply, restrictDist_apply, restrictDist_apply, regular_apply hloc]
    have hφB : tsupport (φ : ℂ → ℝ) ⊆ ball z r := by
      have := φ.tsupport_subset
      rwa [show ((win (ball z r) : TopologicalSpace.Opens ℂ) : Set ℂ) = ball z r from
        points_ballWin z r] at this
    have hrB : ball z r ⊆ points W := (ball_subset_ball (by linarith)).trans hzW
    have hincl : ((testIncl (win (ball z r)) W φ : Test W) : ℂ → ℝ) = φ :=
      coe_testIncl (fun x hx => hrB (by rw [← points_ballWin z r]; exact hx)) φ
    rw [hrep _ (by rw [hincl]; exact hφB.trans hrB), hincl]
    unfold mass
    rw [← integral_const_mul, ← integral_add]
    · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only
      by_cases hx : x ∈ ball z r
      · have := hFeq x (by rwa [show (1 / 4 : ℝ) * (4 * r) = r by ring])
        simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
        rw [this]
        field_simp
        ring
      · have : (φ : ℂ → ℝ) x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hφB h))
        rw [this]; ring
    · exact (hfc.mul φ.continuous).integrable_of_hasCompactSupport
        (φ.hasCompactSupport.mul_left)
    · exact (φ.continuous.const_mul _).integrable_of_hasCompactSupport
        (φ.hasCompactSupport.mul_left)
  · -- the energy
    show dirichletEnergyOn (W : Set ℂ) (s • F) ≤ max K₀ 0 * s ^ 2
    have h1 : ContDiff ℝ 1 F := hF.1.of_le (by exact_mod_cast le_top)
    rw [energy_smul h1, energy_eq_of_tsupport_subset hFW]
    rw [energy_eq_of_tsupport_subset hF.2.2] at hFE
    rw [← energy_eq_of_tsupport_subset hFW] at hFE ⊢
    nlinarith [le_max_left K₀ 0, sq_nonneg s]

end IGBlueprint.Lib.N25_2
