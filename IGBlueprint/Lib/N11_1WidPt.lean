import IGBlueprint.Lib.N11_1FinPt
import IGBlueprint.Lib.N11_1WidBase

/-! # Node 11.1 for wider gates: the representative in a rectangle -/

set_option autoImplicit false

set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory
open Filter
open Topology
open Set
open Function
open QuantumZipper
open QuantumZipper.K3
open InteractingSLE.LocalSets (energyC norm_gradFeat_sq_eq_energyC)
open scoped ENNReal

namespace IGBlueprint.Lib.Wid.N11_1FinCov

open IGBlueprint.Lib.N11_1FinCov

variable [Tall]

variable {A : Set ℝ} {h : ℝ} {F : ℂ → ℂ} {D V : Set ℂ}

namespace Gated

variable (H : Gated A h F D)

include H

end Gated

/-- **The uniform bound** of the representative in a rectangle of the height `Hh`. -/
theorem exists_unif : ∃ K₁ : ℝ, 0 < K₁ ∧ ∀ (A : Set ℝ) (F : ℂ → ℂ) (D V : Set ℂ), Gated A Hh F D →
    IsOpen D → D ⊆ QuantumZipper.H → IsOpen V → V ⊆ D → MapsTo F (box A 0 Hh) V →
    ∀ e ∈ Perp D V, ∀ g, Rep D V e g → ∀ z ∈ box A 0 Hh,
      Icc (z.re - 1 / 10) (z.re + 1 / 10) ⊆ A → g (F z) ^ 2 ≤ K₁ * ‖e‖ ^ 2 := by
  obtain ⟨K, hK0, hK⟩ := exists_mean
  have hHp := Hh_pos
  refine ⟨K * 200 * Hh ^ 2 * (2 * Real.pi), by positivity, fun A F D V H hD hDH hV hVD hFV e he g hg z hz hzA => ?_⟩
  obtain ⟨f, hf, hfe⟩ := exists_seq hD he.1
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set η := ε / (K * 200 * Hh ^ 2 * (2 * Real.pi)) with hη
  have hη0 : 0 < η := by positivity
  -- one disk
  have key : ∀ (δ s : ℝ), 0 < δ → s ^ 2 / δ ^ 2 ≤ 100 * Hh ^ 2 → 0 ≤ s → δ ≤ 1 / 10 → ∀ p q : ℝ, 0 ≤ p →
      q ≤ Hh → q - p = s → (p = 0 ∨ q = Hh) → p < z.im - δ → z.im + δ < q →
      g (F z) ^ 2 ≤ K * 200 * Hh ^ 2 * (2 * Real.pi) * ‖e‖ ^ 2 + ε := by
    intro δ s hδ hs hs0 hδ1 p q hp hq hpq hpq' h1 h2
    set B : Set ℝ := Icc (z.re - δ) (z.re + δ)
    have hBA : B ⊆ A := (Icc_subset_Icc (by linarith) (by linarith)).trans hzA
    have hbb : Metric.closedBall z δ ⊆ box B p q := ball_box h1 h2 subset_rfl
    have hbA : box B p q ⊆ box A 0 Hh := fun w hw =>
      ⟨hBA hw.1, hp.trans_lt hw.2.1, hw.2.2.trans_le hq⟩
    have hS : ∀ᶠ n in atTop, ∫⁻ w in Metric.closedBall z δ,
        ENNReal.ofReal (pull A Hh F (f n) w ^ 2) ≤
          ENNReal.ofReal (s ^ 2 * (2 * Real.pi * (‖e‖ ^ 2 + η))) := by
      refine (energy_ev hf hfe hη0).mono fun n hn => ?_
      refine (lintegral_mono_set hbb).trans ((H.box_sq (hf n) measurableSet_Icc hBA
        (by linarith) hpq').trans ?_)
      rw [hpq, ENNReal.ofReal_mul (sq_nonneg s)]
      refine mul_le_mul_right ((H.energy_le (hf n) hbA).trans (ENNReal.ofReal_le_ofReal ?_)) _
      gcongr
    have h3 := H.point hK hD hDH hV hVD hg hf hfe hδ (hbb.trans hbA)
      (hFV.mono_left (hbb.trans hbA)) hS
    have h30 : ∀ t : ℝ, 2 * ENNReal.ofReal t = ENNReal.ofReal (2 * t) := fun t => by
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    rw [h30, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
    refine h3.trans ?_
    have h4 : K / δ ^ 2 * (2 * (s ^ 2 * (2 * Real.pi * (‖e‖ ^ 2 + η)))) =
        s ^ 2 / δ ^ 2 * (K * 2 * (2 * Real.pi) * (‖e‖ ^ 2 + η)) := by ring
    have h5 : K * 200 * Hh ^ 2 * (2 * Real.pi) * ‖e‖ ^ 2 + ε =
        100 * Hh ^ 2 * (K * 2 * (2 * Real.pi) * (‖e‖ ^ 2 + η)) := by
      rw [hη]; field_simp; norm_num
    rw [h4, h5]
    exact mul_le_mul_of_nonneg_right hs (by positivity)
  obtain ⟨hz1, hz2, hz3⟩ := hz
  have hH := one_le_Hh
  have hH2 : (1 : ℝ) ≤ Hh ^ 2 := one_le_pow₀ hH
  by_cases c1 : z.im / 2 ≤ 1 / 10
  · exact key (z.im / 2) (3 / 2 * z.im + z.im / 4) (by linarith) ((by
      rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg z.im] : _ ≤ (100 : ℝ)).trans (by linarith)) (by linarith) c1 0
      (3 / 2 * z.im + z.im / 4) le_rfl (by linarith) (by ring) (Or.inl rfl) (by linarith) (by linarith)
  by_cases c2 : (Hh - z.im) / 2 ≤ 1 / 10
  · exact key ((Hh - z.im) / 2) (7 / 4 * (Hh - z.im)) (by linarith) ((by
      rw [div_le_iff₀ (by nlinarith)]; nlinarith [sq_nonneg (Hh - z.im)] : _ ≤ (100 : ℝ)).trans (by linarith)) (by linarith) c2
      (Hh - 7 / 4 * (Hh - z.im)) Hh (by linarith) le_rfl (by ring) (Or.inr rfl) (by linarith)
      (by linarith)
  · push Not at c1 c2
    exact key (1 / 10) Hh (by norm_num) (by ring_nf; linarith) (by linarith) le_rfl 0 Hh le_rfl le_rfl
      (by ring) (Or.inl rfl) (by linarith) (by linarith)

end IGBlueprint.Lib.Wid.N11_1FinCov
