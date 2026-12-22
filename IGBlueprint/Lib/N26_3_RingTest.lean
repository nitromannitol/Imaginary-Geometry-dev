import IGBlueprint.Lib.N26_3_Types
import IGBlueprint.Lib.N30_2AroundBase
import IGBlueprint.Lib.N30_2AnnulusSequence

/-! 26.3: ring tests with small weighted norm in a prescribed small annulus, and their translates. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal Classical
namespace IGBlueprint.Lib.N26_3
open IGBlueprint IGBlueprint.Lib
open QuantumZipper N30_2AnnulusBumps

def RingTest (F : ℂ → ℝ) (z : ℂ) (a b d : ℝ) : Prop :=
  0 < a ∧ a < b ∧ tsupport F ⊆ {w | ‖w-z‖ ∈ Ioo a b} ∧
  (2*Real.pi)^3 * (∫ w, (F w * ‖w-z‖)^2) ≤ d^2

theorem ring_shift {F : ℂ → ℝ} {z : ℂ} {a b d : ℝ} (hF : RingTest F z a b d)
    (u : ℂ) (c : ℝ) :
    RingTest (fun w => c * F (w+u)) (z-u) a b (|c| * d) := by
  obtain ⟨ha, hab, hs, hi⟩ := hF
  refine ⟨ha, hab, ?_, ?_⟩
  · intro w hw
    have h1 : w ∈ tsupport (fun w => F (w + u)) :=
      (tsupport_smul_subset_right (fun _ : ℂ => c) (fun w => F (w + u))) hw
    rw [N30_2Around.tsupport_translate] at h1
    have h2 := hs h1
    show ‖w - (z - u)‖ ∈ Ioo a b
    rw [show w - (z - u) = w + u - z by ring]
    exact h2
  · have e : (∫ w, (c * F (w + u) * ‖w - (z - u)‖) ^ 2)
        = c ^ 2 * ∫ w, (F w * ‖w - z‖) ^ 2 := by
      rw [← integral_add_right_eq_self (fun w => (F w * ‖w - z‖) ^ 2) u, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      dsimp only
      rw [show w - (z - u) = w + u - z by ring]
      ring
    rw [e, mul_pow |c| d, sq_abs]
    calc (2 * Real.pi) ^ 3 * (c ^ 2 * ∫ w, (F w * ‖w - z‖) ^ 2)
        = c ^ 2 * ((2 * Real.pi) ^ 3 * ∫ w, (F w * ‖w - z‖) ^ 2) := by ring
      _ ≤ c ^ 2 * d ^ 2 := mul_le_mul_of_nonneg_left hi (sq_nonneg _)

theorem small_ring {r d : ℝ} (hr : 0 < r) (hd : 0 < d) :
    ∃ a : ℝ, ∃ F : PlaneTest, RingTest F 0 a r d ∧ mass F = 1 ∧ ∀ w, 0 ≤ F w := by
  obtain ⟨n, hn⟩ := (N30_2AnnulusSequence.tendsto_annulusVarianceBound.eventually
    (gt_mem_nhds (pow_pos hd 2))).exists
  obtain ⟨a, ha, har, φ, hs, h0, hm, hw⟩ :=
    N30_2AnnulusTests.exists_normalized_annulus_test (U := ⊤) 0 (n := n + 1) (by omega) hr
      (subset_univ _)
  refine ⟨a, φ, ⟨ha, har, hs, ?_⟩, hm, h0⟩
  have h1 := mul_le_mul_of_nonneg_left hw (show (0 : ℝ) ≤ (2 * Real.pi) ^ 3 by positivity)
  refine h1.trans (le_of_lt (lt_of_eq_of_lt ?_ hn))
  unfold N30_2AnnulusSequence.annulusVarianceBound
  rw [mul_div_assoc]
  push_cast
  ring

end IGBlueprint.Lib.N26_3
