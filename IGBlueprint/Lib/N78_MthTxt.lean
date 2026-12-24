import IGBlueprint.Lib.N78_McoGen
import IGBlueprint.Lib.N39_2FinPtHit

/-!
# Node 78.1, thin seed lines: the one-point estimates

`RadOneStep` (proved in `N78_MthRad`): for `4/29 < ‖w‖ ≤ 4/5` the conformal radius seen from a point drops by the factor `ε` before the radial ray of weight `2 - q` cuts the
point off with probability at most `C ε ^ α`. For `q = 2` this is `N39_2Fin.radStep` with the exponent `3/4`; here some positive exponent is enough.
`PlaneOneStep`: the whole-plane ray from `0` comes within `δ` of `y` with probability at most `C (δ / ‖y‖) ^ α`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mth

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib
open IGBlueprint.Lib.N39_2Fin (Drop)
open IGBlueprint.Lib.N78_Mco (nearSet ThinIn)

/-- The one-point estimate for the radial ray with the weight of a flow line, some positive exponent. The mark sits at the angle `v + x`, both ends
`x = 0` and `x = 2π` are allowed. -/
def RadOneStep : Prop :=
  ∀ q : ℝ, flowing q → ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ v x : ℝ, x ∈ Icc (0 : ℝ) (2 * π) → ∀ (w : ℂ) (ε : ℝ), 4 / 29 < ‖w‖ → ‖w‖ ≤ 4 / 5 → 0 < ε → ε ≤ 1 / 2 →
    OneRadial q (2 - q) 0 v x {r | Drop w ε r.W} ≤ ENNReal.ofReal (C * ε ^ α)

/-- The one-point estimate for the whole-plane ray from `0`. -/
def PlaneOneStep : Prop :=
  ∀ q : ℝ, flowing q → ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ (y : ℂ) (δ : ℝ), y ≠ 0 → 0 < δ →
    (Seed.flow q 0 0).rayLaw {a | ∃ t, ‖a.η t - y‖ < δ} ≤ ENNReal.ofReal (C * (δ / ‖y‖) ^ α)

/-- The neighbourhoods of `A` have area at most a power of their width, on bounded sets of the plane. -/
def ThinPl (A : Set ℂ) : Prop :=
  ∀ R : ℕ, ∃ α C : ℝ, 0 < α ∧ ∀ ε ∈ Ioc (0 : ℝ) 1, volume (nearSet (closedBall 0 R) A ε) ≤ ENNReal.ofReal (C * ε ^ α)

theorem ThinPl.mono {A B : Set ℂ} (h : ThinPl B) (hAB : A ⊆ B) : ThinPl A := fun R => by
  obtain ⟨α, C, ha, h1⟩ := h R
  refine ⟨α, C, ha, fun ε hε => (measure_mono ?_).trans (h1 ε hε)⟩
  rintro z ⟨hz, y, hy, hd⟩
  exact ⟨hz, y, hAB hy, hd⟩

/-- A thin set of the plane, moved: a set which agrees with it near `K` is thin on `K`. -/
theorem ThinPl.thinIn_on {A : Set ℂ} (h : ThinPl A) (z : ℂ) {B K : Set ℂ} (hK : IsCompact K)
    (hB : ∃ δ > 0, B ∩ cthickening δ K ⊆ (· + z) '' A) :
    ∃ α C : ℝ, 0 < α ∧ ∀ ε ∈ Ioc (0 : ℝ) 1, volume (nearSet K B ε) ≤ ENNReal.ofReal (C * ε ^ α) := by
  obtain ⟨δ, hδ, hsub⟩ := hB
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall z
  obtain ⟨n, hn⟩ := exists_nat_ge R
  obtain ⟨α, C, hα, hC⟩ := h n
  have hV : volume K = ENNReal.ofReal (volume K).toReal := (ENNReal.ofReal_toReal hK.measure_lt_top.ne).symm
  set V := (volume K).toReal
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have hδα : 0 < δ ^ α := Real.rpow_pos_of_pos hδ α
  refine ⟨α, |C| + V / δ ^ α, hα, fun ε hε => ?_⟩
  have hεα : 0 ≤ ε ^ α := Real.rpow_nonneg hε.1.le α
  rcases le_or_gt ε δ with hεδ | hεδ
  · have h1 : nearSet K B ε ⊆ (· + z) '' nearSet (closedBall 0 n) A ε := by
      rintro u ⟨hu, y, hy, hd⟩
      obtain ⟨a, ha, rfl⟩ := hsub ⟨hy, mem_cthickening_of_dist_le _ _ _ _ hu (by rw [dist_comm]; exact hd.trans hεδ)⟩
      refine ⟨u - z, ⟨?_, a, ha, ?_⟩, by simp⟩
      · have := mem_closedBall.1 (hR hu)
        rw [mem_closedBall, dist_zero_right, ← dist_eq_norm]
        exact this.trans hn
      · rw [dist_eq_norm] at hd ⊢
        convert hd using 2
        ring
    refine (measure_mono h1).trans ?_
    rw [image_add_right, measure_preimage_add_right]
    refine (hC ε hε).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hεα))
    have := le_abs_self C
    have : 0 ≤ V / δ ^ α := by positivity
    linarith
  · refine (measure_mono fun u hu => hu.1).trans ?_
    rw [hV]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : δ ^ α ≤ ε ^ α := Real.rpow_le_rpow hδ.le hεδ.le hα.le
    have h2 : V ≤ V / δ ^ α * ε ^ α := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδα]
      exact mul_le_mul_of_nonneg_left h1 hV0
    have h3 := mul_nonneg (abs_nonneg C) hεα
    nlinarith

end IGBlueprint.Lib.N78_Mth
