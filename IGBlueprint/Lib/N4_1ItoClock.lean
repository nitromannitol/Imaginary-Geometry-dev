import Mathlib.Topology.Instances.NNReal.Lemmas

/-! Bounds on the stopped clock and its unit-speed continuation. -/
set_option autoImplicit false
noncomputable section
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

variable {Ω : Type*} {I : ℝ≥0 → Ω → ℝ} {K c : ℝ} {σ : Ω → ℝ≥0}

theorem stopped_clock_bounds (hc : 0 < c) (hc1 : c ≤ 1) (hk : 0 ≤ K)
    (hiσ : ∀ t ω, I (min t (σ ω)) ω = I t ω)
    (hl : ∀ ω, ∀ p q : ℝ≥0, p ≤ q → q ≤ σ ω → c * ((q : ℝ) - p) ≤ I q ω - I p ω)
    (hu : ∀ ω, ∀ p q : ℝ≥0, p ≤ q → q ≤ σ ω → I q ω - I p ω ≤ K * ((q : ℝ) - p))
    (s t : ℝ≥0) (hst : s ≤ t) (ω : Ω) :
    (0 ≤ I t ω - I s ω ∧ I t ω - I s ω ≤ K * ((t : ℝ) - s)) ∧
      c * ((t : ℝ) - s) ≤ (I t ω + ((t : ℝ) - ↑(min t (σ ω)))) -
        (I s ω + ((s : ℝ) - ↑(min s (σ ω)))) := by
  have hm : min s (σ ω) ≤ min t (σ ω) := min_le_min_right _ hst
  have h1 := hl ω _ _ hm (min_le_right _ _)
  have h2 := hu ω _ _ hm (min_le_right _ _)
  rw [hiσ t ω, hiσ s ω] at h1 h2
  have hs : (s : ℝ) ≤ t := hst
  have hd : (↑(min t (σ ω)) : ℝ) - ↑(min s (σ ω)) ≤ (t : ℝ) - s := by
    simp only [NNReal.coe_min]
    rcases le_total (s : ℝ) (σ ω) with he | he
    · rw [min_eq_left he]
      exact sub_le_sub (min_le_left _ _) le_rfl
    · rw [min_eq_right he, min_eq_right (he.trans hs), sub_self]
      exact sub_nonneg.mpr hs
  refine ⟨⟨le_trans (mul_nonneg hc.le (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hm))) h1,
    h2.trans (mul_le_mul_of_nonneg_left hd hk)⟩, ?_⟩
  linarith [mul_nonneg (sub_nonneg.mpr hc1) (sub_nonneg.mpr hd)]

end IGBlueprint.Lib.N4_1
