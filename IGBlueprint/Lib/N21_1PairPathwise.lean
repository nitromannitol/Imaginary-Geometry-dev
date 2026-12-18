import IGBlueprint.Lib.N21_1PairGlobalContinuation
import IGBlueprint.Lib.N21_1PairRadialCorner

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N21_1Pair

/-- Two frozen radial paths of the same initially killed word coincide. -/
theorem radial_eq_of_initial_killing {q μ : ℝ} {a : CircleWord} {R S : Radial} {B : Angle}
    (hs : R.solves q μ a B) (hs' : S.solves q μ a B) (hB₀ : B 0=0) (hk : a.killed) : R=S := by
  have hR : R.life=0 := by
    have hp : ¬ 0 < R.life := fun h => (radial_life_pos_iff_not_killed hs hB₀).1 h hk
    exact le_antisymm (not_lt.1 hp) zero_le
  have hS : S.life=0 := by
    have hp : ¬ 0 < S.life := fun h => (radial_life_pos_iff_not_killed hs' hB₀).1 h hk
    exact le_antisymm (not_lt.1 hp) zero_le
  have he := radial_initial_agreement hs hs' hB₀
  have hw : R.W=S.W := by
    funext t
    have h1 := (hs.1.2.2.2 t (by rw [hR]; exact zero_le)).1
    have h2 := (hs'.1.2.2.2 t (by rw [hS]; exact zero_le)).1
    rw [hR,ENNReal.toNNReal_zero] at h1
    rw [hS,ENNReal.toNNReal_zero] at h2
    exact h1.trans (he.1.trans h2.symm)
  have hv : R.V=S.V := by
    funext i t
    have h1 := (hs.1.2.2.2 t (by rw [hR]; exact zero_le)).2 i
    have h2 := (hs'.1.2.2.2 t (by rw [hS]; exact zero_le)).2 i
    rw [hR,ENNReal.toNNReal_zero] at h1
    rw [hS,ENNReal.toNNReal_zero] at h2
    exact h1.trans ((he.2 i).trans h2.symm)
  cases R; cases S; simp_all

/-- Deterministic global pathwise uniqueness for every word without
simultaneous initial contacts at both cut ends. -/
theorem radial_pathwise_no_opposite {q μ : ℝ} {a : CircleWord} {R S : Radial} {B : Angle}
    (hs : R.solves q μ a B) (hs' : S.solves q μ a B) (hB₀ : B 0=0)
    (hno : ¬ ((∃ i : a.Idx, a.gap i=0) ∧ ∃ j : a.Idx, a.gap j=2*π)) : R=S := by
  classical
  by_cases hk : a.killed
  · exact radial_eq_of_initial_killing hs hs' hB₀ hk
  · have hR := (radial_life_pos_iff_not_killed hs hB₀).2 hk
    have hS := (radial_life_pos_iff_not_killed hs' hB₀).2 hk
    let T := (min 1 (min R.life S.life)).toNNReal
    have hmin : min 1 (min R.life S.life) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _)
    have hT₀ : 0 < T := ENNReal.toNNReal_pos (lt_min one_pos (lt_min hR hS)).ne' hmin
    have hcoe : (T:ℝ≥0∞) = min 1 (min R.life S.life) := ENNReal.coe_toNNReal hmin
    have hTR : (T:ℝ≥0∞) ≤ R.life := hcoe.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hTS : (T:ℝ≥0∞) ≤ S.life := hcoe.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hordered := (hs.2 0 (by simp)).1
    rw [radial_atCut_zero hs hB₀] at hordered
    obtain ⟨s,hs₀,hsT,hagree⟩ := radial_local_agreement_no_opposite hs hs' hB₀ hordered hk hno hT₀ hTR hTS
    exact radial_eq_of_local_agreement hs hs' hs₀ ((ENNReal.coe_le_coe.2 hsT).trans hTR)
      ((ENNReal.coe_le_coe.2 hsT).trans hTS) hagree

/-- Global same-Brownian pathwise uniqueness for the actual two-sided
frozen word with two adjacent force groups. The deterministic no-fresh-
corner continuation starts from the positive stochastic localization
interval already established by the entrance comparison. -/
theorem twoWord_pathwise {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {q μ w l r : ℝ} (hq : 0 < q) (hl : -2 < l) (hr : -2 < r)
    {X₁ X₂ : Ω → Radial} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredBrownianReal F B P) (hBc : ∀ ω, Continuous (B · ω)) (hB₀ : ∀ ω, B 0 ω = 0)
    (hX₁ : Adapted F (fun t ω => (X₁ ω).past t)) (hX₂ : Adapted F (fun t ω => (X₂ ω).past t))
    (hs₁ : ∀ᵐ ω ∂P, (X₁ ω).solves q μ (twoWord w l r) (B · ω))
    (hs₂ : ∀ᵐ ω ∂P, (X₂ ω).solves q μ (twoWord w l r) (B · ω))
    (hnull : ∀ S : Set Ω, MeasurableSet S → P S = 0 → MeasurableSet[F 0] S) : X₁ =ᵐ[P] X₂ := by
  obtain ⟨τ,hτ,hagree⟩ := twoWord_local_pathwise hq hl hr hB hBc hB₀ hX₁ hX₂ hs₁ hs₂ hnull
  filter_upwards [hagree,hs₁,hs₂] with ω h h₁ h₂
  exact radial_eq_of_local_agreement h₁ h₂ h.1 h.2.1 h.2.2.1 h.2.2.2

end IGBlueprint.Lib.N21_1Pair
