import IGBlueprint.Lib.RadCoverE
import IGBlueprint.Lib.RadialChordal

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.N29_1

open IGBlueprint RadSew

/-- A generated radial driver whose short rational-cut windows have interior
tips at positive times has an interior tip at every positive real time. The
continuous inverse from the earlier cut maps the open unit disk into itself. -/
theorem radialTip_interior_of_short_windows {W : Angle} (hW : Continuous W)
    (hgen : ∀ t : ℝ≥0, diskGenerated W t)
    (hshort : ∀ s τ : ℚ, 0 ≤ s → 0 < τ → (τ : ℝ) ≤ Real.pi/16 →
      (∀ r ∈ Icc (0 : ℝ) τ,
        |W ((s : ℝ).toNNReal+r.toNNReal)-W (s : ℝ).toNNReal| < Real.pi/8) →
      ∀ r : ℝ≥0, (r : ℝ) ≤ τ →
        diskGenerated (shiftW W (s : ℝ).toNNReal) r ∧
        (0 < r → radialTip (shiftW W (s : ℝ).toNNReal) r ∈ D)) :
    ∀ t : ℝ≥0, 0 < t → radialTip W t ∈ D := by
  intro t ht
  let g : ℝ → ℝ := fun r => W r.toNNReal
  have hg : Continuous g := continuous_toNNReal_comp hW
  have huc := (isCompact_Icc (a := (0 : ℝ)) (b := (t : ℝ)+2)).uniformContinuousOn_of_continuous hg.continuousOn
  obtain ⟨ε, hε, hεc⟩ := Metric.uniformContinuousOn_iff.1 huc (Real.pi/8) (by positivity)
  obtain ⟨τ, hτ0, hτ⟩ := exists_rat_btwn (show (0 : ℝ) < min ε (min 1 (Real.pi/16)) by positivity)
  have hτq : (0 : ℚ) < τ := by exact_mod_cast hτ0
  have hτε : (τ : ℝ) < ε := hτ.trans_le (min_le_left _ _)
  have hτ1 : (τ : ℝ) ≤ 1 := hτ.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτπ : (τ : ℝ) ≤ Real.pi/16 := hτ.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨s, hs, hst⟩ := exists_rat_btwn (show max 0 ((t : ℝ)-τ) < (t : ℝ) by
    exact max_lt ht (sub_lt_self _ hτ0))
  have hs0 : 0 ≤ (s : ℝ) := (le_max_left _ _).trans hs.le
  have hsq : (0 : ℚ) ≤ s := by exact_mod_cast hs0
  let s' := (s : ℝ).toNNReal
  have hs' : (s' : ℝ) = s := Real.coe_toNNReal _ hs0
  have hst' : s' ≤ t := by rw [← NNReal.coe_le_coe, hs']; exact hst.le
  let r := t-s'
  have hr0 : 0 < r := tsub_pos_iff_lt.2 (by rw [← NNReal.coe_lt_coe, hs']; exact hst)
  have hrest : s'+r = t := add_tsub_cancel_of_le hst'
  have hrτ : (r : ℝ) ≤ τ := by
    have h := congrArg NNReal.toReal hrest
    push_cast at h
    rw [hs'] at h
    have hsτ := (le_max_right 0 ((t : ℝ)-τ)).trans hs.le
    linarith
  have hcl : ∀ v ∈ Icc (0 : ℝ) τ, |W (s'+v.toNNReal)-W s'| < Real.pi/8 := by
    intro v hv
    have h1 : (s : ℝ) ∈ Icc (0 : ℝ) ((t : ℝ)+2) := ⟨hs0, by linarith⟩
    have h2 : (s : ℝ)+v ∈ Icc (0 : ℝ) ((t : ℝ)+2) := ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have hdist : dist ((s : ℝ)+v) s < ε := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hv.1]
      exact hv.2.trans_lt hτε
    have hc := hεc _ h2 _ h1 hdist
    rw [Real.dist_eq] at hc
    change |W (((s : ℝ)+v).toNNReal)-W s'| < Real.pi/8 at hc
    have he : ((s : ℝ)+v).toNNReal = s' + v.toNNReal := by
      rw [← hs', RadSew.toNNReal_add hv.1]
    rwa [he] at hc
  have hloc := hshort s τ hsq hτq hτπ hcl r hrτ
  rw [← hrest, radialTip_add hW (hgen s').1 hloc.1.1]
  exact radialInv_mem_D hW (hloc.2 hr0)

end IGBlueprint.Lib.N29_1
