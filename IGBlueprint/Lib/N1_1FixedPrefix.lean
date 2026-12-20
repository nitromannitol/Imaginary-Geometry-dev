import IGBlueprint.Lib.N1_1SampleTransfer
import IGBlueprint.Lib.N1_1PrefixData
import IGBlueprint.Lib.N1_1InteriorData

/-! Conditional test identities for a single observed prefix. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace IGBlueprint.Lib.N1_1.GapCutoff

open IGBlueprint
open scoped ENNReal

theorem observed_eq {E : Set Curve} {c : Curve} (hc : c ∈ E) (x : ℝ) :
    observed E x c = gapR E x c := by
  rw [observed,indicator_of_mem hc]
  rfl

theorem mean_fixed_prefix {E : Set Curve} {Φ : Curve → ℝ≥0∞}
    (hg : ∀ c ∈ E, GoodD c)
    (he : ∀ c ∈ E, ∀ w ∈ unitInterval, Φ (c.part 0 w) = capU c w)
    (m σ : ℝ) (k n : ℕ) {u v : ℝ≥0} (huv : u ≤ v) {ε x y : ℝ}
    (hε : 0 < ε) (hx : 0 ≤ x) {P : Measure Curve} [IsProbabilityMeasure P]
    (hi : 0 < y → InteriorData P y m σ)
    (Z : Curve → Curve) (a : Curve)
    (hz : ∀ᵐ c ∂P, Z c ∈ E ∧ (passStop Φ u).cut (Z c) = a ∧ gapR E x (Z c) u = y ∧
      ∀ s : ℝ, 0 ≤ s → gapR E x (Z c) (u + s) = gapR univ y c s)
    (hc : ∀ w, Continuous (control (observed E x) · w)) :
    let X := observed E x
    let b := m + σ^2/2
    let M := fun t w => correctedTest b σ n (X w) (cap X k t w)
    let Q := fun t w => M t w ^ 2 - testClock σ n (X w) (cap X k t w)
    let H := hittingBtwn (fun (t : ℝ≥0) w => X w t) (Iic ε) u v
    (∫ c, M (H (Z c)) (Z c) - M u (Z c) ∂P) = 0 ∧
    (∫ c, Q (H (Z c)) (Z c) - Q u (Z c) ∂P) = 0 := by
  intro X b M Q H
  obtain ⟨c₀,h₀⟩ := hz.exists
  have hprefix : ∀ᵐ c ∂P, EqOn (X (Z c)) (X (Z c₀)) (Icc 0 (u : ℝ)) :=
    hz.mono fun c h => observed_at_cut hg he h.1 h₀.1 x (h.2.1.trans h₀.2.1.symm)
  by_cases hact : ε < y ∧ u ≤ exitT (control X) k (Z c₀)
  · have hy := hε.trans hact.1
    obtain ⟨F,Y,ha,hY,h0,hphys,hm⟩ := hi hy
    let I := ∫ t in (0 : ℝ)..u, (X (Z c₀) t)⁻¹
    let d := correctedTest b σ n (X (Z c₀)) u
    refine sampled_mean (X := X) Z m σ x I d k n huv hε hy ha hY h0 (hm n) hc ?_
    filter_upwards [hz,hprefix,hphys] with c h hp hph
    obtain ⟨hG,hD,hL⟩ := hg _ h.1
    obtain ⟨-,hv,hle,hint,-⟩ := mark_fields_stageE h.1 hG hD hL hx
    have hX : X (Z c) = gapR E x (Z c) := observed_eq h.1 x
    have hu := exit_after_of_prefix hp k hact.2
    refine ⟨hX.symm ▸ continuous_gapR E x (Z c),?_,?_,?_,hu,
      common_integral hp (fun z => z⁻¹) le_rfl,?_,?_⟩
    · rw [hX]
      exact fun _ => sub_nonneg.mpr (hle _)
    · rw [hX,gapR,Real.toNNReal_zero,hv,WE_zero h.1 hD hL,sub_zero]
    · rw [hX]
      exact hint
    · change correctedTest b σ n (X (Z c)) (cap X k u (Z c)) = d
      rw [cap,min_eq_left (NNReal.coe_le_coe.mpr hu)]
      exact common_test hp b σ n
    · intro r hr
      rw [hX,h.2.2.2 _ (physT_nonneg _ hr)]
      exact hph r hr
  · have hcap : ∀ᵐ c ∂P, cap X k (H (Z c)) (Z c) = cap X k u (Z c) := by
      filter_upwards [hz,hprefix] with c h hp
      by_cases ht : y ≤ ε
      · have hxu : X (Z c) u ≤ ε := by rw [show X (Z c) = _ from observed_eq h.1 x,h.2.2.1]; exact ht
        have heq : H (Z c) = u :=
          le_antisymm (hittingBtwn_le_of_mem le_rfl huv hxu) (le_hittingBtwn huv _)
        rw [heq]
      · have hr : exitT (control X) k (Z c) ≤ u :=
          le_of_not_gt fun hlt => hact ⟨not_le.mp ht,exit_after_of_prefix hp.symm k hlt.le⟩
        have hhu : u ≤ H (Z c) := le_hittingBtwn huv _
        rw [cap,cap,min_eq_right (NNReal.coe_le_coe.mpr (hr.trans hhu)),
          min_eq_right (NNReal.coe_le_coe.mpr hr)]
    constructor
    · refine Eq.trans (integral_congr_ae ?_) (integral_zero _ _)
      filter_upwards [hcap] with c h
      simp only [M,h,sub_self]
    · refine Eq.trans (integral_congr_ae ?_) (integral_zero _ _)
      filter_upwards [hcap] with c h
      simp only [Q,M,h,sub_self]

end IGBlueprint.Lib.N1_1.GapCutoff
