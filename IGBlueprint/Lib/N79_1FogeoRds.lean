import IGBlueprint.Lib.N79_1FogeoExt
import IGBlueprint.Lib.N79_1FotTxt

/-!
# `GeoStep` of 79.1, part 10: the clock

`late`: for one good sample the curve is the second line read in the disc, and before its times the second line is not outside the stub.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N79_1Fogeo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin
open IGBlueprint.Lib.N79_1RulOrd (Straight)
open IGBlueprint.Lib.N79_1Fog (Smp ps one two gap rot chart)
open IGBlueprint.Lib.N79_1Foa (Late)

/-- The chart sends the point `cis (v - v₁) exp (i y)` to the value of the cover map. -/
theorem chart_cover {p : PairParameters} {v : ℝ} {k : Smp p} (hg : (one p k).generated) {y : ℂ} (hy : Vis (one p k) 1 y) :
    chart p v k (cis (v - (one p k).v 1) * cexp (I * y)) = cexp (Psi (one p k) 1 y) := by
  unfold N79_1Fog.chart rot
  rw [← mul_assoc, ← N29_6Fin.cis_add, show (one p k).v 1 - v + (v - (one p k).v 1) = 0 by ring, show cis 0 = 1 by simp [cis], one_mul]
  show value ((one p k).inv 1 (pt (cexp (I * y)))) = _
  rw [inv_exp hg hy]; rfl

theorem chart_exterior {p : PairParameters} {v : ℝ} {k : Smp p} (hg : (one p k).generated) {u : ℂ} (hu : u ∈ D \ {0}) :
    chart p v k u ∈ (one p k).exterior 1 := by
  obtain ⟨y, hy, he⟩ : ∃ y ∈ H, cis (v - (one p k).v 1) * cexp (I * y) = u := by
    have hc : cis (v - (one p k).v 1) ≠ 0 := Complex.exp_ne_zero _
    have hw : (cis (v - (one p k).v 1))⁻¹ * u ≠ 0 := mul_ne_zero (inv_ne_zero hc) hu.2
    refine ⟨-I * Complex.log ((cis (v - (one p k).v 1))⁻¹ * u), ?_, ?_⟩
    · refine N23_1Fin.exp_mem_D_iff.1 ?_
      rw [show I * (-I * Complex.log ((cis (v - (one p k).v 1))⁻¹ * u)) = Complex.log ((cis (v - (one p k).v 1))⁻¹ * u) by
        rw [← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul], Complex.exp_log hw]
      have h1 : ‖u‖ < 1 := by have := hu.1; rwa [D, mem_ball_zero_iff] at this
      show _ ∈ ball (0 : ℂ) 1
      rwa [mem_ball_zero_iff, norm_mul, norm_inv, norm_cis', inv_one, one_mul]
    · rw [show I * (-I * Complex.log ((cis (v - (one p k).v 1))⁻¹ * u)) = Complex.log ((cis (v - (one p k).v 1))⁻¹ * u) by
        rw [← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul], Complex.exp_log hw, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  rw [← he, chart_cover hg (vis_of_pos hg 1 hy)]
  exact mem_Dm hg hy

/-- **The curve is the second line, read in the disc.** -/
theorem late {p : PairParameters} (v : ℝ) {k : Smp p} {n : ℤ} {F : Flattening} (h1 : Fine (one p k)) (h2 : Fine (two p k))
    (h : Mid (one p k).tipLog (deck n ∘ (two p k).tipLog)) (hF : Straight F (deck n ∘ (two p k).tipLog)) :
    Late p v k (cu (one p k) F (deck n ∘ (two p k).tipLog) v) := by
  have hb : ∀ r, cexp ((deck n ∘ (two p k).tipLog) r) = (two p k).η r := fun r => by
    show cexp (deck n ((two p k).tipLog r)) = _
    rw [exp_deck, h2.exp]
  refine ⟨tm (one p k).tipLog (deck n ∘ (two p k).tipLog), tm_cont h, tm_mono h, fun t ht _ => ?_, fun u hu hc => ?_⟩
  · obtain ⟨a1, a2⟩ := cov_spec h1 h hF (tm_after h ht)
    rw [cu_pos F v ht, chart_cover h1.gen a1, a2, hb]
  · obtain ⟨w, hw, hwu⟩ := hc
    have h3 : (two p k).η u ∈ (one p k).exterior 1 := hwu ▸ chart_exterior h1.gen hw
    rcases tm_dich h with ⟨x, hx, -, h4⟩ | ⟨-, h4⟩
    · have h5 : u ≤ x := by
        by_contra h6
        have h7 := hu ((u - x) / 2) (by linarith)
        rw [h4] at h7
        have h7 : u < x + (u - x) / 2 := h7
        linarith
      refine late_out h1 h hx h5 ?_
      show cexp ((deck n ∘ (two p k).tipLog) u) ∈ (one p k).exterior 1
      rw [hb]; exact h3
    · have h5 := hu (Real.exp u) (Real.exp_pos u)
      rw [h4, Real.log_exp] at h5
      exact lt_irrefl _ h5

end IGBlueprint.Lib.N79_1Fogeo
