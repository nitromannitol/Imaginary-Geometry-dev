import IGBlueprint.Lib.N2_4Region
import IGBlueprint.Lib.N2_4Tamed

set_option autoImplicit false
noncomputable section

open Set MeasureTheory
open scoped NNReal

namespace IGBlueprint.Lib.N2_4

open InteractingSLE InteractingSLE.Aux25

/-- The uncentred coordinates of a pair of gap paths relative to their common Brownian motion. -/
def liftGaps (sk b u v : ℝ) : OneMarkState :=
  ((0, fun _ => u + sk * b, fun _ => 0, v + sk * b), b)

theorem gapU_liftGaps (sk b u v : ℝ) : gapU sk 0 (liftGaps sk b u v) = u := by
  simp [gapU, liftGaps, stW]

theorem gapX_liftGaps (sk b u v : ℝ) : gapX sk (liftGaps sk b u v) = v := by
  simp [gapX, liftGaps, stW]

theorem pointDistance_liftGaps (sk b u v : ℝ) : pointDistance 0 (liftGaps sk b u v) = v - u := by
  simp [pointDistance, liftGaps]

theorem continuous_liftGaps (sk : ℝ) :
    Continuous (fun p : ℝ × ℝ × ℝ => liftGaps sk p.1 p.2.1 p.2.2) := by
  unfold liftGaps
  fun_prop

theorem exists_first_nonpos {f : ℝ≥0 → ℝ} {b : ℝ≥0} (hf : ContinuousOn f (Icc 0 b))
    (hb : f b ≤ 0) : ∃ T ≤ b, f T ≤ 0 ∧ ∀ t < T, 0 < f t := by
  let K := Icc (0 : ℝ≥0) b ∩ f ⁻¹' Iic (0 : ℝ)
  have hK : IsCompact K := isCompact_Icc.of_isClosed_subset
    (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨T, hT, hmin⟩ := hK.exists_isMinOn ⟨b, ⟨zero_le, le_rfl⟩, hb⟩ continuous_id.continuousOn
  exact ⟨T, hT.1.2, hT.2, fun t ht => lt_of_not_ge fun h =>
    (not_lt_of_ge (hmin ⟨⟨zero_le, ht.le.trans hT.1.2⟩, h⟩)) ht⟩

variable {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
  {sk ρ c x y a d R : ℝ} {T N : ℝ≥0} {u v : ℝ → ℝ}

/-- A first barrier crossing inside a compact path segment is the exit of the coupled
tamed process. The endpoint may hit either barrier. -/
theorem first_exit_eq (hρ : -2 < ρ) (hc : 0 < c) (hBc : Continuous (B · ω))
    (hu : ContinuousOn u (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T))
    (hcut : ∀ s ∈ Icc (0 : ℝ) T, c < u s ∧ c ≤ v s)
    (hueq : ∀ s ∈ Icc (0 : ℝ) T,
      u s + sk * B s.toNNReal ω - x = ∫ t in (0 : ℝ)..s, (2 + ρ) / u t)
    (hveq : ∀ s ∈ Icc (0 : ℝ) T,
      v s + sk * B s.toNNReal ω - y - (ρ / (2 + ρ)) * (u s + sk * B s.toNNReal ω - x) =
        ∫ t in (0 : ℝ)..s, 2 / v t)
    (hN : T ≤ N)
    (hR : ∀ t : ℝ≥0, t ≤ T → ‖liftGaps sk (B t ω) (u t) (v t)‖ < R)
    (hbefore : ∀ t : ℝ≥0, t < T → u t < a * v t ∧ d < v t - u t)
    (hT : a * v T ≤ u T ∨ v T - u T ≤ d) :
    let Λ := tState sk ρ c y (fun _ => x) B
    hitStop Λ B (landingExit sk c a d R) N ω = T ∧
      statePath Λ B (hitStop Λ B (landingExit sk c a d R) N ω) ω =
        liftGaps sk (B T ω) (u T) (v T) := by
  dsimp only
  let Λ := tState sk ρ c y (fun _ => x) B
  have hpath (t : ℝ≥0) (ht : t ≤ T) :
      statePath Λ B t ω = liftGaps sk (B t ω) (u t) (v t) :=
    tamed_agrees hρ hc hBc hu hv (fun s hs => ⟨(hcut s hs).1.le, (hcut s hs).2⟩) hueq hveq ht
  have heq : hitStop Λ B (landingExit sk c a d R) N ω = T := by
    apply hittingBtwn_eq_of_first hN
    · rw [hpath T le_rfl]
      simp only [landingExit, mem_ofPred_eq, gapU_liftGaps, gapX_liftGaps, pointDistance_liftGaps]
      exact Or.inr (hT.elim Or.inl (fun h => Or.inr (Or.inl h)))
    · intro t ht
      rw [hpath t ht.le]
      have ht' : (t : ℝ) ∈ Icc (0 : ℝ) T := ⟨t.2, NNReal.coe_le_coe.2 ht.le⟩
      simp only [landingExit, mem_ofPred_eq, gapU_liftGaps, gapX_liftGaps, pointDistance_liftGaps,
        not_or, not_le]
      exact ⟨(hcut t ht').1, (hbefore t ht).1, (hbefore t ht).2, hR t ht.le⟩
  exact ⟨heq, by rw [heq]; exact hpath T le_rfl⟩

end IGBlueprint.Lib.N2_4
