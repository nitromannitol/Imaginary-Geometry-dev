import IGBlueprint.Lib.N2_5NoDefect
import IGBlueprint.Lib.N2_5SeedPath
import InteractingSLE.Spec.Sec4.RepulsionNoncollision
import InteractingSLE.Spec.Supplement.GW2SdgNear

/-!
# Node 6.1: the seed images have no singular part

Along an evolution of an ordered word, almost surely the image of the seed `0⁺` (on either side)
solves the Loewner equation without defect before the lifetime: if the word has a seed on that
side, the seed is one of its marks (`vR_eq`); otherwise this is `seedNoDefect` (node 2.5).
The statements are for every continuous driver agreeing with the evolution before the lifetime.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N6_1

open IGBlueprint InteractingSLE InteractingSLE.Sec2 MartChar MartChar.RealFlow

section Seed

variable {κ : ℝ} {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ}
  {ρR : Fin nR → ℝ} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
  {VR : Fin nR → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}

/-- The seed image of a driver agreeing with a path up to a time before its lifetime. -/
theorem seed_congr {w : ℝ≥0 → ℝ} {τ : ℝ≥0∞} (hw : ContinuousOn w {t | (t : ℝ≥0∞) < τ})
    {g : ℝ → ℝ} (hg : Continuous g) (hgw : ∀ t : ℝ≥0, (t : ℝ≥0∞) < τ → g t = w t) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < τ) : N2_5.seedImg w t = rightImg g 0 t := by
  rw [N2_5.seedImg_eq hw le_rfl ht]
  refine Supp8.GB6.rightImg_congr hg t.coe_nonneg fun r hr => ?_
  have h1 : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hr.2
  rw [N2_5.frz_eq h1, ← hgw _ (lt_of_le_of_lt (by exact_mod_cast h1) ht),
    Real.coe_toNNReal _ hr.1]

theorem forceDefect_rightImg_zero {g : ℝ → ℝ} (hg : Continuous g) (hg0 : g 0 = 0) {t : ℝ≥0}
    {f : ℝ → ℝ} (hf : ∀ s : ℝ, 0 ≤ s → s ≤ t → rightImg g 0 s = f s)
    (hft : f t = ∫ s in (0 : ℝ)..t, 2 / (f s - g s)) :
    forceDefect (fun t : ℝ≥0 => g t) (fun t : ℝ≥0 => rightImg g 0 t) t = 0 := by
  unfold forceDefect
  simp only
  have h0 : rightImg g 0 ((0 : ℝ≥0) : ℝ) = 0 := by
    rw [NNReal.coe_zero]; exact rightImg_zero hg hg0 le_rfl
  rw [h0, hf t t.coe_nonneg le_rfl, hft, sub_zero, sub_eq_zero]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le t.coe_nonneg] at hs
  simp only [Real.coe_toNNReal _ hs.1]
  rw [hf s hs.1 hs.2]

/-- **The right seed image has no defect**, almost surely. -/
theorem ae_seedR [IsProbabilityMeasure P] (hκ : 0 < κ) (hord : IsOrderedForceWord xL xR)
    (hE : IsIntegratedSLEEvolution κ xL xR ρL ρR P 𝓕 W VL VR B ζ) :
    ∀ᵐ ω ∂P, ∀ g : ℝ → ℝ, Continuous g → (∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω → g t = W t ω) →
      ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω →
        forceDefect (fun t : ℝ≥0 => g t) (fun t : ℝ≥0 => rightImg g 0 t) t = 0 := by
  by_cases hs : ∃ j, xR j = 0
  · obtain ⟨j, hj⟩ := hs
    filter_upwards [hE.2.2.2.2] with ω hp g hg hgW t ht
    have hp' := hp.isSLEPathUpTo le_rfl
    have hg0 : g 0 = 0 := by
      have := hgW 0 (lt_of_le_of_lt bot_le ht)
      rw [NNReal.coe_zero] at this
      rw [this]; exact hp'.w_zero
    have hwc := hp'.continuousOn_w
    have himg : ∀ s : ℝ≥0, (s : ℝ≥0∞) < ζ ω → rightImg g 0 s = VR j s ω := by
      intro s hs'
      rw [Theorem14.GW2Sdg.vR_eq_rightImg_upTo hp' hs' j, hj]
      symm
      refine Supp8.GB6.rightImg_congr hg s.coe_nonneg fun r hr => ?_
      have h1 : r.toNNReal ≤ s := Real.toNNReal_le_iff_le_coe.2 hr.2
      rw [frozenDrive_eq hr, ← hgW _ (lt_of_le_of_lt (by exact_mod_cast h1) hs'),
        Real.coe_toNNReal _ hr.1]
    refine forceDefect_rightImg_zero hg hg0 (f := fun s => VR j s.toNNReal ω) (fun s hs0 hst => ?_)
      ?_
    · have hlt : (s.toNNReal : ℝ≥0∞) < ζ ω :=
        lt_of_le_of_lt (by exact_mod_cast Real.toNNReal_le_iff_le_coe.2 hst) ht
      rw [← himg _ hlt, Real.coe_toNNReal _ hs0]
    · simp only [Real.toNNReal_coe]
      rw [hp'.vR_eq ht j, hj, zero_add]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le t.coe_nonneg] at hs
      have hlt : (s.toNNReal : ℝ≥0∞) < ζ ω :=
        lt_of_le_of_lt (by exact_mod_cast Real.toNNReal_le_iff_le_coe.2 hs.2) ht
      rw [← hgW _ hlt, Real.coe_toNNReal _ hs.1]
  · push Not at hs
    have hpos : ∀ j, 0 < xR j := fun j => lt_of_le_of_ne (hord.2.2.2 j) (hs j).symm
    filter_upwards [hE.2.2.2.2, N2_5.seedNoDefect κ hκ xL xR ρL ρR hord hpos P 𝓕 W VL VR B ζ hE]
      with ω hp hD g hg hgW t ht
    have hp' := hp.isSLEPathUpTo le_rfl
    have hg0 : g 0 = 0 := by
      have := hgW 0 (lt_of_le_of_lt bot_le ht)
      rw [NNReal.coe_zero] at this
      rw [this]; exact hp'.w_zero
    have hwc := hp'.continuousOn_w
    refine forceDefect_rightImg_zero hg hg0 (f := fun s => N2_5.seedImg (fun s => W s ω) s.toNNReal)
      (fun s hs0 hst => ?_) ?_
    · have hlt : (s.toNNReal : ℝ≥0∞) < ζ ω :=
        lt_of_le_of_lt (by exact_mod_cast Real.toNNReal_le_iff_le_coe.2 hst) ht
      show _ = N2_5.seedImg (fun s => W s ω) s.toNNReal
      rw [seed_congr hwc hg hgW hlt, Real.coe_toNNReal _ hs0]
    · simp only [Real.toNNReal_coe]
      rw [hD t ht]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le t.coe_nonneg] at hs
      have hlt : (s.toNNReal : ℝ≥0∞) < ζ ω :=
        lt_of_le_of_lt (by exact_mod_cast Real.toNNReal_le_iff_le_coe.2 hs.2) ht
      rw [← hgW _ hlt, Real.coe_toNNReal _ hs.1]

/-- **The left seed image has no defect**, almost surely (by reflection). -/
theorem ae_seedL [IsProbabilityMeasure P] (hκ : 0 < κ) (hord : IsOrderedForceWord xL xR)
    (hE : IsIntegratedSLEEvolution κ xL xR ρL ρR P 𝓕 W VL VR B ζ) :
    ∀ᵐ ω ∂P, ∀ g : ℝ → ℝ, Continuous g → (∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω → g t = W t ω) →
      ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω →
        forceDefect (fun t : ℝ≥0 => -g t) (fun t : ℝ≥0 => rightImg (fun s => -g s) 0 t) t = 0 := by
  filter_upwards [ae_seedR hκ (N2_5.ordered_reflect hord) hE.reflect] with ω h g hg hgW t ht
  exact h (fun s => -g s) hg.neg (fun s hs => by simp only [Pi.neg_apply]; rw [hgW s hs]) t ht

end Seed

end IGBlueprint.Lib.N6_1
