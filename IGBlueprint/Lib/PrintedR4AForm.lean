import IGBlueprint.Lib.PrintedR4APath

/-!
# The harmonic function of the singular line under the limit law

Before the lifetime the harmonic function of the limit drive is the harmonic function of the current
state, plus the shift of the flow, plus the mirror term. The force points of the limit drive start at
the given positions.
-/

set_option autoImplicit false

open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal
open QuantumZipper (H fwdHull fwdMap)
open InteractingSLE InteractingSLE.StoppedPath

namespace IGBlueprint.PrintedIV.R4A

variable {nL nR : ℕ}

theorem flowShift_congr {α β : ℝ} {W W' : ℝ → ℝ} {t : ℝ} {z w : ℂ}
    (hf : fwdMap W t = fwdMap W' t) (hK : fwdHull W t = fwdHull W' t) :
    flowShift α β W t z w = flowShift α β W' t z w := by
  have h : quotLog W t z = quotLog W' t z := by
    unfold quotLog
    rw [hf, hK]
  simp only [flowShift, h, hf]

/-- **The start and the formula under the limit law.** -/
theorem limit_form {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {κ α β : ℝ} {X Br : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ}
    {ζ : Ω → ℝ≥0∞} {M : ℝ≥0 → Ω → ℝ} {σ : ℕ → Ω → ℝ≥0} {z : ℂ} {ρL : Fin nL → ℝ}
    {ρR : Fin nR → ℝ} {vL₀ : Fin nL → ℝ} {vR₀ : Fin nR → ℝ} {Q : Measure (SkelObs (DState nL nR))}
    {Z : ℕ → SkelObs (DState nL nR) → C(ℝ≥0, DState nL nR)}
    {c : ℕ → SkelObs (DState nL nR) → ℝ≥0} {Y : ℕ → Ω → C(ℝ≥0, DState nL nR)}
    (hL : LimitDrive P X VL VR ζ M σ z ρL ρR (0, vL₀, vR₀) Q Z c Y) (hz : 0 < z.im)
    (hI : ∀ᵐ o ∂P, IsIntegratedSLEPath κ vL₀ vR₀ ρL ρR (fun t => X t o) (fun i t => VL i t o)
      (fun i t => VR i t o) (fun t => Br t o) (ζ o)) :
    (∀ᵐ y ∂Q, ∀ i, (limPath Z 0 y).2.1 i = vL₀ i) ∧
    (∀ᵐ y ∂Q, ∀ i, (limPath Z 0 y).2.2 i = vR₀ i) ∧
    ∀ᵐ y ∂Q, ∀ t : ℝ≥0, (t : ℝ≥0∞) < limLife c y →
      z ∈ H \ fwdHull (fun r : ℝ => (limPath Z r.toNNReal y).1) t ∧
      ∀ w ∈ H \ fwdHull (fun r : ℝ => (limPath Z r.toNNReal y).1) t,
        qU κ α β ρL ρR z Z c y t (fwdMap (fun r : ℝ => (limPath Z r.toNNReal y).1) t w)
          = stateExt κ ρL ρR ((limPath Z t y).1, fun i => (limPath Z t y).2.1 i,
              fun i => (limPath Z t y).2.2 i)
              (fwdMap (fun r : ℝ => (limPath Z r.toNNReal y).1) t w)
            + flowShift α β (fun r : ℝ => (limPath Z r.toNNReal y).1) t z w
            + mirrorPart α β z w := by
  have h0 : ∀ᵐ y ∂Q, limPath Z 0 y = (0, vL₀, vR₀) := by
    filter_upwards [hL.consistent, hL.start] with y hcons hstart
    rw [limPath_eq hcons (n := 0) zero_le, hstart 0]
  refine ⟨h0.mono fun y h i => by rw [h], h0.mono fun y h i => by rw [h], ?_⟩
  filter_upwards [hL.consistent, hL.start, hL.ae_stopped hz hI] with y hcons hstart hst
  intro t ht
  obtain ⟨n, hn⟩ := lt_limLife_iff.1 ht
  have hstart' : ∀ J, (Z J y 0).1 = 0 := fun J => by rw [hstart J]
  have hpos : 0 < stateIm z (Z n y, t) :=
    lt_of_lt_of_le (hst n).2 (stateIm_anti hz hn.le (hst n).2)
  have hzt := mem_compl_hull_of_stateIm_pos hz (Z n y) hpos
  have hK : fwdHull (fun r : ℝ => (limPath Z r.toNNReal y).1) t = fwdHull (drvC (Z n y) t) t :=
    fwdHull_limPath_eq hcons hstart' hn.le ht
  have hf : fwdMap (fun r : ℝ => (limPath Z r.toNNReal y).1) t = fwdMap (drvC (Z n y) t) t := by
    funext w
    refine InteractingSLE.Ito.fwdMap_congr_of_eqOn (fun r hr => ?_)
    have hr' : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hr.2
    show (limPath Z r.toNNReal y).1 = (Z n y (min r.toNNReal t)).1 - (Z n y 0).1
    rw [min_eq_left hr', hstart' n, sub_zero, limPath_eq hcons (hr'.trans hn.le)]
  refine ⟨hK ▸ hzt, fun w hw => ?_⟩
  rw [hK] at hw
  have hq := qU_apply (κ := κ) (α := α) (β := β) (ρL := ρL) (ρR := ρR) hcons hn.le hzt hw
  rw [hf, flowShift_congr (α := α) (β := β) (z := z) (w := w) hf hK,
    limPath_eq hcons hn.le]
  exact hq

end IGBlueprint.PrintedIV.R4A
