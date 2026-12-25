import IGBlueprint.Lib.PrintedR4AGoTransfer
import IGBlueprint.Lib.PrintedR4AGoCount

/-!
# The windows cover the lifetime of the singular line

Almost surely every time before the lifetime is below a localising time whose hull lies in one of
the countably many windows and misses the starting point.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Complex Metric
open scoped Classical NNReal ENNReal
open QuantumZipper (H fwdHull)
open InteractingSLE InteractingSLE.StoppedPath InteractingSLE.Sec7.RandRestart

namespace IGBlueprint.PrintedIV.R4A

variable {nL nR : ℕ}

theorem ae_exists_window_of_lt {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {μ : Measure Ω'}
    {W : ℝ≥0 → Ω' → ℝ} {WL : Fin nL → ℝ≥0 → Ω' → ℝ} {WR : Fin nR → ℝ≥0 → Ω' → ℝ}
    {ζ' : Ω' → ℝ≥0∞} {Z : ℕ → Ω' → C(ℝ≥0, DState nL nR)} {c : ℕ → Ω' → ℝ≥0}
    {Y : ℕ → Ω → C(ℝ≥0, DState nL nR)} {σ : ℕ → Ω → ℝ≥0}
    {xL ρL : Fin nL → ℝ} {xR ρR : Fin nR → ℝ} {z : ℂ} (hz : 0 < z.im)
    (hD : DriveAC P X VL VR ζ μ W WL WR ζ' Z c Y σ)
    (hsp : ∀ᵐ ω ∂μ, SingularPath xL xR ρL ρR z (fun t => W t ω) (fun i t => WL i t ω)
      (fun i t => WR i t ω) (ζ' ω)) :
    ∀ᵐ p ∂μ, ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ' p →
      ∃ (n : ℕ) (l : List (ℚ × ℚ)) (m : ℕ), t ≤ c n p ∧ WinOK z l m ∧
        stHull n (Z n p, fun k => c (min k n) p) ⊆ winC z l m ∧
        z ∉ stHull n (Z n p, fun k => c (min k n) p) := by
  filter_upwards [hsp, hD.lt, hD.eq] with p h1 hlt heq t ht
  rw [hD.life p, lt_iSup_iff] at ht
  obtain ⟨n, hn⟩ := ht
  set r := c n p with hr
  have e1 : fwdHull (fun s : ℝ => W s.toNNReal p) r = fwdHull (drvC (Z n p) r) r := by
    refine fwdHull_eq_drvC_of_stopped (w := fun t => W t p) (ζ := ζ' p) (fun u hu => ?_) h1.1
      h1.2.2.2.1 (hlt n)
    rw [← heq n u hu]
  have hz1 := (h1.2.2.2.2.2.2.2.2.2.2.1 r (hlt n)).2
  rw [e1] at hz1
  have h0 : drvC (Z n p) r 0 = 0 := by simp [drvC]
  obtain ⟨l, m, hok, hsub⟩ := exists_winOK_of_notMem_hull (continuous_drvC (Z n p) r) h0
    r.coe_nonneg (z := z) ⟨hz, hz1⟩
  have e2 : stHull n (Z n p, fun k => c (min k n) p) = fwdHull (drvC (Z n p) r) r := by
    simp only [stHull, min_self, ← hr]
  refine ⟨n, l, m, (ENNReal.coe_lt_coe.1 hn).le, hok, ?_, ?_⟩
  · rw [e2]; exact hsub
  · rw [e2]; exact hz1

end IGBlueprint.PrintedIV.R4A
