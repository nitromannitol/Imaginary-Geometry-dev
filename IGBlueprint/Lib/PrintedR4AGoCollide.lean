import IGBlueprint.Lib.PrintedR4A
import IGBlueprint.Lib.PrintedR4ATrace
import InteractingSLE.Spec.Supplement.GB7aCmpPath

/-!
# No force point meets the driver while the line is off the real line
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open QuantumZipper (H fwdHull)
open InteractingSLE InteractingSLE.GB7a

namespace IGBlueprint.PrintedIV.R4A

variable {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ}
  {z : ℂ} {w : ℝ≥0 → ℝ} {vL : Fin nL → ℝ≥0 → ℝ} {vR : Fin nR → ℝ≥0 → ℝ} {ζ : ℝ≥0∞}

/-- At a time before the lifetime at which the line is in the open half plane, the driver is at
none of the force points. -/
theorem no_collision_of_trace (h : SingularPath xL xR ρL ρR z w vL vR ζ)
    (h0 : traceFn w 0 = 0) (hc : ContinuousOn (traceFn w) {t : ℝ≥0 | (t : ℝ≥0∞) < ζ})
    (hfill : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ →
      IsFilling (fwdHull (fun s : ℝ => w s.toNNReal) t) (traceFn w '' Icc 0 t))
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < ζ) (him : 0 < (traceFn w t).im) :
    (∀ i, w t ≠ vL i t) ∧ ∀ i, w t ≠ vR i t := by
  obtain ⟨hw0, -, -, hwc, hvLc, hvRc, hord, hI, hvolL, hvolR, -⟩ := h
  obtain ⟨T, htT, hTζ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ht
  have htT' : t < T := ENNReal.coe_lt_coe.1 htT
  have htR : (t : ℝ) < T := NNReal.coe_lt_coe.2 htT'
  have hlt : ∀ s : ℝ≥0, s ≤ T → (s : ℝ≥0∞) < ζ := fun s hs =>
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 hs) hTζ
  have hη : IsGeneratingTrace w T (traceFn w) :=
    ⟨h0, hc.mono fun s hs => hlt s (ENNReal.coe_le_coe.1 hs),
      fun s hs => hfill s (lt_trans hs hTζ)⟩
  set U : ℝ → ℝ := fun s => w (min s.toNNReal T) with hUdef
  have hU : Continuous U :=
    hwc.comp_continuous (continuous_real_toNNReal.min continuous_const)
      fun s => hlt _ (min_le_right _ _)
  have hU0 : U 0 = 0 := by simp [hUdef, hw0]
  have hUw : ∀ s : ℝ, 0 ≤ s → s < T → U s = w s.toNNReal := fun s hs hsT => by
    simp only [hUdef]
    rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hsT.le)]
  have hηR := isLoewnerTraceLT_of_agree hη le_rfl hUw
  have hle : ∀ s : ℝ, s ∈ Icc (0 : ℝ) t → (s.toNNReal : ℝ≥0∞) < ζ := fun s hs =>
    hlt _ (Real.toNNReal_le_iff_le_coe.2 (hs.2.trans htR.le))
  have hreal : ∀ x : ℝ, traceFn w ((t : ℝ).toNNReal) = x → False := fun x hx => by
    rw [Real.toNNReal_coe] at hx
    rw [hx, Complex.ofReal_im] at him
    exact lt_irrefl _ him
  constructor
  · intro i heq
    obtain ⟨hcc, hue, hi, hn⟩ := centredPkg hwc (hvLc i) (fun s hs => ((hI s hs).1 i).1)
      (fun s hs => ((hI s hs).1 i).2) (hvolL i) hTζ.le hUw t.coe_nonneg htR
    obtain ⟨x, hx, -, -⟩ := hηR.exists_tip_real_of_collision_left hU hU0 t.coe_nonneg htR hcc
      (fun s hs => sub_nonpos.2 ((hord _ (hle s hs)).2.1 i)) hue hi hn (by simp [heq])
    exact hreal x hx
  · intro i heq
    obtain ⟨hcc, hue, hi, hn⟩ := centredPkg hwc (hvRc i) (fun s hs => ((hI s hs).2 i).1)
      (fun s hs => ((hI s hs).2 i).2) (hvolR i) hTζ.le hUw t.coe_nonneg htR
    obtain ⟨x, hx, -, -⟩ := hηR.exists_tip_real_of_collision_right hU hU0 t.coe_nonneg htR hcc
      (fun s hs => sub_nonneg.2 ((hord _ (hle s hs)).2.2.1 i)) hue hi hn (by simp [heq])
    exact hreal x hx

end IGBlueprint.PrintedIV.R4A
