import IGBlueprint.Lib.N11_1FinLoc
import IGBlueprint.Lib.N11_1WidPt

/-! # Node 11.1 for wider gates: the uniform trace bound for a finite row of rectangles -/

set_option autoImplicit false

set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory
open Filter
open Topology
open Set
open Function
open LQGMetric
open QuantumZipper
open QuantumZipper.K3
open InteractingSLE (upperHalfPlaneOpens)
open scoped ENNReal

namespace IGBlueprint.Lib.Wid.N11_1FinCov

open IGBlueprint.Lib.N11_1FinCov

variable [Tall]

theorem volume_box_ccells (n : ℕ) {a : ℝ} (_ha : 0 ≤ a) :
    volume (box (ccells n a) 0 Hh) ≤ ENNReal.ofReal (n * (2 * a * Hh)) := by
  have h1 := volume_strip n (p := 0) (q := Hh) _ha Hh_pos.le
  rwa [sub_zero, mul_assoc] at h1

/-- The integral of the squared slope times a bounded weight. -/
theorem slope_int {n : ℕ} {θ : ℝ → ℝ} {L B : ℝ} {A : Set ℝ} (hc : HCut A (ccells n (33 / 10)) θ L)
    {μ : ℂ → ℝ} (hμ0 : ∀ z, 0 ≤ μ z) (hμB : ∀ z, μ z ≤ B) :
    ∫ z in box (ccells n (33 / 10)) 0 Hh, deriv θ z.re ^ 2 * μ z ≤ L ^ 2 * B * (n * (33 / 5 * Hh)) := by
  have hHp := Hh_pos
  have hv := volume_box_ccells n (a := 33 / 10) (by norm_num)
  have hfin : volume (box (ccells n (33 / 10)) 0 Hh) < ⊤ := hv.trans_lt ENNReal.ofReal_lt_top
  have hB0 : 0 ≤ B := (hμ0 0).trans (hμB 0)
  have h1 : ∀ z ∈ box (ccells n (33 / 10)) 0 Hh, ‖deriv θ z.re ^ 2 * μ z‖ ≤ L ^ 2 * B := fun z _ => by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hμ0 z))]
    refine mul_le_mul ?_ (hμB z) (hμ0 z) (sq_nonneg _)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hc.slope _) 2
  refine (le_abs_self _).trans ((norm_setIntegral_le_of_norm_le_const hfin h1).trans ?_)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hv).trans_eq ?_
  rw [ENNReal.toReal_ofReal (by positivity)]
  ring

/-- **The uniform trace bound.** -/
theorem exists_uniform (n : ℕ) : ∃ τ : ℝ, 0 ≤ τ ∧ ∀ (F : ℂ → ℂ) (D V : Set ℂ),
    Gated (cells n 4) Hh F D → IsOpen D → D ⊆ QuantumZipper.H → IsOpen V → V ⊆ D →
    F '' box (cells n (7 / 2)) 0 Hh ⊆ V → ∀ (r : ℕ) (Φ : Fin r → TestOn upperHalfPlaneOpens),
    (∀ i z, Φ i z ≠ 0 → z ∈ F '' box (cells n (31 / 10)) 0 Hh) →
    (∀ i j, zeroGFFTestCov V (Φ i) (Φ j) = if i = j then 1 else 0) →
    ∑ i, (zeroGFFTestCov D (Φ i) (Φ i) - zeroGFFTestCov V (Φ i) (Φ i)) ≤ τ := by
  have hHp := Hh_pos
  obtain ⟨K₁, hK₁, hK⟩ := exists_unif
  obtain ⟨L, hL, hcut⟩ := exists_hcut
  obtain ⟨θ, hθ, hθ1⟩ := hcut n
  refine ⟨(2 * Real.pi)⁻¹ * (L ^ 2 * K₁ * (n * (33 / 5 * Hh))), by positivity,
    fun F D V H hD hDH hV hVD hFV r Φ hs ho => ?_⟩
  have H' : Gated (cells n (7 / 2)) Hh F D := H.mono (isOpen_cells _ _) (cells_mono n (by norm_num))
  have h1 := gate_trace H' hD hDH hθ hV hVD
    ((image_mono (box_mono (ccells_sub n (by norm_num)) 0 Hh)).trans hFV) (μ := fun _ => K₁)
    (fun _ => hK₁.le) measurable_const (B := K₁) (fun _ => le_rfl)
    (fun e he g hg z hz => hK _ F D V H' hD hDH hV hVD (mapsTo_iff_image_subset.2 hFV) e he g hg z
      (box_mono (ccells_sub n (by norm_num)) 0 Hh hz) (near_cells hz.1))
    (cells_mono n (by norm_num)) hθ1 Φ hs ho
  exact h1.trans (mul_le_mul_of_nonneg_left
    (slope_int hθ (fun _ => hK₁.le) fun _ => le_rfl) (by positivity))

end IGBlueprint.Lib.Wid.N11_1FinCov
