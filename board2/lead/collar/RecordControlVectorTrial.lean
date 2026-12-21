import IGBlueprint.Lib.N4_1RecordForceGeometry
import IGBlueprint.Lib.N4_1CanonicalLocalize
import IGBlueprint.Lib.N4_1CanonicalClockProcess

/-! All quantities used in bounded protected comparison are canonical
scalar observations of a stopped original driver. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex MeasureTheory
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

variable {nL nR mL mR : ℕ}

def recordSlope (a : ℝ) (K : Set ℂ) (w : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  (deriv (canonicalChart a K w t) (w t)).re

def recordCurvature (q a : ℝ) (K : Set ℂ) (w : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  Real.sqrt q*(deriv (deriv (canonicalChart a K w t)) (w t)).re/2

def recordImageValue (a : ℝ) (K : Set ℂ) (w : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  (canonicalChart a K w t (w t)).re

def recordImageMark (a : ℝ) (K : Set ℂ) (xL : Fin nL → ℝ) (xR : Fin nR → ℝ)
    (eL : Fin mL ↪ Fin nL) (eR : Fin mR ↪ Fin nR) (w : ℝ≥0 → ℝ) (t : ℝ≥0)
    (i : Fin mL ⊕ Fin mR) : ℝ :=
  (canonicalChart a K w t (retainedRecordForces xL xR eL eR w t i)).re

def recordImageInnovation (q a : ℝ) (K : Set ℂ)
    (xL ρL : Fin nL → ℝ) (xR ρR : Fin nR → ℝ)
    (eL : Fin mL ↪ Fin nL) (eR : Fin mR ↪ Fin nR) (w : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  (recordImageValue a K w t-recordImageValue a K w 0-
    ∑ i, (-(Sum.elim (ρL ∘ eL) (ρR ∘ eR)) i/2)*
      (recordImageMark a K xL xR eL eR w t i-recordImageMark a K xL xR eL eR w 0 i))/Real.sqrt q

def recordImageClock (a : ℝ) (K : Set ℂ) (w : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  ∫ u in (0:ℝ)..t, recordSlope a K w u.toNNReal ^ 2

def recordChartDrift (q a : ℝ) (K : Set ℂ)
    (xL ρL : Fin nL → ℝ) (xR ρR : Fin nR → ℝ)
    (eL : Fin mL ↪ Fin nL) (eR : Fin mR ↪ Fin nR) (w : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  chartDrift q (Sum.elim (ρL ∘ eL) (ρR ∘ eR)) (canonicalChart a K w t) (w t)
    (fun i => (retainedRecordForces xL xR eL eR w t i:ℂ))
    (remoteRecordDrift xL ρL xR ρR eL eR w t)

def recordControlVector (q a : ℝ) (K : Set ℂ)
    (xL ρL : Fin nL → ℝ) (xR ρR : Fin nR → ℝ)
    (eL : Fin mL ↪ Fin nL) (eR : Fin mR ↪ Fin nR) (w : ℝ≥0 → ℝ) (t : ℝ≥0) :
    Fin 7 → ℝ :=
  ![recordInnovation q xL ρL xR ρR w t, recordSlope a K w t, recordCurvature q a K w t,
    recordImageInnovation q a K xL ρL xR ρR eL eR w t, recordImageClock a K w t,
    recordChartDrift q a K xL ρL xR ρR eL eR w t, (recordSlope a K w t)⁻¹]

def recordControlEnvelope (q a : ℝ) (K : Set ℂ)
    (xL ρL : Fin nL → ℝ) (xR ρR : Fin nR → ℝ)
    (eL : Fin mL ↪ Fin nL) (eR : Fin mR ↪ Fin nR) (w : ℝ≥0 → ℝ) (σ t : ℝ≥0) : ℝ :=
  ∑ i, |recordControlVector q a K xL ρL xR ρR eL eR w (min t σ) i|

theorem recordControlVector_prefix {w v : ℝ≥0 → ℝ} (hv : Continuous v) {t : ℝ≥0}
    (he : EqOn w v (Icc 0 t))
    (q a : ℝ) (K : Set ℂ) (xL ρL : Fin nL → ℝ) (xR ρR : Fin nR → ℝ)
    (eL : Fin mL ↪ Fin nL) (eR : Fin mR ↪ Fin nR) :
    recordControlVector q a K xL ρL xR ρR eL eR w t=
      recordControlVector q a K xL ρL xR ρR eL eR v t := by
  have hF (u : ℝ≥0) (hu : u≤t) := canonicalChart_prefix (a:=a) (K:=K) (he.mono (Icc_subset_Icc_right hu))
  have hX (u : ℝ≥0) (hu : u≤t) := retainedRecordForces_prefix hv (he.mono (Icc_subset_Icc_right hu)) xL xR eL eR
  have hI : recordImageClock a K w t=recordImageClock a K v t := by
    unfold recordImageClock
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le t.coe_nonneg] at hu
    have hu' := Real.toNNReal_le_iff_le_coe.2 hu.2
    unfold recordSlope
    dsimp only
    rw [hF _ hu',he ⟨bot_le,hu'⟩]
  have hG : recordImageInnovation q a K xL ρL xR ρR eL eR w t=
      recordImageInnovation q a K xL ρL xR ρR eL eR v t := by
    unfold recordImageInnovation recordImageValue recordImageMark
    have h0 : w 0=v 0 := he (show (0:ℝ≥0)∈Icc 0 t from ⟨bot_le,bot_le⟩)
    simp only [hF t le_rfl,hF 0 bot_le,he ⟨bot_le,le_rfl⟩,h0,hX t le_rfl,hX 0 bot_le]
  have hD : recordSlope a K w t=recordSlope a K v t := by
    rw [recordSlope,recordSlope,hF t le_rfl,he ⟨bot_le,le_rfl⟩]
  have hH : recordCurvature q a K w t=recordCurvature q a K v t := by
    rw [recordCurvature,recordCurvature,hF t le_rfl,he ⟨bot_le,le_rfl⟩]
  have hC : recordChartDrift q a K xL ρL xR ρR eL eR w t=
      recordChartDrift q a K xL ρL xR ρR eL eR v t := by
    unfold recordChartDrift
    rw [hF t le_rfl,he ⟨bot_le,le_rfl⟩,hX t le_rfl,remoteRecordDrift_prefix hv he]
  rw [recordControlVector,recordControlVector,recordInnovation_prefix hv he,hD,hH,hG,hI,hC]

theorem recordControlEnvelope_prefix {w v : ℝ≥0 → ℝ} (hv : Continuous v)
    {τ σ σ' : ℝ≥0} (hτ : τ≤σ) (hτ' : τ≤σ') (he : EqOn w v (Icc 0 τ))
    (q a : ℝ) (K : Set ℂ) (xL ρL : Fin nL → ℝ) (xR ρR : Fin nR → ℝ)
    (eL : Fin mL ↪ Fin nL) (eR : Fin mR ↪ Fin nR) :
    EqOn (recordControlEnvelope q a K xL ρL xR ρR eL eR w σ)
      (recordControlEnvelope q a K xL ρL xR ρR eL eR v σ') (Icc 0 τ) := by
  intro t ht
  unfold recordControlEnvelope
  rw [min_eq_left (ht.2.trans hτ),min_eq_left (ht.2.trans hτ'),
    recordControlVector_prefix hv (he.mono (Icc_subset_Icc_right ht.2))]

theorem recordControlEnvelope_zero {w : ℝ≥0 → ℝ} (hw0 : w 0=0)
    (q a : ℝ) (K : Set ℂ) (xL ρL : Fin nL → ℝ) (xR ρR : Fin nR → ℝ)
    (eL : Fin mL ↪ Fin nL) (eR : Fin mR ↪ Fin nR) (σ : ℝ≥0) :
    recordControlEnvelope q a K xL ρL xR ρR eL eR w σ 0=
      recordControlEnvelope q a K xL ρL xR ρR eL eR (fun _ => 0) 0 0 := by
  exact recordControlEnvelope_prefix (show Continuous (fun _ : ℝ≥0 => (0:ℝ)) from continuous_const)
    (τ:=0) bot_le bot_le (fun u hu => by have h : u=0 := le_antisymm hu.2 bot_le; simpa only [h] using hw0)
    q a K xL ρL xR ρR eL eR ⟨bot_le,le_rfl⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.recordControlVector_prefix
#print axioms IGBlueprint.Lib.N4_1.recordControlEnvelope_prefix
#print axioms IGBlueprint.Lib.N4_1.recordControlEnvelope_zero
