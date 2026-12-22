import IGBlueprint.Lib.ExtMillerWuWinC
import IGBlueprint.Lib.ExtMillerWuUnif
import QuantumZipper.Proofs.RS.TraceShift

/-!
# Miller–Wu, intersection dimension: windows of the forward inverse map at all scales
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open QuantumZipper QuantumZipper.RS InteractingSLE QuantumZipper.UnzipInvariance
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.ExtMillerWu

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {κ r : ℝ}

/-- The scaled path. -/
def sB (s : ℝ≥0) (B : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ := fun t ω => (√((s ^ 2 : ℝ≥0) : ℝ))⁻¹ * B (s ^ 2 * t) ω

omit mΩ in
theorem sB_eq (s : ℝ≥0) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : sB s B t ω = B (s ^ 2 * t) ω / s := by
  rw [sB, NNReal.coe_pow, Real.sqrt_sq s.coe_nonneg, inv_mul_eq_div]

theorem Gb.scale (h : Gb P B) {s : ℝ≥0} (hs : 0 < s) : Gb P (sB s B) :=
  ⟨h.bm.smul (pow_pos hs 2).ne', fun ω => continuous_const.mul ((h.c ω).comp (continuous_const.mul continuous_id)),
    fun t => (h.m _).const_mul _, fun ω => by rw [sB_eq, mul_zero, h.z, zero_div]⟩

theorem Gb.rev (h : Gb P B) (τ : ℝ≥0) : Gb P (revBM B τ) := by
  have h1 : ∀ s ω, revBM B τ s ω = B (τ - s) ω + B (max s τ) ω - 2 * B τ ω := revBM_apply B τ
  refine ⟨(isBrownianReal_revBM h.bm h.c τ).toIsPreBrownianReal, fun ω => ?_, fun t => ?_, fun ω => ?_⟩
  · simp only [h1]
    exact (((h.c ω).comp (continuous_const.sub continuous_id)).add ((h.c ω).comp
      (continuous_id.max continuous_const))).sub continuous_const
  · have : revBM B τ t = fun ω => B (τ - t) ω + B (max t τ) ω - 2 * B τ ω := funext (h1 t)
    rw [this]
    exact ((h.m _).add (h.m _)).sub ((h.m _).const_mul 2)
  · rw [h1, tsub_zero, max_eq_right zero_le]; ring

theorem Win.congr {h h' : ℂ → ℂ} {α η a x₀ x₁ c₀ L₀ b R ε : ℝ} (hh : ∀ z ∈ QuantumZipper.H, h z = h' z)
    (H : Win h α η a x₀ x₁ c₀ L₀ b R ε) : Win h' α η a x₀ x₁ c₀ L₀ b R ε := by
  obtain ⟨y, S, l, r, w, hy, hyε, hF, hS⟩ := H
  have e : ∀ x, h (zp x y) = h' (zp x y) := fun x => hh _ hy
  simp only [e] at hF hS
  exact ⟨y, S, l, r, w, hy, hyε, hF, hS⟩

/-- **Windows of the forward inverse map**, with constants that do not depend on the scale. -/
theorem win_fwd [IsProbabilityMeasure P] (hκ : 0 < κ) (hκ4 : κ < 4) (hr0 : 0 ≤ r) (hr : r < 1 / 2)
    (hag : gg κ r < rsLam κ r) {α η : ℝ} (hα : 0 ≤ α) (hη : 0 ≤ η)
    (hs : rsLam κ r - gg κ r + α + η < 1) :
    ∃ (T : ℝ≥0) (c₀ L₀ b R p : ℝ), 0 < T ∧ 0 < c₀ ∧ 0 < L₀ ∧ 0 < b ∧ 0 < p ∧ ∀ B : ℝ≥0 → Ω → ℝ, Gb P B →
      ∀ s : ℝ≥0, 0 < s → ∃ A : Set Ω, MeasurableSet A ∧ ENNReal.ofReal p ≤ P A ∧
        ∀ ω ∈ A, ∃ᶠ n : ℕ in atTop, Win (fun z => fwdMapInv (drive κ B ω) (s ^ 2 * T) (s * z) / s) α η
          (rsLam κ r) 4 5 c₀ L₀ b R (1 / ((n : ℝ) + 1)) := by
  obtain ⟨T, c₀, L₀, b, R, p, hT, hc₀, hL₀, hb, hp, hw⟩ := win_prob (P := P) hκ hκ4 hr0 hr hag hα hη hs
  refine ⟨T, c₀, L₀, b, R, p, hT, hc₀, hL₀, hb, hp, fun B h s hs => ?_⟩
  have h2 := (h.scale hs).rev T
  choose A hAm hAp hA using fun n : ℕ => hw _ h2 (1 / ((n : ℝ) + 1)) (by positivity)
  refine ⟨limsup A atTop, MeasurableSet.measurableSet_limsup hAm, ?_, fun ω hω => ?_⟩
  · exact le_limsup_measure hAm (Eventually.of_forall hAp)
  · rw [mem_limsup_iff_frequently_mem] at hω
    refine hω.mono fun n hn => (hA n ω hn).congr fun z hz => ?_
    have h3 := fwdMapInv_drive_eq_revMap_revBM κ (sB s B) (t := T) T.coe_nonneg ((h.scale hs).c ω)
      ((h.scale hs).z ω) hz
    rw [Real.toNNReal_coe] at h3
    rw [← h3, ← fwdMapInv_scale (h.dc κ ω) (h.d0 κ ω) (by exact_mod_cast hs) T.coe_nonneg hz]
    congr 1
    funext t
    simp only [drive, sB_eq]
    rw [Real.toNNReal_mul (by positivity), ← mul_div_assoc]
    congr 3
    rw [← NNReal.coe_pow, Real.toNNReal_coe]

end IGBlueprint.Lib.ExtMillerWu
