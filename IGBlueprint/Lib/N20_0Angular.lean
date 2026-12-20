import IGBlueprint.Lib.N20_1R
import IGBlueprint.Lib.N21_3

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N20_0

open OneRad N20_1R

/-- The unnormalized whole-plane driver lift from the uniform phase coordinate,
bilateral noise and sided gap. -/
def phaseDriver (q ρ μ θ : ℝ) (B X : ℝ → ℝ) (t : ℝ) : ℝ :=
  θ + 2 / (ρ + 2) * (Real.sqrt q * B t + q * μ * t) - ρ / (ρ + 2) * X t

/-- Fix the real lift at time zero by the principal angular representative. -/
def normalizedPhaseDriver (q ρ μ θ : ℝ) (B X : ℝ → ℝ) (t : ℝ) : ℝ :=
  phaseDriver q ρ μ θ B X t + fracTurn (phaseDriver q ρ μ θ B X 0) - phaseDriver q ρ μ θ B X 0

theorem normalizedPhaseDriver_zero (q ρ μ θ : ℝ) (B X : ℝ → ℝ) :
    normalizedPhaseDriver q ρ μ θ B X 0 = fracTurn (phaseDriver q ρ μ θ B X 0) := by
  unfold normalizedPhaseDriver
  ring

/-- The lift normalization leaves the increments unchanged. In the exterior
clock the driver has the expected one-force drift. -/
theorem phaseDriver_delta {q ρ μ θ : ℝ} (hρ : -2 < ρ) {B X : ℝ → ℝ} {s : ℝ}
    (hX : GoodGap q ρ μ (X s) (fun u : ℝ≥0 => B (s + u) - B s) (fun u : ℝ≥0 => X (s + u)))
    (u : ℝ≥0) :
    normalizedPhaseDriver q ρ μ θ B X (s + u) - normalizedPhaseDriver q ρ μ θ B X s =
      Real.sqrt q * (B (s + u) - B s) + q * μ * u - ρ / 2 * cotInt (fun t => X (s + t)) u := by
  have hd := hX.2.2.2 u
  change X (s + u) = X s - Real.sqrt q * (B (s + u) - B s) - q * μ * u +
    (ρ + 2) / 2 * cotInt (fun t => X (s + t)) u at hd
  have hn : ρ + 2 ≠ 0 := by linarith
  simp only [normalizedPhaseDriver, phaseDriver]
  rw [hd]
  field_simp
  ring

/-- The reciprocal cut has reflected gap, reversed angular drift and the
opposite Brownian sign. This solves the frozen reciprocal word itself. -/
theorem inward_solves_phaseDriver {q ρ μ θ : ℝ} (hρ : -2 < ρ) {B X : ℝ → ℝ} {η : ℝ → ℂ} {s : ℝ}
    (hB : Continuous B)
    (hX : GoodGap q ρ μ (X s) (fun u : ℝ≥0 => B (s + u) - B s) (fun u : ℝ≥0 => X (s + u))) :
    let a : PlaneRay := ⟨normalizedPhaseDriver q ρ μ θ B X, X, η⟩
    (a.inward s).solves q (-μ) (a.initial ρ s) (fun u => -(B (s + u) - B s)) := by
  let a : PlaneRay := ⟨normalizedPhaseDriver q ρ μ θ B X, X, η⟩
  let Y : Angle := fun t => 2 * π - X (s + t)
  let C : Angle := fun t => -(B (s + t) - B s)
  have hYc : Continuous Y := continuous_const.sub hX.1
  have hy (u : ℝ≥0) : Y u ∈ Icc 0 (2 * π) :=
    ⟨by dsimp [Y]; linarith [(hX.2.1 u).2], by dsimp [Y]; linarith [(hX.2.1 u).1]⟩
  have hnc (u : ℝ≥0) : noCollisionTime Y u := N21_3.noCollisionTime_reflect (hX.2.2.1 u)
  have hcot (u : ℝ≥0) : cotInt Y u = -cotInt (fun t => X (s + t)) u := by
    simp only [cotInt, Y, N21_3.cot_two_pi_sub, intervalIntegral.integral_neg]
  have hW (u : ℝ≥0) : (a.inward s).W u = a.w s + Real.sqrt q * C u + q * (-μ) * u -
      ρ / 2 * cotInt Y u := by
    change a.w s - (a.U (s + u) - a.U s) = _
    rw [show a.U (s + u) - a.U s = _ from phaseDriver_delta (θ := θ) hρ hX u, hcot]
    dsimp [C]
    ring
  have hV (u : ℝ≥0) : (a.inward s).V 0 u = a.v s + cotInt Y u := by
    simp only [PlaneRay.inward, if_pos rfl]
    have hd := hX.2.2.2 u
    change X (s + u) = X s - Real.sqrt q * (B (s + u) - B s) - q * μ * u +
      (ρ + 2) / 2 * cotInt (fun t => X (s + t)) u at hd
    change a.w s - (a.U (s + u) - a.U s) - X (s + u) = a.w s - X s + cotInt Y u
    rw [show a.U (s + u) - a.U s = _ from phaseDriver_delta (θ := θ) hρ hX u, hcot, hd]
    ring
  have hgap : G (a.inward s) 1 = Y := by
    funext t
    simp only [G, PlaneRay.inward, if_true, Int.cast_one, mul_one, Y]
    change a.w s - (a.U (s + t) - a.U s) - X (s + t) + 2 * π - (a.w s - (a.U (s + t) - a.U s)) = _
    ring
  change (a.inward s).solves q (-μ) (a1 (a.w s) (a.v s) ρ 1) C
  apply (solves_iff (a.inward s) q (-μ) C).2
  unfold NF
  rw [hgap]
  have hV₀ : (a.inward s).V 0 = fun u => a.v s + cotInt Y u := funext hV
  have hW₀ : (a.inward s).W = fun u => a.w s + Real.sqrt q * C u + q * (-μ) * u -
      ρ / 2 * cotInt Y u := funext hW
  have hCc : Continuous C :=
    ((hB.comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const).neg
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun u _ => ⟨hy u, ?_, ⟨hnc u, ?_⟩, ?_⟩⟩
  · rw [hW₀]
    exact (((continuous_const.add (continuous_const.mul hCc)).add
      (continuous_const.mul NNReal.continuous_coe)).sub
      (continuous_const.mul (continuous_cotInt hYc hnc)))
  · intro i
    by_cases hi : i = 0
    · rw [hi, hV₀]
      exact continuous_const.add (continuous_cotInt hYc hnc)
    · simpa only [PlaneRay.inward, if_neg hi] using (continuous_const : Continuous (fun _ : ℝ≥0 => (0 : ℝ)))
  · intro i hi
    have he : i ≠ 0 := by omega
    simp [PlaneRay.inward, he]
  · intro u hu
    simp [PlaneRay.inward] at hu
  · have hone (p : Prop) [Decidable p] : ¬ (if p then ρ else 0) ≤ -2 := by split <;> linarith
    simp only [PlaneRay.inward, ENNReal.coe_ne_top, hone, or_self]
  · simpa only [add_zero] using hV u
  · rw [hW u]
    ring

end IGBlueprint.Lib.N20_0
