import IGBlueprint.Ends
import IGBlueprint.Lib.N6_1

/-!
# Node 6.1: the assembly (item 3)

From a stopped density with second moment at most `exp b` and an energy bound `b ≤ K δ²`
(the deterministic drift-energy bound of the printed proof, IG.tex 2290-2305), both parts of
node 6.1 follow: equivalence from the a.e. positive density, and `tv ≤ √(exp(Kδ²) - 1) ≤ C δ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N6_1

open IGBlueprint

/-- The density statement of item 1, with an abstract energy bound `b`. -/
def DensityBound (q : ℝ) (b : Boxes → Word → Word → ℝ → ℝ) (L : Boxes) (w v : Word) (δ : ℝ) :
    Prop :=
  ∃ ρ : Curve → ℝ, (∀ c, 0 ≤ ρ c) ∧ IsProbabilityMeasure (L.stopped q w) ∧
    Integrable ρ (L.stopped q w) ∧ Integrable (fun c => ρ c ^ 2) (L.stopped q w) ∧
    ∫ c, ρ c ∂(L.stopped q w) = 1 ∧ (∀ᵐ c ∂(L.stopped q w), 0 < ρ c) ∧
    L.stopped q v = weight (L.stopped q w) ρ ∧
    ∫ c, ρ c ^ 2 ∂(L.stopped q w) ≤ Real.exp (b L w v δ)

/-- `exp x - 1 ≤ x exp x` for `x ≥ 0`. -/
theorem exp_sub_one_le (x : ℝ) : Real.exp x - 1 ≤ x * Real.exp x := by
  have h := Real.add_one_le_exp (-x)
  have he : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  have hp := Real.exp_pos x
  nlinarith

/-- **Assembly of node 6.1** from the stopped density and the energy bound. -/
theorem n6_1_of_density (q : ℝ) (b : Boxes → Word → Word → ℝ → ℝ)
    (hdens : ∀ (L : Boxes) (w v : Word) (δ : ℝ), L.comparison w v δ → DensityBound q b L w v δ)
    (hb : ∀ (n : ℕ) (B : ℝ), 0 < B → ∃ K : ℝ, 0 ≤ K ∧ ∀ (L : Boxes) (w v : Word) (δ : ℝ),
      L.comparison w v δ → w.limited n B → v.limited n B → b L w v δ ≤ K * δ ^ 2) :
    (∀ (L : Boxes) (w v : Word) (δ : ℝ), L.comparison w v δ →
      Equivalent (L.stopped q w) (L.stopped q v)) ∧
    ∀ (n : ℕ) (B : ℝ), 0 < B → ∃ C : ℝ, 0 < C ∧
      ∀ (L : Boxes) (w v : Word) (δ : ℝ), L.comparison w v δ → w.limited n B → v.limited n B →
        tv (L.stopped q w) (L.stopped q v) ≤ C*δ := by
  refine ⟨fun L w v δ h => ?_, fun n B hB => ?_⟩
  · obtain ⟨ρ, -, -, hint, -, -, hpos, heq, -⟩ := hdens L w v δ h
    refine ⟨?_, ?_⟩
    · rw [heq]
      refine withDensity_absolutelyContinuous' hint.aemeasurable.ennreal_ofReal ?_
      filter_upwards [hpos] with c hc
      exact (ENNReal.ofReal_pos.2 hc).ne'
    · rw [heq]; exact withDensity_absolutelyContinuous _ _
  · obtain ⟨K, hK0, hK⟩ := hb n B hB
    refine ⟨√(K * Real.exp (K / 16)) + 1, by positivity, fun L w v δ h hw hv => ?_⟩
    obtain ⟨ρ, hρ0, hP, hint, hint2, h1, -, heq, hsq⟩ := hdens L w v δ h
    have hδ0 : 0 ≤ δ := h.2.1
    have hδ1 : δ ≤ 1 / 4 := h.2.2.1
    rw [heq]
    refine (tv_weight_le _ hρ0 hint hint2 h1).trans ?_
    have hbK := hK L w v δ h hw hv
    set x := K * δ ^ 2 with hx
    have hx0 : 0 ≤ x := by positivity
    have hx1 : x ≤ K / 16 := by
      have : δ ^ 2 ≤ 1 / 16 := by nlinarith
      nlinarith
    have h2 : ∫ c, ρ c ^ 2 ∂(L.stopped q w) - 1 ≤ δ ^ 2 * (K * Real.exp (K / 16)) := by
      have e1 : Real.exp (b L w v δ) ≤ Real.exp x := Real.exp_le_exp.2 hbK
      have e2 := exp_sub_one_le x
      have e3 : Real.exp x ≤ Real.exp (K / 16) := Real.exp_le_exp.2 hx1
      have e4 : x * Real.exp x ≤ x * Real.exp (K / 16) := mul_le_mul_of_nonneg_left e3 hx0
      rw [hx] at e4
      nlinarith
    calc √(∫ c, ρ c ^ 2 ∂(L.stopped q w) - 1)
        ≤ √(δ ^ 2 * (K * Real.exp (K / 16))) := Real.sqrt_le_sqrt h2
      _ = δ * √(K * Real.exp (K / 16)) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hδ0]
      _ ≤ (√(K * Real.exp (K / 16)) + 1) * δ := by nlinarith

end IGBlueprint.Lib.N6_1
