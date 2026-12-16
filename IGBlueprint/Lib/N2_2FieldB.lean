import IGBlueprint.Lib.N2_2Green5

/-!
# Node 2.2, item 3: the bracket clause of `FieldMartAt` for the signed coupling

For the signed coupling and a time `τ` before the lifetime almost surely, the Green identity of the stage
(`N2_2Green.green_stage`) holds at `τ` for almost every sample (`fieldMartAt_bracket`), and the tested Green energy
up to `τ` is at most the half-plane one (`integral_sq_le_greenCov`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Function
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N2_2FieldB

open IGBlueprint IGBlueprint.Lib.N2_2Green

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- Path regularity of the signed coupling: almost surely a generating trace, a continuous driver before the
lifetime and a driver starting at `0`. -/
theorem ae_path {q : ℝ} {w : Word} {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage}
    {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField} (hC : SignedCoupling q w P F X B h) :
    ∀ᵐ ω ∂P, InteractingSLE.IsGeneratingTrace (X ω).W (X ω).life (X ω).η ∧
      ContinuousOn (X ω).W {s | (s : ℝ≥0∞) < (X ω).life} ∧ (X ω).W 0 = 0 := by
  filter_upwards [hC.2.2, hC.2.1.1.2.2.2.2] with ω h1 h2
  exact ⟨h1, h2.2.2.2.1, h2.1⟩

theorem toNNReal_lt_of_lt {τ T : ℝ≥0∞} (h : τ < T) : ((τ.toNNReal : ℝ≥0) : ℝ≥0∞) < T := by
  rw [ENNReal.coe_toNNReal (ne_top_of_lt h)]; exact h

/-- **The bracket clause of `FieldMartAt`.** -/
theorem fieldMartAt_bracket {q : ℝ} {w : Word} {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
    {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField} (hC : SignedCoupling q w P F X B h)
    {τ : Ω → ℝ≥0∞} (hτ : ∀ᵐ ω ∂P, τ ω < (X ω).life) (φ ψ : HTest) :
    ∀ᵐ ω ∂P,
      (∫ t in (0 : ℝ)..(τ ω).toReal, against (chordPoisson (X ω).toDrive t.toNNReal) φ *
          against (chordPoisson (X ω).toDrive t.toNNReal) ψ) =
        greenCov (points hWin) φ ψ - greenCov (H \ (H ∩ (X ω).track (τ ω).toNNReal)) φ ψ := by
  filter_upwards [ae_path hC, hτ] with ω hp hτω
  have := (green_stage (X ω) hp.1 hp.2.1 hp.2.2 (toNNReal_lt_of_lt hτω) φ ψ).2
  simpa only [ENNReal.coe_toNNReal_eq_toReal] using this

/-- The tested Green energy up to `τ` is at most the half-plane one. -/
theorem integral_sq_le_greenCov {q : ℝ} {w : Word} {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
    {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField} (hC : SignedCoupling q w P F X B h)
    {τ : Ω → ℝ≥0∞} (hτ : ∀ᵐ ω ∂P, τ ω < (X ω).life) (φ : HTest) :
    ∀ᵐ ω ∂P, (∫ t in (0 : ℝ)..(τ ω).toReal, against (chordPoisson (X ω).toDrive t.toNNReal) φ ^ 2) ≤
      greenCov (points hWin) φ φ := by
  filter_upwards [ae_path hC, hτ] with ω hp hτω
  have := green_stage_le (X ω) hp.1 hp.2.1 hp.2.2 (toNNReal_lt_of_lt hτω) φ
  simpa only [ENNReal.coe_toNNReal_eq_toReal] using this

end IGBlueprint.Lib.N2_2FieldB
