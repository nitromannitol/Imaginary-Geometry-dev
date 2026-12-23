import IGBlueprint.S56BanksData

/-!
# Node 56.14: the steps, and the statement from them

The node compares formulas only: no field, no path and no dimension of a set occurs in it. `DriftStep`: the disk coordinate.
`HeightStep`: the forced height. `DimStep`: the one-sided formula at a height `X * lam K`. `OtherStep`: the free side at the
first level. `EightStep`: the height at `K = 8`, `ρ = 2`. Each step stands alone; `n56_14_of_steps` is the statement.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N56_14Fin

/-- The text of the shared main (`IGBlueprint/S56Banks.lean`), written out. -/
def Shared56_14 : Prop :=
  ∀ (K ρ β : ℝ) (j : ℕ), 4 < K → crit K < ρ → 1 ≤ j →
    let μ := -(inwardSeed K ((ρ+2)*lam K) (-β)).μ
    let k := dual K
    let Δ := forcedHeight K ρ j
    μ = -β/Real.sqrt K ∧ K*μ = -Real.sqrt K*β ∧
    (K = 8 → β = 1 → K*μ = -Real.sqrt 8 ∧ K*β = 8) ∧
    Δ = j*((ρ+2)*lam K) - period k/2 ∧
    (Δ ∈ Ioo 0 (2*lam K) → oneSidedDimension k Δ = circleDimension K ρ j) ∧
    (K < 8 → otherHeight K ρ 1 ∈ Ioo 0 (2*lam K) ∧
      oneSidedDimension k (otherHeight K ρ 1) = 2-8/K) ∧
    otherHeight 8 2 2 = 4*lam 8

/-- The disk coordinate of the seed with the logarithm `-β`. -/
def DriftStep : Prop := ∀ K r β : ℝ, 0 < K →
  -(inwardSeed K r (-β)).μ = -β/Real.sqrt K ∧ K*(-(inwardSeed K r (-β)).μ) = -Real.sqrt K*β

/-- The forced height is `j` gaps less half a period. -/
def HeightStep : Prop := ∀ (K ρ : ℝ) (j : ℕ), 0 < K →
  forcedHeight K ρ j = j*((ρ+2)*lam K) - period (dual K)/2

/-- The one-sided formula at the height `lam K * X`; no restriction on `X`. -/
def DimStep : Prop := ∀ K X : ℝ, 0 < K →
  oneSidedDimension (dual K) (lam K*X) = 1 - X*(X+K/2-2)/K

/-- The height of the free side at the first level. -/
def OtherStep : Prop := ∀ K ρ : ℝ, 4 < K → K < 8 → otherHeight K ρ 1 ∈ Ioo 0 (2*lam K)

/-- The height at `K = 8`, `ρ = 2`, level two. -/
def EightStep : Prop := otherHeight 8 2 2 = 4*lam 8

theorem n56_14_of_steps (h1 : DriftStep) (h2 : HeightStep) (h3 : DimStep) (h4 : OtherStep) (h5 : EightStep) :
    Shared56_14 := by
  intro K ρ β j hK _ _
  have h0 : 0 < K := by linarith
  have hd := h1 K ((ρ+2)*lam K) β h0
  refine ⟨hd.1, hd.2, ?_, h2 K ρ j h0, fun _ => ?_, fun h8 => ⟨h4 K ρ hK h8, ?_⟩, h5⟩
  · rintro rfl rfl
    exact ⟨by rw [hd.2, mul_one], by norm_num⟩
  · rw [forcedHeight, h3 K _ h0, circleDimension]
    congr 2
    ring
  · rw [otherHeight, h3 K _ h0]
    field_simp
    push_cast
    ring

end IGBlueprint.Lib.N56_14Fin
