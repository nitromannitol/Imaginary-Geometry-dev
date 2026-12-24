import IGBlueprint.Lib.N79_1FedPteTxt

/-!
# Node 79.1: the texts for `LateDoorS` (parts O1a, O1c, O1d; O1b is `N79_1FedPtb.doorSide`)

* `RunsAtS`, `DoorRunS κ` (O1a): `RunsAt`, `DoorRun κ`, and the root of the line is between the tip and the contact.
* `GoesOnAt` (O1c): the rule at one real point. `LateMeasS` (O1d): `LateMeas` with `LatePlusS`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1FedPtc

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedPsd IGBlueprint.Lib.N79_1FedPtd IGBlueprint.Lib.N79_1FedPte
open IGBlueprint.AnnularCut (halfDisc)
open IGBlueprint.Lib.N24_2Fin (pc pd)
open IGBlueprint.Lib.N23_1 (radialCoverTip)

attribute [local instance] N22_1Fin.fldStd

/-- `RunsAt` at the point `f ξ`, and the root `-y` of the line is on the side of the contact `ξ` on which the tip `w` is. -/
def RunsAtS (q val : ℝ) (c ε : ℚ) (f : ℂ → ℂ) (G : Fld (halfDisc c ε)) (T : ℝ≥0 → ℂ) (v₀ : ℝ≥0) (w ξ : ℝ) : Prop :=
  ∃ c' ε' y : ℚ, 0 < ε' ∧ |(c' : ℝ) - c| + ε' ≤ ε ∧ |(y : ℝ) - c'| < ε' ∧ ((N79_1FedPsd.flat val).word q (-(y : ℝ)) 0).ready ∧ 0 < ((f ξ).re - w) * (ξ + y) ∧
    ∃ (t₁ t₂ : ℝ) (D : ℝ → ℂ), 0 ≤ t₁ ∧ t₁ < v₀ ∧
    v₀ < t₂ ∧ ContinuousOn D (Icc t₁ t₂) ∧ (∀ u ∈ Icc t₁ t₂, 0 ≤ (D u).im ∧ ‖D u + (c' : ℝ)‖ < ε' ∧ T u.toNNReal = f (D u)) ∧
      (Curve.ofFun fun u => pt (D (t₁ + (t₂ - t₁) * u))).subarc (flatLine q val c' ε' y (restrictField (halfDisc c' ε') G))

/-- **Part O1a: `DoorRun` with the side of the root.** -/
def DoorRunS (κ : ℝ) : Prop := ∀ p : PairParameters, p.good → ∀ L : CircleWord → Measure DiskPair, DiskKernels p.q 0 (refC p) L →
  ∀ w v : ℝ, (CircleWord.reciprocal w v p.ρ).legal → v + 2 * π - w ∈ Icc 0 (2 * π) → ∀ (c ε : ℚ) (f : ℂ → ℂ) (a : ℂ → ℝ), Into c ε f a → OffMarks c ε w v f →
    ∀ val : ℝ, Below (L (CircleWord.reciprocal w v p.ρ)) val c ε (fun x => discRead p.q ((CircleWord.reciprocal w v p.ρ).strength p.q) c ε f a x.2) →
      ∀ b : ℚ≥0, (2 * b : ℝ) ≤ κ^2 → ∀ᵐ x ∂L (CircleWord.reciprocal w v p.ρ), Short κ 0 b x.1 → ∀ v₀ : ℝ≥0, 0 < v₀ → v₀ ≤ (b : ℝ≥0) → ∀ ξ : ℝ, |ξ + c| < ε →
        radialCoverTip x.1.W v₀ = f ξ →
          RunsAtS p.q val c ε f (discRead p.q ((CircleWord.reciprocal w v p.ρ).strength p.q) c ε f a x.2) (radialCoverTip x.1.W) v₀ w ξ

/-- `L'` goes on in `Z` from the real point `x`. -/
def GoesOnAt (L' : Curve) (Z : Set Sph) (x : ℝ) : Prop := ∀ σ₁ σ₂ : ℝ, 0 ≤ σ₁ → σ₁ < σ₂ → σ₂ < 1 → L'.run σ₂ = pt x → (∀ σ ∈ Icc σ₁ σ₂, L'.run σ ∈ Z) →
  ∃ σ₃, σ₂ < σ₃ ∧ σ₃ ≤ 1 ∧ ∀ σ ∈ Icc σ₂ σ₃, L'.run σ ∈ Z

/-- **Part O1d: `LatePlusS` is an event for each single door.** -/
def LateMeasS : Prop := ∀ (p : PairParameters) (I : AnnularCut), p.good → I.marked → I.separated → TipRead I → ∀ x ∈ Ioo 0 I.modulus,
  ∀ L : CircleWord → Measure DiskPair, IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L → ∀ V, Reader V → ∀ c ε : ℚ, 0 < ε →
    2 * (ε : ℝ) < min π I.modulus → (ε : ℝ) < mid I x → ∀ (κ : ℝ) (s b : ℚ≥0) (k : ℤ) (o ρ : ℚ), 0 < ρ → |(o : ℝ) + c| + ρ < ε →
      ∃ S : Door → Set Cod, (∀ (d : Door) (μ : Measure Cod) [IsFiniteMeasure μ], NullMeasurableSet (S d) μ) ∧
        ∀ᵐ z ∂(L (refWord p I)).map pc, ∀ d : Door, z ∈ S d ↔ LatePlusS p I x V c ε κ s b k o ρ d z

end IGBlueprint.Lib.N79_1FedPtc
