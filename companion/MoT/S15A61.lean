import MoT.S15A6A
import MoT.S15A6B

/-!
# 15.A61: trivial germs (`21-thin` 118-127, 168-196)

Proofs: (a), (c) `S15A6A`, (b) `S15A6B`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper.GermZeroOne (IsTrivialSigma)
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A6

open MoT.Anc MoT.Sk15

/-- **15.A61, trivial germs.** (a) The joint germ of the field `G` and of an independent chord is trivial. (b) The germ at label `0` of the Poisson
chain is trivial. (c) If `ν ≪ μ` and the decreasing σ-algebras `F n` have trivial intersection under `μ`, then `ν` and `μ` differ on `F n` by `o(1)` in
total variation. -/
theorem trivial_germs {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    (∀ l r : ℝ, -2 < l → -2 < r → IsTrivialSigma (⨅ δ : {δ : ℝ // 0 < δ}, MeasurableSpace.comap
      (fun p : HField × Curve => (near δ.1 p.1, p.2.stub δ.1)) inferInstance) ((modelH 0).prod (adjLaw (γ ^ 2) l r))) ∧
    (∀ w : ℝ, 0 < w → w < γ ^ 2 / 2 → IsTrivialSigma (⨅ δ : {δ : ℝ // 0 < δ}, MeasurableSpace.comap (labelsBelow δ.1) inferInstance)
      (thinRaw γ w)) ∧
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ ν : Measure Ω) (F : ℕ → MeasurableSpace Ω), IsProbabilityMeasure μ → IsProbabilityMeasure ν →
      ν ≪ μ → Antitone F → (∀ n, F n ≤ mΩ) → IsTrivialSigma (⨅ n, F n) μ →
      Tendsto (fun n => ⨆ A : {A : Set Ω // MeasurableSet[F n] A}, |ν.real A.1 - μ.real A.1|) atTop (𝓝 0) :=
  ⟨fun l r => joint_germ hγ l r, fun w _ _ => thin_germ γ w, density_germ⟩

end MoT.S15A6
