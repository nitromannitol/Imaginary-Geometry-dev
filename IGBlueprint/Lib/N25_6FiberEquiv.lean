import IGBlueprint.Lib.N22_1GivenIntensity
import IGBlueprint.Laws
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N25_6
open IGBlueprint

/-- Equivalent joint observations have equivalent actual conditional
kernels for almost every record. The common record parameter is kept
through all later chart-dependent reads. -/
theorem kernel_equiv_of_joint {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountableOrCountablyGenerated X Y]
    {μ ν : Measure (X×Y)} {K L : Kernel X Y} [IsMarkovKernel K] [IsMarkovKernel L]
    [SigmaFinite (μ.map Prod.fst)] [SigmaFinite (ν.map Prod.fst)]
    (hK : Given μ Prod.fst Prod.snd K) (hL : Given ν Prod.fst Prod.snd L)
    (hEq : Equivalent μ ν) : ∀ᵐ x∂μ.map Prod.fst,Equivalent (K x) (L x) := by
  have hμ := N22_1.given_sigmaFinite_pair measurable_fst measurable_snd hK
  have hν := N22_1.given_sigmaFinite_pair measurable_fst measurable_snd hL
  change μ.map id=μ.map Prod.fst ⊗ₘ K at hμ
  change ν.map id=ν.map Prod.fst ⊗ₘ L at hν
  rw [Measure.map_id] at hμ hν
  have h₁ : μ.map Prod.fst ⊗ₘ K ≪ ν.map Prod.fst ⊗ₘ L := by
    rw [←hμ,←hν]
    exact hEq.1
  have h₂ : ν.map Prod.fst ⊗ₘ L ≪ μ.map Prod.fst ⊗ₘ K := by
    rw [←hμ,←hν]
    exact hEq.2
  exact h₁.kernel_of_compProd.and ((hEq.1.map measurable_fst).ae_le h₂.kernel_of_compProd)

/-- The exact positive Radon–Nikodym seam density changes the intensity
without changing its null sets, including the retained ray/field
joint. The density depends on the actual retained field observation. -/
theorem joint_equiv_of_positive_observation_tilt {X Y Z : Type}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ ν : Measure (X×Y)} {W Q : Measure Y} {f : Y→Z} (hf : Measurable f)
    [SigmaFinite (W.map f)] [SigmaFinite (Q.map f)]
    (hW : μ.map Prod.snd=W) (hEq : Equivalent Q W)
    (hν : ν=μ.withDensity (((Q.map f).rnDeriv (W.map f)) ∘ f ∘ Prod.snd)) :
    Equivalent μ ν := by
  let d : Z→ℝ≥0∞ := (Q.map f).rnDeriv (W.map f)
  have hd : Measurable d := Measure.measurable_rnDeriv _ _
  have hposZ : ∀ᵐ z∂W.map f,d z≠0 :=
    (Measure.rnDeriv_pos' (hEq.2.map hf)).mono fun _ h=>h.ne'
  have hposY : ∀ᵐ y∂W,d (f y)≠0 := ae_of_ae_map hf.aemeasurable hposZ
  have hpos : ∀ᵐ p∂μ,d (f p.2)≠0 :=
    ae_of_ae_map measurable_snd.aemeasurable (hW.symm ▸ hposY)
  rw [hν]
  exact ⟨withDensity_absolutelyContinuous' (hd.comp (hf.comp measurable_snd)).aemeasurable hpos,
    withDensity_absolutelyContinuous _ _⟩

end IGBlueprint.Lib.N25_6
