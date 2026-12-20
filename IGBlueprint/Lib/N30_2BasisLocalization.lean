import IGBlueprint.Lib.N30_2GaussianSeries
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-! A Hilbert--Schmidt image of an isonormal process is an actual
Hilbert-valued L² random variable, with all scalar evaluations given
by the adjoint. Arbitrary Hilbert bases include finite or zero spaces. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace IGBlueprint.Lib.N30_2BasisLocalization

open N30_2GaussianSeries

variable {Ω E F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Taking a real scalar product of a coefficient term multiplies
its scalar Gaussian coefficient by the deterministic pairing. -/
theorem inner_comp_coefficientTerm (ξ : Lp ℝ 2 μ) (v q : F) :
    (innerSL ℝ q).compLp (coefficientTerm ξ v) = ⟪q,v⟫ • ξ := by
  apply Lp.ext
  filter_upwards [(innerSL ℝ q).coeFn_compLp (coefficientTerm ξ v),
    ((ContinuousLinearMap.id ℝ ℝ).smulRight v).coeFn_compLp ξ,
    Lp.coeFn_smul ⟪q,v⟫ ξ] with ω h1 h2 h3
  rw [h1,show coefficientTerm ξ v ω = ξ ω • v from h2,h3]
  simp only [innerSL_apply_apply,real_inner_smul_right,Pi.smul_apply,smul_eq_mul]
  ring

/-- Localizing a complete isonormal energy process gives an actual
L² random vector whose scalar pairings are exactly the process
applied to the adjoint test vectors. -/
theorem exists_localized_isometry (X : E →ₗᵢ[ℝ] Lp ℝ 2 μ) (A : E →L[ℝ] F)
    {C : ℝ} (hC : 0 ≤ C)
    (hHS : ∀ (m : ℕ) (w : Fin m → E), Orthonormal ℝ w → ∑ i, ‖A (w i)‖^2 ≤ C) :
    ∃ Y : Lp F 2 μ, ∀ q : F, (innerSL ℝ q).compLp Y = X (A.adjoint q) := by
  obtain ⟨I,b,_⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := E)
  have hX : Orthonormal ℝ (fun i : I => X (b i)) := b.orthonormal.comp_linearIsometry X
  have hs := summable_coefficient_series (A := A) b.orthonormal (fun i => X (b i)) hX hC hHS
  let Y := ∑' i : I, coefficientTerm (X (b i)) (A (b i))
  refine ⟨Y,fun q => ?_⟩
  have hsum := ((innerSL ℝ q).compLpL 2 μ).hasSum hs.hasSum
  have hbase := X.toContinuousLinearMap.hasSum (b.hasSum_repr (A.adjoint q))
  have heq : (fun i : I => (innerSL ℝ q).compLp (coefficientTerm (X (b i)) (A (b i)))) =
      fun i : I => X (b.repr (A.adjoint q) i • b i) := by
    funext i
    rw [inner_comp_coefficientTerm,map_smul,b.repr_apply_apply,ContinuousLinearMap.adjoint_inner_right,real_inner_comm]
  have hsum' : HasSum (fun i : I => (innerSL ℝ q).compLp (coefficientTerm (X (b i)) (A (b i))))
      ((innerSL ℝ q).compLp Y) := hsum
  rw [heq] at hsum'
  exact hsum'.unique hbase

/-- Conditional expectation of the localized vector commutes with
every deterministic scalar test. -/
theorem condExp_localized_pairing [IsFiniteMeasure μ] {G : MeasurableSpace Ω}
    (Y : Lp F 2 μ) (X : E →ₗᵢ[ℝ] Lp ℝ 2 μ) (A : E →L[ℝ] F)
    (hY : ∀ q : F, (innerSL ℝ q).compLp Y = X (A.adjoint q)) (q : F) :
    (fun ω => ⟪q,condExp G μ (fun x => Y x) ω⟫) =ᵐ[μ]
      condExp G μ (fun x => X (A.adjoint q) x) := by
  have hint : Integrable (fun x => Y x) μ := (Lp.memLp Y).integrable one_le_two
  have hcomp : (fun x => ⟪q,Y x⟫) =ᵐ[μ] fun x => X (A.adjoint q) x := by
    have hc := (innerSL ℝ q).coeFn_compLp Y
    rw [hY q] at hc
    filter_upwards [hc] with ω hω
    exact hω.symm
  exact ((innerSL ℝ q).comp_condExp_comm (m := G) hint).trans (condExp_congr_ae hcomp)

end IGBlueprint.Lib.N30_2BasisLocalization
