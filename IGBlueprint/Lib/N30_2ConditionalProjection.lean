import IGBlueprint.Lib.N30_2BasisLocalization
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2

/-! The zero conditional expectation constraint extends continuously
from actual test directions to their closed support subspace. Removing
that subspace from an isonormal process leaves its conditional mean
unchanged. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace IGBlueprint.Lib.N30_2ConditionalProjection

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Conditional zero is a closed condition on vectors of the isonormal
energy process. -/
theorem isClosed_condExp_zero (X : E →ₗᵢ[ℝ] Lp ℝ 2 μ)
    {G : MeasurableSpace Ω} (hG : G ≤ mΩ) :
    IsClosed {v : E | condExp G μ (fun ω => X v ω) =ᵐ[μ] 0} := by
  have heq (v : E) : (condExp G μ (fun ω => X v ω) =ᵐ[μ] 0) ↔
      condExpL2 ℝ ℝ hG (X v) = 0 := by
    have hc := (Lp.memLp (X v)).condExpL2_ae_eq_condExp (𝕜 := ℝ) hG
    rw [Lp.toLp_coeFn] at hc
    constructor
    · intro hv
      apply Subtype.ext
      apply Lp.ext
      exact hc.trans (hv.trans (Lp.coeFn_zero ℝ 2 μ).symm)
    · intro hv
      rw [hv] at hc
      exact hc.symm.trans (Lp.coeFn_zero ℝ 2 μ)
  simp only [heq]
  exact isClosed_eq ((condExpL2 ℝ ℝ hG).continuous.comp X.continuous) continuous_const

/-- Removing the closed component of a vector on which conditional
noise vanishes does not affect the scalar conditional expectation. -/
theorem condExp_orthogonal_component (X : E →ₗᵢ[ℝ] Lp ℝ 2 μ)
    (S : Submodule ℝ E) (hS : IsClosed (S : Set E)) {G : MeasurableSpace Ω}
    (hz : ∀ v : S, condExp G μ (fun ω => X v.1 ω) =ᵐ[μ] 0) (q : E) :
    condExp G μ (fun ω => X ((Sᗮ).subtypeL ((Sᗮ).subtypeL.adjoint q)) ω) =ᵐ[μ]
      condExp G μ (fun ω => X q ω) := by
  let H := Sᗮ
  let a : H := H.subtypeL.adjoint q
  have hd : q-(a : E) ∈ S := by
    have hh : q-(a : E) ∈ Hᗮ := by
      have ha : a = H.orthogonalProjectionOnto q := by
        dsimp only [a]
        rw [H.adjoint_subtypeL]
      rw [ha]
      exact H.sub_starProjection_mem_orthogonal q
    rw [show Hᗮ = S from S.orthogonal_orthogonal_eq_closure.trans hS.submodule_topologicalClosure_eq] at hh
    exact hh
  let d : S := ⟨q-(a : E),hd⟩
  have he : X d.1 = X q-X (a : E) := X.map_sub q a.1
  have hfun : (fun ω => X d.1 ω) =ᵐ[μ] (fun ω => X q ω-X (a : E) ω) := by
    rw [he]
    exact Lp.coeFn_sub _ _
  have hcond := condExp_congr_ae (m := G) hfun
  have hsub := condExp_sub ((Lp.memLp (X q)).integrable one_le_two)
    ((Lp.memLp (X (a : E))).integrable one_le_two) G
  filter_upwards [hz d,hcond,hsub] with ω h0 h1 h2
  change condExp G μ (fun x => X (a : E) x) ω = condExp G μ (fun x => X q x) ω
  change condExp G μ (fun x => X d.1 x) ω = condExp G μ (fun x => X q x-X (a : E) x) ω at h1
  change condExp G μ (fun x => X q x-X (a : E) x) ω = condExp G μ (fun x => X q x) ω - condExp G μ (fun x => X (a : E) x) ω at h2
  change condExp G μ (fun x => X d.1 x) ω = 0 at h0
  linarith

/-- Restriction of an operator to a closed subspace composes its
adjoint with the adjoint of the subspace inclusion. -/
theorem adjoint_restrict_apply (T : E →L[ℝ] E) (H : Submodule ℝ E) [CompleteSpace H]
    (q r : E) (hr : T.adjoint q = r) : (T.comp H.subtypeL).adjoint q = H.subtypeL.adjoint r := by
  rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.comp_apply,hr]

end IGBlueprint.Lib.N30_2ConditionalProjection
