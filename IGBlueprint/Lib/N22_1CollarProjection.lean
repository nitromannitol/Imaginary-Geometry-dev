import IGBlueprint.Lib.N22_1EnergyOrthogonal
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

set_option autoImplicit false
noncomputable section
open Set
open scoped RealInnerProductSpace
namespace IGBlueprint.Lib.N22_1

/-- An interior test's residual under collar conditioning is transported
by the isometric embedding of its local domain if every ambient residual
splits into a local residual and a component orthogonal to interior tests. -/
theorem projection_transport {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (I : E→ₗᵢ[ℝ] F) (S : Submodule ℝ E) (T : Submodule ℝ F) [CompleteSpace S] [CompleteSpace T]
    {q : E} {v : F} (hpair : ∀ x : E,⟪v,I x⟫=⟪q,x⟫)
    (hi : ∀ x∈S,I x∈T)
    (hsplit : ∀ y∈T,∃ x∈S,∃ z : F,y=I x+z ∧ ⟪v,z⟫=0 ∧ ∀ w : S,⟪I w.1,z⟫=0) :
    T.starProjection v=I (S.starProjection q) := by
  have hx : I (S.starProjection q)∈T := hi _ (S.starProjection_apply_mem q)
  apply T.eq_starProjection_of_mem_of_inner_eq_zero hx
  intro y hy
  obtain ⟨x,hx,z,rfl,hvz,hIz⟩ := hsplit y hy
  rw [inner_sub_left,inner_add_right,inner_add_right,hpair,hvz,I.inner_map_map,
    hIz ⟨S.starProjection q,S.starProjection_apply_mem q⟩,add_zero,add_zero]
  have he := S.starProjection_inner_eq_zero q x hx
  rwa [inner_sub_left] at he

end IGBlueprint.Lib.N22_1
