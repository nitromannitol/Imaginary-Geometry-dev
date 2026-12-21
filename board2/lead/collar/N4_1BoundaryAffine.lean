import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Ring.Basic

/-! Affine equality in a common conformal chart extends to the
boundary values wherever both continuous readings exist. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N4_1

theorem boundary_affine_of_tendsto {X : Type*} [TopologicalSpace X]
    {U : Set X} {z : X} (hz : z∈closure U) {f g : X → ℂ} {a b : ℝ}
    (he : EqOn g (fun x => (a:ℂ)*f x+b) U) {v w : ℂ}
    (hf : Tendsto f (𝓝[U] z) (𝓝 v)) (hg : Tendsto g (𝓝[U] z) (𝓝 w)) :
    w=(a:ℂ)*v+b := by
  letI : (𝓝[U] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hz
  have ht := (hf.const_mul (a:ℂ)).add_const (b:ℂ)
  exact tendsto_nhds_unique hg (ht.congr' (he.symm.eventuallyEq_of_mem self_mem_nhdsWithin))

theorem centered_affine_values {a b : ℝ} (ha : 0<a) {F G : ℝ → ℂ} {S : Set ℝ}
    (h0 : (0:ℝ)∈S) (he : ∀ x∈S, G x=(a:ℂ)*F x+b) :
    ∀ x∈S, ((G x).re-(G 0).re)/a=(F x).re-(F 0).re := by
  intro x hx
  rw [he x hx,he 0 h0]
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  field_simp [ha.ne'] <;> ring

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.boundary_affine_of_tendsto
#print axioms IGBlueprint.Lib.N4_1.centered_affine_values
