import MoT.S12R1E

/-!
# 12-R1: an arc with summable shadows is locally removable (text Lemma 12.1, single arc)

The statement here is stronger than the plan in four points:
* the arc `A` need not lie in the open set `U` (only `U ∩ A` matters);
* `S` need not be bounded;
* the decay of the square sums is needed only from some level on;
* `A` has area zero, so the hypothesis "empty interior" for the injectivity is not needed.
-/

set_option autoImplicit false

open Set MeasureTheory

namespace MoT.S12R1

/-- An arc with summable shadows has area zero. -/
theorem volume_eq_zero {A : Set ℂ} (hA : IsShadowArc A) : volume A = 0 :=
  volume_arc hA

/-- **12-R1** (text Lemma 12.1 for one arc). Let `A` be an arc with summable shadows and `U` open. A
map which is continuous on `U`, and holomorphic and injective on `U \ A`, is holomorphic and
injective on `U`. -/
theorem removable {A U : Set ℂ} (hA : IsShadowArc A) (hU : IsOpen U) {S : ℂ → ℂ}
    (hS : ContinuousOn S U) (hd : DifferentiableOn ℂ S (U \ A)) (hi : InjOn S (U \ A)) :
    DifferentiableOn ℂ S U ∧ InjOn S U := by
  have h1 : DifferentiableOn ℂ S U := by
    obtain ⟨R, N, F, h, rfl⟩ := exists_centred hA
    exact differentiableOn_of_centred h hU hS hd hi
  exact ⟨h1, injOn_of_null hA.isCompact.isClosed (volume_eq_zero hA) hU h1 hi⟩

end MoT.S12R1
