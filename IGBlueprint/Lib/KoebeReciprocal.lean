import IGBlueprint.PlaneGrowth

/-! Basic analytic properties of normalized reciprocal charts. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N74_1Ray

theorem atTip_of_generated {e : PlaneRay} (hg : e.generated) (u : ℝ) : e.atTip u :=
  ((hg u).2.2.2 u le_rfl).2.1

theorem zero_mem_trace (e : PlaneRay) (u : ℝ) : (0 : ℂ) ∈ e.trace u := mem_insert 0 _

theorem pt_zero_notMem_unboundedComp {K : Set ℂ} (hK : (0 : ℂ) ∈ K) :
    pt 0 ∉ unboundedComp K := fun h =>
  (connectedComponentIn_subset _ _ h) (mem_image_of_mem pt hK)

/-- `value ∘ invert` is the reciprocal of `value`. -/
theorem value_invert (y : Sph) : value (invert y) = (value y)⁻¹ := by
  induction y using OnePoint.rec with
  | infty => show value (pt 0) = (0 : ℂ)⁻¹; rw [inv_zero]; rfl
  | coe z =>
    by_cases hz : z = 0
    · subst hz
      show value (if (0 : ℂ) = 0 then pole else pt 0⁻¹) = (0 : ℂ)⁻¹
      simp only [↓reduceIte, inv_zero]
      rfl
    · show value (if z = 0 then pole else pt z⁻¹) = z⁻¹
      simp only [hz, ↓reduceIte]
      rfl

theorem value_injOn : InjOn value {pt 0}ᶜ := by
  intro x hx y hy hxy
  induction x using OnePoint.rec with
  | infty =>
    induction y using OnePoint.rec with
    | infty => rfl
    | coe w =>
      have : (0 : ℂ) = w := hxy
      subst this
      exact absurd rfl hy
  | coe z =>
    induction y using OnePoint.rec with
    | infty =>
      have : z = (0 : ℂ) := hxy
      subst this
      exact absurd rfl hx
    | coe w =>
      have : z = w := hxy
      rw [this]

/-- The reciprocal chart of a uniformization `f` of `U ∌ pt 0` with `f (pt 0) = pole`. -/
def recip (f : SphereMap) : ℂ → ℂ := localCoord (invert ∘ f)

theorem recip_apply (f : SphereMap) (z : ℂ) : recip f z = (value (f (pt z)))⁻¹ :=
  value_invert _

section Recip

variable {K : Set ℂ} {s : ℝ} {f : SphereMap} (hf : reciprocalDisk K s f) (hK : (0 : ℂ) ∈ K)
include hf hK

omit hK in
theorem mem_of_mem_D {z : ℂ} (hz : z ∈ D) : f (pt z) ∈ unboundedComp K :=
  hf.1.1.2.2.1.mapsTo (mem_image_of_mem pt hz)

omit hK in
theorem recip_zero : recip f 0 = 0 := by
  rw [recip_apply, hf.2.1]
  show (0 : ℂ)⁻¹ = 0
  exact inv_zero

theorem differentiableOn_recip : DifferentiableOn ℂ (recip f) D := by
  intro z hz
  refine DifferentiableAt.differentiableWithinAt ?_
  by_cases hp : f (pt z) = pole
  · have hz0 : z = 0 := by
      have := hf.1.1.2.2.1.injOn (mem_image_of_mem pt hz)
        (mem_image_of_mem pt (mem_ball_self one_pos)) (hp.trans hf.2.1.symm)
      exact OnePoint.coe_injective this
    subst hz0
    refine differentiableAt_of_deriv_ne_zero ?_
    have h := hf.2.2
    rw [show localCoord (invert ∘ f) = recip f from rfl] at h
    rw [h]
    exact_mod_cast (Real.exp_pos _).ne'
  · have hd : DifferentiableAt ℂ (localCoord f) z := hf.1.1.2.2.2.2 z (mem_image_of_mem pt hz) hp
    have hne : localCoord f z ≠ 0 := by
      intro h0
      apply pt_zero_notMem_unboundedComp hK
      have hmem := mem_of_mem_D hf hz
      induction hy : f (pt z) using OnePoint.rec with
      | infty => exact absurd hy hp
      | coe w =>
        have : w = 0 := by
          have : localCoord f z = w := by
            show value (f (pt z)) = w
            rw [hy]
            rfl
          rw [← this, h0]
        rw [hy, this] at hmem
        exact hmem
    have heq : recip f = fun w => (localCoord f w)⁻¹ := funext fun w => recip_apply f w
    rw [heq]
    exact hd.inv hne

theorem injOn_recip : InjOn (recip f) D := by
  intro z hz w hw h
  rw [recip_apply, recip_apply, inv_inj] at h
  have hmz := mem_of_mem_D hf hz
  have hmw := mem_of_mem_D hf hw
  have h0 : ∀ {y}, y ∈ unboundedComp K → y ∈ ({pt 0}ᶜ : Set Sph) := fun hy hy0 =>
    pt_zero_notMem_unboundedComp hK (mem_singleton_iff.1 hy0 ▸ hy)
  have := value_injOn (h0 hmz) (h0 hmw) h
  exact OnePoint.coe_injective (hf.1.1.2.2.1.injOn (mem_image_of_mem pt hz)
    (mem_image_of_mem pt hw) this)

end Recip

end IGBlueprint.Lib.N74_1Ray
