import IGBlueprint.Lib.N5_3LiftEdge
import IGBlueprint.Lib.N5_3LiftDivide
import IGBlueprint.Lib.N4_5X
import Mathlib.Topology.ExtendFrom

/-! Extension of divided-difference lifts to the ordered closure pairs and transport of secant
arguments through conformal inclusions. The diagonal fixes the argument of the derivative. -/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Complex

namespace IGBlueprint.Lib.N5_3LiftTransport

open IGBlueprint IGBlueprint.Lib.N4_2 IGBlueprint.Lib.N5_3LiftBase IGBlueprint.Lib.N5_3LiftDivide

/-- Pairs of distinct points of the closure of a plane domain. -/
def distinctClosurePairs (D : Set ℂ) : Set (ℂ × ℂ) :=
  {p | p.1 ∈ closure D ∧ p.2 ∈ closure D ∧ p.1 ≠ p.2}

/-- The canonical extension of the divided-difference argument lift is continuous on the
distinct closure pairs when the conformal chart extends injectively to the closure. -/
theorem continuous_extended_dd_lift {D : Set ℂ} (hD : Convex ℝ D) (ho : IsOpen D)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f D) (hfc : ContinuousOn f (closure D))
    (hfi : InjOn f (closure D)) {b : ℂ × ℂ → ℝ} (hb : ContinuousOn b (D ×ˢ D))
    (hb' : ∀ p ∈ D ×ˢ D, ArgOf (b p) (dd f p.1 p.2)) :
    ContinuousOn (extendFrom (D ×ˢ D) b) (distinctClosurePairs D) ∧
      ∀ p ∈ distinctClosurePairs D, ArgOf (extendFrom (D ×ˢ D) b p) (dd f p.1 p.2) := by
  have hsub : distinctClosurePairs D ⊆ closure (D ×ˢ D) := by
    rw [closure_prod_eq]
    exact fun p hp => ⟨hp.1, hp.2.1⟩
  have hlim (p : ℂ × ℂ) (hp : p ∈ distinctClosurePairs D) :=
    dd_boundary_limit hD ho hf hfc hb hb' hp.1 hp.2.1 hp.2.2
      (fun h => hp.2.2 (hfi hp.1 hp.2.1 h))
  refine ⟨continuousOn_extendFrom hsub (fun p hp => by
      obtain ⟨B, -, hB⟩ := hlim p hp
      exact ⟨B, hB⟩), ?_⟩
  intro p hp
  obtain ⟨B, hB, hlim'⟩ := hlim p hp
  rw [extendFrom_eq (hsub hp) hlim', dd, if_neg hp.2.2]
  exact hB

/-- Transported forward secants have the argument obtained by adding the divided-difference
argument of the inclusion. Agreement at one pair fixes this equality throughout the triangle. -/
theorem secant_transport {γ f : ℝ → ℂ} {u v d : ℝ × ℝ → ℝ}
    (hu : ContinuousOn u orderedTriangle) (hv : ContinuousOn v orderedTriangle)
    (hd : ContinuousOn d orderedTriangle)
    (hu' : ∀ p ∈ orderedTriangle, ArgOf (u p) (secant γ p))
    (hv' : ∀ p ∈ orderedTriangle, ArgOf (v p) (secant f p))
    (hd' : ∀ p ∈ orderedTriangle, ArgOf (d p) (secant f p / secant γ p))
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ orderedTriangle) (h₀ : v p₀ = u p₀ + d p₀) :
    EqOn v (fun p => u p + d p) orderedTriangle := by
  refine arg_lifts_eqOn convex_orderedTriangle.isPreconnected hv (hu.add hd) hv' ?_ hp₀ h₀
  intro p hp
  have h := N4_5X.argOf_mul (hu' p hp) (hd' p hp)
  rwa [mul_comm (secant γ p), div_mul_cancel₀ _ (hu' p hp).1] at h

/-- The divided difference of a composition is the product of the two divided differences,
including the diagonal derivative identity. -/
theorem dd_comp {f g : ℂ → ℂ} {x y : ℂ} (hg : DifferentiableAt ℂ g y)
    (hf : DifferentiableAt ℂ f (g y)) (hi : x ≠ y → g x ≠ g y) :
    dd (f ∘ g) x y = dd f (g x) (g y) * dd g x y := by
  by_cases h : x = y
  · subst y
    simp only [dd, if_pos rfl]
    exact deriv_comp _ hf hg
  · simp only [dd, if_neg h, if_neg (hi h), Function.comp_apply]
    field_simp [sub_ne_zero.2 (hi h), sub_ne_zero.2 h]

/-- If the arguments of two divided-difference descriptions agree at some pair in the closure,
their diagonal derivative arguments agree as well. The descriptions may arise from two
compositions of gap charts. -/
theorem diagonal_eq_of_dd_boundary_eq {D : Set ℂ} (hD : Convex ℝ D)
    {f : ℂ → ℂ} {b₁ b₂ : ℂ × ℂ → ℝ} (hb₁ : ContinuousOn b₁ (D ×ˢ D))
    (hb₂ : ContinuousOn b₂ (D ×ˢ D))
    (hb₁' : ∀ p ∈ D ×ˢ D, ArgOf (b₁ p) (dd f p.1 p.2))
    (hb₂' : ∀ p ∈ D ×ˢ D, ArgOf (b₂ p) (dd f p.1 p.2))
    {x y : ℂ} (hx : x ∈ closure D) (hy : y ∈ closure D) {A : ℝ}
    (h₁ : Tendsto b₁ (𝓝[D ×ˢ D] (x,y)) (𝓝 A))
    (h₂ : Tendsto b₂ (𝓝[D ×ˢ D] (x,y)) (𝓝 A)) :
    ∀ z ∈ D, b₁ (z,z) = b₂ (z,z) := by
  have hp : (x,y) ∈ closure (D ×ˢ D) := by rw [closure_prod_eq]; exact ⟨hx,hy⟩
  exact fun z hz => arg_lifts_eq_of_boundary_limit (hD.prod hD).isPreconnected hb₁ hb₂
    hb₁' hb₂' hp h₁ h₂ ⟨hz,hz⟩

/-- For the composed chart, adding the inclusion lifts gives an argument of the composed
divided difference at every pair in the source domain. -/
theorem composite_dd_arg {D U : Set ℂ} (hGo : IsOpen D) (hFo : IsOpen U)
    {f g : ℂ → ℂ} (hg : DifferentiableOn ℂ g D) (hf : DifferentiableOn ℂ f U)
    (hgu : MapsTo g D U) (hgi : InjOn g D)
    {bG bF : ℂ × ℂ → ℝ} (hG : ∀ p ∈ D ×ˢ D, ArgOf (bG p) (dd g p.1 p.2))
    (hF : ∀ p ∈ U ×ˢ U, ArgOf (bF p) (dd f p.1 p.2)) :
    ∀ p ∈ D ×ˢ D, ArgOf (bF (g p.1, g p.2) + bG p) (dd (f ∘ g) p.1 p.2) := by
  intro p hp
  rw [dd_comp (hg.differentiableAt (hGo.mem_nhds hp.2))
    (hf.differentiableAt (hFo.mem_nhds (hgu hp.2))) (fun h he => h (hgi hp.1 hp.2 he))]
  exact N4_5X.argOf_mul (hF _ ⟨hgu hp.1, hgu hp.2⟩) (hG p hp)

end IGBlueprint.Lib.N5_3LiftTransport
