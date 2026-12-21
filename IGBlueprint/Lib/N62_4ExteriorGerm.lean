import IGBlueprint.Lib.N62_4GermTransition
import IGBlueprint.Lib.N62_4PrincipalLift

set_option autoImplicit false
noncomputable section
open Set Topology Metric Complex
open scoped ComplexConjugate
namespace IGBlueprint.Lib.N62_4
open QuantumZipper (H Hbar)

/-- The complex exchange is a bijection between the exterior physical
collar and the punctured disk at the exchanged pole. -/
def exterior (δ : ℝ) : Set ℂ := {z | z≠0 ∧ -z⁻¹∈ball (0:ℂ) δ}

theorem exterior_open (δ : ℝ) : IsOpen (exterior δ) := by
  let U : Set ℂ := {z | z≠0}
  have ho : IsOpen U := isOpen_ne_fun continuous_id continuous_const
  have hC : ContinuousOn (fun z : ℂ=>-z⁻¹) U :=
    (continuousOn_id.inv₀ fun z hz=>hz).neg
  exact hC.isOpen_inter_preimage ho isOpen_ball

theorem exchange_complex_upper {z : ℂ} (hz : z∈H) : -z⁻¹∈H := by
  change 0<(-z⁻¹).im
  rw [neg_im,inv_im,neg_div,neg_neg]
  exact div_pos (show 0<z.im from hz) (normSq_pos.mpr fun he=>by change 0<z.im at hz; simp [he] at hz)

theorem exchange_complex_closed {z : ℂ} (hz : z∈Hbar) : -z⁻¹∈Hbar := by
  change 0≤(-z⁻¹).im
  rw [neg_im,inv_im,neg_div,neg_neg]
  exact div_nonneg hz (normSq_nonneg _)

theorem exchange_complex_injective : Function.Injective (fun z : ℂ=>-z⁻¹) :=
  fun z w he=>inv_injective (neg_injective he)

theorem exchange_complex_twice (z : ℂ) : -(-z⁻¹)⁻¹=z := by rw [←neg_inv,neg_neg,inv_inv]

/-- The punctured upper collar is connected, since complex exchange
identifies it with the ordinary open upper half-disk. -/
theorem exterior_upper_preconnected {δ : ℝ} (hδ : 0<δ) : IsPreconnected (exterior δ∩H) := by
  have he : exterior δ∩H=(fun z : ℂ=>-z⁻¹) '' (ball 0 δ∩H) := by
    ext z
    constructor
    · intro hz
      exact ⟨-z⁻¹,⟨hz.1.2,exchange_complex_upper hz.2⟩,exchange_complex_twice z⟩
    · rintro ⟨u,hu,rfl⟩
      have hn : u≠0 := fun he=>by rw [he] at hu; exact (lt_irrefl (0:ℝ)) hu.2
      exact ⟨⟨neg_ne_zero.mpr (inv_ne_zero hn),by rw [exchange_complex_twice]; exact hu.1⟩,exchange_complex_upper hu.2⟩
  rw [he]
  have hc : ContinuousOn (fun z : ℂ=>-z⁻¹) (ball 0 δ∩H) :=
    (continuousOn_id.inv₀ (fun z hz he=>by change z=0 at he; have hh : 0<z.im := hz.2; rw [he] at hh; exact (lt_irrefl (0:ℝ)) hh)).neg
  exact ((convex_ball (0:ℂ) δ).inter (convex_halfSpace_im_gt 0)).isPreconnected.image _ hc

/-- A normalized exterior conjugate of the exchanged transition is
holomorphic, injective, symmetric and upper-preserving on the full
physical collar. -/
theorem exterior_germ_geometry {T : ℂ→ℂ} {δ : ℝ} (hδ : 0<δ)
    (hi : InjOn T (ball 0 δ)) (h0 : T 0=0)
    (hs : ∀ z∈ball (0:ℂ) δ,T (conj z)=conj (T z))
    (hm : MapsTo T (ball 0 δ∩H) H)
    (hExt : ∀ z:ℂ,z≠0 → -z⁻¹∈ball 0 δ →
      DifferentiableAt ℂ (fun z=>-(T (-z⁻¹))⁻¹) z ∧
      0<(deriv (fun z=>-(T (-z⁻¹))⁻¹) z).re) :
    let P := fun z : ℂ=>-(T (-z⁻¹))⁻¹
    DifferentiableOn ℂ P (exterior δ) ∧ InjOn P (exterior δ) ∧
      MapsTo P (exterior δ∩H) H ∧
      (∀ z∈exterior δ,z.im=0 → (P z).im=0) ∧
      Lift (exterior δ) P (arg ∘ deriv P) ∧
      ∀ y : ℝ,(y:ℂ)∈exterior δ → ContinuousAt (arg ∘ deriv P) y ∧ (arg ∘ deriv P) y=0 := by
  let P := fun z : ℂ=>-(T (-z⁻¹))⁻¹
  have hPd : DifferentiableOn ℂ P (exterior δ) := fun z hz=>(hExt z hz.1 hz.2).1.differentiableWithinAt
  have hp : ∀ z∈exterior δ,0<(deriv P z).re := fun z hz=>(hExt z hz.1 hz.2).2
  have hPi : InjOn P (exterior δ) := fun z hz w hw he=>exchange_complex_injective
    (hi hz.2 hw.2 (exchange_complex_injective he))
  have hPm : MapsTo P (exterior δ∩H) H := fun z hz=>exchange_complex_upper
    (hm ⟨hz.1.2,exchange_complex_upper hz.2⟩)
  have hr : ∀ z∈exterior δ,z.im=0 → (P z).im=0 := by
    intro z hz hreal
    have hzR : z=(z.re:ℂ) := Complex.ext rfl (by simp [hreal])
    have hq : conj (-z⁻¹) = -z⁻¹ := by rw [hzR,map_neg,map_inv₀,conj_ofReal]
    have hT := hs (-z⁻¹) hz.2
    rw [hq] at hT
    have hTi := conj_eq_iff_im.mp hT.symm
    change (- (T (-z⁻¹))⁻¹).im=0
    rw [neg_im,inv_im,hTi,neg_zero,zero_div,neg_zero]
  exact ⟨hPd,hPi,hPm,hr,principal_lift_of_positive_re (exterior_open δ) hPd hp hr⟩

end IGBlueprint.Lib.N62_4
