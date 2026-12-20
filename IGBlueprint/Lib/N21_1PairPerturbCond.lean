import IGBlueprint.Lib.N21_1PairExtendedDrift

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.StrongW

/-- Bounded Lipschitz additional drift and nonsingular coordinates may be
included in the same weighted generator estimate. The width density is
unchanged, while the mean gap drift changes by a bounded amount. -/
theorem cond_add_bounded_drift {l r : ℝ} (w : Wts r l)
    {K S σ X μX Lx Ly Lz ℓx ℓy ℓz h k : ℝ}
    (hc : w.Cond K S σ X μX Lx Ly Lz ℓx ℓy ℓz h k) (hK : 0 ≤ K)
    {Lz' ℓx' ℓy' ℓz' δμ C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hz : Lz ≤ Lz')
    (hx : ℓx' ≤ ℓx+C*(Lx+Ly+Lz')) (hy : ℓy' ≤ ℓy+C*(Lx+Ly+Lz'))
    (hz' : ℓz' ≤ ℓz+C*(Lx+Ly+Lz')) (hμ : |δμ| ≤ D) :
    w.Cond (K+C+D) S σ X (μX+δμ) Lx Ly Lz' ℓx' ℓy' ℓz' h k := by
  obtain ⟨hS,hu,hh,hk,hLx,hLy,hLz,hH,hsep,hx₀,hy₀,hz₀,hσ,hμ₀⟩ := hc
  have hLz' := hLz.trans hz
  have hsum : 0 ≤ Lx+Ly+Lz' := by positivity
  have hdiff : K*(Lx+Ly+Lz) ≤ K*(Lx+Ly+Lz') := mul_le_mul_of_nonneg_left (by linarith) hK
  have he : K*(Lx+Ly+Lz')+C*(Lx+Ly+Lz') ≤ (K+C+D)*(Lx+Ly+Lz') := by
    nlinarith [mul_nonneg hD hsum]
  refine ⟨hS,hu,hh,hk,hLx,hLy,hLz',hH,hsep,?_,?_,?_,?_,?_⟩
  · linarith [hx,hx₀,hdiff,he]
  · linarith [hy,hy₀,hdiff,he]
  · linarith [hz',hz₀,hdiff,he]
  · exact hσ.trans (by linarith)
  · let u := X/S
    let H := u*h+(1-u)*k
    let j := J r l u (u*h/H)
    change |(μX+δμ-u*σ)/S-H*j| ≤ (K+C+D)/S
    rw [show (μX+δμ-u*σ)/S-H*j = ((μX-u*σ)/S-H*j)+δμ/S by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div,abs_of_pos hS]
    have hμ' := div_le_div_of_nonneg_right hμ hS.le
    change |(μX-u*σ)/S-H*j| ≤ K/S at hμ₀
    calc
      _ ≤ K/S+D/S := add_le_add hμ₀ hμ'
      _ ≤ _ := by rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hS.le

/-- The signed density of a perturbed difference grows by at most the
absolute size of the additional drift difference. -/
theorem signed_density_add_le (d e e' : ℝ) : sgnDens d (e+e') ≤ sgnDens d e+|e'| := by
  rw [sd_add]
  exact add_le_add (le_refl _) (sd_le_abs _ _)

end IGBlueprint.Lib.N21_1Pair
