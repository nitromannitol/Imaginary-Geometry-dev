import IGBlueprint.Lib.N2_6Obs

/-!
# Node 2.6: the derivatives of the observable in the Brownian coordinate

Only `x = N/G` depends on `y = B`, through `W = Γ + √q y`:
`∂_y obs = (-√q/G) p x^{p-1}` and `∂²_y obs = q p (p-1) x^{p-2} / G²`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Finset

namespace IGBlueprint.Lib.N2_6

variable {nL nR : ℕ} (D : ObsData nL nR)

/-- The part of the observable that does not involve the driver. -/
def obsRest (z : Co nL nR × ℝ) : ℝ :=
  ∑ i, |D.ρ i| / 2 * (2 * (((oP D z - z.1.2.2 i) / oG D z + D.η) / 2) ^ D.p) -
    ∑ j, |D.l j| / 2 * (1 + D.θ) *
      (((1 - (z.1.2.1 j - oM D z) / oG D z) / (1 + D.θ)) ^ D.p) +
    D.k * Real.log (oG D z)

theorem obs_eq (z : Co nL nR × ℝ) : obs D z = (oN D z / oG D z) ^ D.p + obsRest D z := by
  unfold obs obsRest
  ring

theorem hasDerivAt_X (z : Co nL nR × ℝ) :
    HasDerivAt (fun y : ℝ => oN D (z.1, y) / oG D (z.1, y)) (-Real.sqrt D.q / oG D z) z.2 := by
  have h := ((((hasDerivAt_id' z.2).const_mul (Real.sqrt D.q)).const_add z.1.1).const_sub
    (oP D z)).div_const (oG D z)
  exact h.congr_deriv (by ring)

theorem partialSnd_obs (hθ : 0 < D.θ) {z : Co nL nR × ℝ} (hz : z ∈ obsRegion D) :
    InteractingSLE.Ito.partialSnd (obs D) z =
      -Real.sqrt D.q / oG D z * D.p * (oN D z / oG D z) ^ (D.p - 1) := by
  refine InteractingSLE.Ito.partialSnd_eq_of_hasDerivAt
    ((contDiffAt_obs D hθ (n := 1) hz).differentiableAt one_ne_zero) ?_
  have hX := (hasDerivAt_X D z).rpow_const (p := D.p) (Or.inl (div_pos hz.2.1 hz.1).ne')
  have h2 := hX.add_const (obsRest D z)
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  show obs D (z.1, y) = (oN D (z.1, y) / oG D (z.1, y)) ^ D.p + obsRest D z
  rw [obs_eq]
  rfl

theorem partialSndSnd_obs (hq : 0 ≤ D.q) (hθ : 0 < D.θ) {z : Co nL nR × ℝ}
    (hz : z ∈ obsRegion D) :
    InteractingSLE.Ito.partialSndSnd (obs D) z =
      D.q * D.p * (D.p - 1) * (oN D z / oG D z) ^ (D.p - 2) / oG D z ^ 2 := by
  refine InteractingSLE.Ito.partialSndSnd_eq_of_hasDerivAt (contDiffAt_obs D hθ hz)
    (g := fun y => -Real.sqrt D.q / oG D z * D.p * (oN D (z.1, y) / oG D z) ^ (D.p - 1)) ?_ ?_
  · have hopen : ∀ᶠ y in 𝓝 z.2, ((z.1, y) : Co nL nR × ℝ) ∈ obsRegion D := by
      have hc : Continuous fun y : ℝ => ((z.1, y) : Co nL nR × ℝ) :=
        continuous_const.prodMk continuous_id
      exact hc.continuousAt.preimage_mem_nhds ((isOpen_obsRegion D).mem_nhds hz)
    exact hopen.mono fun y hy => partialSnd_obs D hθ hy
  · have hX := (hasDerivAt_X D z).rpow_const (p := D.p - 1) (Or.inl (div_pos hz.2.1 hz.1).ne')
    have h := hX.const_mul (-Real.sqrt D.q / oG D z * D.p)
    refine h.congr_deriv ?_
    have e : D.p - 1 - 1 = D.p - 2 := by ring
    have hs : Real.sqrt D.q * Real.sqrt D.q = D.q := Real.mul_self_sqrt hq
    simp only [e, Prod.mk.eta]
    linear_combination
      (D.p * (D.p - 1) * (oN D z / oG D z) ^ (D.p - 2) / oG D z ^ 2) * hs

end IGBlueprint.Lib.N2_6
