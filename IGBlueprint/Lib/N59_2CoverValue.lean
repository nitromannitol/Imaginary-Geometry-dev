import IGBlueprint.Lib.N59_2CoverArgument

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex ComplexConjugate
namespace IGBlueprint.Lib.N59_2

theorem cover_disk_value_ne_one (u : ℂ) {z : ℂ} (hz : z∈H) : cis (2*u.arg)*exp (-I/z)≠1 := by
  intro he
  have hn : ‖cis (2*u.arg)*exp (-I/z)‖<1 := by
    rw [norm_mul, cis, Complex.norm_exp_ofReal_mul_I,one_mul]
    exact cover_exp_small hz
  rw [he,norm_one] at hn
  exact (lt_irrefl _ hn)

/-- The outgoing chart of the interior seed on the nonzero sheet is finite. -/
theorem outward_disk_cover_value {u z : ℂ} (hu : u∈H) (hz : z∈H) :
    value (exchange (pt ((u-(cis (2*u.arg)*exp (-I/z))*conj u)/(1-cis (2*u.arg)*exp (-I/z))))) =
      (cis (2*u.arg)*exp (-I/z)-1)/(u*(1-exp (-I/z))) := by
  have hU : u≠0 := fun e => by simpa [e,H,QuantumZipper.H] using hu
  let w := cis (2*u.arg)*exp (-I/z)
  have hW : w≠1 := cover_disk_value_ne_one u hz
  have he : u-w*conj u=u*(1-exp (-I/z)) := by
    dsimp [w]
    rw [cover_cis_ratio hU]
    field_simp [show conj u≠0 from star_ne_zero.mpr hU] <;> ring
  have hN : u-w*conj u≠0 := by rw [he]; exact mul_ne_zero hU (cover_exp_ne hz)
  have hD : 1-w≠0 := sub_ne_zero.2 (Ne.symm hW)
  change value (exchange (pt ((u-w*conj u)/(1-w))))=(w-1)/(u*(1-exp (-I/z)))
  unfold exchange invert dilation
  simp only [Function.comp_apply,pt,OnePoint.elim_some,if_neg (div_ne_zero hN hD),atInfinity,OnePoint.map_some,value,OnePoint.elim_some,id_eq,ofReal_neg,ofReal_one,neg_one_mul]
  rw [he]
  field_simp [hU,cover_exp_ne hz,hD] <;> ring

end IGBlueprint.Lib.N59_2
