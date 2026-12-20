import IGBlueprint.Lib.N29_1OpeningBank
import IGBlueprint.Lib.N29_2FieldIndex
import IGBlueprint.Lib.N29_1V

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N29_1
open IGBlueprint N29_2

/-- The inverse of a genuine opening sends its entire finite real bank back
to the actual real coordinate. -/
theorem opening_inv_f_real (o : Opening) (hz : 0 < o.z.im) (u : ℝ) :
    o.f (u : ℂ) ≠ o.poleImage ∧ o.inv (o.f (u : ℂ)) = (u : ℂ) := by
  have hz0 : o.z ≠ 0 := fun h => by simp [h] at hz
  have hP : o.poleImage ≠ 0 := div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (star_ne_zero.2 hz0)) hz0
  have hden : (u : ℂ)-star o.z ≠ 0 := by
    intro h
    have hh := congrArg Complex.im h
    simp at hh
    linarith
  have hzz : o.z ≠ star o.z := by
    intro h
    have hh := congrArg Complex.im h
    simp at hh
    linarith
  have himage : o.f (u : ℂ)*((u : ℂ)-star o.z) = o.poleImage*((u : ℂ)-o.z) :=
    by unfold Opening.f; exact div_mul_cancel₀ _ hden
  have hne : o.f (u : ℂ) ≠ o.poleImage := by
    intro h
    rw [h] at himage
    have hh := mul_left_cancel₀ hP himage
    exact hzz (by linear_combination hh)
  refine ⟨hne,(div_eq_iff (sub_ne_zero.2 hne)).2 ?_⟩
  change o.f (u : ℂ)*star o.z-o.poleImage*o.z = (u : ℂ)*(o.f (u : ℂ)-o.poleImage)
  linear_combination -himage

/-- The real opening bank has no driver point away from zero. -/
theorem opening_f_ne_driver {w v ρ : ℝ} {z : ℂ} {R x u : ℝ} (hz : 0 < z.im) (hu : u ≠ 0) :
    (PlaneTurn.before w v ρ z R x).f (u : ℂ) ≠ cis w := by
  let o := PlaneTurn.before w v ρ z R x
  have hf : o.f 0 = cis w := by
    rw [show o.f 0 = cis w*star z/z*(0-z)/(0-star z) from rfl]
    have hz0 : z ≠ 0 := fun h => by simp [h] at hz
    field_simp [hz0,star_ne_zero.2 hz0] <;> ring
  intro h
  have he := (opening_inv_f_real o hz u).2
  have h0 := (opening_inv_f_real o hz 0).2
  change o.inv (o.f 0) = (0 : ℂ) at h0
  change o.inv (o.f (u : ℂ)) = _ at he
  change o.f (u : ℂ) = cis w at h
  rw [h,← hf,h0] at he
  exact hu (Complex.ofReal_eq_zero.1 he.symm)

/-- The sole force mark cannot lie on the closed chosen anchoring subarc if
its location is outside the annulus. -/
theorem opening_f_ne_force {w v ρ : ℝ} {z : ℂ} {R x u : ℝ}
    (hz : 0 < z.im) (hu : |u| ∈ Ioo (3*R/2) (2*R))
    (hm : |(PlaneTurn.before w v ρ z R x).location (0 : Fin 1)| ∉ Ioo (3*R/2) (2*R)) :
    (PlaneTurn.before w v ρ z R x).f (u : ℂ) ≠ cis v := by
  intro h
  let o := PlaneTurn.before w v ρ z R x
  have he := (opening_inv_f_real o hz u).2
  change o.inv (o.f (u : ℂ)) = _ at he
  change o.f (u : ℂ) = cis v at h
  rw [h] at he
  apply hm
  have hloc : o.location (0 : Fin 1) = u := by
    change (o.inv (cis v)).re = u
    rw [he,Complex.ofReal_re]
  change |o.location (0 : Fin 1)| ∈ Ioo (3*R/2) (2*R)
  rwa [hloc]

end IGBlueprint.Lib.N29_1
