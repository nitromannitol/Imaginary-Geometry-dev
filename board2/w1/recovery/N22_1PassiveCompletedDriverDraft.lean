import IGBlueprint.Lib.N22_1ExtendAngles
import IGBlueprint.Lib.N21_3CenterReal

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Real
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N21_3

/-- In the passive case the completed center alone determines the
full driver, without any separator reconstruction across collisions. -/
theorem passive_completed_driver_prefix {p : Seed} (hp : p.good) (hρ : p.ρ=0)
    (e : PlaneRay) (T : ℝ) (β : ℝ→ℝ) {t : ℝ} (ht : t≤T) :
    extendedDriver p (extendedCenter p e T β) (fun _=>0) t=e.U t := by
  have hu : uu p=0 := by simp [uu,hρ]
  have hc := (cc_pos p hp.1).ne'
  simp only [extendedDriver,extendedCenter,min_eq_left ht,add_sub_cancel_right,
    centerValue_explicit,hu,zero_mul,add_zero,sub_zero]
  field_simp [hc]
  ring

theorem passive_completed_driver_increment {p : Seed} (hp : p.good) (hρ : p.ρ=0)
    (N : ℝ→ℝ) (s t : ℝ) :
    extendedDriver p N (fun _=>0) t-extendedDriver p N (fun _=>0) s=
      Real.sqrt p.q*(N t-N s)+p.q*p.μ*(t-s) := by
  have hu : uu p=0 := by simp [uu,hρ]
  have hq := Real.sqrt_pos.2 hp.1
  have hsq := Real.sq_sqrt hp.1.le
  have hb : p.q*p.μ= - Real.sqrt p.q*p.b := by
    unfold Seed.μ
    field_simp [hq.ne']
    rw [hsq]
    ring
  simp only [extendedDriver,hu,zero_mul,add_zero,sub_zero,cc,one_div,div_inv_eq_mul]
  rw [hb]
  ring

end IGBlueprint.Lib.N22_1
