import IGBlueprint.Seeds
import IGBlueprint.RayFamilies

/-!
The mean of a ray which was cut at time `t` and shifted in two steps agrees at
time `t` with the mean of the uncut ray shifted once.
-/

set_option autoImplicit false
noncomputable section

open Set
open scoped Real

namespace IGBlueprint.Lib.G19

open IGBlueprint

theorem trace_cut (a : PlaneRay) (k o : ℤ) (t : ℝ) :
    (((a.addIndex k).absolute t).addIndex (-o)).trace t = (a.addIndex (k - o)).trace t := by
  have h : (fun s => a.η (min t s)) '' Iic t = a.η '' Iic t :=
    image_congr fun s hs => by rw [min_eq_right (show s ≤ t from hs)]
  show insert 0 ((fun s => a.η (min t s)) '' Iic t) = insert 0 (a.η '' Iic t)
  rw [h]

theorem mean_cut (a : PlaneRay) (k o : ℤ) (t : ℝ) (p : Seed) {z : ℂ}
    (hz : z ∈ (a.addIndex (k - o)).exterior t) :
    (((a.addIndex k).absolute t).addIndex (-o)).mean p t z = (a.addIndex (k - o)).mean p t z := by
  have htr := trace_cut a k o t
  have hext : (((a.addIndex k).absolute t).addIndex (-o)).exterior t
      = (a.addIndex (k - o)).exterior t := by
    unfold PlaneRay.exterior PlaneRay.domain
    rw [htr]
  have hj : (((a.addIndex k).absolute t).addIndex (-o)).jCoord t
      = (a.addIndex (k - o)).jCoord t := by
    unfold PlaneRay.jCoord PlaneRay.j PlaneRay.inv
    rw [htr]
  have hlog : ∀ f : ℂ → ℂ, (((a.addIndex k).absolute t).addIndex (-o)).extLog t f
      = (a.addIndex (k - o)).extLog t f := fun f => by
    unfold PlaneRay.extLog
    rw [hext]
  have hU : (((a.addIndex k).absolute t).addIndex (-o)).U t = (a.addIndex (k - o)).U t := by
    show a.U (min t t) + (k : ℝ) * fullTurn + ((-o : ℤ) : ℝ) * fullTurn
      = a.U t + ((k - o : ℤ) : ℝ) * fullTurn
    rw [min_self]
    push_cast
    ring
  have hX : (((a.addIndex k).absolute t).addIndex (-o)).X t = (a.addIndex (k - o)).X t := by
    show a.X (min t t) = a.X t
    rw [min_self]
  unfold PlaneRay.mean
  rw [if_pos (show z ∈ (((a.addIndex k).absolute t).addIndex (-o)).exterior t by rw [hext]; exact hz),
    if_pos hz]
  unfold PlaneRay.extMean PlaneRay.chartTerm PlaneRay.lifted PlaneRay.V
  rw [hj, hU, hX]
  simp only [hlog]

end IGBlueprint.Lib.G19
