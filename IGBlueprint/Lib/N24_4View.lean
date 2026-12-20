import IGBlueprint.Lib.N24_5ScaleCore
import IGBlueprint.Lib.N21_2

set_option autoImplicit false
noncomputable section
namespace IGBlueprint.Lib.N29_1
open IGBlueprint

/-- Viewing from successive capacity origins composes exactly. The angular
normalization is invariant under the first whole-turn change. -/
theorem viewedAt_add (e : PlaneRay) (s t : ℝ) :
    (e.viewedAt s).viewedAt t = e.viewedAt (t+s) := by
  have hangle : fracTurn ((e.viewedAt s).U t) = fracTurn (e.U (t+s)) := by
    apply N24_5Scale.fracTurn_congr
    change cis (fracTurn (e.U s)+(e.U (t+s)-e.U s)) = _
    rw [N21_2.cis_add,N24_5Scale.cis_fracTurn,← N21_2.cis_add]
    congr 1
    ring
  have hU : ((e.viewedAt s).viewedAt t).U = (e.viewedAt (t+s)).U := by
    funext u
    change fracTurn ((e.viewedAt s).U t) + ((e.viewedAt s).U (u+t)-(e.viewedAt s).U t) =
      fracTurn (e.U (t+s))+(e.U (u+(t+s))-e.U (t+s))
    rw [hangle]
    simp only [PlaneRay.viewedAt,add_assoc]
    ring
  have hX : ((e.viewedAt s).viewedAt t).X = (e.viewedAt (t+s)).X := by
    funext u
    simp [PlaneRay.viewedAt,add_assoc]
  have hη : ((e.viewedAt s).viewedAt t).η = (e.viewedAt (t+s)).η := by
    funext u
    simp only [PlaneRay.viewedAt,← mul_assoc,← Complex.ofReal_mul,← Real.exp_add,← neg_add,add_assoc]
  cases e
  simp only [PlaneRay.viewedAt] at *
  congr

/-- A normalized ray re-viewed at time zero is itself. -/
theorem viewedAt_zero {e : PlaneRay} (he : e.normalized) : e.viewedAt 0 = e := by
  cases e
  simp [PlaneRay.normalized,PlaneRay.viewedAt] at he ⊢
  exact funext fun u => by rw [← he]; ring

end IGBlueprint.Lib.N29_1
