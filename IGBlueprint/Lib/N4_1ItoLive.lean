import IGBlueprint.Lib.N4_1ItoDensity
import IGBlueprint.Lib.N4_1ItoWindow

/-! Pass the four evolution equations on the live interval to the
global increment identities in the moving Itô formula. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

theorem live_chart_densities {B J D H : ℝ≥0 → ℝ} {R : ℝ≥0 × ℝ≥0 → ℝ}
    {Z : ℝ≥0 → ℝ≥0 → ℝ} {b : ℝ → ℝ} {r : ℝ≥0}
    (hb : IntervalIntegrable b volume 0 r)
    (hd : Continuous D) (hh : Continuous H) (hr : Continuous R)
    (hB : ∀ t, B (min t r) = B t) (hJ : ∀ t, J (min t r) = J t)
    (hZ : ∀ t v, Z (min t r) v = Z t v)
    (eB : ∀ t ≤ r, B t - B 0 = ∫ u in (0 : ℝ)..t, b u)
    (eZ : ∀ v, ∀ t ≤ r, Z t v - Z 0 v = ∫ u in (0 : ℝ)..t, R (u.toNNReal,v))
    (eJ : ∀ t ≤ r, J t - J 0 = ∫ u in (0 : ℝ)..t,
      R (u.toNNReal,u.toNNReal) + D u.toNNReal * b u + H u.toNNReal) :
    let U := Ioc (0 : ℝ) r
    let k := U.indicator (fun _ => (1 : ℝ))
    let L := fun t : ℝ≥0 => ∫ u in (0 : ℝ)..t, U.indicator (fun x => 2 + |b x|) u
    ChartDensities (fun t => ↑(min t r)) B J L D H R Z k (U.indicator b) k := by
  intro U k L
  let j := fun u : ℝ => R (u.toNNReal,u.toNNReal) + D u.toNNReal * b u + H u.toNNReal
  have hk : Integrable k := integrable_live (r := r) intervalIntegrable_const
  have hr' : Continuous (fun u : ℝ => R (u.toNNReal,u.toNNReal)) :=
    hr.comp (continuous_real_toNNReal.prodMk continuous_real_toNNReal)
  have hz (v : ℝ≥0) : Continuous (fun u : ℝ => R (u.toNNReal,v)) :=
    hr.comp (continuous_real_toNNReal.prodMk continuous_const)
  have hj : IntervalIntegrable j volume 0 r :=
    ((hr'.intervalIntegrable _ _).add
      (hb.continuousOn_mul (hd.comp continuous_real_toNNReal).continuousOn)).add
        ((hh.comp continuous_real_toNNReal).intervalIntegrable _ _)
  have hcomp : chartComp D H R k (U.indicator b) k = U.indicator j := by
    funext u
    by_cases hu : u ∈ U <;> simp [chartComp, k, j, hu]
  have htime (v : ℝ≥0) : (fun u : ℝ => R (u.toNNReal,v) * k u) =
      U.indicator (fun u : ℝ => R (u.toNNReal,v)) := by
    funext u
    by_cases hu : u ∈ U <;> simp [k, hu]
  have hl : (fun u : ℝ => |k u| + |U.indicator b u| + |k u|) =
      U.indicator (fun x => 2 + |b x|) := by
    funext u
    by_cases hu : u ∈ U <;> simp [k, hu] <;> ring
  refine ⟨fun _ _ => hk.intervalIntegrable,fun _ _ => (integrable_live hb).intervalIntegrable,
    fun _ _ => hk.intervalIntegrable,?_,?_,frozen_increments hb hB eB,?_,?_,?_,?_⟩
  · intro u v
    rw [htime]
    exact (integrable_live (r := r) ((hz v).intervalIntegrable _ _)).intervalIntegrable
  · intro u v
    rw [hcomp]
    exact (integrable_live hj).intervalIntegrable
  · intro u v
    refine frozen_increments (r := r) (X := fun t => (↑(min t r) : ℝ))
      (b := fun _ => 1) intervalIntegrable_const (fun t => by simp) ?_ u v
    intro t ht
    simp [min_eq_left ht,intervalIntegral.integral_const]
  · intro u v
    rw [htime]
    exact frozen_increments (X := fun t => Z t v) ((hz v).intervalIntegrable _ _)
      (fun t => hZ t v) (eZ v) u v
  · intro u v
    rw [hcomp]
    exact frozen_increments hj hJ eJ u v
  · intro u v
    rw [hl]
    have hL := integrable_live (r := r) (intervalIntegrable_const.add hb.abs)
      (b := fun x => 2 + |b x|)
    exact intervalIntegral.integral_interval_sub_left hL.intervalIntegrable hL.intervalIntegrable

end IGBlueprint.Lib.N4_1
