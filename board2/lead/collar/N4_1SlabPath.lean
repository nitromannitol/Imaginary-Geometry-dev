import IGBlueprint.Lib.N4_1SlabLive
import IGBlueprint.Lib.N4_1SlabDrift
import IGBlueprint.Lib.N4_1ItoPathLive

/-! Stopped Itô data for the transformed driver under the change of
measure. The bounds on the derivatives are spatial, while the bound
on the force drift is only an integral bound. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal
namespace IGBlueprint.Lib.N4_1.SharedSlab
variable {ι : Type} [Fintype ι] {T : ℝ≥0} (p : SharedSlab ι T)

theorem path_data {q K C : ℝ} (hq : 0 < q) (b : ι → ℝ) {R : ℝ → ℝ}
    {M : ℝ≥0 → ℝ} (hc : Continuous M)
    (hi : IntervalIntegrable (p.drift q b R) volume 0 T)
    (hm : ∀ t ≤ T, p.w t / Real.sqrt q = M t + ∫ u in (0 : ℝ)..t, p.drift q b R u)
    (hx : ∀ t ∈ Icc 0 (T : ℝ), |p.w t / Real.sqrt q| ≤ K)
    (hv : ∀ t ∈ Icc 0 (T : ℝ), ∀ v ∈ Icc 0 (T : ℝ), |p.sliceSpeed q t v| ≤ K)
    (h3 : ∀ t ∈ Icc 0 (T : ℝ), ∀ x ∈ Icc p.left p.right,
      |q * (deriv (deriv (deriv (p.f t))) (x : ℂ)).re / 2| ≤ C)
    (hL : (∫ u in (0 : ℝ)..T, 2 + |p.drift q b R u|) ≤ K) :
    Nonempty (ChartPathData (fun t => M (min t T))
      (fun t => M (min t T) ^ 2 - ↑(min t T)) (p.innovation q b)
      (fun t => p.a (cut T t)) (fun t => p.curvature q (cut T t)) K C) := by
  let A := fun t => ∫ u in (0 : ℝ)..cut T t, p.drift q b R u
  let J := fun t => p.compensator q b (cut T t)
  let Z := fun u : ℝ≥0 × ℝ≥0 => p.sliceSpeed q (cut T u.1) (cut T u.2)
  have hD (t : ℝ≥0) : p.a (cut T t) = p.d1 q t (p.position q t) := by
    rw [d1,p.position_cancel hq,p.slope _ (cut_mem T t),Complex.ofReal_re]
  have hH (t : ℝ≥0) : p.curvature q (cut T t) = p.d2 q t (p.position q t) := by
    rw [d2,p.position_cancel hq];rfl
  have hA (t : ℝ≥0) (ht : t ≤ T) :
      A t - A 0 = ∫ u in (0 : ℝ)..t, p.drift q b R u := by
    dsimp only [A]
    rw [cut_eq ht,cut_eq (show (0 : ℝ≥0) ≤ T from bot_le),NNReal.coe_zero]
    simp
  refine path_data_live (r := T) (X := p.position q) (B := A) (J := J) (R := Z)
    (f := p.slice q) (d := p.d1 q) (h := p.d2 q) (j := p.d3 q)
    (l := p.left / Real.sqrt q) (y := p.right / Real.sqrt q)
    (fun t => hm _ (min_le_right t T)) ?_ hD hH hi
    (hc.comp (continuous_id.min continuous_const)) (p.cont_driver.div_const _)
    p.cont_slope (p.cont_curvature q) (p.cont_slice q)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hA (fun v _ ht => p.slice_live hq v ht)
    (fun _ ht => p.comp_live hq b R ht) (p.derivatives hq h3) (p.position_mem hq)
    (fun t => hx _ (cut_mem T t)) (drift_bound hi hL)
    (fun u => hv _ (cut_mem T u.1) _ (cut_mem T u.2)) hL
  · intro t
    rw [p.slice_diagonal hq];rfl
  · intro t
    simp
  · intro t
    simp only [A,cut_cut]
  · intro t
    simp only [J,cut_cut]
  · intro t
    funext z
    simp only [slice,cut_cut]
  · intro t
    funext z
    simp only [d1,cut_cut]
  · intro t
    funext z
    simp only [d2,cut_cut]
  · intro t v
    simp only [Z,cut_cut]

end IGBlueprint.Lib.N4_1.SharedSlab
