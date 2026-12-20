import IGBlueprint.Lib.N4_1SlabPath
import IGBlueprint.Lib.N4_1SlabImage

/-! Analytic localization for the stopped moving chart. Derivatives and
the normalized driver are bounded on the compact collar. The bound for
the singular part is imposed on total variation only. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal
namespace IGBlueprint.Lib.N4_1.SharedSlab
variable {ι : Type} [Fintype ι] {T : ℝ≥0} (p : SharedSlab ι T)

structure Bounds (q : ℝ) (b : ι → ℝ) (R : ℝ → ℝ) (K C c : ℝ) : Prop where
  time : (T : ℝ) ≤ K
  location : ∀ u ∈ Icc 0 (T : ℝ), |p.w u / Real.sqrt q| ≤ K
  velocity : ∀ u ∈ Icc 0 (T : ℝ), ∀ v ∈ Icc 0 (T : ℝ), |p.sliceSpeed q u v| ≤ K
  third : ∀ u ∈ Icc 0 (T : ℝ), ∀ x ∈ Icc p.left p.right,
    |q * (deriv (deriv (deriv (p.f u))) (x : ℂ)).re / 2| ≤ C
  variation : (∫ u in (0 : ℝ)..T, 2 + |p.drift q b R u|) ≤ K
  speed : ∀ u ∈ Icc 0 (T : ℝ), c ≤ p.a u ^ 2 ∧ p.a u ^ 2 ≤ K
  curvature : ∀ u ∈ Icc 0 (T : ℝ), |p.curvature q u| ≤ K
  innovation : ∀ t ≤ T, |p.innovation q b t| ≤ K
  capacity : p.s T ≤ K

variable {p} {q K C c : ℝ} {b : ι → ℝ} {R : ℝ → ℝ}

theorem Bounds.slope_bound (h : p.Bounds q b R K C c) (hK : 1 ≤ K) (t : ℝ≥0) :
    |p.a (cut T t)| ≤ K := by
  have hv := (h.speed _ (cut_mem T t)).2
  rw [abs_of_pos (p.positive _ (cut_mem T t))]
  nlinarith [sq_nonneg (p.a (cut T t) - 1)]

theorem Bounds.capacity_bound (h : p.Bounds q b R K C c) (t : ℝ≥0) :
    |p.s (cut T t)| ≤ K := by
  have hs := p.clock_mem (cut_mem T t)
  rw [abs_of_nonneg hs.1]
  exact hs.2.trans h.capacity

theorem Bounds.innovation_bound (h : p.Bounds q b R K C c) (t : ℝ≥0) :
    |p.innovation q b t| ≤ K := by
  have hi := h.innovation _ (min_le_right t T)
  simpa only [SharedSlab.innovation,cut_cut] using hi

theorem Bounds.to_data (h : p.Bounds q b R K C c)
    (hq : 0 < q) (hR : IntervalIntegrable R volume 0 T)
    (he : ContinuousOn (p.correction q b R) (Icc 0 (T : ℝ)))
    {β M : ℝ≥0 → ℝ} (hc : Continuous M)
    (hw : ∀ t ≤ T, p.w t = Real.sqrt q * β t +
       ∫ u in (0 : ℝ)..t, (∑ i, b i / (p.w u - p.v u i)) + R u)
    (hm : ∀ t ≤ T, M t = β t + ∫ u in (0 : ℝ)..t, p.correction q b R u) :
    Nonempty (ChartPathData (fun t => M (min t T))
      (fun t => M (min t T) ^ 2 - ↑(min t T)) (p.innovation q b)
      (fun t => p.a (cut T t)) (fun t => p.curvature q (cut T t)) K C) := by
  obtain ⟨hi,hm'⟩ := p.tilted_driver hq b hR he hw hm
  exact p.path_data hq b hc hi hm' h.location h.velocity h.third h.variation

end IGBlueprint.Lib.N4_1.SharedSlab
