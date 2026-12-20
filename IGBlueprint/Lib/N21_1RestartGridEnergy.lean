import IGBlueprint.Lib.N21_1RestartGridClip

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.N2_2Ito IGBlueprint.Lib.N2_2Avg

/-- The rounded interval length is bounded by the original width plus
one mesh, even when the interval extends beyond the finite grid. -/
theorem restartGrid_width_le {s t : ℝ≥0} (hst : s ≤ t) (n : ℕ) :
    grid n (restartGridIndex n (min t (gridT n ((n+1)^2))))-
      grid n (restartGridIndex n (min s (gridT n ((n+1)^2)))) ≤ (t:ℝ)-(s:ℝ)+mesh n := by
  let H := gridT n ((n+1)^2)
  have h1 := restartGrid_lt_add_mesh n (min t H)
  have h2 := NNReal.coe_le_coe.2 (le_restartGrid n (min s H))
  simp only [coe_gridT,NNReal.coe_min] at h1 h2
  have h3 : min (t:ℝ) (H:ℝ)-min (s:ℝ) (H:ℝ) ≤ (t:ℝ)-(s:ℝ) := by
    have hst' : (s:ℝ) ≤ t := NNReal.coe_le_coe.2 hst
    rcases le_total (t:ℝ) (H:ℝ) with h | h
    · rw [min_eq_left h,min_eq_left (hst'.trans h)]
    · rw [min_eq_right h]
      rcases le_total (s:ℝ) (H:ℝ) with h' | h'
      · rw [min_eq_left h'];linarith
      · rw [min_eq_right h'];linarith
  change grid n (restartGridIndex n (min t H))-grid n (restartGridIndex n (min s H)) ≤ _
  linarith

theorem restartGrid_mesh_le_one (n : ℕ) : mesh n ≤ 1 := by
  unfold mesh
  exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])

/-- The rounded interval coefficient has uniformly bounded half-line
energy and converges in squared norm to the exact interval coefficient. -/
theorem restartGrid_energy {s t : ℝ≥0} (hst : s ≤ t) (c : ℝ) :
    (∀ n,∫ u, (stepC n (fun i => if s ≤ gridT n i ∧ gridT n i<t then c else 0) u)^2 ≤ c^2*((t:ℝ)-(s:ℝ)+1)) ∧
    Tendsto (fun n => ∫ u, (stepC n (fun i => if s ≤ gridT n i ∧ gridT n i<t then c else 0) u-
      (Ioc (s:ℝ) (t:ℝ)).indicator (fun _ => c) u)^2) atTop (𝓝 0) := by
  let a (n : ℕ) := grid n (restartGridIndex n (min s (gridT n ((n+1)^2))))
  let b (n : ℕ) := grid n (restartGridIndex n (min t (gridT n ((n+1)^2))))
  let p (n : ℕ) (u : ℝ) := (Ioc (a n) (b n)).indicator (fun _ => c) u
  let g (u : ℝ) := (Ioc (s:ℝ) (t:ℝ)).indicator (fun _ => c) u
  have hp (n : ℕ) (u : ℝ) : stepC n (fun i => if s ≤ gridT n i ∧ gridT n i<t then c else 0) u=p n u :=
    stepC_gridInterval_clip hst n c u
  have hab (n : ℕ) : a n ≤ b n := grid_mono n (restartGridIndex_mono n (min_le_min_right _ hst))
  have hbound (n : ℕ) : (∫ u,p n u^2) ≤ c^2*((t:ℝ)-(s:ℝ)+1) := by
    have he : (fun u => p n u^2)= (Ioc (a n) (b n)).indicator (fun _ => c^2) := by
      funext u; by_cases h : u∈Ioc (a n) (b n) <;> simp [p,h]
    rw [he,integral_indicator_const _ measurableSet_Ioc,Real.volume_real_Ioc_of_le (hab n),smul_eq_mul]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left ((restartGrid_width_le hst n).trans (by linarith [restartGrid_mesh_le_one n])) (sq_nonneg c)
  refine ⟨fun n => by simpa only [hp] using hbound n,?_⟩
  simp_rw [hp]
  have hsupport (n : ℕ) : Ioc (a n) (b n)⊆Ioc (0:ℝ) ((t:ℝ)+1) := by
    intro u hu
    have hb : b n ≤ (t:ℝ)+1 := by
      have h := restartGrid_lt_add_mesh n (min t (gridT n ((n+1)^2)))
      rw [coe_gridT,NNReal.coe_min] at h
      exact h.le.trans (add_le_add (min_le_left _ _) (restartGrid_mesh_le_one n))
    exact ⟨(grid_nonneg _ _).trans_lt hu.1,hu.2.trans hb⟩
  let bound : ℝ → ℝ := (Ioc (0:ℝ) ((t:ℝ)+1)).indicator (fun _ => 4*c^2)
  have hbi : Integrable bound := (integrable_indicator_iff measurableSet_Ioc).2
    (integrableOn_const (by rw [Real.volume_Ioc];exact ENNReal.ofReal_ne_top))
  have hme (n : ℕ) : Measurable (fun u => (p n u-g u)^2) :=
    ((measurable_const.indicator measurableSet_Ioc).sub (measurable_const.indicator measurableSet_Ioc)).pow_const 2
  have hdom (n : ℕ) : ∀ᵐ u ∂volume,‖(p n u-g u)^2‖ ≤ bound u := ae_of_all _ fun u => by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    by_cases h : u∈Ioc (0:ℝ) ((t:ℝ)+1)
    · rw [show bound u=4*c^2 from indicator_of_mem h _]
      by_cases hp' : u∈Ioc (a n) (b n) <;> by_cases hg' : u∈Ioc (s:ℝ) (t:ℝ) <;>
        simp [p,g,hp',hg'] <;> nlinarith [sq_nonneg c]
    · have hp' : u∉Ioc (a n) (b n) := fun hu => h (hsupport n hu)
      have hg' : u∉Ioc (s:ℝ) (t:ℝ) := fun hu => h ⟨s.2.trans_lt hu.1,by linarith [hu.2]⟩
      simp [p,g,bound,h,hp',hg']
  have hlim : ∀ᵐ u ∂volume,Tendsto (fun n => (p n u-g u)^2) atTop (𝓝 (0:ℝ)) := by
    filter_upwards [ae_tendsto_gridInterval hst c] with u hu
    have he : Tendsto (fun n => p n u) atTop (𝓝 (g u)) := hu.congr (fun n => hp n u)
    simpa using (he.sub_const (g u)).pow 2
  simpa using tendsto_integral_of_dominated_convergence bound (fun n => (hme n).aestronglyMeasurable) hbi hdom hlim

end IGBlueprint.Lib.N21_1Pair
