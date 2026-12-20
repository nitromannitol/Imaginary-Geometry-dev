import IGBlueprint.Lib.N29_4UniformHydro

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric
open scoped NNReal

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE

/-- The boundary limit at a surviving real mark is bounded uniformly by
the original mark and the physical hull radius. -/
theorem survivingImage_bound {a : HalfPath} (ha : a.valid) (t : ℝ≥0) {R : ℝ}
    (hR : 0 < R) (hK : fillH (a.track t) ⊆ closedBall (0 : ℂ) R)
    {s : Side} {x : ℝ} (hx : a.extent s t < s.sign*x) :
    |a.survivingImage t x| ≤ |x|+5*R := by
  have hσ : s.sign = 1 ∨ s.sign = -1 := by cases s <;> simp [Side.sign]
  obtain ⟨ρ,hρ,hdis⟩ := N29_3M.free_of_extent ha.1 ha.2.1 hσ t x hx
  have hlim := N29_3R.tendsto_bv (prefix_hull ha t) (actual_mapOut ha t) hρ hdis
  have hlim' : Tendsto (fun z => ‖a.g t z‖) (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 ‖N29_3R.bv (a.g t) x‖) := hlim.norm
  have hp : NeBot (𝓝[QuantumZipper.H] (x : ℂ)) := N29_3R.neBot x
  have hm : ‖N29_3R.bv (a.g t) x‖ ≤ ‖(x : ℂ)‖+5*R := by
    apply le_of_tendsto_of_tendsto hlim' ((continuous_norm.tendsto _).mono_left nhdsWithin_le_nhds |>.add_const (5*R))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (x : ℂ) hρ),self_mem_nhdsWithin] with z hz hH
    have hz' : z ∈ QuantumZipper.H \ fillH (a.track t) := ⟨hH,fun hzK => Set.disjoint_left.1 hdis hz hzK⟩
    simpa using (actual_mapOut ha t).norm_sub_center_le (prefix_hull ha t) (x := 0) hR (by simpa using hK) hz'
  have he : a.survivingImage t x = (N29_3R.bv (a.g t) x).re := by
    unfold HalfPath.survivingImage
    rw [exterior_eq_fill ha]
    exact congrArg Complex.re (N29_3M.limUnder_exterior_eq (prefix_hull ha t) (actual_mapOut ha t) (fun _ _ => rfl) hρ hdis)
  rw [he]
  exact (abs_re_le_norm _).trans (by simpa using hm)

/-- The physical extent stays within the containing radius of the trace. -/
theorem extent_bound {a : HalfPath} (ha : a.valid) (t : ℝ≥0) {R : ℝ}
    (hK : a.track t ⊆ closedBall (0 : ℂ) R) (s : Side) :
    a.extent s t ≤ R := by
  unfold HalfPath.extent
  apply csSup_le
  · exact ⟨0,N29_3M.zero_mem_S ha.2.1 t⟩
  · intro r hr
    have h := hK hr.2
    rw [mem_closedBall,dist_zero_right,norm_real,Real.norm_eq_abs,abs_mul] at h
    have hσ : |s.sign| = 1 := by cases s <;> norm_num [Side.sign]
    rw [hσ,one_mul,abs_of_nonneg hr.1] at h
    exact h

/-- The two outermost current force marks have a common bounded image. -/
theorem edge_bound {a : HalfPath} (ha : a.valid) (t : ℝ≥0) {R : ℝ}
    (hR : 0 < R) (hK : fillH (a.track t) ⊆ closedBall (0 : ℂ) R)
    (htrack : a.track t ⊆ closedBall (0 : ℂ) R) (s : Side) :
    |a.edge s t| ≤ 6*R := by
  have hσ : s.sign = 1 ∨ s.sign = -1 := by cases s <;> simp [Side.sign]
  have hsa : |s.sign| = 1 := by rcases hσ with h|h <;> rw [h] <;> norm_num
  have hfree := N29_3M.free_of_extent ha.1 ha.2.1 hσ t
  have hlim := (N29_3M.tendsto_edge (prefix_hull ha t) (actual_mapOut ha t) hσ hfree).2.2
  have he : (fun r => a.survivingImage t (s.sign*r)) =ᶠ[𝓝[>] (a.extent s t)]
      (fun r => (N29_3R.bv (a.g t) (s.sign*r)).re) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    obtain ⟨ρ,hρ,hdis⟩ := hfree _ (by rw [N29_3M.sign_mul_sign_mul hσ]; exact hr)
    unfold HalfPath.survivingImage
    rw [exterior_eq_fill ha]
    exact congrArg Complex.re (N29_3M.limUnder_exterior_eq (prefix_hull ha t) (actual_mapOut ha t) (fun _ _ => rfl) hρ hdis)
  have hlim' := hlim.congr' he.symm
  have hEq : a.edge s t = _ := hlim'.limUnder_eq
  rw [hEq]
  have hE : 0 ≤ a.extent s t := N29_3M.extent_nonneg ha.1 ha.2.1 hσ t
  have hbound : |s.sign * sInf (N29_3M.F (a.g t) s.sign '' Ioi (a.extent s t))| ≤ |a.extent s t|+5*R := by
    apply le_of_tendsto_of_tendsto hlim'.abs ((continuous_abs.tendsto _).mono_left nhdsWithin_le_nhds |>.add_const (5*R))
    filter_upwards [self_mem_nhdsWithin] with r hr
    have h := survivingImage_bound ha t hR hK (s := s) (x := s.sign*r)
      (by rw [N29_3M.sign_mul_sign_mul hσ]; exact hr)
    simpa [abs_mul,hsa] using h
  rw [abs_of_nonneg hE] at hbound
  change |s.sign * sInf (N29_3M.F (a.g t) s.sign '' Ioi (a.extent s t))| ≤ 6*R
  linarith [extent_bound ha t htrack s]

/-- A force mark is either swallowed at an edge or a surviving boundary read. -/
theorem mark_bound {a : HalfPath} (ha : a.valid) (t : ℝ≥0) {R : ℝ}
    (hR : 0 < R) (hK : fillH (a.track t) ⊆ closedBall (0 : ℂ) R)
    (htrack : a.track t ⊆ closedBall (0 : ℂ) R) {s : Side} {x : ℝ} (hx : 0 ≤ s.sign*x) :
    |a.mark s x t| ≤ |x|+6*R := by
  unfold HalfPath.mark
  split_ifs with h
  · linarith [edge_bound ha t hR hK htrack s,abs_nonneg x]
  · have he : |x| = s.sign*x := by
      cases s <;> simp [Side.sign] at hx ⊢
      · exact hx
      · exact hx
    have := survivingImage_bound ha t hR hK (s := s) (x := x) (by rw [←he]; exact lt_of_not_ge h)
    linarith

end IGBlueprint.Lib.N29_4
