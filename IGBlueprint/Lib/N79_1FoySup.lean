import IGBlueprint.Lib.N79_1FoyMol

/-!
# Node 79.1, `LayerStep`: the superposition of the dipoles between `w` and `w'`
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex InnerProductSpace MeasureTheory
open scoped ComplexConjugate ContDiff Convolution Interval

namespace IGBlueprint.Lib.N79_1Foy

open IGBlueprint.Lib.N80GreenUnique InteractingSLE.GFF

/-- The layer of dipoles between `w` and `w'`. -/
def lay (r w w' : ℝ) (z : ℂ) : ℝ := ∫ x in w..w', dip r (z - x)

/-- The points at a distance at most `r` from the segment. -/
def seg (r w w' : ℝ) : Set ℂ := (fun p : ℝ × ℂ => (p.1 : ℂ) + p.2) '' (uIcc w w' ×ˢ closedBall (0 : ℂ) r)

theorem seg_compact (r w w' : ℝ) : IsCompact (seg r w w') :=
  (isCompact_uIcc.prod (isCompact_closedBall _ _)).image (by fun_prop)

theorem mem_seg {r w w' : ℝ} {z : ℂ} : z ∈ seg r w w' ↔ ∃ x ∈ uIcc w w', z ∈ closedBall (x : ℂ) r := by
  constructor
  · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    exact ⟨x, hx, by simpa [dist_eq] using hy⟩
  · rintro ⟨x, hx, hz⟩
    exact ⟨(x, z - x), ⟨hx, by simpa [dist_eq] using hz⟩, by simp⟩

theorem lay_zero {r w w' : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ∉ seg r w w') : lay r w w' z = 0 := by
  unfold lay
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun x hx => ?_, intervalIntegral.integral_zero]
  refine dip_zero hr fun h => hz (mem_seg.2 ⟨x, hx, ?_⟩)
  simpa [dist_eq] using h

theorem lay_compact {r w w' : ℝ} (hr : 0 < r) : HasCompactSupport (lay r w w') :=
  HasCompactSupport.intro (seg_compact r w w') fun _ h => lay_zero hr h

theorem fin_uIoc (w w' : ℝ) : IsFiniteMeasure (volume.restrict (Ι w w') : Measure ℝ) := by
  unfold uIoc; infer_instance

theorem lay_smooth {r w w' : ℝ} (hr : 0 < r) : ContDiff ℝ ∞ (lay r w w') := by
  have := fin_uIoc w w'
  set μ : Measure ℂ := (volume.restrict (Ι w w')).map ((↑) : ℝ → ℂ)
  have hfin : IsFiniteMeasure μ := Measure.isFiniteMeasure_map _ _
  have h1 : ContDiff ℝ ∞ ((fun _ => (1 : ℝ)) ⋆[ContinuousLinearMap.mul ℝ ℝ, μ] dip r) :=
    (dip_compact hr).contDiff_convolution_right _ (integrable_const (1 : ℝ)).locallyIntegrable (dip_smooth r)
  have h2 : lay r w w' = fun z => (if w ≤ w' then (1 : ℝ) else -1) * ((fun _ => (1 : ℝ)) ⋆[ContinuousLinearMap.mul ℝ ℝ, μ] dip r) z := by
    funext z
    rw [lay, intervalIntegral.intervalIntegral_eq_integral_uIoc, convolution_def, smul_eq_mul]
    congr 1
    rw [integral_map continuous_ofReal.measurable.aemeasurable]
    · simp
    · have := (dip_smooth r).continuous
      exact (by fun_prop : Continuous fun t : ℂ => (ContinuousLinearMap.mul ℝ ℝ) 1 (dip r (z - t))).aestronglyMeasurable
  rw [h2]
  exact contDiff_const.mul h1

/-- **The pairing with the layer is the difference of the conjugate.** -/
theorem pair_sup {f : ℂ → ℂ} {h : ℝ → ℝ} {w w' r R : ℝ} (hr : 0 < r) (hrR : r < R) (hf : Bdry f h w w' R) :
    IntegrableOn (fun z => (f z).re * lay r w w' z) up ∧ ∫ z in up, (f z).re * lay r w w' z = (h w' - h w) * mass r / 2 := by
  have := fin_uIoc w w'
  set U := oddExt fun z => (f z).re with hU
  have hUf : ∀ z ∈ up, U z = (f z).re := fun z hz => ite_eq_left hz
  have hUc : ContinuousOn U (seg r w w') := fun z hz => by
    obtain ⟨x, hx, hzx⟩ := mem_seg.1 hz
    exact ((pair_up hr hrR hf hx).2.2.1.continuousAt (isOpen_ball.mem_nhds (closedBall_subset_ball hrR hzx))).continuousWithinAt
  have hAi : Integrable ((seg r w w').indicator U) :=
    (hUc.integrableOn_compact (seg_compact _ _ _)).integrable_indicator (seg_compact _ _ _).measurableSet
  have hdc := (dip_smooth r).continuous
  obtain ⟨M, hM⟩ := (dip_compact hr).exists_bound_of_continuous hdc
  have hI1 : Integrable (Function.uncurry fun (x : ℝ) (z : ℂ) => (seg r w w').indicator U z * dip r (z - x))
      ((volume.restrict (Ι w w')).prod (volume.restrict up)) :=
    (hAi.restrict.comp_snd (volume.restrict (Ι w w'))).mul_bdd (c := M)
      (by fun_prop : Continuous fun p : ℝ × ℂ => dip r (p.2 - p.1)).aestronglyMeasurable (.of_forall fun p => hM _)
  have hsw := intervalIntegral_integral_swap hI1
  have hin : ∀ x ∈ uIcc w w', ∫ z in up, (seg r w w').indicator U z * dip r (z - x) = deriv h x * mass r / 2 := fun x hx => by
    rw [← (pair_up hr hrR hf hx).2.2.2]
    refine integral_congr_ae (.of_forall fun z => ?_)
    by_cases hz : z ∈ seg r w w'
    · simp only [indicator_of_mem hz]; rfl
    · have : dip r (z - x) = 0 := dip_zero hr fun h' => hz (mem_seg.2 ⟨x, hx, by simpa [dist_eq] using h'⟩)
      simp only [this, mul_zero]
  have hcd : ContinuousOn (deriv h) (uIcc w w') := fun x hx => (pair_up hr hrR hf hx).2.1.continuousWithinAt
  have hftc : ∫ x in w..w', deriv h x = h w' - h w :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => (pair_up hr hrR hf hx).1) hcd.intervalIntegrable
  have hl : ∀ z : ℂ, ∫ x in w..w', (seg r w w').indicator U z * dip r (z - x) = (seg r w w').indicator U z * lay r w w' z := fun z => by
    rw [intervalIntegral.integral_const_mul]; rfl
  have heq : ∀ z ∈ up, (seg r w w').indicator U z * lay r w w' z = (f z).re * lay r w w' z := fun z hz => by
    by_cases hs : z ∈ seg r w w'
    · rw [indicator_of_mem hs, hUf z hz]
    · rw [lay_zero hr hs, mul_zero, mul_zero]
  have hlc := (lay_smooth (w := w) (w' := w') hr).continuous
  obtain ⟨N, hN⟩ := (lay_compact (w := w) (w' := w') hr).exists_bound_of_continuous hlc
  constructor
  · refine IntegrableOn.congr_fun ?_ heq isOpen_up.measurableSet
    exact (hAi.mul_bdd (c := N) hlc.aestronglyMeasurable (.of_forall hN)).integrableOn
  · rw [← setIntegral_congr_fun isOpen_up.measurableSet heq]
    simp_rw [hl] at hsw
    rw [← hsw, intervalIntegral.integral_congr hin, intervalIntegral.integral_div, intervalIntegral.integral_mul_const, hftc]

end IGBlueprint.Lib.N79_1Foy
