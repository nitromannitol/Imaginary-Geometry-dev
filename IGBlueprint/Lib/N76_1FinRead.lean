import IGBlueprint.Lib.N76_1FinDefs
import IGBlueprint.Lib.N76_1FinSmeared
import IGBlueprint.Lib.N4_6FieldCompose

/-!
# Node 76.1, step 2: the circle readings of a pulled-back field

`step_read`: the mollified circle readings of `h ∘ F + b` converge on every available circle to the reading
of the image circle plus the circle average of `b`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric TopologicalSpace QuantumZipper LQGMetric
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N76_1Fin

open N76_1CircleIndex N76_1ZeroWidth N76_1CircleRead N76_1CoupledProbe N76_1CirclePatch
  N76_1PushedTest N76_1TargetSmooth

theorem avg_close {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℝ}
    (hf : AEStronglyMeasurable f μ) {c ε : ℝ} (h : ∀ᵐ x ∂μ, |f x - c| ≤ ε) : |∫ x, f x ∂μ - c| ≤ ε := by
  have hi : Integrable (fun x => f x - c) μ :=
    Integrable.of_bound (hf.sub aestronglyMeasurable_const) ε (by simpa using h)
  have hi' : Integrable f μ := (hi.add (integrable_const c)).congr
    (ae_of_all _ fun x => by simp)
  have h1 : ∫ x, f x ∂μ - c = ∫ x, (f x - c) ∂μ := by
    rw [integral_sub hi' (integrable_const c)]; simp
  rw [h1]
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (f := fun x => f x - c) (C := ε)
    (by simpa using h)

theorem integral_circleKernel {t : ℝ} (ht : 0 < t) (z : ℂ) (r : ℝ) :
    ∫ w, circleKernel t (z, r) w = 1 := by
  rw [← N76_1SourceMixture.literal_kernel]
  have : IsProbabilityMeasure ((circleUnif 0 1).map fun v : ℂ => z + r • v) :=
    ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  exact targetKernel_integral ht _

variable {V : Window} {z : ℂ} {r ρ : ℝ}

theorem mem_shift {t : ℝ} (ht : 0 < t) (hr : 0 < r) (h : t + r ≤ ρ) {u v : ℂ} (hu : ‖u‖ ≤ 1)
    (hv : ‖v‖ = 1) : z + t • u + r • v ∈ closedBall z ρ := by
  rw [mem_closedBall, dist_eq_norm, show z + t • u + r • v - z = t • u + r • v by abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, hv, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht, abs_of_pos hr]
  nlinarith

/-- The mollified circle test integrates a continuous function to its circle average. -/
theorem tendsto_average {b : ℂ → ℝ} (hb : ContinuousOn b (points V)) (hr : 0 < r) (hrρ : r < ρ)
    (hρ : closedBall z ρ ⊆ points V) :
    Tendsto (fun n => ∫ w, b w * circleTest (U := V) z r n w) atTop
      (𝓝 (Real.circleAverage b z r)) := by
  let g : ℂ → ℝ := (points V).piecewise b fun _ => 0
  have hg : Measurable g := ContinuousOn.measurable_piecewise hb continuousOn_const
    V.isOpen.measurableSet
  have hge : ∀ w ∈ points V, g w = b w := fun w hw => piecewise_eq_of_mem _ _ _ hw
  have hae : ∀ᵐ p ∂base, ‖p.1‖ ≤ 1 ∧ ‖p.2‖ = 1 := by
    rw [base_eq]
    exact (Measure.quasiMeasurePreserving_fst.ae N76_1BumpScale.unit_bump_ae).and
      (Measure.quasiMeasurePreserving_snd.ae ae_unit_circle)
  have h0 : Real.circleAverage b z r = ∫ p, g (z + r • p.2) ∂base := by
    rw [base_eq, integral_fun_snd (fun v : ℂ => g (z + r • v)), probReal_univ, one_smul,
      ← integral_map (φ := fun v : ℂ => z + r • v) (by fun_prop) hg.aestronglyMeasurable,
      N76_1SourceMixture.circle_map, CoordReg.integral_circleUnif_eq_circleAverage hg]
    refine Real.circleAverage_congr_sphere fun w hw => (hge w (hρ ?_)).symm
    rw [abs_of_pos hr] at hw
    exact closedBall_subset_closedBall hrρ.le (sphere_subset_closedBall hw)
  have hK := isCompact_closedBall z ρ
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hb.mono hρ)
  have hint : ∀ t : ℝ, 0 < t → t + r ≤ ρ →
      Integrable (fun p : ℂ × ℂ => g (z + t • p.1 + r • p.2)) base := fun t ht htr => by
    refine Integrable.of_bound (hg.comp (by fun_prop)).aestronglyMeasurable C ?_
    filter_upwards [hae] with p hp
    have h1 := mem_shift (z := z) ht hr htr hp.1 hp.2
    rw [hge _ (hρ h1)]
    exact hC _ h1
  have hint0 : Integrable (fun p : ℂ × ℂ => g (z + r • p.2)) base := by
    refine Integrable.of_bound (hg.comp (by fun_prop)).aestronglyMeasurable C ?_
    filter_upwards [hae] with p hp
    have h1 : z + r • p.2 ∈ closedBall z ρ := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hp.2, mul_one,
        Real.norm_eq_abs, abs_of_pos hr]
      exact hrρ.le
    rw [hge _ (hρ h1)]
    exact hC _ h1
  rw [h0, Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous (hb.mono hρ)) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (scales_limit.eventually
    (Iio_mem_nhds (lt_min hδ (sub_pos.2 hrρ))))
  refine ⟨N, fun n hn => ?_⟩
  have ht : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
  have hn' : ((n : ℝ) + 1)⁻¹ < min δ (ρ - r) := hN n hn.le
  have h1 : ((n : ℝ) + 1)⁻¹ < δ := hn'.trans_le (min_le_left _ _)
  have h2 : ((n : ℝ) + 1)⁻¹ + r ≤ ρ := by linarith [hn'.trans_le (min_le_right δ (ρ - r))]
  have h3 : ∫ w, b w * circleTest (U := V) z r n w =
      ∫ p, g (z + ((n : ℝ) + 1)⁻¹ • p.1 + r • p.2) ∂base := by
    rw [← integral_kernel_mul ht z r hg]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only
    rw [circleTest_apply hr ((closedBall_subset_closedBall (by linarith)).trans hρ), mul_comm]
    by_cases hw : w ∈ points V
    · rw [hge w hw]
    · have h4 : circleKernel ((n : ℝ) + 1)⁻¹ (z, r) w = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun h => hw (hρ ?_)
        have := circleKernel_support ht (z, r) h
        rw [abs_of_pos hr] at this
        exact closedBall_subset_closedBall (by linarith) this
      rw [h4, zero_mul, zero_mul]
  rw [h3, dist_eq_norm, ← integral_sub (hint _ ht h2) hint0]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le_const (C := ε / 2) ?_) (by simp; linarith)
  filter_upwards [hae] with p hp
  have m1 := mem_shift (z := z) ht hr h2 hp.1 hp.2
  have m2 : z + r • p.2 ∈ closedBall z ρ := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hp.2, mul_one,
      Real.norm_eq_abs, abs_of_pos hr]
    exact hrρ.le
  rw [hge _ (hρ m1), hge _ (hρ m2), ← dist_eq_norm]
  refine (hu _ m1 _ m2 ?_).le
  rw [dist_eq_norm, show z + ((n : ℝ) + 1)⁻¹ • p.1 + r • p.2 - (z + r • p.2) =
    ((n : ℝ) + 1)⁻¹ • p.1 by abel, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  nlinarith [hp.1]

/-- The reading of the pushed circle tests converges to the reading of the image circle. -/
theorem tendsto_pushed {U : Window} {F : ℂ → ℂ} {h : Fld U} (hh : ChartGood h)
    (hF : DifferentiableOn ℂ F (points V)) (hi : InjOn F (points V))
    (hm : MapsTo F (points V) (points U)) {P : Test V → Test U}
    (p1 : ∀ φ, tsupport (P φ : ℂ → ℝ) ⊆ F '' points V)
    (p3 : ∀ (a : ℂ → ℝ) (φ : Test V), ∫ y, a y * P φ y = ∫ z, a (F z) * φ z)
    (p4 : ∀ (φ : Test V), ∀ z ∈ points V, P φ (F z) * ‖deriv F z‖ ^ 2 = φ z) (hr : 0 < r)
    (hrρ : r < ρ) (hρ : closedBall z ρ ⊆ points V) :
    Tendsto (fun n => h (P (circleTest (U := V) z r n))) atTop (𝓝 (rawRead h (curve F z r))) := by
  have hc := rawRead_cont hh hF hi hm
  have hd : ∀ z', dist z' z ≤ ρ - r → (z', r) ∈ circleDomain V := fun z' hz' =>
    ⟨hr, (ball_in (by rw [← dist_eq_norm]; linarith)).trans hρ⟩
  have h0 := hd z (by rw [dist_self]; linarith)
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨δ, hδ, hu⟩ := Metric.continuousOn_iff.1 hc _ h0 (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (scales_limit.eventually
    (Iio_mem_nhds (lt_min hδ (sub_pos.2 hrρ))))
  refine ⟨N, fun n hn => ?_⟩
  have ht : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
  have hn' : ((n : ℝ) + 1)⁻¹ < min δ (ρ - r) := hN n hn.le
  have h1 : ((n : ℝ) + 1)⁻¹ < δ := hn'.trans_le (min_le_left _ _)
  have h2 : ((n : ℝ) + 1)⁻¹ + r < ρ := by linarith [hn'.trans_le (min_le_right δ (ρ - r))]
  have hφ : ∀ w, circleTest (U := V) z r n w = circleKernel ((n : ℝ) + 1)⁻¹ (z, r) w :=
    circleTest_apply hr ((closedBall_subset_closedBall (by linarith)).trans hρ)
  have hsup := (push_properties hF hi (circleTest (U := V) z r n) (P (circleTest z r n)) (p1 _)
    (p4 _) (fun b => p3 b _) (fun w => by rw [hφ]; exact circleKernel_nonneg ht _ _)
    (by simp_rw [hφ]; exact integral_circleKernel ht z r)).1
  rw [smeared hh hF hi hm hr ht h2 hρ _ hφ _ hsup fun a => p3 a _, Real.dist_eq]
  have hshift : ∀ u ∈ closedBall (0 : ℂ) 1, dist (z + ((n : ℝ) + 1)⁻¹ • u) z ≤ ((n : ℝ) + 1)⁻¹ := by
    intro u hu
    have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.1 hu
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    nlinarith
  refine lt_of_le_of_lt (avg_close (ε := ε / 2) ?_ ?_) (by linarith)
  · have hco : ContinuousOn (fun u : ℂ => rawRead h (curve F (z + ((n : ℝ) + 1)⁻¹ • u) r))
        (closedBall 0 1) := by
      refine hc.comp (f := fun u : ℂ => (z + ((n : ℝ) + 1)⁻¹ • u, r))
        (Continuous.continuousOn (by fun_prop)) fun u hu => hd _ ?_
      exact (hshift u hu).trans (by linarith)
    have := hco.aestronglyMeasurable (μ := beta) measurableSet_closedBall
    rwa [Measure.restrict_eq_self_of_ae_mem ae_beta_mem] at this
  · filter_upwards [ae_beta_mem] with u hu'
    have h3 := hshift u hu'
    refine (hu (z + ((n : ℝ) + 1)⁻¹ • u, r) (hd _ (h3.trans (by linarith))) ?_).le
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    exact h3.trans_lt h1

/-- **Step 2.** -/
theorem step_read : StepRead := by
  intro U V F b h hh hF hi hm hb
  refine ⟨rawRead_cont hh hF hi hm, fun z r hz => ?_⟩
  obtain ⟨ρ, hrρ, hρ⟩ := exists_larger hz
  obtain ⟨P, p1, p2, p3, p4⟩ := N4_6FieldCompose.pullAdd_rule hF hi hm hb
  simp_rw [p2]
  exact (tendsto_pushed hh hF hi hm p1 p3 p4 hz.1 hrρ hρ).add (tendsto_average hb hz.1 hrρ hρ)

end IGBlueprint.Lib.N76_1Fin
