import IGBlueprint.Lib.N4_1ShareTests

/-! One common version of the active readings suffices. Construct it
only under the dominating law and pass to the limit with bounded
Fourier tests. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Complex
namespace IGBlueprint.Lib.N4_1
open LQGMetric

theorem testWave_continuous (J : Finset CoordJ) (u : CoordJ → ℝ) :
    Continuous (testWave J u) := by
  unfold testWave
  fun_prop

theorem tendsto_testWave {X : Type} [MeasurableSpace X] {P : Measure X} [IsFiniteMeasure P]
    {f : ℕ → X → CoordJ → ℝ} {g : X → CoordJ → ℝ}
    (hf : ∀ n, Measurable (f n)) (hg : ∀ᵐ x ∂P, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (J : Finset CoordJ) (u : CoordJ → ℝ) :
    Tendsto (fun n => ∫ x, testWave J u (f n x) ∂P) atTop (𝓝 (∫ x, testWave J u (g x) ∂P)) := by
  have hw := testWave_continuous J u
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun n => (hw.measurable.comp (hf n)).aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall fun x => ?_) ?_
  · rw [testWave,norm_exp_I_mul_ofReal]
  · filter_upwards [hg] with x hx
    exact (hw.tendsto _).comp hx

theorem ac_of_limiting_tests {U V : Window} {μ ν : Measure (Fld U)} {α β : Measure (Fld V)}
    {P : Measure (CoordJ → ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure α] [IsProbabilityMeasure β] [IsProbabilityMeasure P]
    (h : α ≪ β) {f : ℕ → Fld V → CoordJ → ℝ} (hf : ∀ n, Measurable (f n))
    (hc : ∀ᵐ x ∂β, ∀ j, ∃ r : ℝ, Tendsto (fun n => f n x j) atTop (𝓝 r))
    (hμ : ∀ J u, Tendsto (fun n => (∫ x, testWave J u (f n x) ∂α) * ∫ y, testWave J u y ∂P)
      atTop (𝓝 (∫ T, testWave J u (pairJ U T) ∂μ)))
    (hν : ∀ J u, Tendsto (fun n => (∫ x, testWave J u (f n x) ∂β) * ∫ y, testWave J u y ∂P)
      atTop (𝓝 (∫ T, testWave J u (pairJ U T) ∂ν))) :
    μ ≪ ν := by
  have hβ : ∀ᵐ x ∂β, ∃ g : CoordJ → ℝ, Tendsto (fun n => f n x) atTop (𝓝 g) := by
    filter_upwards [hc] with x hx
    choose g hg using hx
    exact ⟨g,tendsto_pi_nhds.mpr hg⟩
  obtain ⟨g,hg,hlim⟩ := measurable_limit_of_tendsto_metrizable_ae
    (fun n => (hf n).aemeasurable) hβ
  refine ac_of_split_tests (P := P) h hg (fun J u => ?_) (fun J u => ?_)
  · exact tendsto_nhds_unique (hμ J u)
      ((tendsto_testWave hf (h.ae_le hlim) J u).mul_const _)
  · exact tendsto_nhds_unique (hν J u) ((tendsto_testWave hf hlim J u).mul_const _)

end IGBlueprint.Lib.N4_1
