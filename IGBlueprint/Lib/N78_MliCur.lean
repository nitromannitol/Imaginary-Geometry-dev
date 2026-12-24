import IGBlueprint.Lib.N36_3Order

/-!
# Node 78.1, limit step: a limit of parts of a curve is measurable for the parts
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N78_Mli

open IGBlueprint

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

theorem lim_set {X : Type*} {m : MeasurableSpace X} {f : ℕ → X → Curve} (hf : ∀ n, Measurable (f n)) :
    MeasurableSet {x | ∃ l, Tendsto (fun n => f n x) atTop (𝓝 l)} :=
  MeasureTheory.StronglyMeasurable.measurableSet_exists_tendsto fun n => (hf n).stronglyMeasurable

theorem lim_ver {X : Type*} {m : MeasurableSpace X} {μ : Measure X} {f : ℕ → X → Curve} (hf : ∀ n, Measurable (f n))
    (h : ∀ᵐ x ∂μ, ∃ l, Tendsto (fun n => f n x) atTop (𝓝 l)) : ∃ Y, Measurable Y ∧ ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (Y x)) :=
  measurable_limit_of_tendsto_metrizable_ae (fun n => (hf n).aemeasurable) h

/-- A limit of parts of a curve has a version which is measurable for the σ-field of the parts. -/
theorem lim_sub {X : Type*} {m0 m : MeasurableSpace X} (hle : m ≤ m0) {μ : @Measure X m0} {f : ℕ → X → Curve} (hf : ∀ n, @Measurable _ _ m _ (f n))
    {Y : X → Curve} (hY : ∀ᵐ x ∂μ, ∃ (s : ℕ → ℝ) (u : ℝ), (∀ n, f n x = (Y x).part 0 (s n)) ∧ Tendsto s atTop (𝓝 u) ∧ (Y x).part 0 u = Y x) :
    ∃ Y', @Measurable _ _ m _ Y' ∧ Y' =ᵐ[μ] Y := by
  have h : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (Y x)) := by
    filter_upwards [hY] with x hx
    obtain ⟨s, u, h1, h2, h3⟩ := hx
    have h4 := ((N36_3.continuous_part0 (Y x)).tendsto u).comp h2
    rw [h3] at h4
    exact h4.congr fun n => (h1 n).symm
  have h1 : ∀ᵐ x ∂μ.trim hle, ∃ l, Tendsto (fun n => f n x) atTop (𝓝 l) := by
    refine ae_iff.2 ?_
    rw [show {a | ¬∃ l : Curve, Tendsto (fun n => f n a) atTop (𝓝 l)} = {x | ∃ l, Tendsto (fun n => f n x) atTop (𝓝 l)}ᶜ from rfl,
      trim_measurableSet_eq hle (@MeasurableSet.compl _ _ m (lim_set hf))]
    exact ae_iff.1 (h.mono fun x h3 => ⟨_, h3⟩)
  obtain ⟨Y', h2, h3⟩ := lim_ver hf h1
  refine ⟨Y', h2, ?_⟩
  filter_upwards [ae_of_ae_trim hle h3, h] with x h4 h5
  exact tendsto_nhds_unique h4 h5

end IGBlueprint.Lib.N78_Mli
