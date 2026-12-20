import IGBlueprint.Lib.N29_4MixedChainAE

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N29_4

/-- Continuous bounded integrands have a continuous primitive under a
continuous Stieltjes clock, including when the clock has flat intervals. -/
theorem continuous_stieltjes_primitive {A : StieltjesFunction ℝ≥0} (hA : Continuous A)
    {f : ℝ≥0 → ℝ} (hf : Continuous f) {K : ℝ} (hK : ∀ u, |f u| ≤ K) :
    Continuous (fun t => ∫ u in Ioc 0 t, f u ∂A.measure) := by
  let J := fun t => ∫ u in Ioc 0 t, f u ∂A.measure
  have hi (a b : ℝ≥0) : IntegrableOn f (Ioc a b) A.measure :=
    (hf.integrableOn_Icc (μ := A.measure)).mono_set Ioc_subset_Icc_self
  have hd (a b : ℝ≥0) (hab : a ≤ b) : |J b-J a| ≤ K*|A b-A a| := by
    have he : J b = J a+∫ u in Ioc a b, f u ∂A.measure := by
      unfold J
      rw [←Ioc_union_Ioc_eq_Ioc (zero_le (a := a)) hab,
        setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hi 0 a) (hi a b)]
    rw [he,add_sub_cancel_left,abs_of_nonneg (sub_nonneg.2 (A.mono hab))]
    have h := norm_setIntegral_le_of_norm_le_const (μ := A.measure) (f := f) (s := Ioc a b)
      (by rw [A.measure_Ioc]; exact ENNReal.ofReal_lt_top) (fun u _ => by rw [Real.norm_eq_abs]; exact hK u)
    rw [Measure.real,A.measure_Ioc,ENNReal.toReal_ofReal (sub_nonneg.2 (A.mono hab)),Real.norm_eq_abs] at h
    exact h
  have hdist (a b : ℝ≥0) : dist (J a) (J b) ≤ K*dist (A a) (A b) := by
    rw [Real.dist_eq,Real.dist_eq]
    rcases le_total a b with h | h
    · rw [abs_sub_comm (J a),abs_sub_comm (A a)]; exact hd a b h
    · exact hd b a h
  apply continuous_iff_continuousAt.2
  intro t
  apply tendsto_iff_dist_tendsto_zero.2
  apply squeeze_zero (fun _ => dist_nonneg) (fun u => hdist u t)
  have hc : Continuous (fun u : ℝ≥0 => K * dist (A u) (A t)) :=
    continuous_const.mul (hA.dist continuous_const)
  convert hc.tendsto t using 1
  simp

/-- A fixed-time mixed bracket identity extends simultaneously to all
times once both the geometric compensator and clock are continuous. -/
theorem simultaneous_clock_identity {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {A C θ : ℝ≥0 → Ω → ℝ} {K : ℝ}
    (hg : ∀ᵐ x ∂μ, Continuous (A · x) ∧ Monotone (A · x) ∧ Continuous (C · x) ∧
      Continuous (θ · x) ∧ ∀ u, |θ u x| ≤ K)
    (he : ∀ t : ℝ≥0, ∀ᵐ x ∂μ, C t x-C 0 x =
      ∫ u in Ioc 0 t, θ u x ∂(continuousClock A x).measure) :
    ∀ᵐ x ∂μ, ∀ t : ℝ≥0, C t x-C 0 x =
      ∫ u in Ioc 0 t, θ u x ∂(continuousClock A x).measure := by
  obtain ⟨D,hDc,hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  haveI := hDc.to_subtype
  have hall : ∀ᵐ x ∂μ, ∀ t : D, C t x-C 0 x =
      ∫ u in Ioc 0 (t : ℝ≥0), θ u x ∂(continuousClock A x).measure :=
    ae_all_iff.2 fun t => he t
  filter_upwards [hg,hall] with x hx hD
  have hA : Continuous (continuousClock A x) := hx.1.congr
    (fun u => (continuousClock_apply ⟨hx.1,hx.2.1⟩ u).symm)
  have hc := continuous_stieltjes_primitive hA hx.2.2.2.1 hx.2.2.2.2
  have hclosed : IsClosed {t | C t x-C 0 x =
      ∫ u in Ioc 0 t, θ u x ∂(continuousClock A x).measure} :=
    isClosed_eq (hx.2.2.1.sub continuous_const) hc
  have hsub : D ⊆ {t | C t x-C 0 x =
      ∫ u in Ioc 0 t, θ u x ∂(continuousClock A x).measure} := fun t ht => hD ⟨t,ht⟩
  have h := closure_minimal hsub hclosed
  rw [hDd.closure_eq] at h
  exact fun t => h (mem_univ t)

end IGBlueprint.Lib.N29_4
