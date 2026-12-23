import IGBlueprint.Lib.MathlibAll
import IGBlueprint.Laws

/-!
# Node 8.1: limits of integrals along couplings

`coupled_limit`: let `J n` couple `μ` with `ν n` so that the second point is `θ n` of the first with
probability tending to one. If bounded functions `φ n` satisfy `φ n (θ n c) → ψ c` for almost every
`c`, along subsequences on which `θ n c` stays in sets of full `ν n` measure, then
`∫ φ n ∂ν n → ∫ ψ ∂μ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N8_1Fin

theorem coupled_limit {C : Type*} [MeasurableSpace C] {μ : Measure C} [IsProbabilityMeasure μ]
    {ν : ℕ → Measure C} {J : ℕ → Measure (C × C)}
    (hJ : ∀ n, (J n).map Prod.fst = μ ∧ (J n).map Prod.snd = ν n)
    {θ : ℕ → C → C} (hθ : ∀ n, Measurable (θ n)) {B : ℕ → Set (C × C)}
    (hB : ∀ n p, p.2 ≠ θ n p.1 → p ∈ B n)
    (hlim : Tendsto (fun n => J n (B n)) atTop (𝓝 0))
    {φ : ℕ → C → ℝ≥0∞} {ψ : C → ℝ≥0∞} {M : ℝ≥0∞} (hM : M ≠ ⊤) (hφM : ∀ n c, φ n c ≤ M)
    (hφm : ∀ n, AEMeasurable (φ n) (ν n)) {g : ℕ → C → Prop} (hg : ∀ n, ∀ᵐ c ∂ν n, g n c)
    (hconv : ∀ᵐ c ∂μ, ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop → (∀ i, g (ns i) (θ (ns i) c)) →
      Tendsto (fun i => φ (ns i) (θ (ns i) c)) atTop (𝓝 (ψ c))) :
    Tendsto (fun n => ∫⁻ c, φ n c ∂ν n) atTop (𝓝 (∫⁻ c, ψ c ∂μ)) := by
  -- measurable versions and measurable good sets
  choose G hGm hG0 hGg using fun n => (hφm n).ae_eq_mk.and (hg n) |>.exists_measurable_mem
  set φ' : ℕ → C → ℝ≥0∞ := fun n c => min ((hφm n).mk (φ n) c) M with hφ'
  have hφ'm : ∀ n, Measurable (φ' n) := fun n => (hφm n).measurable_mk.min measurable_const
  have hφ'M : ∀ n c, φ' n c ≤ M := fun n c => min_le_right _ _
  have hφ'e : ∀ n, ∀ c ∈ G n, φ n c = φ' n c := fun n c hc => by
    show _ = min _ _
    rw [← (hGg n c hc).1, min_eq_left (hφM n c)]
  have hfst : ∀ n (f : C → ℝ≥0∞), Measurable f → ∫⁻ p, f p.1 ∂J n = ∫⁻ c, f c ∂μ := fun n f hf => by
    rw [← (hJ n).1, lintegral_map hf measurable_fst]
  have hsnd : ∀ n (f : C → ℝ≥0∞), Measurable f → ∫⁻ p, f p.2 ∂J n = ∫⁻ c, f c ∂ν n :=
    fun n f hf => by rw [← (hJ n).2, lintegral_map hf measurable_snd]
  have hI : ∀ n, ∫⁻ c, φ n c ∂ν n = ∫⁻ c, φ' n c ∂ν n := fun n =>
    lintegral_congr_ae (mem_of_superset (hGm n) fun c hc => hφ'e n c hc)
  -- the bad set has measurable hull of the same mass
  set B' : ℕ → Set (C × C) := fun n => toMeasurable (J n) (B n)
  have hB'm : ∀ n, MeasurableSet (B' n) := fun n => measurableSet_toMeasurable _ _
  have hB' : ∀ n, J n (B' n) = J n (B n) := fun n => measure_toMeasurable _
  have key : ∀ n (f h : C × C → ℝ≥0∞), Measurable h → (∀ p, f p ≤ M) → (∀ p ∉ B' n, f p = h p) →
      ∫⁻ p, f p ∂J n ≤ ∫⁻ p, h p ∂J n + M * J n (B n) := fun n f h hh hf hfh => by
    calc ∫⁻ p, f p ∂J n ≤ ∫⁻ p, h p + (B' n).indicator (fun _ => M) p ∂J n := by
          refine lintegral_mono fun p => ?_
          by_cases hp : p ∈ B' n
          · rw [indicator_of_mem hp]; exact (hf p).trans le_add_self
          · rw [indicator_of_notMem hp, add_zero, hfh p hp]
      _ = _ := by
          rw [lintegral_add_left hh, lintegral_indicator_const (hB'm n), hB' n]
  have hc1 : ∀ n, ∫⁻ c, φ' n c ∂ν n ≤ ∫⁻ c, φ' n (θ n c) ∂μ + M * J n (B n) := fun n => by
    rw [← hsnd n _ (hφ'm n), ← hfst n (fun c => φ' n (θ n c)) ((hφ'm n).comp (hθ n))]
    refine key n _ _ ((hφ'm n).comp ((hθ n).comp measurable_fst)) (fun p => hφ'M n _) fun p hp => ?_
    have : p.2 = θ n p.1 := by
      by_contra h
      exact hp (subset_toMeasurable _ _ (hB n p h))
    rw [this]
  have hc2 : ∀ n, ∫⁻ c, φ' n (θ n c) ∂μ ≤ ∫⁻ c, φ' n c ∂ν n + M * J n (B n) := fun n => by
    rw [← hsnd n _ (hφ'm n), ← hfst n (fun c => φ' n (θ n c)) ((hφ'm n).comp (hθ n))]
    refine key n _ _ ((hφ'm n).comp measurable_snd) (fun p => hφ'M n _) fun p hp => ?_
    have : p.2 = θ n p.1 := by
      by_contra h
      exact hp (subset_toMeasurable _ _ (hB n p h))
    rw [this]
  -- the first point of the coupling is mapped to a good point
  have hbad : ∀ n, μ {c | θ n c ∉ G n} ≤ J n (B n) := fun n => by
    have h1 : MeasurableSet {c | θ n c ∉ G n} := (hθ n (hG0 n)).compl
    rw [← (hJ n).1, Measure.map_apply measurable_fst h1]
    have h2 : J n {p | p.2 ∉ G n} = 0 := by
      have := hGm n
      rw [← (hJ n).2] at this
      exact ae_iff.1 (ae_of_ae_map measurable_snd.aemeasurable this)
    calc J n (Prod.fst ⁻¹' {c | θ n c ∉ G n}) ≤ J n (B n ∪ {p | p.2 ∉ G n}) := by
          refine measure_mono fun p hp => ?_
          by_cases h : p.2 = θ n p.1
          · exact Or.inr (by show p.2 ∉ G n; rw [h]; exact hp)
          · exact Or.inl (hB n p h)
      _ ≤ _ := (measure_union_le _ _).trans (by rw [h2, add_zero])
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ms, hms, hmsb⟩ := extraction_forall_of_eventually (P := fun i n =>
    J (ns n) (B (ns n)) ≤ (2⁻¹ : ℝ≥0∞) ^ i) fun i => by
      have h : (0 : ℝ≥0∞) < 2⁻¹ ^ i := ENNReal.pow_pos (by simp) i
      exact ((hlim.comp hns).eventually (Iic_mem_nhds h))
  refine ⟨ms, ?_⟩
  set r : ℕ → ℕ := fun i => ns (ms i) with hr
  have hr' : Tendsto r atTop atTop := hns.comp hms.tendsto_atTop
  have hJr : Tendsto (fun i => M * J (r i) (B (r i))) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (a := M) (hlim.comp hr') (Or.inr hM)
    simpa using this
  have hev : ∀ᵐ c ∂μ, ∀ᶠ i in atTop, θ (r i) c ∈ G (r i) := by
    have h1 : ∑' i, μ {c | θ (r i) c ∉ G (r i)} ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun i => (hbad (r i)).trans (hmsb i))
      rw [ENNReal.tsum_geometric]
      simp
    filter_upwards [measure_setOfPred_frequently_eq_zero h1 |> ae_iff.2] with c hc
    simpa using hc
  have hmain : Tendsto (fun i => ∫⁻ c, φ' (r i) (θ (r i) c) ∂μ) atTop (𝓝 (∫⁻ c, ψ c ∂μ)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun _ => M)
      (fun i => (hφ'm _).comp (hθ _)) (fun i => ae_of_all _ fun c => hφ'M _ _)
      (by rw [lintegral_const, measure_univ, mul_one]; exact hM) ?_
    filter_upwards [hev, hconv] with c hc hcv
    obtain ⟨N, hN⟩ := eventually_atTop.1 hc
    have h1 := hcv (fun i => r (i + N)) (hr'.comp (tendsto_add_atTop_nat N))
      fun i => (hGg _ _ (hN _ (Nat.le_add_left N i))).2
    refine (tendsto_add_atTop_iff_nat N).1 (h1.congr fun i => ?_)
    exact hφ'e _ _ (hN _ (Nat.le_add_left N i))
  simp only [hI]
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · have h1 : Tendsto (fun i => ∫⁻ c, φ' (r i) (θ (r i) c) ∂μ - M * J (r i) (B (r i))) atTop
        (𝓝 (∫⁻ c, ψ c ∂μ)) := by
      have := ENNReal.Tendsto.sub hmain hJr (Or.inr ENNReal.zero_ne_top)
      simpa using this
    rw [← h1.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun i => tsub_le_iff_right.2 (hc2 (r i)))
  · have h1 : Tendsto (fun i => ∫⁻ c, φ' (r i) (θ (r i) c) ∂μ + M * J (r i) (B (r i))) atTop
        (𝓝 (∫⁻ c, ψ c ∂μ)) := by simpa using hmain.add hJr
    rw [← h1.limsup_eq]
    exact limsup_le_limsup (Eventually.of_forall fun i => hc1 (r i))

end IGBlueprint.Lib.N8_1Fin
