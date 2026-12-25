import MoT.S03A1AM

/-!
# A1a, part N: almost sure vague convergence, and the theorem for one law

A countable family of tests on an open set (`exists_cut`, `tests_dense`), `seq_ae` for each of them, and
`tendsto_of_approx`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open MoT.S03F1 (kerC Ker pair IsGauss)
open scoped NNReal ENNReal Real

namespace MoT.S03A1A

variable {U : Window} {K g : ℂ → ℂ → ℝ} {a : ℂ → ℝ} {P : Measure (Fld U)} {γ : ℝ}

/-- Compact sets which exhaust an open set, with cutoffs. -/
theorem exists_cut {V : Set ℂ} (hV : IsOpen V) : ∃ (E : ℕ → Set ℂ) (χ : ℕ → C(ℂ, ℝ)),
    (∀ m, IsCompact (E m) ∧ E m ⊆ V) ∧ (∀ A, IsCompact A → A ⊆ V → ∃ m, A ⊆ E m) ∧
    ∀ m, HasCompactSupport (χ m) ∧ tsupport (χ m) ⊆ V ∧ (∀ z ∈ E m, χ m z = 1) ∧ ∀ z, χ m z ∈ Icc (0 : ℝ) 1 := by
  have : LocallyCompactSpace V := hV.locallyCompactSpace
  let D := CompactExhaustion.choice V
  have hD : ∀ m, IsCompact (Subtype.val '' D m) ∧ Subtype.val '' D m ⊆ V := fun m =>
    ⟨(D.isCompact m).image continuous_subtype_val, by rintro _ ⟨x, -, rfl⟩; exact x.2⟩
  have hχ : ∀ m, ∃ f : C(ℂ, ℝ), HasCompactSupport f ∧ tsupport f ⊆ V ∧ (∀ z ∈ Subtype.val '' D m, f z = 1) ∧
      ∀ z, f z ∈ Icc (0 : ℝ) 1 := by
    intro m
    obtain ⟨k, k1, k2, k3, k4⟩ := exists_compact_closed_between (hD m).1 hV (hD m).2
    obtain ⟨f, f1, f2, f3, f4⟩ := exists_continuous_one_zero_of_isCompact (hD m).1 isOpen_interior.isClosed_compl
      (disjoint_compl_right_iff_subset.2 k3)
    refine ⟨f, f3, (closure_minimal (fun z hz => ?_) k2).trans k4, fun z hz => f1 hz, f4⟩
    by_contra h
    exact hz (f2 fun h' => h (interior_subset h'))
  choose χ hχ using hχ
  refine ⟨fun m => Subtype.val '' D m, χ, hD, fun A hA hAV => ?_, hχ⟩
  have hA' : IsCompact (Subtype.val ⁻¹' A : Set V) := by
    rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.2 hAV]; exact hA
  obtain ⟨m, hm⟩ := D.exists_superset_of_isCompact hA'
  exact ⟨m, fun z hz => ⟨⟨z, hAV hz⟩, hm hz, rfl⟩⟩

theorem exists_dense_near {A : Set ℂ} (hA : IsCompact A) (f : C(ℂ, ℝ)) {η : ℝ} (hη : 0 < η) :
    ∃ k : ℕ, ∀ z ∈ A, |f z - TopologicalSpace.denseSeq C(ℂ, ℝ) k z| ≤ η := by
  have h1 : {d : C(ℂ, ℝ) | ∀ z ∈ A, dist (f z) (d z) < η} ∈ 𝓝 f := by
    have := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn (F := fun d : C(ℂ, ℝ) => d) (f := f) (p := 𝓝 f)).1
      tendsto_id A hA
    exact Metric.tendstoUniformlyOn_iff.1 this η hη
  obtain ⟨_, h2, k, rfl⟩ := mem_closure_iff_nhds.1 (TopologicalSpace.denseRange_denseSeq C(ℂ, ℝ) f) _ h1
  exact ⟨k, fun z hz => (h2 z hz).le⟩

/-- The mass of a compact set is finite if `ρ_n` is integrable on it. -/
theorem app_lt_top {h : Fld U} {n : ℕ} {A : Set ℂ} (hA : MeasurableSet A)
    (hi : Integrable fun z => rho γ h n z * A.indicator (fun _ => (1 : ℝ)) z) : areaApp γ h n A < ∞ := by
  have e : (fun z => rho γ h n z * A.indicator (fun _ => (1 : ℝ)) z) = A.indicator (rho γ h n) := by
    funext z
    by_cases hz : z ∈ A
    · rw [indicator_of_mem hz, indicator_of_mem hz, mul_one]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz, mul_zero]
  rw [e, integrable_indicator_iff hA] at hi
  rw [areaApp_eq, withDensity_apply _ hA, Measure.restrict_restrict hA]
  have h1 : IntegrableOn (rho γ h n) (A ∩ points U) := hi.mono_set inter_subset_left
  refine lt_of_eq_of_lt (lintegral_congr fun z => ?_) h1.hasFiniteIntegral
  rw [Real.enorm_eq_ofReal (rho_nonneg _ _ _)]

/-- **Almost sure vague convergence.** -/
theorem vague_ae (hγ : γ ∈ Ioo 0 2) (H : Split U K g a) (hP : IsGauss U K P id) :
    ∀ᵐ h ∂P, QuantumZipper.IsVagueLimitOn (points U) (areaSeq γ h) (qArea γ h) := by
  have hUo : IsOpen (points U) := U.isOpen
  obtain ⟨E, χ, hE, hEx, hχ⟩ := exists_cut hUo
  set d := TopologicalSpace.denseSeq C(ℂ, ℝ)
  -- finite mass
  have fin : ∀ m, ∀ᵐ h ∂P, ∀ᶠ j in atTop, areaSeq γ h j (E m) < ∞ := by
    intro m
    have hm := (hE m).1.isClosed.measurableSet
    obtain ⟨-, -, -, -, h4⟩ := seq_ae hγ H hP (hE m).1 (hE m).2 ((E m).indicator fun _ => (1 : ℝ)) (M := 1)
      (measurable_const.indicator hm) (fun z => by
        by_cases hz : z ∈ E m
        · rw [indicator_of_mem hz, abs_one]
        · rw [indicator_of_notMem hz, abs_zero]; exact zero_le_one) fun z hz => indicator_of_notMem hz _
    filter_upwards [h4] with h hh
    filter_upwards [hh] with j hj
    exact app_lt_top hm hj
  -- convergence for continuous tests
  have con : ∀ f : ℂ → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ points U →
      ∀ᵐ h ∂P, ∃ l, Tendsto (fun j => ∫ z, f z ∂areaSeq γ h j) atTop (𝓝 l) := by
    intro f hf hc hs
    obtain ⟨M, hM⟩ := hf.bounded_above_of_compact_support hc
    obtain ⟨X, -, -, h3, -⟩ := seq_ae hγ H hP hc.isCompact hs f hf.measurable hM fun z hz => image_eq_zero_of_notMem_tsupport hz
    exact h3.mono fun h hh => ⟨X h, hh⟩
  have c1 : ∀ m, ∀ᵐ h ∂P, ∃ l, Tendsto (fun j => ∫ z, χ m z ∂areaSeq γ h j) atTop (𝓝 l) := fun m =>
    con _ (χ m).continuous (hχ m).1 (hχ m).2.1
  have c2 : ∀ m k, ∀ᵐ h ∂P, ∃ l, Tendsto (fun j => ∫ z, χ m z * d k z ∂areaSeq γ h j) atTop (𝓝 l) := fun m k =>
    con _ ((χ m).continuous.mul (d k).continuous) (hχ m).1.mul_right ((tsupport_mul_subset_left).trans (hχ m).2.1)
  filter_upwards [ae_all_iff.2 fin, ae_all_iff.2 c1, ae_all_iff.2 fun m => ae_all_iff.2 (c2 m)] with h h1 h2 h3
  have hfin : ∀ A, IsCompact A → A ⊆ points U → ∀ᶠ j in atTop, areaSeq γ h j A < ∞ := by
    intro A hA hAU
    obtain ⟨m, hm⟩ := hEx A hA hAU
    exact (h1 m).mono fun j hj => (measure_mono hm).trans_lt hj
  obtain ⟨μ, hμ⟩ := QuantumZipper.VagueOpen.exists_isVagueLimitOn_of_tendsto_open hUo hfin fun f hf hc hs => by
    obtain ⟨m, hm⟩ := hEx _ hc.isCompact hs
    obtain ⟨m', hm'⟩ := hEx _ (hχ m).1.isCompact (hχ m).2.1
    have hsub : tsupport f ⊆ tsupport (χ m) := fun z hz => subset_tsupport _ (by
      rw [Function.mem_support, (hχ m).2.2.1 z (hm hz)]; exact one_ne_zero)
    refine QuantumZipper.VagueOpen.tendsto_of_approx (hχ m).1.isCompact (hfin _ (hχ m).1.isCompact (hχ m).2.1) hf hc hsub (φ := χ m')
      (χ m').continuous (hχ m').1 (hfin _ (hχ m').1.isCompact (hχ m').2.1) (fun z => ((hχ m').2.2.2 z).1)
      (fun z hz => ((hχ m').2.2.1 z (hm' hz)).ge) (h2 m') fun η hη => ?_
    obtain ⟨k, hk⟩ := exists_dense_near (hχ m).1.isCompact ⟨f, hf⟩ hη
    refine ⟨fun z => χ m z * d k z, (χ m).continuous.mul (d k).continuous, (hχ m).1.mul_right, tsupport_mul_subset_left,
      fun z => ?_, h3 m k⟩
    have e : f z = χ m z * f z := by
      by_cases hz : z ∈ tsupport f
      · rw [(hχ m).2.2.1 z (hm hz), one_mul]
      · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
    have h5 := (hχ m).2.2.2 z
    change |f z - χ m z * d k z| ≤ η
    by_cases hz : z ∈ tsupport (χ m)
    · have h6 : |f z - d k z| ≤ η := hk z hz
      rw [e, ← mul_sub, abs_mul, abs_of_nonneg h5.1]
      nlinarith [h5.2, abs_nonneg (f z - d k z)]
    · rw [e, image_eq_zero_of_notMem_tsupport hz, zero_mul, zero_mul, sub_zero, abs_zero]; exact hη.le
  exact qArea_eq hμ

/-- **A1a for one law on fields.** -/
theorem conv_law (hγ : γ ∈ Ioo 0 2) (H : Split U K g a) (hP : IsGauss U K P id) : AreaConv γ (brate γ) P (id : Fld U → Fld U) := by
  have hprob := hP.prob
  have hv := vague_ae hγ H hP
  refine ⟨hv, fun f hf hc hs => ?_⟩
  obtain ⟨M, hM⟩ := hf.bounded_above_of_compact_support hc
  obtain ⟨X, hX, h2, h3, -⟩ := seq_ae hγ H hP hc.isCompact hs f hf.measurable hM fun z hz => image_eq_zero_of_notMem_tsupport hz
  have e : ∀ᵐ h ∂P, X h = ∫ z, f z ∂qArea γ h := by
    filter_upwards [hv, h3] with h a1 a2
    exact tendsto_nhds_unique a2 (a1.2.2 f hf hc hs)
  refine ⟨hX.congr e, fun φ Hφ => ?_⟩
  obtain ⟨C, s₀, hC⟩ := h2 φ Hφ
  refine ⟨C, s₀, fun s hs => ⟨(hC s hs).1.int, le_trans (le_of_eq (integral_congr_ae ?_)) (hC s hs).2⟩⟩
  filter_upwards [e] with h hh
  simp only [ms, id, hh]

/-- **A1a for a field on any probability space.** -/
theorem conv_of_split (hγ : γ ∈ Ioo 0 2) (H : Split U K g a) {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} {h : Ω → Fld U}
    (hQ : IsGauss U K Q h) : AreaConv γ (brate γ) Q h := by
  have hprob := hQ.prob
  have hm := hQ.meas
  obtain ⟨c1, c2⟩ := conv_law hγ H (S03F1.isGauss_id.2 ((S03F1.isGauss_iff_law hm).1 hQ))
  refine ⟨ae_of_ae_map hm c1, fun f hf hc hs => ?_⟩
  obtain ⟨d1, d2⟩ := c2 f hf hc hs
  refine ⟨d1.comp_aemeasurable hm, fun φ Hφ => ?_⟩
  obtain ⟨C, s₀, h3⟩ := d2 φ Hφ
  refine ⟨C, s₀, fun s hs => ?_⟩
  obtain ⟨e1, e2⟩ := h3 s hs
  refine ⟨e1.comp_aemeasurable hm, ?_⟩
  have e3 := integral_map (f := fun g : Fld U => |(∫ z, f z * molDens γ φ g s z) - ∫ z, f z ∂qArea γ g|) hm
    (e1.sub d1).abs.aestronglyMeasurable
  exact e3.symm.trans_le e2

end MoT.S03A1A
