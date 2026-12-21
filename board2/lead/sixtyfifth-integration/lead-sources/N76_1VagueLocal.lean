import QuantumZipper.Proofs.LQG.VagueOpenExist
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! Generalize QuantumZipper.VagueOpen's Riesz–Markov construction and
approximation lemma from the plane to a proper second-countable metric
space. This covers both the planar area and real length readings. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set
open scoped CompactlySupported ENNReal Classical

namespace IGBlueprint.Lib.N76_1VagueLocal

variable {X : Type*} [MetricSpace X] [ProperSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

/-- The exact local sequential limit and eventual compact finiteness
conditions of the approved dyadic quantum measure encoding. -/
def LocalVague (U : Set X) (μs : ℕ → Measure X) (μ : Measure X) : Prop :=
  μ Uᶜ=0 ∧ (∀ K⊆U,IsCompact K → μ K<⊤) ∧
    (∀ K⊆U,IsCompact K → ∀ᶠ n : ℕ in atTop, μs n K<⊤) ∧
    ∀ f : X → ℝ,Continuous f → HasCompactSupport f → tsupport f⊆U →
      Tendsto (fun n=>∫ z,f z∂μs n) atTop (𝓝 (∫ z,f z∂μ))

/-- A continuous compactly supported function is integrable when its support has finite mass. -/
theorem integrable_of_testFun {μ : Measure X} {f : X → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) (hμ : μ (tsupport f) < ∞) : Integrable f μ := by
  obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support hfc
  have hs : MeasurableSet (tsupport f) := (isClosed_tsupport f).measurableSet
  have hi : Integrable ((tsupport f).indicator (fun _ => C)) μ :=
    (integrable_indicator_iff hs).2 (integrableOn_const hμ.ne)
  refine hi.mono' hf.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  by_cases hz : z ∈ tsupport f
  · rw [indicator_of_mem hz]; exact hC z
  · rw [indicator_of_notMem hz, image_eq_zero_of_notMem_tsupport hz, norm_zero]

/-- **Existence of the vague limit** from convergence against every test function. -/
theorem exists_localVague_of_tendsto {U : Set X} (hUo : IsOpen U) {μs : ℕ → Measure X}
    (hfin : ∀ K, IsCompact K → K ⊆ U → ∀ᶠ k in atTop, μs k K < ∞)
    (hconv : ∀ f : X → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ U → ∃ l, Tendsto (fun k => ∫ z, f z ∂(μs k)) atTop (𝓝 l)) :
    ∃ μ, LocalVague U μs μ := by
  classical
  have : LocallyCompactSpace U := hUo.locallyCompactSpace
  let E : C_c(U, ℝ) → X → ℝ := fun g => Subtype.val.extend g 0
  have hE : ∀ g, Continuous (E g) ∧ HasCompactSupport (E g) ∧ tsupport (E g) ⊆ U := fun g =>
    ⟨HasCompactSupport.continuous_extend_zero hUo (map_continuous g) g.hasCompactSupport,
      g.hasCompactSupport.extend_zero continuous_subtype_val,
      (g.hasCompactSupport.tsupport_extend_zero_subset continuous_subtype_val).trans
        (Subtype.coe_image_subset _ _)⟩
  have hEval : ∀ g (z : U), E g z = g z := fun g z =>
    Subtype.val_injective.extend_apply _ _ _
  have hEout : ∀ g (z : X), z ∉ U → E g z = 0 := fun g z hz => by
    simp only [E]
    rw [Function.extend_apply' _ _ _ (by rintro ⟨w, rfl⟩; exact hz w.2)]
    rfl
  have hEadd : ∀ g h, E (g + h) = fun z => E g z + E h z := by
    intro g h; funext z
    by_cases hz : z ∈ U
    · rw [hEval (g + h) ⟨z, hz⟩, hEval g ⟨z, hz⟩, hEval h ⟨z, hz⟩]; rfl
    · rw [hEout _ _ hz, hEout _ _ hz, hEout _ _ hz, add_zero]
  have hEsmul : ∀ (c : ℝ) g, E (c • g) = fun z => c * E g z := by
    intro c g; funext z
    by_cases hz : z ∈ U
    · rw [hEval (c • g) ⟨z, hz⟩, hEval g ⟨z, hz⟩]; rfl
    · rw [hEout _ _ hz, hEout _ _ hz, mul_zero]
  let Λ₀ : C_c(U, ℝ) → ℝ := fun g => limUnder atTop (fun k => ∫ z, E g z ∂(μs k))
  have hΛ : ∀ g, Tendsto (fun k => ∫ z, E g z ∂(μs k)) atTop (𝓝 (Λ₀ g)) := fun g =>
    tendsto_nhds_limUnder (hconv _ (hE g).1 (hE g).2.1 (hE g).2.2)
  have hint : ∀ f : X → ℝ, Continuous f ∧ HasCompactSupport f ∧ tsupport f ⊆ U →
      ∀ᶠ k in atTop, Integrable f (μs k) := fun f hf =>
    (hfin _ hf.2.1 hf.2.2).mono fun k hk => integrable_of_testFun hf.1 hf.2.1 hk
  have hadd : ∀ g h, Λ₀ (g + h) = Λ₀ g + Λ₀ h := by
    intro g h
    refine tendsto_nhds_unique (hΛ (g + h)) ?_
    refine ((hΛ g).add (hΛ h)).congr' ?_
    filter_upwards [hint _ (hE g), hint _ (hE h)] with k h1 h2
    rw [hEadd, integral_add h1 h2]
  have hsmul : ∀ (c : ℝ) g, Λ₀ (c • g) = c • Λ₀ g := by
    intro c g
    refine tendsto_nhds_unique (hΛ (c • g)) ?_
    refine ((hΛ g).const_mul c).congr' (Eventually.of_forall fun k => ?_)
    rw [hEsmul]
    exact (integral_const_mul c _).symm
  have hpos : ∀ g, 0 ≤ g → 0 ≤ Λ₀ g := by
    intro g hg
    refine ge_of_tendsto' (hΛ g) fun k => integral_nonneg fun z => ?_
    by_cases hz : z ∈ U
    · rw [hEval g ⟨z, hz⟩]; exact hg ⟨z, hz⟩
    · rw [hEout g z hz]; exact le_rfl
  let Λ : C_c(U, ℝ) →ₚ[ℝ] ℝ :=
    PositiveLinearMap.mk₀ { toFun := Λ₀, map_add' := hadd, map_smul' := hsmul } hpos
  refine ⟨(RealRMK.rieszMeasure Λ).map Subtype.val, ?_, ?_, (fun K hKU hK => hfin K hK hKU), ?_⟩
  · rw [Measure.map_apply measurable_subtype_coe hUo.measurableSet.compl]
    have : (Subtype.val ⁻¹' Uᶜ : Set U) = ∅ := by
      ext z; simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]
      exact z.2
    rw [this, measure_empty]
  · intro K hKU hK
    rw [Measure.map_apply measurable_subtype_coe hK.measurableSet]
    have hK' : IsCompact (Subtype.val ⁻¹' K : Set U) := by
      rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.2 hKU]
      exact hK
    exact hK'.measure_lt_top
  · intro f hf hfc hfU
    have hg : HasCompactSupport (fun z : U => f z) := by
      refine HasCompactSupport.intro (K := (Subtype.val ⁻¹' tsupport f : Set U)) ?_ ?_
      · rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.2 hfU]
        exact hfc
      · intro z hz
        exact image_eq_zero_of_notMem_tsupport hz
    let g : C_c(U, ℝ) := ⟨⟨fun z => f z, hf.comp continuous_subtype_val⟩, hg⟩
    have hEg : E g = f := by
      funext z
      by_cases hz : z ∈ U
      · exact hEval g ⟨z, hz⟩
      · rw [hEout g z hz, image_eq_zero_of_notMem_tsupport (fun h => hz (hfU h))]
    have h1 : ∫ z, f z ∂((RealRMK.rieszMeasure Λ).map Subtype.val) = Λ g := by
      rw [integral_map measurable_subtype_coe.aemeasurable hf.aestronglyMeasurable]
      exact RealRMK.integral_rieszMeasure Λ g
    rw [h1]
    have := hΛ g
    rw [hEg] at this
    exact this

/-- **Convergence of a test integral from convergent approximants** (the Cauchy argument of
`VagueH.tendsto_of_denseTestFamily`, with the approximating family given abstractly). -/
theorem tendsto_of_approx {μs : ℕ → Measure X} {K : Set X} (hK : IsCompact K)
    (hfinK : ∀ᶠ k in atTop, μs k K < ∞) {f : X → ℝ} (hf : Continuous f)
    (hfs : HasCompactSupport f) (hfK : tsupport f ⊆ K) {φ : X → ℝ} (hφc : Continuous φ)
    (hφs : HasCompactSupport φ) (hφfin : ∀ᶠ k in atTop, μs k (tsupport φ) < ∞)
    (hφ0 : ∀ z, 0 ≤ φ z) (hφ1 : ∀ z ∈ K, 1 ≤ φ z)
    (hφconv : ∃ l, Tendsto (fun k => ∫ z, φ z ∂(μs k)) atTop (𝓝 l))
    (happrox : ∀ η > 0, ∃ g : X → ℝ, Continuous g ∧ HasCompactSupport g ∧ tsupport g ⊆ K ∧
      (∀ z, |f z - g z| ≤ η) ∧ ∃ l, Tendsto (fun k => ∫ z, g z ∂(μs k)) atTop (𝓝 l)) :
    ∃ l, Tendsto (fun k => ∫ z, f z ∂(μs k)) atTop (𝓝 l) := by
  obtain ⟨lφ, hlφ⟩ := hφconv
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_)
  set B := |lφ| + 1 with hB
  have hB0 : 0 < B := by positivity
  set η := ε / (4 * B) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨g, hgc, hgs, hgK, hfg, lg, hlg⟩ := happrox η hη0
  obtain ⟨N1, hN1⟩ := Metric.cauchySeq_iff.1 hlg.cauchySeq (ε / 2) (by positivity)
  have hev : ∀ᶠ k in atTop, |∫ z, f z ∂(μs k) - ∫ z, g z ∂(μs k)| ≤ ε / 4 := by
    have hbφ : ∀ᶠ k in atTop, ∫ z, φ z ∂(μs k) < B :=
      hlφ.eventually (gt_mem_nhds (by rw [hB]; linarith [le_abs_self lφ]))
    filter_upwards [hfinK, hφfin, hbφ] with k hkK hkφ hkb
    have hif : Integrable f (μs k) := integrable_of_testFun hf hfs ((measure_mono hfK).trans_lt hkK)
    have hig : Integrable g (μs k) := integrable_of_testFun hgc hgs ((measure_mono hgK).trans_lt hkK)
    have hiφ : Integrable φ (μs k) := integrable_of_testFun hφc hφs hkφ
    have hpt : ∀ z, |f z - g z| ≤ η * φ z := by
      intro z
      by_cases hz : z ∈ K
      · calc |f z - g z| ≤ η := hfg z
          _ = η * 1 := (mul_one η).symm
          _ ≤ η * φ z := mul_le_mul_of_nonneg_left (hφ1 z hz) hη0.le
      · rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hfK h)),
          image_eq_zero_of_notMem_tsupport (fun h => hz (hgK h)), sub_zero, abs_zero]
        exact mul_nonneg hη0.le (hφ0 z)
    calc |∫ z, f z ∂(μs k) - ∫ z, g z ∂(μs k)| = |∫ z, (f z - g z) ∂(μs k)| := by
          rw [integral_sub hif hig]
      _ ≤ ∫ z, |f z - g z| ∂(μs k) := abs_integral_le_integral_abs
      _ ≤ ∫ z, η * φ z ∂(μs k) :=
          integral_mono (hif.sub hig).abs (hiφ.const_mul η) hpt
      _ = η * ∫ z, φ z ∂(μs k) := integral_const_mul _ _
      _ ≤ η * B := mul_le_mul_of_nonneg_left hkb.le hη0.le
      _ = ε / 4 := by rw [hη]; field_simp
  obtain ⟨N2, hN2⟩ := eventually_atTop.1 hev
  refine ⟨max N1 N2, fun m hm n hn => ?_⟩
  have h1 := hN2 m (le_of_max_le_right hm)
  have h2 := hN2 n (le_of_max_le_right hn)
  have h3 := hN1 m (le_of_max_le_left hm) n (le_of_max_le_left hn)
  rw [Real.dist_eq] at h3 ⊢
  calc |∫ z, f z ∂(μs m) - ∫ z, f z ∂(μs n)|
      ≤ |∫ z, f z ∂(μs m) - ∫ z, g z ∂(μs m)| + |∫ z, g z ∂(μs m) - ∫ z, g z ∂(μs n)| +
        |∫ z, g z ∂(μs n) - ∫ z, f z ∂(μs n)| := by
        have := abs_sub_le (∫ z, f z ∂(μs m)) (∫ z, g z ∂(μs m)) (∫ z, f z ∂(μs n))
        have := abs_sub_le (∫ z, g z ∂(μs m)) (∫ z, g z ∂(μs n)) (∫ z, f z ∂(μs n))
        linarith
    _ < ε / 4 + ε / 2 + ε / 4 := by
        rw [abs_sub_comm (∫ z, g z ∂(μs n))]
        linarith
    _ = ε := by ring


end IGBlueprint.Lib.N76_1VagueLocal

#print axioms IGBlueprint.Lib.N76_1VagueLocal.exists_localVague_of_tendsto
#print axioms IGBlueprint.Lib.N76_1VagueLocal.tendsto_of_approx
