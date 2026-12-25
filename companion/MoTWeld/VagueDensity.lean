import MoTWeld.Defs

/-!
# Vague limits and continuous densities

`vague_tilt`: let `m ε → μ` vaguely in `U`, and let `m' ε` have the density `r ε` with respect to `m ε`. If `r ε → G` uniformly on compact subsets
of `U` and `G ≥ 0` is continuous on `U`, then `m' ε → G μ` vaguely in `U`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal Real

namespace MoT.Weld.StripSum

variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]

/-- A continuous density keeps the measure off `Uᶜ` and finite on compact sets, and it is read by the integrals. -/
theorem weight_facts {U : Set X} (hU : IsOpen U) {μ : Measure X} (h0 : μ Uᶜ = 0) (hf : ∀ B ⊆ U, IsCompact B → μ B < ⊤)
    {G : X → ℝ} (hG : ContinuousOn G U) (hG0 : ∀ x ∈ U, 0 ≤ G x) :
    weight μ G Uᶜ = 0 ∧ (∀ B ⊆ U, IsCompact B → weight μ G B < ⊤) ∧ ∀ f : X → ℝ, ∫ x, f x ∂weight μ G = ∫ x, G x * f x ∂μ := by
  have hr : μ.restrict U = μ := Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact h0)
  have hm : AEMeasurable G μ := by
    have := hG.aemeasurable (μ := μ) hU.measurableSet
    rwa [hr] at this
  have hU' : ∀ᵐ x ∂μ, x ∈ U := by rw [ae_iff]; exact h0
  refine ⟨withDensity_absolutelyContinuous _ _ h0, fun B hB hBc => ?_, fun f => ?_⟩
  · obtain ⟨C, hC⟩ := hBc.exists_bound_of_continuousOn (hG.mono hB)
    unfold weight
    rw [withDensity_apply _ hBc.measurableSet]
    calc ∫⁻ x in B, ENNReal.ofReal (G x) ∂μ ≤ ∫⁻ _ in B, ENNReal.ofReal C ∂μ :=
          setLIntegral_mono measurable_const fun x hx => ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC x hx))
      _ = ENNReal.ofReal C * μ B := by rw [setLIntegral_const]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hf B hB hBc)
  · unfold weight
    rw [integral_withDensity_eq_integral_toReal_smul₀ hm.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae ?_
    filter_upwards [hU'] with x hx
    rw [ENNReal.toReal_ofReal (hG0 x hx), smul_eq_mul]

omit [T2Space X] [MeasurableSpace X] [BorelSpace X] in
theorem continuous_mul_of_tsupport {U : Set X} (hU : IsOpen U) {f G : X → ℝ} (hf : Continuous f) (hs : tsupport f ⊆ U)
    (hG : ContinuousOn G U) : Continuous fun x => G x * f x := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ U
  · exact (hG.continuousAt (hU.mem_nhds hx)).mul hf.continuousAt
  · have h1 : (tsupport f)ᶜ ∈ 𝓝 x := (isClosed_tsupport f).isOpen_compl.mem_nhds fun h => hx (hs h)
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [h1] with z hz
    rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]

theorem vague_tilt {U : Set X} (hU : IsOpen U) {m m' : ℝ → Measure X} {μ : Measure X} (H : vagueLocal U m μ)
    {G : X → ℝ} (hG : ContinuousOn G U) (hG0 : ∀ x ∈ U, 0 ≤ G x) (r : ℝ → X → ℝ)
    (hr : ∀ f : X → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ U → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Integrable f (m ε) ∧ Integrable (fun x => r ε x * f x) (m ε) ∧ ∫ x, f x ∂m' ε = ∫ x, r ε x * f x ∂m ε)
    (hu : ∀ K ⊆ U, IsCompact K → ∀ η > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ K, |r ε x - G x| ≤ η) :
    vagueLocal U m' (weight μ G) := by
  obtain ⟨h0, hfin, hlim⟩ := H
  obtain ⟨w0, w1, w2⟩ := weight_facts hU h0 hfin hG hG0
  refine ⟨w0, w1, fun f hf hc hs => ?_⟩
  rw [w2 f]
  have hGf := continuous_mul_of_tsupport hU hf hs hG
  have hGs : tsupport (fun x => G x * f x) ⊆ U := (tsupport_mul_subset_right).trans hs
  have hGc : HasCompactSupport fun x => G x * f x := hc.mul_left
  have h1 := hlim _ hGf hGc hGs
  have hac : HasCompactSupport fun x => |f x| := hc.comp_left (g := fun t : ℝ => |t|) abs_zero
  have has : tsupport (fun x => |f x|) ⊆ U := (closure_mono fun x hx => by
    simp only [Function.mem_support] at hx ⊢; exact fun h => hx (by rw [h, abs_zero])).trans hs
  have h2 := hlim _ hf.abs hac has
  let A : ℝ := ∫ x, |f x| ∂μ
  have hA : 0 ≤ A := integral_nonneg fun x => abs_nonneg _
  have hd : Tendsto (fun ε => ∫ x, f x ∂m' ε - ∫ x, G x * f x ∂m ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun e he => ?_
    have he' : 0 < e / (2 * (A + 1)) := by positivity
    filter_upwards [hr f hf hc hs, hr _ hGf hGc hGs, hu _ hs hc.isCompact _ he', h2.eventually (gt_mem_nhds (lt_add_one A))]
      with ε ⟨i1, i2, e1⟩ ⟨i3, _, _⟩ h4 h5
    rw [Real.dist_eq, sub_zero, e1, ← integral_sub i2 i3, ← Real.norm_eq_abs]
    have h6 : ‖∫ x, (r ε x * f x - G x * f x) ∂m ε‖ ≤ ∫ x, e / (2 * (A + 1)) * |f x| ∂m ε := by
      refine norm_integral_le_of_norm_le (i1.abs.const_mul _) (ae_of_all _ fun x => ?_)
      rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      by_cases hx : x ∈ tsupport f
      · exact mul_le_mul_of_nonneg_right (h4 x hx) (abs_nonneg _)
      · simp [image_eq_zero_of_notMem_tsupport hx]
    rw [integral_const_mul] at h6
    refine h6.trans_lt ?_
    calc e / (2 * (A + 1)) * ∫ x, |f x| ∂m ε ≤ e / (2 * (A + 1)) * (A + 1) := by gcongr
      _ = e / 2 := by field_simp
      _ < e := by linarith
  simpa using hd.add h1

end MoT.Weld.StripSum
