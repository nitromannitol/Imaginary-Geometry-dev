import IGBlueprint.Lib.N42_1FinIndep
import IGBlueprint.Lib.N42_1FinCut

/-!
# Node 42.1: the part of a field off a component is independent of the component

Let `h` have Gaussian characters with the Green variance of `D ∪ U`, `D`, `U` disjoint open. For a
test `φ` there is an `L²` limit `Ξ` of tests in `U` such that `h φ - E[h φ] - Ξ` is a centred
Gaussian variable of variance `σ²_D(φ)`, independent of every field read from the tests in `U`
(`exists_split`).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N42_1Fin

open IGBlueprint IGBlueprint.Lib.N4_5L IGBlueprint.Lib.N2_2Integrand

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {κ : Measure Ω} [IsProbabilityMeasure κ]
  {D U V : Set ℂ} {h Y : Ω → HField}

theorem gc_comm (hV : IsOpen V) (hVH : V ⊆ IGBlueprint.H) (a b : HTest) : gc V a b = gc V b a := by
  rw [gc_inner hV hVH, gc_inner hV hVH, real_inner_comm]

/-- A test in `U` has no Green energy off `U`. -/
theorem cov_off (hD : IsOpen D) (hU : IsOpen U) (hd : Disjoint D U) (hH : D ∪ U ⊆ IGBlueprint.H)
    (ρ ψ : HTest) (hψ : tsupport (ψ : ℂ → ℝ) ⊆ U) : gc D ρ ψ = 0 := by
  have hDH := subset_union_left.trans hH
  have h1 := cov_part hU hD hd.symm (by rwa [union_comm]) ψ ρ hψ
  have h2 := cov_union hU hD hd.symm (by rwa [union_comm]) ψ ρ
  rw [gc_comm hD hDH]
  linarith

theorem gc_expand (hV : IsOpen V) (hVH : V ⊆ IGBlueprint.H) (s : ℝ) (ρ ψ : HTest) :
    gc V (s • ρ + ψ) (s • ρ + ψ) = s ^ 2 * gc V ρ ρ + 2 * s * gc V ρ ψ + gc V ψ ψ := by
  rw [cov_sq hV hVH, map_add, map_smul, norm_add_sq_real, cov_sq hV hVH, cov_sq hV hVH,
    gc_inner hV hVH, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_left]
  ring

omit [IsProbabilityMeasure κ] in
theorem norm_cis_sub_le (a b : ℝ) : ‖cis a - cis b‖ ≤ |a - b| := by
  have h1 : cis a - cis b = cis b * (cis (a - b) - 1) := by
    rw [mul_sub, ← cis_add, mul_one]; congr 2; ring
  rw [h1, norm_mul]
  have h2 : ‖cis b‖ = 1 := by unfold cis; exact Complex.norm_exp_ofReal_mul_I b
  rw [h2, one_mul]
  exact norm_cis_sub_one_le _

theorem tendsto_integral_cis {G : ℕ → Ω → ℝ} {G' : Ω → ℝ} (hG : ∀ j, MemLp (G j) 2 κ)
    (hG' : MemLp G' 2 κ) (hL : Tendsto (fun j => eLpNorm (G j - G') 2 κ) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ ω, cis (G j ω) ∂κ) atTop (𝓝 (∫ ω, cis (G' ω) ∂κ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun j => (eLpNorm (G j - G') 2 κ).toReal) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hL
    simpa [Function.comp_def] using this
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) h1
  have hi := integrable_cis (hG j).aestronglyMeasurable
  have hi' := integrable_cis hG'.aestronglyMeasurable
  rw [← integral_sub hi hi']
  have hd : MemLp (G j - G') 2 κ := (hG j).sub hG'
  have hd1 : MemLp (G j - G') 1 κ := hd.mono_exponent (by norm_num)
  calc ‖∫ ω, (cis (G j ω) - cis (G' ω)) ∂κ‖ ≤ ∫ ω, ‖(G j - G') ω‖ ∂κ :=
        norm_integral_le_of_norm_le (memLp_one_iff_integrable.1 hd1).norm
          (Eventually.of_forall fun ω => norm_cis_sub_le _ _)
    _ = (eLpNorm (G j - G') 1 κ).toReal := by
        rw [integral_norm_eq_lintegral_enorm hd1.aestronglyMeasurable, eLpNorm_one_eq_lintegral_enorm]
    _ ≤ (eLpNorm (G j - G') 2 κ).toReal :=
        ENNReal.toReal_mono hd.eLpNorm_ne_top
          (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) hd.aestronglyMeasurable)

/-- The centred test. -/
def ctr (κ : Measure Ω) (h : Ω → HField) (φ : HTest) (ω : Ω) : ℝ := h ω φ - ∫ ω, h ω φ ∂κ

theorem ctr_sub (hG : GaussOn κ V h) (hh : Measurable h) (hV : IsOpen V) (hVH : V ⊆ IGBlueprint.H)
    (φ ψ : HTest) : ctr κ h φ - ctr κ h ψ = ctr κ h (φ - ψ) := by
  funext ω
  have e : ∫ ω, h ω (φ - ψ) ∂κ = (∫ ω, h ω φ ∂κ) - ∫ ω, h ω ψ ∂κ := by
    simp_rw [map_sub]
    exact integral_sub ((hG.memLp hh hV hVH φ).integrable (by norm_num))
      ((hG.memLp hh hV hVH ψ).integrable (by norm_num))
  simp only [ctr, Pi.sub_apply, e]
  rw [map_sub]
  ring

theorem ctr_memLp (hG : GaussOn κ V h) (hh : Measurable h) (hV : IsOpen V) (hVH : V ⊆ IGBlueprint.H)
    (φ : HTest) : MemLp (ctr κ h φ) 2 κ := (hG.memLp hh hV hVH φ).sub (memLp_const _)

/-- **The `L²` limit of the tests in `U`.** -/
theorem exists_limit (hG : GaussOn κ (D ∪ U) h) (hh : Measurable h) (hD : IsOpen D) (hU : IsOpen U)
    (hd : Disjoint D U) (hH : D ∪ U ⊆ IGBlueprint.H) {φ : HTest} {ψ : ℕ → HTest}
    (hs : ∀ j, tsupport (ψ j : ℂ → ℝ) ⊆ U)
    (hl : Tendsto (fun j => gc U (φ - ψ j) (φ - ψ j)) atTop (𝓝 0)) :
    ∃ Ξ : Ω → ℝ, MemLp Ξ 2 κ ∧ Tendsto (fun j => eLpNorm (ctr κ h (ψ j) - Ξ) 2 κ) atTop (𝓝 0) := by
  have hV := hD.union hU
  have hUH := subset_union_right.trans hH
  have hm := fun j => ctr_memLp hG hh hV hH (ψ j)
  have hcau : CauchySeq fun j => covL hU hUH (ψ j) := by
    refine Tendsto.cauchySeq (x := covL hU hUH φ) ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h2 := hl.sqrt
    rw [Real.sqrt_zero] at h2
    refine h2.congr fun j => ?_
    rw [cov_sq hU hUH, Real.sqrt_sq (norm_nonneg _), map_sub, norm_sub_rev]
  have hdist : ∀ i j, dist ((hm i).toLp _) ((hm j).toLp _) =
      dist (covL hU hUH (ψ i)) (covL hU hUH (ψ j)) := fun i j => by
    rw [dist_eq_norm, dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp, ctr_sub hG hh hV hH,
      show ctr κ h (ψ i - ψ j) = fun ω => h ω (ψ i - ψ j) - ∫ ω, h ω (ψ i - ψ j) ∂κ from rfl,
      hG.eLp hh hV hH, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), cov_union hD hU hd hH,
      cov_off hD hU hd hH _ _ ((tsupport_sub _ _).trans (union_subset (hs i) (hs j))), zero_add,
      cov_sq hU hUH, Real.sqrt_sq (norm_nonneg _), map_sub]
  have hcau' : CauchySeq fun j => (hm j).toLp (ctr κ h (ψ j)) := by
    rw [Metric.cauchySeq_iff] at hcau ⊢
    intro ε hε
    obtain ⟨n, hn⟩ := hcau ε hε
    exact ⟨n, fun i hi j hj => by rw [hdist]; exact hn i hi j hj⟩
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcau'
  refine ⟨L, Lp.memLp L, ?_⟩
  have h1 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hL
  refine h1.congr fun j => eLpNorm_congr_ae ?_
  filter_upwards [(hm j).coeFn_toLp] with ω h1
  simp only [Pi.sub_apply, h1]

/-- The fields read from the tests in `U`. -/
structure Reads (κ : Measure Ω) (U : Set ℂ) (h Y : Ω → HField) : Prop where
  into : ∀ ψ : HTest, tsupport (ψ : ℂ → ℝ) ⊆ U →
    ∃ (ψ' : HTest) (c : ℝ), ∀ᵐ ω ∂κ, h ω ψ = Y ω ψ' + c
  back : ∀ ψ' : HTest, ∃ (ψ : HTest) (c : ℝ), tsupport (ψ : ℂ → ℝ) ⊆ U ∧
    ∀ᵐ ω ∂κ, Y ω ψ' = h ω ψ + c

/-- The limit is known for the field read from the tests in `U`. -/
theorem limit_known (hG : GaussOn κ (D ∪ U) h) (hh : Measurable h) (hY : Measurable Y)
    (hD : IsOpen D) (hU : IsOpen U) (hH : D ∪ U ⊆ IGBlueprint.H) (hR : Reads κ U h Y)
    {ψ : ℕ → HTest} (hs : ∀ j, tsupport (ψ j : ℂ → ℝ) ⊆ U) {Ξ : Ω → ℝ} (hΞ : MemLp Ξ 2 κ)
    (hl : Tendsto (fun j => eLpNorm (ctr κ h (ψ j) - Ξ) 2 κ) atTop (𝓝 0)) :
    AEStronglyMeasurable[MeasurableSpace.comap Y inferInstance] Ξ κ := by
  have hm := fun j => ctr_memLp hG hh (hD.union hU) hH (ψ j)
  obtain ⟨ns, -, hns⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num)
    (fun j => (hm j).aestronglyMeasurable) hΞ.aestronglyMeasurable hl).exists_seq_tendsto_ae
  refine aesm_tendsto hY.comap_le (fun n => ?_) hns
  obtain ⟨ψ', c, hc⟩ := hR.into (ψ (ns n)) (hs _)
  have h1 : Measurable[MeasurableSpace.comap Y inferInstance]
      fun ω => Y ω ψ' + c - ∫ ω, h ω (ψ (ns n)) ∂κ :=
    (((LQGMetric.measurable_distOn_apply ψ').comp (comap_measurable Y)).add_const c).sub_const _
  refine h1.stronglyMeasurable.aestronglyMeasurable.congr ?_
  filter_upwards [hc] with ω h2
  simp only [ctr, h2]

end IGBlueprint.Lib.N42_1Fin
