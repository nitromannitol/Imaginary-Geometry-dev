import IGBlueprint.Lib.N26_1FinIndex
import IGBlueprint.Lib.N27_1FinCond

/-!
# Node 72.9 (adapted copy of a file of node 72.0, ig24), the source ray: tests which see one turn of the ray

* `exists_test`: near a compact set `K` of positive capacity there are tests off `K` whose surviving variance is as small as we
  like, while their pairing with the increment `u` of one turn stays equal to the capacity.
* `singular_of_shift`: two laws of a field with the same surviving covariance off `K`, whose means differ by `c u`, `c ≠ 0`, are
  mutually singular.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_9Fin.Src

open IGBlueprint LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm IGBlueprint.Lib.N26_1Fin

variable {U : Window} {K : Set ℂ} {f : ℂ → ℝ}

/-- The increment of one turn is the same for all plateaus. -/
theorem plateU_same (hU : ZBAdmissible U) (hUne : (U : Set ℂ).Nonempty) (hK : IsClosed K) {g : ℂ → ℝ}
    (hf : plateau K U f 1) (hg : plateau K U g 1) (φ : Test U) : plateU U K f φ = plateU U K g φ := by
  rw [plateU_off hU hUne hK hf hg φ, plateU_off hU hUne hK hg hg φ]

/-- **Tests off `K` of small variance which see the increment.** -/
theorem exists_test (hU : ZBAdmissible U) (hUne : (U : Set ℂ).Nonempty) (hK : IsClosed K)
    (hf : plateau K U f 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : Test U, tsupport φ ⊆ points U \ K ∧ plateU U K f φ = capacity U K ∧ greenCov (points U \ K) φ φ < ε := by
  have hne : {c | ∃ g, plateau K U g 1 ∧ c = energy (points U) g}.Nonempty := ⟨_, f, hf, rfl⟩
  obtain ⟨_, ⟨g, hg, rfl⟩, h1⟩ := exists_lt_of_csInf_lt hne (show capacity U K < capacity U K + ε by linarith)
  let G : zsSub (U : Set ℂ) := ⟨g, zs_plateau hg⟩
  have hGz : (cmTestOn G : ℂ → ℝ) = negLap g := coe_cmTestOn G
  refine ⟨cmTestOn G, fun z hz => ⟨(cmTestOn G).tsupport_subset hz, fun hzK => ?_⟩, ?_, ?_⟩
  · obtain ⟨V, hV, hKV, hgV⟩ := hg.2.2.2
    refine notMem_tsupport_iff_eventuallyEq.2 ?_ hz
    filter_upwards [hV.mem_nhds (hKV hzK)] with w hw
    have h5 : g =ᶠ[𝓝 w] fun _ => 1 := eventually_of_mem (hV.mem_nhds hw) hgV
    rw [hGz, N22_1Fin.negLap_congr h5, negLap_harmonic (InnerProductSpace.harmonicOnNhd_const (1 : ℝ) w (mem_univ w))]
    rfl
  · rw [plateU_same hU hUne hK hf hg, capacity_eq hU hK hg]
    exact plateU_plate hUne hU hK G
  · have h2 := capacity_eq hU hK hg
    have h3 : greenCov (points U \ K) (cmTestOn G) (cmTestOn G) = plateVar U K g := by rw [hGz]; rfl
    rw [h3]
    unfold plateQ at h2
    linarith

/-- The distance of a character to its value at the mean. -/
theorem sq_char {Ω : Type} [MeasurableSpace Ω] {κ : Measure Ω} [IsProbabilityMeasure κ] {Y : Ω → ℝ} (hY : Measurable Y)
    {a v : ℝ} (h : ∫ x, cis (Y x) ∂κ = charGaussian a v) :
    ∫ x, ‖cis (Y x) - cis a‖ ^ 2 ∂κ = 2 - 2 * Real.exp (-v / 2) := by
  have hm : Measurable fun x => cis (Y x) := N27_1Fin.cis_cont.measurable.comp hY
  have hi : Integrable (fun x => cis (Y x) * (starRingEnd ℂ) (cis a)) κ :=
    Integrable.of_bound (hm.mul_const _).aestronglyMeasurable 1 (ae_of_all _ fun x => by
      rw [norm_mul, N27_1Fin.norm_cis_one, RCLike.norm_conj, N27_1Fin.norm_cis_one, one_mul])
  have e : ∀ x, ‖cis (Y x) - cis a‖ ^ 2 = 2 - 2 * (cis (Y x) * (starRingEnd ℂ) (cis a)).re := fun x => by
    have h1 : ‖cis (Y x)‖ = 1 := N27_1Fin.norm_cis_one _
    have h2 : ‖cis a‖ = 1 := N27_1Fin.norm_cis_one _
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, h1, h2]
    ring
  simp only [e]
  have hi' : Integrable (fun x => (cis (Y x) * (starRingEnd ℂ) (cis a)).re) κ := hi.re
  rw [integral_sub (integrable_const _) (hi'.const_mul 2), integral_const_mul]
  have h3 : ∫ x, (cis (Y x) * (starRingEnd ℂ) (cis a)).re ∂κ = (∫ x, cis (Y x) * (starRingEnd ℂ) (cis a) ∂κ).re :=
    integral_re hi
  rw [h3, integral_mul_const, h]
  have h4 : charGaussian a v * (starRingEnd ℂ) (cis a) = ((Real.exp (-v / 2) : ℝ) : ℂ) := by
    unfold charGaussian cis
    rw [← Complex.exp_conj, ← Complex.exp_add, Complex.ofReal_exp]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  rw [h4, Complex.ofReal_re]
  simp

/-- Characters which are far from their mean have a small chance. -/
theorem far_char {Ω : Type} [MeasurableSpace Ω] {κ : Measure Ω} [IsProbabilityMeasure κ] {Y : Ω → ℝ} (hY : Measurable Y)
    {a v δ : ℝ} (hδ : 0 < δ) (h : ∫ x, cis (Y x) ∂κ = charGaussian a v) :
    κ {x | δ ≤ ‖cis (Y x) - cis a‖} ≤ ENNReal.ofReal ((2 - 2 * Real.exp (-v / 2)) / δ ^ 2) := by
  have hm : Measurable fun x => ‖cis (Y x) - cis a‖ ^ 2 :=
    (((N27_1Fin.cis_cont.measurable.comp hY).sub_const _).norm).pow_const 2
  have hi : Integrable (fun x => ‖cis (Y x) - cis a‖ ^ 2) κ :=
    Integrable.of_bound hm.aestronglyMeasurable 4 (ae_of_all _ fun x => by
      have h1 : ‖cis (Y x) - cis a‖ ≤ 2 := (norm_sub_le _ _).trans (by
        rw [N27_1Fin.norm_cis_one, N27_1Fin.norm_cis_one]; norm_num)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [norm_nonneg (cis (Y x) - cis a)])
  have h1 := mul_meas_ge_le_integral_of_nonneg (ae_of_all κ fun x => sq_nonneg ‖cis (Y x) - cis a‖) hi (δ ^ 2)
  rw [sq_char hY h] at h1
  have h2 : {x | δ ≤ ‖cis (Y x) - cis a‖} ⊆ {x | δ ^ 2 ≤ ‖cis (Y x) - cis a‖ ^ 2} := fun x hx =>
    pow_le_pow_left₀ hδ.le hx 2
  refine (measure_mono h2).trans ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top κ _)]
  refine ENNReal.ofReal_le_ofReal ((le_div_iff₀ (by positivity)).2 ?_)
  rw [mul_comm]
  exact h1

/-- **A shift by the increment of a set of positive capacity is seen by the field.** -/
theorem singular_of_shift (hU : ZBAdmissible U) (hUne : (U : Set ℂ).Nonempty) (hK : IsClosed K) (hf : plateau K U f 1)
    (hcap : 0 < capacity U K) {κ κ' : Measure (Fld U)} [IsProbabilityMeasure κ] [IsProbabilityMeasure κ'] {M M' : Fld U} {c : ℝ}
    (hc : c ≠ 0) (h1 : ∀ φ : Test U, ∫ y, cis (y φ) ∂κ = charGaussian (M φ) (greenCov (points U \ K) φ φ))
    (h2 : ∀ φ : Test U, ∫ y, cis (y φ) ∂κ' = charGaussian (M' φ) (greenCov (points U \ K) φ φ))
    (hM : ∀ φ : Test U, tsupport φ ⊆ points U \ K → M' φ = M φ + c * plateU U K f φ) : κ ⟂ₘ κ' := by
  set s : ℝ := (c * capacity U K)⁻¹ with hs
  have hs0 : c * capacity U K ≠ 0 := mul_ne_zero hc hcap.ne'
  -- tests of small variance on which the means differ by one
  have hψ : ∀ n : ℕ, ∃ ψ : Test U, M' ψ = M ψ + 1 ∧ greenCov (points U \ K) ψ ψ ≤ 1 / ((n : ℝ) + 1) := fun n => by
    have hs2 : 0 < s ^ 2 := by have := inv_ne_zero hs0; positivity
    obtain ⟨φ, a1, a2, a3⟩ := exists_test hU hUne hK hf (ε := 1 / ((n : ℝ) + 1) / s ^ 2) (by positivity)
    refine ⟨s • φ, ?_, ?_⟩
    · rw [hM (s • φ) ((closure_mono (Function.support_const_smul_subset s φ)).trans a1), map_smul, map_smul, a2, smul_eq_mul, smul_eq_mul, hs]
      field_simp
    · have e : greenCov (points (sv U K hK)) (s • φ : Test U) (s • φ : Test U) = s ^ 2 * greenCov (points (sv U K hK)) φ φ := by
        rw [greenCov_smul_left hU (sv_le hK), greenCov_comm hU (sv_le hK), greenCov_smul_left hU (sv_le hK)]; ring
      change greenCov (points (sv U K hK)) _ _ ≤ _
      rw [e]
      have a3' : greenCov (points (sv U K hK)) φ φ < 1 / ((n : ℝ) + 1) / s ^ 2 := a3
      rw [lt_div_iff₀ hs2] at a3'
      linarith
  choose ψ hψ1 hψ2 using hψ
  have hψ0 : ∀ n, 0 ≤ greenCov (points U \ K) (ψ n) (ψ n) := fun n => greenCov_nonneg hU (sv_le hK) (ψ n)
  have hlim : Tendsto (fun n => greenCov (points U \ K) (ψ n) (ψ n)) atTop (𝓝 0) :=
    squeeze_zero hψ0 hψ2 tendsto_one_div_add_atTop_nhds_zero_nat
  -- the two values
  have hne : cis 1 ≠ 1 := fun h => by
    have h3 := congrArg Complex.re h
    unfold cis at h3
    rw [Complex.exp_ofReal_mul_I_re, Complex.one_re] at h3
    have hπ := Real.pi_gt_three
    exact one_ne_zero ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)).1 h3)
  set δ : ℝ := ‖cis 1 - 1‖ / 2 with hδ
  have hδ0 : 0 < δ := half_pos (norm_pos_iff.2 (sub_ne_zero.2 hne))
  have hb : Tendsto (fun n => ENNReal.ofReal ((2 - 2 * Real.exp (-greenCov (points U \ K) (ψ n) (ψ n) / 2)) / δ ^ 2)) atTop (𝓝 0) := by
    have h3 : Continuous fun v : ℝ => ENNReal.ofReal ((2 - 2 * Real.exp (-v / 2)) / δ ^ 2) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    have h4 := (h3.tendsto 0).comp hlim
    rw [show ENNReal.ofReal ((2 - 2 * Real.exp (-0 / 2)) / δ ^ 2) = 0 by simp] at h4
    exact h4
  rw [Measure.mutuallySingular_iff_disjoint]
  intro ξ hξ hξ'
  rw [le_bot_iff]
  refine Measure.measure_univ_eq_zero.1 (le_antisymm ?_ bot_le)
  refine ge_of_tendsto' (by simpa using hb.add hb) fun n => ?_
  have hm : Measurable fun y : Fld U => y (ψ n) := measurable_distOn_apply (ψ n)
  have b1 := far_char hm hδ0 (h1 (ψ n))
  have b2 := far_char hm hδ0 (h2 (ψ n))
  have hcov : (univ : Set (Fld U)) ⊆ {y | δ ≤ ‖cis (y (ψ n)) - cis (M (ψ n))‖} ∪ {y | δ ≤ ‖cis (y (ψ n)) - cis (M' (ψ n))‖} :=
      fun y _ => by
    by_contra hcon
    rw [mem_union, not_or, mem_ofPred_eq, mem_ofPred_eq, not_le, not_le] at hcon
    have e1 : ‖cis (M' (ψ n)) - cis (M (ψ n))‖ = 2 * δ := by
      have e2 : cis (M' (ψ n)) - cis (M (ψ n)) = cis (M (ψ n)) * (cis 1 - 1) := by
        rw [hψ1 n]
        unfold cis
        rw [Complex.ofReal_add, add_mul, Complex.exp_add]; ring
      rw [e2, norm_mul, N27_1Fin.norm_cis_one, one_mul, hδ]; ring
    have e3 : cis (M' (ψ n)) - cis (M (ψ n)) =
        (cis (y (ψ n)) - cis (M (ψ n))) - (cis (y (ψ n)) - cis (M' (ψ n))) := by ring
    have e4 := norm_sub_le (cis (y (ψ n)) - cis (M (ψ n))) (cis (y (ψ n)) - cis (M' (ψ n)))
    rw [← e3, e1] at e4
    linarith [hcon.1, hcon.2]
  calc ξ univ ≤ ξ {y | δ ≤ ‖cis (y (ψ n)) - cis (M (ψ n))‖} + ξ {y | δ ≤ ‖cis (y (ψ n)) - cis (M' (ψ n))‖} :=
        (measure_mono hcov).trans (measure_union_le _ _)
    _ ≤ _ := add_le_add ((hξ _).trans b1) ((hξ' _).trans b2)

end IGBlueprint.Lib.N72_9Fin.Src
