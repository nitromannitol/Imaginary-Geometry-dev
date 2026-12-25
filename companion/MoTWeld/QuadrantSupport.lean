import MoTWeld.QuadrantLaw

/-!
# The stable law charges every small box of the open quadrant

`box_jump`: the jump measure charges every box; `box_weight`: so does the law with exponent `T Λ`, that is the measure with density `q T`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Weld.Quadrant

variable {α : ℝ} {Λ : Measure (ℝ × ℝ)}

/-- The jump measure charges every box in the open quadrant. -/
theorem box_jump (h : Jumps α Λ) {x y ε : ℝ} (hx : 0 < x) (hy : 0 < y) (hε : 0 < ε) :
    0 < Λ (Icc x (x + ε) ×ˢ Icc y (y + ε)) := by
  obtain ⟨s, hs, s1, s2, s3⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ s * (3 * x) ≤ ε ∧ s * y ≤ ε := by
    refine ⟨min 1 (min (ε / (3 * x)) (ε / y)), by positivity, min_le_left _ _, ?_, ?_⟩
    · exact (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_left _ _))
    · exact (le_div_iff₀ hy).1 ((min_le_right _ _).trans (min_le_right _ _))
  set l : ℝ := 1 + s with hl
  have hl1 : 1 < l := by linarith
  have hl0 : 0 < l := by linarith
  have hxy : 0 < x / y := div_pos hx hy
  set C : Set (ℝ × ℝ) := {z | x / y * z.2 < z.1 ∧ z.1 < x / y * l * z.2} with hC
  have hC0 : 0 < Λ C := h.ratio _ _ hxy (by nlinarith)
  obtain ⟨k, hk⟩ : ∃ k : ℤ, 0 < Λ (C ∩ {z | l ^ k ≤ z.2 ∧ z.2 < l ^ (k + 1)}) := by
    by_contra! hc
    have h0 : Λ (⋃ k : ℤ, C ∩ {z | l ^ k ≤ z.2 ∧ z.2 < l ^ (k + 1)}) = 0 := measure_iUnion_null fun k => le_zero_iff.1 (hc k)
    refine hC0.ne' (measure_mono_null_ae ?_ h0)
    filter_upwards [h.pos] with z hz hzC
    obtain ⟨k, hk⟩ := exists_mem_Ico_zpow hz.2 hl1
    exact mem_iUnion.2 ⟨k, hzC, hk⟩
  have hlk : 0 < l ^ k := zpow_pos hl0 k
  set t : ℝ := y / l ^ k with ht
  have ht0 : 0 < t := div_pos hy hlk
  have htk : t * l ^ k = y := div_mul_cancel₀ _ hlk.ne'
  set B := Icc x (x + ε) ×ˢ Icc y (y + ε) with hB
  have hBm : MeasurableSet B := measurableSet_Icc.prod measurableSet_Icc
  have h1 := congrArg (fun ν : Measure (ℝ × ℝ) => ν B) (h.scale t ht0)
  simp only [Measure.smul_apply, smul_eq_mul] at h1
  rw [Measure.map_apply (by fun_prop) hBm] at h1
  have h2 : 0 < Λ ((fun z : ℝ × ℝ => (t * z.1, t * z.2)) ⁻¹' B) := by
    refine hk.trans_le (measure_mono ?_)
    rintro z ⟨⟨c1, c2⟩, c3, c4⟩
    rw [zpow_add_one₀ hl0.ne'] at c4
    have d1 : y ≤ t * z.2 := by rw [← htk]; exact mul_le_mul_of_nonneg_left c3 ht0.le
    have d2 : t * z.2 ≤ y * l := by
      calc t * z.2 ≤ t * (l ^ k * l) := mul_le_mul_of_nonneg_left c4.le ht0.le
        _ = y * l := by rw [← mul_assoc, htk]
    have d3 : x / y * (t * z.2) ≤ t * z.1 := by nlinarith
    have d4 : t * z.1 ≤ x / y * l * (t * z.2) := by nlinarith
    have d5 : x ≤ x / y * (t * z.2) := by
      calc x = x / y * y := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left d1 hxy.le
    have d6 : x / y * l * (t * z.2) ≤ x * (l * l) := by
      calc _ ≤ x / y * l * (y * l) := mul_le_mul_of_nonneg_left d2 (by positivity)
        _ = _ := by field_simp
    have d7 : x * (l * l) ≤ x + ε := by
      have : l * l ≤ 1 + 3 * s := by rw [hl]; nlinarith
      nlinarith
    have d8 : y * l ≤ y + ε := by rw [hl]; nlinarith
    exact ⟨⟨d5.trans d3, d4.trans (d6.trans d7)⟩, d1, d2.trans d8⟩
  rw [h1] at h2
  exact pos_iff_ne_zero.2 fun h0 => by simp [h0] at h2

/-- The transform of a sum of two independent vectors of the quadrant. -/
theorem conv_spec {μ ν : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {A B : ℝ × ℝ → ℂ}
    (hμ : ∀ ξ, ∫ z, cis (dot ξ z) ∂μ = Complex.exp (A ξ)) (hν : ∀ ξ, ∫ z, cis (dot ξ z) ∂ν = Complex.exp (B ξ))
    (qμ : ∀ᵐ z ∂μ, 0 ≤ z.1 ∧ 0 ≤ z.2) (qν : ∀ᵐ z ∂ν, 0 ≤ z.1 ∧ 0 ≤ z.2) :
    IsProbabilityMeasure ((μ.prod ν).map fun p => p.1 + p.2) ∧
      (∀ ξ, ∫ z, cis (dot ξ z) ∂(μ.prod ν).map (fun p => p.1 + p.2) = Complex.exp (A ξ + B ξ)) ∧
      ∀ᵐ z ∂(μ.prod ν).map (fun p => p.1 + p.2), 0 ≤ z.1 ∧ 0 ≤ z.2 := by
  have hm : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1 + p.2 := by fun_prop
  refine ⟨inferInstance, fun ξ => ?_, ?_⟩
  · rw [integral_map (f := fun z => cis (dot ξ z)) hm.aemeasurable (continuous_cis.measurable.comp (measurable_dot ξ)).aestronglyMeasurable]
    simp only [dot_add, cis_add]
    rw [integral_prod_mul (fun z => cis (dot ξ z)) (fun z => cis (dot ξ z)), hμ, hν, Complex.exp_add]
  · refine (ae_map_iff hm.aemeasurable
      ((measurableSet_le measurable_const measurable_fst).inter (measurableSet_le measurable_const measurable_snd))).2 ?_
    have h1 := Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν) |>.ae qμ
    have h2 := Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν) |>.ae qν
    filter_upwards [h1, h2] with p a b
    exact ⟨add_nonneg a.1 b.1, add_nonneg a.2 b.2⟩

theorem psi_smul {T : ℝ} (hT : 0 < T) (ξ : ℝ × ℝ) : Psi (ENNReal.ofReal T • Λ) ξ = T * ∫ z, (1 - cis (dot ξ z)) ∂Λ := by
  rw [Psi, integral_smul_measure, ENNReal.toReal_ofReal hT.le, Complex.real_smul]

theorem smul_pos_small (h : Jumps α Λ) (T : ℝ) : (∀ᵐ z ∂ENNReal.ofReal T • Λ, 0 < z.1 ∧ 0 < z.2) ∧
    ∫⁻ z, ENNReal.ofReal (min 1 (z.1 + z.2)) ∂(ENNReal.ofReal T • Λ) < ⊤ := by
  refine ⟨Measure.ae_smul_measure h.pos _, ?_⟩
  rw [lintegral_smul_measure]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h.small

/-- The law with exponent `T Λ`; its density is `q T`. -/
theorem exists_stable (h : Jumps α Λ) {q : ℝ → ℝ × ℝ → ℝ} (hq : Densities Λ q) {T : ℝ} (hT : 0 < T) :
    IsProbabilityMeasure (weight volume (q T)) ∧
      (∀ ξ, ∫ z, cis (dot ξ z) ∂weight volume (q T) = Complex.exp (-(T * ∫ z, (1 - cis (dot ξ z)) ∂Λ))) ∧
      ∀ᵐ z ∂weight volume (q T), 0 ≤ z.1 ∧ 0 ≤ z.2 := by
  obtain ⟨μ, h1, h2, h3, -⟩ := exists_law (smul_pos_small h T).1 (smul_pos_small h T).2
  have h2' : ∀ ξ, ∫ z, cis (dot ξ z) ∂μ = Complex.exp (-(T * ∫ z, (1 - cis (dot ξ z)) ∂Λ)) := fun ξ => by rw [h2, psi_smul hT]
  rw [← hq.2 T μ hT h1 h2' h3]
  exact ⟨h1, h2', h3⟩

/-- The mean of the small jumps is small. -/
theorem small_mean {M : Measure (ℝ × ℝ)} (hp : ∀ᵐ z ∂M, 0 < z.1 ∧ 0 < z.2)
    (hs : ∫⁻ z, ENNReal.ofReal (min 1 (z.1 + z.2)) ∂M < ⊤) :
    Tendsto (fun n : ℕ => ∫⁻ z in {z : ℝ × ℝ | z.1 + z.2 < 1 / ((n : ℝ) + 1)}, ENNReal.ofReal (z.1 + z.2) ∂M) atTop (𝓝 0) := by
  have hm : ∀ n : ℕ, MeasurableSet {z : ℝ × ℝ | z.1 + z.2 < 1 / ((n : ℝ) + 1)} := fun n => measurableSet_lt (by fun_prop) measurable_const
  have h0 : ∫⁻ _ : ℝ × ℝ, (0 : ℝ≥0∞) ∂M = 0 := lintegral_zero
  rw [← h0]
  simp_rw [← lintegral_indicator (hm _)]
  refine tendsto_lintegral_of_dominated_convergence (fun z => ENNReal.ofReal (min 1 (z.1 + z.2)))
    (fun n => (by fun_prop : Measurable fun z : ℝ × ℝ => ENNReal.ofReal (z.1 + z.2)).indicator (hm n)) (fun n => .of_forall fun z => ?_) hs.ne ?_
  · refine indicator_le (fun z hz => ENNReal.ofReal_le_ofReal (le_min ?_ le_rfl)) z
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
    exact (le_of_lt hz).trans this
  · filter_upwards [hp] with z hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (add_pos hz.1 hz.2)] with n hn
    have hz' : z ∉ {z : ℝ × ℝ | z.1 + z.2 < 1 / ((n : ℝ) + 1)} := fun h => lt_asymm h hn
    exact (indicator_of_notMem hz' _).symm

/-- **The law charges every box in the open quadrant**: one jump there, no other large jump, small sum of the small jumps. -/
theorem box_weight (h : Jumps α Λ) {q : ℝ → ℝ × ℝ → ℝ} (hq : Densities Λ q) {T : ℝ} (hT : 0 < T) {x y ε : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hε : 0 < ε) : 0 < weight volume (q T) (Icc x (x + ε) ×ˢ Icc y (y + ε)) := by
  set M := ENNReal.ofReal T • Λ with hM
  obtain ⟨hp, hs⟩ := smul_pos_small h T
  have hε2 : 0 < ε / 2 := by positivity
  obtain ⟨n, hn1, hn2⟩ := (((small_mean hp hs).eventually_lt_const (ENNReal.ofReal_pos.2 hε2)).and
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (add_pos hx hy))).exists
  set S : Set (ℝ × ℝ) := {z | z.1 + z.2 < 1 / ((n : ℝ) + 1)} with hS
  have hSm : MeasurableSet S := measurableSet_lt (by fun_prop) measurable_const
  have res : ∀ A : Set (ℝ × ℝ), (∀ᵐ z ∂M.restrict A, 0 < z.1 ∧ 0 < z.2) ∧
      ∫⁻ z, ENNReal.ofReal (min 1 (z.1 + z.2)) ∂M.restrict A < ⊤ := fun A =>
    ⟨ae_restrict_of_ae hp, (setLIntegral_le_lintegral _ _).trans_lt hs⟩
  obtain ⟨μ, a1, a2, a3, a4, -⟩ := exists_law (res S).1 (res S).2
  obtain ⟨ν, b1, b2, b3, -, b5⟩ := exists_law (res Sᶜ).1 (res Sᶜ).2
  have hfin : (M.restrict Sᶜ) univ ≠ ⊤ := by
    rw [Measure.restrict_apply_univ]
    have hn : ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≠ 0 := by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
    refine ne_top_of_le_ne_top ((meas_ge_le_lintegral_div (μ := M) (f := fun z : ℝ × ℝ => ENNReal.ofReal (min 1 (z.1 + z.2)))
      (by fun_prop) hn ENNReal.ofReal_ne_top).trans_lt (ENNReal.div_lt_top hs.ne hn)).ne (measure_mono fun z hz => ?_)
    refine ENNReal.ofReal_le_ofReal (le_min ?_ (not_lt.1 hz))
    rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
  set B := Icc x (x + ε / 2) ×ˢ Icc y (y + ε / 2) with hB
  have hBm : MeasurableSet B := measurableSet_Icc.prod measurableSet_Icc
  have hBS : B ⊆ Sᶜ := fun z hz hzS => by
    have h1 : z.1 + z.2 < 1 / ((n : ℝ) + 1) := hzS
    linarith [hz.1.1, hz.2.1]
  have k1 := a4 _ hε2 hn1
  have k2 : 0 < ν B := by
    refine b5 hfin _ _ _ _ hx.le hy.le ?_
    rw [Measure.restrict_apply hBm, inter_eq_left.2 hBS, hM, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 hT).ne' (box_jump h hx hy hε2).ne'
  obtain ⟨c1, c2, c3⟩ := conv_spec (A := fun ξ => -Psi (M.restrict S) ξ) (B := fun ξ => -Psi (M.restrict Sᶜ) ξ) a2 b2 a3 b3
  have hψ : ∀ ξ, -Psi (M.restrict S) ξ + -Psi (M.restrict Sᶜ) ξ = -(T * ∫ z, (1 - cis (dot ξ z)) ∂Λ) := by
    intro ξ
    rw [← psi_smul hT, ← hM, Psi, Psi, Psi, ← integral_add_compl hSm
      (integrable_one_sub_cis (measurable_dot ξ) (dot_small hp hs ξ)).1]
    ring
  rw [← hq.2 T _ hT c1 (fun ξ => by rw [c2, hψ]) c3, Measure.map_apply (by fun_prop) (measurableSet_Icc.prod measurableSet_Icc)]
  have k3 : 0 < (μ.prod ν) ({z : ℝ × ℝ | z.1 < ε / 2 ∧ z.2 < ε / 2} ×ˢ B) := by
    rw [Measure.prod_prod]; exact ENNReal.mul_pos k1.ne' k2.ne'
  refine k3.trans_le (measure_mono_ae ?_)
  filter_upwards [Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν) |>.ae a3] with p hp1 hp2
  obtain ⟨⟨u1, u2⟩, ⟨u3, u4⟩, u5, u6⟩ := hp2
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [Prod.fst_add, Prod.snd_add]
  · linarith [hp1.1]
  · linarith
  · linarith [hp1.2]
  · linarith

end MoT.Weld.Quadrant
