import MoT.POIHDef

/-!
# part F: characteristic functions of random measures; passage to the limit in the sets
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real symmDiff

namespace MoT.POIH

variable {Ω Z ι κ : Type*} [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z] [Fintype ι] [Fintype κ]

/-- The linear combination of the masses of the sets `E a`. -/
def comb (θ : ι → ℝ) (E : ι → Set Z) (μ : Measure Z) : ℝ := ∑ a, θ a * (μ (E a)).toReal

/-- The exponential formula of a Poisson measure for the step function `∑ θ a 1_{E a}` (the sets need not be disjoint). -/
def Good (N : Ω → Measure Z) (M : Measure Z) (P : Measure Ω) (E : ι → Set Z) : Prop :=
  ∀ θ : ι → ℝ, ∫ ω, Complex.exp (comb θ E (N ω) * Complex.I) ∂P =
    Complex.exp (∫ z, (Complex.exp (comb θ E (Measure.dirac z) * Complex.I) - 1) ∂M)

/-- `N` has mean measure `M`. -/
def Mean (N : Ω → Measure Z) (M : Measure Z) (P : Measure Ω) : Prop :=
  ∀ D, MeasurableSet D → AEMeasurable (fun ω => N ω D) P ∧ ∫⁻ ω, N ω D ∂P = M D

theorem mean_dirac (M : Measure Z) : Mean (fun z => Measure.dirac z) M M := by
  intro D hD
  have h : ∀ z : Z, Measure.dirac z D = D.indicator 1 z := fun z => Measure.dirac_apply' z hD
  simp_rw [h]
  exact ⟨(measurable_one.indicator hD).aemeasurable, lintegral_indicator_one hD⟩

theorem norm_exp_sub_exp (x y : ℝ) : ‖Complex.exp (x * Complex.I) - Complex.exp (y * Complex.I)‖ ≤ |x - y| := by
  have h : Complex.exp (x * Complex.I) - Complex.exp (y * Complex.I) =
      Complex.exp (y * Complex.I) * (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add]; push_cast; ring_nf
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem comb_sub_le (θ : ι → ℝ) {E D : ι → Set Z} (hE : ∀ a, MeasurableSet (E a)) (hD : ∀ a, MeasurableSet (D a)) {μ : Measure Z}
    (h1 : ∀ a, μ (E a) ≠ ⊤) (h2 : ∀ a, μ (D a) ≠ ⊤) :
    |comb θ E μ - comb θ D μ| ≤ ∑ a, |θ a| * (μ (E a ∆ D a)).toReal := by
  unfold comb
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [← mul_sub, abs_mul]
  gcongr
  exact abs_measureReal_sub_le_measureReal_symmDiff' (hE a).nullMeasurableSet (hD a).nullMeasurableSet (h1 a) (h2 a)

section

variable {N : Ω → Measure Z} {M : Measure Z} {P : Measure Ω}

theorem Mean.ae_fin (h : Mean N M P) {D : Set Z} (hD : MeasurableSet D) (hf : M D ≠ ⊤) : ∀ᵐ ω ∂P, N ω D ≠ ⊤ := by
  have := ae_lt_top' (h D hD).1 (by rw [(h D hD).2]; exact hf)
  filter_upwards [this] with ω hω using hω.ne

theorem Mean.integrable (h : Mean N M P) {D : Set Z} (hD : MeasurableSet D) (hf : M D ≠ ⊤) :
    Integrable (fun ω => (N ω D).toReal) P :=
  integrable_toReal_of_lintegral_ne_top (h D hD).1 (by rw [(h D hD).2]; exact hf)

theorem Mean.integral (h : Mean N M P) {D : Set Z} (hD : MeasurableSet D) (hf : M D ≠ ⊤) :
    ∫ ω, (N ω D).toReal ∂P = (M D).toReal := by
  rw [integral_toReal (h D hD).1 (by filter_upwards [h.ae_fin hD hf] with ω hω using lt_top_iff_ne_top.2 hω), (h D hD).2]

theorem Mean.comb_meas (h : Mean N M P) (θ : ι → ℝ) {E : ι → Set Z} (hE : ∀ a, MeasurableSet (E a)) :
    AEMeasurable (fun ω => comb θ E (N ω)) P :=
  Finset.aemeasurable_fun_sum _ fun a _ => ((h _ (hE a)).1.ennreal_toReal).const_mul _

theorem Mean.exp_meas (h : Mean N M P) (θ : ι → ℝ) {E : ι → Set Z} (hE : ∀ a, MeasurableSet (E a)) :
    AEStronglyMeasurable (fun ω => Complex.exp (comb θ E (N ω) * Complex.I)) P := by
  have := h.comb_meas θ hE
  exact (Complex.measurable_exp.comp_aemeasurable ((Complex.measurable_ofReal.comp_aemeasurable this).mul_const _)).aestronglyMeasurable

/-- The expectations of the exponentials for nearby sets are near. -/
theorem Mean.norm_sub_le (h : Mean N M P) (θ : ι → ℝ) {E D : ι → Set Z} (hE : ∀ a, MeasurableSet (E a))
    (hD : ∀ a, MeasurableSet (D a)) (h1 : ∀ a, M (E a) ≠ ⊤) (h2 : ∀ a, M (D a) ≠ ⊤) :
    ‖∫ ω, (Complex.exp (comb θ E (N ω) * Complex.I) - Complex.exp (comb θ D (N ω) * Complex.I)) ∂P‖ ≤
      ∑ a, |θ a| * (M (E a ∆ D a)).toReal := by
  have h3 : ∀ a, M (E a ∆ D a) ≠ ⊤ := fun a =>
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h1 a, h2 a⟩)
      ((measure_mono (symmDiff_le_sup : E a ∆ D a ≤ E a ⊔ D a)).trans (measure_union_le _ _))
  have h4 : ∀ a ∈ Finset.univ, Integrable (fun ω => |θ a| * (N ω (E a ∆ D a)).toReal) P := fun a _ =>
    (h.integrable ((hE a).symmDiff (hD a)) (h3 a)).const_mul _
  calc _ ≤ ∫ ω, ∑ a, |θ a| * (N ω (E a ∆ D a)).toReal ∂P := by
        refine norm_integral_le_of_norm_le (integrable_finsetSum _ h4) ?_
        filter_upwards [ae_all_iff.2 fun a => h.ae_fin (hE a) (h1 a), ae_all_iff.2 fun a => h.ae_fin (hD a) (h2 a)] with ω h5 h6
        exact (norm_exp_sub_exp _ _).trans (comb_sub_le θ hE hD h5 h6)
    _ = _ := by
        rw [integral_finsetSum _ h4]
        exact Finset.sum_congr rfl fun a _ => by rw [integral_const_mul, h.integral ((hE a).symmDiff (hD a)) (h3 a)]

theorem Mean.exp_integrable (h : Mean N M P) (θ : ι → ℝ) {E : ι → Set Z} (hE : ∀ a, MeasurableSet (E a))
    (h1 : ∀ a, M (E a) ≠ ⊤) : Integrable (fun ω => Complex.exp (comb θ E (N ω) * Complex.I) - 1) P := by
  have h4 : ∀ a ∈ Finset.univ, Integrable (fun ω => |θ a| * (N ω (E a)).toReal) P := fun a _ =>
    (h.integrable (hE a) (h1 a)).const_mul _
  refine (integrable_finsetSum _ h4).mono' ((h.exp_meas θ hE).sub aestronglyMeasurable_const) (ae_of_all _ fun ω => ?_)
  have h2 := norm_exp_sub_exp (comb θ E (N ω)) 0
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, sub_zero] at h2
  refine h2.trans ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_))
  rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]

/-- The exponential formula passes to the limit in the sets. -/
theorem good_limit [IsProbabilityMeasure P] (h : Mean N M P) {D : ι → Set Z} (hD : ∀ a, MeasurableSet (D a)) (h2 : ∀ a, M (D a) ≠ ⊤)
    (happ : ∀ ε : ℝ≥0∞, 0 < ε → ∃ E : ι → Set Z, (∀ a, MeasurableSet (E a)) ∧ Good N M P E ∧ ∀ a, M (E a ∆ D a) < ε) :
    Good N M P D := by
  intro θ
  have hpos : ∀ m : ℕ, (0 : ℝ≥0∞) < ENNReal.ofReal (1 / (m + 1)) := fun m => ENNReal.ofReal_pos.2 (by positivity)
  choose E hE hg hεE using fun m : ℕ => happ _ (hpos m)
  have h1 : ∀ m a, M (E m a) ≠ ⊤ := fun m a => by
    have h3 : E m a ⊆ (E m a ∆ D a) ∪ D a := fun z hz => by
      by_cases h : z ∈ D a
      · exact Or.inr h
      · exact Or.inl (Or.inl ⟨hz, h⟩)
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨((hεE m a).trans ENNReal.ofReal_lt_top).ne, h2 a⟩)
      ((measure_mono h3).trans (measure_union_le _ _))
  have hb : ∀ m, ∑ a, |θ a| * (M (E m a ∆ D a)).toReal ≤ (∑ a, |θ a|) * (1 / ((m : ℝ) + 1)) := by
    intro m
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    gcongr
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hεE m a).le
  have hb0 : Tendsto (fun m : ℕ => (∑ a, |θ a|) * (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (∑ a, |θ a|)
  have hint : ∀ {E : ι → Set Z}, (∀ a, MeasurableSet (E a)) →
      Integrable (fun ω => Complex.exp (comb θ E (N ω) * Complex.I)) P := fun hE =>
    Integrable.of_bound (h.exp_meas θ hE) 1 (ae_of_all _ fun ω => (Complex.norm_exp_ofReal_mul_I _).le)
  have t1 : Tendsto (fun m => ∫ ω, Complex.exp (comb θ (E m) (N ω) * Complex.I) ∂P) atTop
      (𝓝 (∫ ω, Complex.exp (comb θ D (N ω) * Complex.I) ∂P)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) hb0)
    rw [← integral_sub (hint (hE m)) (hint hD)]
    exact (h.norm_sub_le θ (hE m) hD (h1 m) h2).trans (hb m)
  have hM := mean_dirac M
  have t2 : Tendsto (fun m => ∫ z, (Complex.exp (comb θ (E m) (Measure.dirac z) * Complex.I) - 1) ∂M) atTop
      (𝓝 (∫ z, (Complex.exp (comb θ D (Measure.dirac z) * Complex.I) - 1) ∂M)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) hb0)
    rw [← integral_sub (hM.exp_integrable θ (hE m) (h1 m)) (hM.exp_integrable θ hD h2)]
    simp_rw [sub_sub_sub_cancel_right]
    exact (hM.norm_sub_le θ (hE m) hD (h1 m) h2).trans (hb m)
  refine tendsto_nhds_unique t1 ?_
  simp_rw [fun m => hg m θ]
  exact (Complex.continuous_exp.tendsto _).comp t2

/-- For disjoint sets the exponent is a sum. -/
theorem integral_disjoint (w : κ → ℝ) {R : κ → Set Z} (hR : ∀ p, MeasurableSet (R p)) (hd : Pairwise (Function.onFun Disjoint R))
    (hf : ∀ p, M (R p) ≠ ⊤) :
    ∫ z, (Complex.exp (comb w R (Measure.dirac z) * Complex.I) - 1) ∂M =
      ∑ p, ((M (R p)).toReal : ℂ) * (Complex.exp (w p * Complex.I) - 1) := by
  classical
  have hM := mean_dirac M
  have h1 : ∀ z, Complex.exp (comb w R (Measure.dirac z) * Complex.I) - 1 =
      ∑ p, ((Measure.dirac z (R p)).toReal : ℂ) * (Complex.exp (w p * Complex.I) - 1) := by
    intro z
    have h2 : ∀ p, (Measure.dirac z (R p)).toReal = if z ∈ R p then 1 else 0 := by
      intro p
      rw [Measure.dirac_apply' z (hR p)]
      by_cases h : z ∈ R p <;> simp [h]
    simp only [comb, h2]
    by_cases h : ∃ p, z ∈ R p
    · obtain ⟨p, hp⟩ := h
      have h3 : ∀ q, q ≠ p → z ∉ R q := fun q hq hz => disjoint_left.1 (hd hq) hz hp
      rw [Finset.sum_eq_single p (fun q _ hq => by simp [h3 q hq]) (by simp),
        Finset.sum_eq_single p (fun q _ hq => by simp [h3 q hq]) (by simp)]
      simp [hp]
    · push Not at h
      simp [h]
  simp_rw [h1]
  rw [integral_finsetSum _ fun p _ => ((hM.integrable (hR p) (hf p)).ofReal).mul_const _]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_mul_const, integral_complex_ofReal, hM.integral (hR p) (hf p)]

/-- Finite unions of cells with independent Poisson counts satisfy the exponential formula. -/
theorem good_of_cells {R : κ → Set Z} (hR : ∀ p, MeasurableSet (R p)) (hd : Pairwise (Function.onFun Disjoint R))
    (hf : ∀ p, M (R p) ≠ ⊤) (hN : ∀ᵐ ω ∂P, ∀ p, N ω (R p) ≠ ⊤)
    (hpc : IsPC (fun p => (M (R p)).toNNReal) (fun p ω => (N ω (R p)).toReal) P)
    {E : ι → Set Z} (U : ι → Set κ) (hE : ∀ a, E a = ⋃ p ∈ U a, R p) : Good N M P E := by
  classical
  intro θ
  let w : κ → ℝ := fun p => ∑ a, if p ∈ U a then θ a else 0
  have h1 : ∀ μ : Measure Z, (∀ p, μ (R p) ≠ ⊤) → comb θ E μ = comb w R μ := by
    intro μ hμ
    have h2 : ∀ a, (μ (E a)).toReal = ∑ p, if p ∈ U a then (μ (R p)).toReal else 0 := by
      intro a
      have h3 : E a = ⋃ p ∈ Finset.univ.filter (· ∈ U a), R p := by rw [hE]; simp
      rw [h3, measure_biUnion_finset (fun p _ q _ hpq => hd hpq) (fun p _ => hR p), ENNReal.toReal_sum fun p _ => hμ p,
        Finset.sum_filter]
    simp only [comb, h2, w, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> simp
  have h4 : ∀ z, comb θ E (Measure.dirac z) = comb w R (Measure.dirac z) := fun z => h1 _ fun p => measure_ne_top _ _
  simp_rw [h4]
  rw [integral_disjoint w hR hd hf]
  have h5 := hpc w
  rw [show (∑ p, ((M (R p)).toReal : ℂ) * (Complex.exp (w p * Complex.I) - 1)) =
    ∑ p, (((M (R p)).toNNReal : ℝ) : ℂ) * (Complex.exp (w p * Complex.I) - 1) from rfl, ← h5]
  refine integral_congr_ae ?_
  filter_upwards [hN] with ω hω
  rw [h1 _ hω, comb]
  push_cast
  rw [Finset.sum_mul]

/-- For disjoint sets the exponential formula says: independent Poisson counts. -/
theorem Good.isPC {D : ι → Set Z} (h : Good N M P D) (hD : ∀ a, MeasurableSet (D a)) (hd : Pairwise (Function.onFun Disjoint D))
    (hf : ∀ a, M (D a) ≠ ⊤) : IsPC (fun a => (M (D a)).toNNReal) (fun a ω => (N ω (D a)).toReal) P := by
  intro θ
  have h1 := h θ
  rw [integral_disjoint θ hD hd hf] at h1
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun ω => ?_)) h1
  dsimp only [comb]
  push_cast
  rw [Finset.sum_mul]

end

end MoT.POIH
