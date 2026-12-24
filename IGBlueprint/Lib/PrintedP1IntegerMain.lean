import IGBlueprint.Lib.PrintedP1IntegerMix

/-! The integer of a Gaussian mixture is a function of the field.

Along tests of small variance the fluctuation of the field about one of the means
vanishes modulo the period, so the integer is read as a limit; the mixture
identity on the event of one integer then follows by Fourier inversion. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib.N22_1Fin LQGMetric QuantumZipper

variable {U : Window} {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {J : Measure Ω} [IsProbabilityMeasure J]
variable {h : Ω → Fld U} {M : ℤ → Ω → Fld U} {w : ℤ → Ω → ℝ} {A : Ω → Set ℂ}

/-- The Green variance of a test. -/
def tv (B : Set ℂ) (φ : Test U) : ℝ := greenCov B φ φ

theorem AnchAt.tv_add_smul {B : Set ℂ} (hB : AnchAt B) (φ : Test U) (ψ : ℕ → Test U) (c : ℝ)
    (hψ : Tendsto (fun i => tv B (ψ i)) atTop (𝓝 0)) :
    Tendsto (fun i => tv B (φ + c • ψ i)) atTop (𝓝 (tv B φ)) := by
  obtain ⟨B, rfl, hB, hne⟩ := hB
  have e1 : ∀ a : Test U, tv (B : Set ℂ) a = ‖rz B (planeT a)‖ ^ 2 := fun a => by
    change greenCov (B : Set ℂ) (planeT a) (planeT a) = _
    exact gc_self (A := B) hB _
  have e2 : ∀ a b : Test U, tv (B : Set ℂ) (a + c • b)
      = ‖rz B (planeT a) + c • rz B (planeT b)‖ ^ 2 := fun a b => by
    have e' : planeT (a + c • b) = planeT a + c • planeT b := rfl
    rw [e1, e', rz_add hB hne, rz_smul hB hne]
  have h0 : Tendsto (fun i => rz B (planeT (ψ i))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have := hψ.sqrt
    rw [Real.sqrt_zero] at this
    exact this.congr fun i => by rw [e1, Real.sqrt_sq (norm_nonneg _)]
  simp only [e2]
  rw [e1]
  have := ((tendsto_const_nhds (x := rz B (planeT φ))).add (h0.const_smul c)).norm.pow 2
  simpa using this

theorem AnchAt.tv_sub_le {B : Set ℂ} (hB : AnchAt B) (φ ψ : Test U) :
    tv B (φ - ψ) ≤ 2 * (tv B φ + tv B ψ) := by
  obtain ⟨B, rfl, hB, hne⟩ := hB
  have e1 : ∀ a : Test U, tv (B : Set ℂ) a = ‖rz B (planeT a)‖ ^ 2 := fun a => by
    change greenCov (B : Set ℂ) (planeT a) (planeT a) = _
    exact gc_self (A := B) hB _
  have e : planeT (φ - ψ) = planeT φ + (-1 : ℝ) • planeT ψ := by
    have : φ - ψ = φ + (-1 : ℝ) • ψ := by module
    rw [this]
    rfl
  rw [e1, e1, e1, e, rz_add hB hne, rz_smul hB hne]
  have h1 := norm_add_le (rz B (planeT φ)) ((-1 : ℝ) • rz B (planeT ψ))
  rw [norm_smul, norm_neg, norm_one, one_mul] at h1
  have h2 := norm_nonneg (rz B (planeT φ) + (-1 : ℝ) • rz B (planeT ψ))
  nlinarith [sq_nonneg (‖rz B (planeT φ)‖ - ‖rz B (planeT ψ)‖),
    norm_nonneg (rz B (planeT φ)), norm_nonneg (rz B (planeT ψ))]

/-- A measurable function of a countably valued measurable index. -/
theorem meas_pick {α ι β : Type} [MeasurableSpace α] [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [MeasurableSpace β] {κ : α → ι} (hκ : Measurable κ)
    (g : ι → α → β) (hg : ∀ j, Measurable (g j)) : Measurable fun x => g (κ x) x := by
  have h2 : Measurable fun q : ι × α => g q.1 q.2 := measurable_from_prod_countable_right hg
  exact h2.comp (hκ.prodMk measurable_id)

theorem aesm_pick {ι β : Type} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [TopologicalSpace β] [PseudoMetrizableSpace β] [MeasurableSpace β] [BorelSpace β]
    [SecondCountableTopology β] {m : MeasurableSpace Ω} {κ : Ω → ι}
    (hκ : @Measurable Ω ι m _ κ) (f : ι → Ω → β)
    (hf : ∀ j, AEStronglyMeasurable[m] (f j) J) :
    AEStronglyMeasurable[m] (fun x => f (κ x) x) J := by
  let g : ι → Ω → β := fun j => (hf j).mk (f j)
  have he : ∀ᵐ x ∂J, ∀ j, f j x = g j x := ae_all_iff.2 fun j => (hf j).ae_eq_mk
  exact ⟨fun x => g (κ x) x,
    (@meas_pick Ω ι β m _ _ _ _ κ hκ g
      fun j => (hf j).stronglyMeasurable_mk.measurable).stronglyMeasurable,
    he.mono fun x hx => hx (κ x)⟩

/-- The characteristic function of the mixture at one test. -/
def mixSum (M : ℤ → Ω → Fld U) (w : ℤ → Ω → ℝ) (A : Ω → Set ℂ) (φ : Test U) (x : Ω) : ℂ :=
  ∑' n, (w n x : ℂ) * charGaussian (M n x φ) (greenCov (A x) φ φ)

/-- The mixture identity against a bounded `G` measurable factor, for a test
chosen by a `G` measurable index. -/
theorem Mixed.integral_mul (H : Mixed J G h M w A) (Φ : ℕ → Test U) {κ : Ω → ℕ}
    (hκ : Measurable[G] κ) {g : Ω → ℂ} (hg : AEStronglyMeasurable[G] g J)
    (hg1 : ∀ᵐ x ∂J, ‖g x‖ ≤ 1) :
    ∫ x, g x * cis (h x (Φ (κ x))) ∂J = ∫ x, g x * mixSum M w A (Φ (κ x)) x ∂J := by
  have hle := H.le
  have hmeas : ∀ j, AEStronglyMeasurable (fun x => cis (h x (Φ j))) J := fun j =>
    continuous_cis'.comp_aestronglyMeasurable (H.meas (Φ j)).aestronglyMeasurable
  have hsm' : AEStronglyMeasurable (fun x => cis (h x (Φ (κ x)))) J :=
    aesm_pick (m := mΩ) (hκ.mono hle le_rfl) (fun j x => cis (h x (Φ j))) hmeas
  have hF : ∀ j, AEStronglyMeasurable[G] (fun x => mixSum M w A (Φ j) x) J := fun j =>
    aesm_tsum _ (fun n => H.term_aesm (Φ j) (H.var_aesm (Φ j)) n)
      ((H.bound (Φ j)).mono fun _ h => h.2.1)
  have hFc : AEStronglyMeasurable[G] (fun x => mixSum M w A (Φ (κ x)) x) J :=
    aesm_pick (m := G) hκ (fun j x => mixSum M w A (Φ j) x) hF
  have hFb : ∀ᵐ x ∂J, ‖mixSum M w A (Φ (κ x)) x‖ ≤ 1 := by
    have : ∀ᵐ x ∂J, ∀ j, ‖mixSum M w A (Φ j) x‖ ≤ 1 :=
      ae_all_iff.2 fun j => (H.bound (Φ j)).mono fun _ h => h.2.2
    exact this.mono fun x hx => hx (κ x)
  have hi1 : Integrable (fun x => cis (h x (Φ (κ x)))) J :=
    Integrable.of_bound hsm' 1 (Eventually.of_forall fun x => (norm_cis_one _).le)
  have hi2 : Integrable (fun x => mixSum M w A (Φ (κ x)) x) J :=
    Integrable.of_bound (hFc.mono hle) 1 hFb
  have hce : (fun x => mixSum M w A (Φ (κ x)) x)
      =ᵐ[J] condExp G J (fun x => cis (h x (Φ (κ x)))) :=
    ae_eq_condExp_of_forall_setIntegral_eq hle hi1 (fun _ _ _ => hi2.integrableOn)
      (fun s hs _ => (H.set_integral Φ hκ hs).symm) hFc
  have hi3 : Integrable (fun x => g x * cis (h x (Φ (κ x)))) J :=
    Integrable.of_bound ((hg.mono hle).mul hsm') 1 (hg1.mono fun x hx => by
      rw [norm_mul, norm_cis_one, mul_one]; exact hx)
  have h4 := condExp_bilin_of_aestronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) hg hi3 hi1
  rw [← integral_condExp hle (f := fun x => g x * cis (h x (Φ (κ x))))]
  refine integral_congr_ae ?_
  filter_upwards [h4, hce] with x hx hx'
  exact hx.trans (by rw [ContinuousLinearMap.mul_apply', ← hx'])

/-- The mixture seen from the mean `M n₀`. -/
def shiftSum (M : ℤ → Ω → Fld U) (w : ℤ → Ω → ℝ) (A : Ω → Set ℂ) (n0 : Ω → ℤ)
    (φ : Test U) (x : Ω) : ℂ :=
  ∑' n, (w n x : ℂ) * (cis (M n x φ - M (n0 x) x φ) * (Real.exp (-(tv (A x) φ) / 2) : ℂ))

theorem norm_cis_exp (u : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    ‖cis u * (Real.exp (-v / 2) : ℂ)‖ ≤ 1 := by
  rw [norm_mul, norm_cis_one, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.2 (by linarith)

theorem Mixed.shift_aesm (H : Mixed J G h M w A) (Φ : ℕ → Test U) {κ : Ω → ℕ}
    (hκ : Measurable[G] κ) {n0 : Ω → ℤ} (hn0 : Measurable[G] n0) :
    AEStronglyMeasurable[G] (fun x => shiftSum M w A n0 (Φ (κ x)) x) J := by
  refine aesm_pick (m := G) hκ (fun j x => shiftSum M w A n0 (Φ j) x) fun j => ?_
  refine aesm_tsum _ (fun n => ?_) ?_
  · have h1 : AEStronglyMeasurable[G] (fun x => (w n x : ℂ)) J :=
      ⟨_, (Complex.measurable_ofReal.comp (H.weight n)).stronglyMeasurable, ae_eq_rfl⟩
    have h2 : AEStronglyMeasurable[G] (fun x => M (n0 x) x (Φ j)) J :=
      aesm_pick (m := G) hn0 (fun m x => M m x (Φ j)) (fun m => H.mean m (Φ j))
    have h3 : AEStronglyMeasurable[G] (fun x => (Real.exp (-(tv (A x) (Φ j)) / 2) : ℂ)) J :=
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_id.neg.div_const 2))).comp_aestronglyMeasurable (H.var_aesm (Φ j))
    exact h1.mul ((continuous_cis'.comp_aestronglyMeasurable ((H.mean n (Φ j)).sub h2)).mul h3)
  · filter_upwards [H.sum, H.anch] with x hx hA
    exact (summable_mix hx fun n => norm_cis_exp _ (hA.nonneg _)).2.1

/-- The mixture identity for the fluctuation about the mean `M n₀`. -/
theorem Mixed.shifted (H : Mixed J G h M w A) (Φ : ℕ → Test U) {κ : Ω → ℕ}
    (hκ : Measurable[G] κ) {n0 : Ω → ℤ} (hn0 : Measurable[G] n0) {g : Ω → ℂ}
    (hg : AEStronglyMeasurable[G] g J) (hg1 : ∀ᵐ x ∂J, ‖g x‖ ≤ 1) :
    ∫ x, g x * cis (h x (Φ (κ x)) - M (n0 x) x (Φ (κ x))) ∂J =
      ∫ x, g x * shiftSum M w A n0 (Φ (κ x)) x ∂J := by
  have hb : AEStronglyMeasurable[G] (fun x => M (n0 x) x (Φ (κ x))) J := by
    have := aesm_pick (J := J) (m := G) (ι := ℤ × ℕ) (κ := fun x => (n0 x, κ x))
      (hn0.prodMk hκ) (fun q x => M q.1 x (Φ q.2)) (fun q => H.mean q.1 (Φ q.2))
    exact this
  let g' : Ω → ℂ := fun x => g x * cis (-(M (n0 x) x (Φ (κ x))))
  have hg' : AEStronglyMeasurable[G] g' J :=
    hg.mul (continuous_cis'.comp_aestronglyMeasurable hb.neg)
  have hg'1 : ∀ᵐ x ∂J, ‖g' x‖ ≤ 1 := hg1.mono fun x hx => by
    simp only [g', norm_mul, norm_cis_one, mul_one]; exact hx
  have key := H.integral_mul Φ hκ hg' hg'1
  have e1 : ∀ x, g x * cis (h x (Φ (κ x)) - M (n0 x) x (Φ (κ x)))
      = g' x * cis (h x (Φ (κ x))) := fun x => by
    simp only [g']
    rw [mul_assoc, ← cis_add', neg_add_eq_sub]
  have e2 : ∀ x, g x * shiftSum M w A n0 (Φ (κ x)) x
      = g' x * mixSum M w A (Φ (κ x)) x := fun x => by
    simp only [g', mixSum, shiftSum]
    rw [mul_assoc, ← tsum_mul_left (a := cis (-(M (n0 x) x (Φ (κ x)))))]
    congr 1
    refine tsum_congr fun n => ?_
    rw [charGaussian_eq, sub_eq_neg_add, cis_add', tv]
    ring
  simp only [e1, e2]
  exact key

/-- A mixture of bounded terms converges term by term. -/
theorem tendsto_mix {ι : Type} {l : Filter ι} {a : ℤ → ℝ} (ha : (∀ n, 0 ≤ a n) ∧ HasSum a 1)
    {f : ι → ℤ → ℂ} {f0 : ℤ → ℂ} (hf : ∀ i n, ‖f i n‖ ≤ 1)
    (hl : ∀ n, a n ≠ 0 → Tendsto (fun i => f i n) l (𝓝 (f0 n))) :
    Tendsto (fun i => ∑' n, (a n : ℂ) * f i n) l (𝓝 (∑' n, (a n : ℂ) * f0 n)) := by
  refine tendsto_tsum_of_dominated_convergence ha.2.summable (fun n => ?_)
    (Eventually.of_forall fun i n => (summable_mix ha (hf i)).1 n)
  by_cases h0 : a n = 0
  · simp only [h0, Complex.ofReal_zero, zero_mul]
    exact tendsto_const_nhds
  · exact tendsto_const_nhds.mul (hl n h0)

/-- The mean of `1 - cos (2 π t d)` over `t` in the unit interval. -/
def fdist (d : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, (1 - Real.cos (2 * π * t * d))

theorem continuous_fdist : Continuous fdist := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun d t => 1 - Real.cos (2 * π * t * d)) ?_ 0 1
  fun_prop

theorem fdist_nonneg (d : ℝ) : 0 ≤ fdist d :=
  intervalIntegral.integral_nonneg zero_le_one fun t _ => by
    linarith [Real.cos_le_one (2 * π * t * d)]

theorem half_le_fdist {d : ℝ} (hd : 1 / 2 ≤ |d|) : 1 / 2 ≤ fdist d := by
  have hd0 : d ≠ 0 := fun h => by
    rw [h, abs_zero] at hd
    linarith
  have ha : 2 * π * d ≠ 0 := by positivity
  have e : fdist d = 1 - Real.sin (2 * π * d) / (2 * π * d) := by
    unfold fdist
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have h1 : (fun t => Real.cos (2 * π * t * d)) = fun t => Real.cos ((2 * π * d) * t) := by
      funext t
      ring_nf
    rw [h1, intervalIntegral.integral_comp_mul_left (fun t => Real.cos t) ha]
    simp [integral_cos]
    ring
  have hb : |Real.sin (2 * π * d) / (2 * π * d)| ≤ 1 / 2 := by
    rw [abs_div]
    have h2 : π ≤ |2 * π * d| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
      nlinarith [Real.pi_pos]
    rw [div_le_iff₀ (by positivity)]
    have := Real.abs_sin_le_one (2 * π * d)
    linarith [Real.two_le_pi]
  rw [e]
  have := (abs_le.1 hb).2
  linarith

theorem ae_tendsto_zero_of_integral_le (u : ℕ → Ω → ℝ) (hu : ∀ i, Integrable (u i) J)
    (h0 : ∀ i x, 0 ≤ u i x) (hb : ∀ i, ∫ x, u i x ∂J ≤ (1 / 2) ^ i) :
    ∀ᵐ x ∂J, Tendsto (fun i => u i x) atTop (𝓝 0) := by
  have hm : ∀ i, AEMeasurable (fun x => ENNReal.ofReal (u i x)) J := fun i =>
    (hu i).aemeasurable.ennreal_ofReal
  have h1 : ∫⁻ x, ∑' i, ENNReal.ofReal (u i x) ∂J ≠ ∞ := by
    rw [lintegral_tsum hm]
    have h2 : ∀ i, ∫⁻ x, ENNReal.ofReal (u i x) ∂J ≤ ENNReal.ofReal ((1 / 2) ^ i) := fun i => by
      rw [← ofReal_integral_eq_lintegral_ofReal (hu i) (Eventually.of_forall (h0 i))]
      exact ENNReal.ofReal_le_ofReal (hb i)
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h2)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) summable_geometric_two]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.ennreal_tsum hm) h1] with x hx
  have h3 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne
  have h4 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h3
  rw [ENNReal.toReal_zero] at h4
  exact h4.congr fun i => ENNReal.toReal_ofReal (h0 i x)

/-- Small steps and vanishing distance to the integers give a limit integer. -/
theorem exists_int_limit {z : ℕ → ℝ} (h1 : ∀ᶠ i in atTop, |z (i + 1) - z i| < 1 / 2)
    (h2 : Tendsto (fun i => Real.cos (2 * π * z i)) atTop (𝓝 1)) :
    ∃ n : ℤ, Tendsto (fun i => round (z i)) atTop (𝓝 n) ∧ Tendsto z atTop (𝓝 (n : ℝ)) := by
  let δ : ℕ → ℝ := fun i => z i - round (z i)
  have hδ : ∀ i, |δ i| ≤ 1 / 2 := fun i => abs_sub_round (z i)
  have hc : ∀ i, Real.arccos (Real.cos (2 * π * z i)) = 2 * π * |δ i| := fun i => by
    have e : Real.cos (2 * π * z i) = Real.cos (2 * π * |δ i|) := by
      have e1 : 2 * π * z i = 2 * π * δ i + (round (z i) : ℤ) * (2 * π) := by
        simp only [δ]
        ring
      have e2 : 2 * π * |δ i| = |2 * π * δ i| := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
      rw [e1, Real.cos_add_int_mul_two_pi, e2, Real.cos_abs]
    rw [e, Real.arccos_cos (by positivity)]
    nlinarith [hδ i, Real.pi_pos, abs_nonneg (δ i)]
  have h3 : Tendsto (fun i => |δ i|) atTop (𝓝 0) := by
    have h4 := (Real.continuous_arccos.tendsto 1).comp h2
    rw [Real.arccos_one] at h4
    have h5 := (h4.congr fun i => hc i).const_mul (2 * π)⁻¹
    rw [mul_zero] at h5
    refine h5.congr fun i => ?_
    field_simp
  have h6 : ∀ᶠ i in atTop, |δ i| < 1 / 4 := h3.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨K, hK⟩ := eventually_atTop.1 (h1.and h6)
  have hstep : ∀ i ≥ K, round (z (i + 1)) = round (z i) := fun i hi => by
    have a := (hK i hi).1
    have b := (hK i hi).2
    have c := (hK (i + 1) (by omega)).2
    have hlt : |((round (z (i + 1)) - round (z i) : ℤ) : ℝ)| < 1 := by
      have e : ((round (z (i + 1)) - round (z i) : ℤ) : ℝ)
          = (z (i + 1) - z i) - δ (i + 1) + δ i := by
        simp only [δ]
        push_cast
        ring
      rw [e, abs_lt]
      rw [abs_lt] at a b c
      constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]
    have : |round (z (i + 1)) - round (z i)| < 1 := by exact_mod_cast hlt
    have := Int.abs_lt_one_iff.1 this
    omega
  have hconst : ∀ i ≥ K, round (z i) = round (z K) := fun i hi => by
    induction i, hi using Nat.le_induction with
    | base => rfl
    | succ i hi ih => rw [hstep i hi, ih]
  refine ⟨round (z K), ?_, ?_⟩
  · exact tendsto_const_nhds.congr' (eventually_atTop.2 ⟨K, fun i hi => (hconst i hi).symm⟩)
  · have h7 : Tendsto δ atTop (𝓝 0) := (tendsto_zero_iff_abs_tendsto_zero _).2 h3
    have h8 := (tendsto_const_nhds (x := ((round (z K) : ℤ) : ℝ))).add h7
    rw [add_zero] at h8
    refine h8.congr' (eventually_atTop.2 ⟨K, fun i hi => ?_⟩)
    simp only [δ, hconst i hi]
    ring

theorem integral_cis_int (k : ℤ) :
    ∫ s in (0 : ℝ)..1, cis (2 * π * s * k) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · simp [hk, cis]
  · have hc : ((2 * π * k : ℝ) : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.2 (by
        have : (k : ℝ) ≠ 0 := Int.cast_ne_zero.2 hk
        positivity)) Complex.I_ne_zero
    have e : (fun s : ℝ => cis (2 * π * s * k))
        = fun s : ℝ => Complex.exp ((((2 * π * k : ℝ) : ℂ) * Complex.I) * s) := by
      funext s
      unfold cis
      congr 1
      push_cast
      ring
    rw [e, integral_exp_mul_complex hc]
    have e1 : Complex.exp ((((2 * π * k : ℝ) : ℂ) * Complex.I) * ((1 : ℝ) : ℂ)) = 1 := by
      have : (((2 * π * k : ℝ) : ℂ) * Complex.I) * ((1 : ℝ) : ℂ) = k * (2 * π * Complex.I) := by
        push_cast
        ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    rw [e1]
    simp

theorem fdist_le (d : ℝ) : fdist d ≤ 2 := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := 2)
    (f := fun t => 1 - Real.cos (2 * π * t * d)) (fun t _ => by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [Real.cos_le_one (2 * π * t * d), Real.neg_one_le_cos (2 * π * t * d)])
  rw [sub_zero, abs_one, mul_one, Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

theorem integral_one_sub_cos {d : Ω → ℝ} (hd : AEMeasurable d J) (c : ℝ) :
    ∫ x, (1 - Real.cos (c * d x)) ∂J = 1 - (∫ x, cis (c * d x) ∂J).re := by
  have hm : AEStronglyMeasurable (fun x => cis (c * d x)) J :=
    continuous_cis'.comp_aestronglyMeasurable (hd.const_mul c).aestronglyMeasurable
  have hi : Integrable (fun x => cis (c * d x)) J :=
    Integrable.of_bound hm 1 (Eventually.of_forall fun x => (norm_cis_one _).le)
  have hre : ∀ x, Real.cos (c * d x) = Complex.reCLM (cis (c * d x)) := fun x => by
    rw [Complex.reCLM_apply]
    exact (Complex.exp_ofReal_mul_I_re _).symm
  have hic : Integrable (fun x => Real.cos (c * d x)) J := by
    simp only [hre]
    exact Complex.reCLM.integrable_comp hi
  rw [integral_sub (integrable_const _) hic]
  simp only [integral_const, probReal_univ, one_smul]
  congr 1
  simp only [hre]
  exact Complex.reCLM.integral_comp_comm hi

/-- Characteristic functions tending to one give small mean of `fdist`. -/
theorem tendsto_fdist {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] (d : ι → Ω → ℝ)
    (hd : ∀ i, AEMeasurable (d i) J)
    (hc : ∀ t : ℝ, Tendsto (fun i => ∫ x, cis (2 * π * t * d i x) ∂J) l (𝓝 1)) :
    Tendsto (fun i => ∫ x, fdist (d i x) ∂J) l (𝓝 0) := by
  have hswap : ∀ i, ∫ x, fdist (d i x) ∂J =
      ∫ t in Ioc (0 : ℝ) 1, (1 - (∫ x, cis (2 * π * t * d i x) ∂J).re) := fun i => by
    have hm : AEStronglyMeasurable (fun q : Ω × ℝ => 1 - Real.cos (2 * π * q.2 * d i q.1))
        (J.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
      have h1 : AEMeasurable (fun q : Ω × ℝ => d i q.1) (J.prod (volume.restrict (Ioc (0 : ℝ) 1))) :=
        (hd i).comp_fst
      exact (aemeasurable_const.sub (Real.measurable_cos.comp_aemeasurable
        ((measurable_snd.const_mul (2 * π)).aemeasurable.mul h1))).aestronglyMeasurable
    have hint : Integrable (Function.uncurry fun x t => 1 - Real.cos (2 * π * t * d i x))
        (J.prod (volume.restrict (Ioc (0 : ℝ) 1))) :=
      Integrable.of_bound hm 2 (Eventually.of_forall fun q => by
        simp only [Function.uncurry]
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [Real.cos_le_one (2 * π * q.2 * d i q.1),
          Real.neg_one_le_cos (2 * π * q.2 * d i q.1)])
    have e : ∀ x, fdist (d i x) = ∫ t in Ioc (0 : ℝ) 1, (1 - Real.cos (2 * π * t * d i x)) :=
      fun x => intervalIntegral.integral_of_le zero_le_one
    simp only [e]
    rw [integral_integral_swap hint]
    exact integral_congr_ae (Eventually.of_forall fun t => integral_one_sub_cos (hd i) _)
  simp only [hswap]
  have hcont : ∀ i, Continuous fun t : ℝ => ∫ x, cis (2 * π * t * d i x) ∂J := fun i => by
    refine continuous_of_dominated (bound := fun _ => (1 : ℝ)) (fun t => ?_)
      (fun t => Eventually.of_forall fun x => (norm_cis_one _).le) (integrable_const _)
      (Eventually.of_forall fun x => continuous_cis'.comp (by fun_prop))
    exact continuous_cis'.comp_aestronglyMeasurable ((hd i).const_mul _).aestronglyMeasurable
  suffices hs : Tendsto (fun i => ∫ t in Ioc (0 : ℝ) 1,
      (1 - (∫ x, cis (2 * π * t * d i x) ∂J).re)) l (𝓝 (∫ _t in Ioc (0 : ℝ) 1, (0 : ℝ))) by
    simpa using hs
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (2 : ℝ))
    (Eventually.of_forall fun i => ?_) (Eventually.of_forall fun i => ?_) (integrable_const _)
    (Eventually.of_forall fun t => ?_)
  · exact (continuous_const.sub (Complex.continuous_re.comp (hcont i))).aestronglyMeasurable
  · refine Eventually.of_forall fun t => ?_
    have h1 : ‖∫ x, cis (2 * π * t * d i x) ∂J‖ ≤ 1 := by
      have := norm_integral_le_of_norm_le_const (μ := J) (C := 1)
        (f := fun x => cis (2 * π * t * d i x)) (Eventually.of_forall fun x => (norm_cis_one _).le)
      simpa using this
    have h2 := (Complex.abs_re_le_norm _).trans h1
    rw [abs_le] at h2
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [h2.1, h2.2]
  · have := (tendsto_const_nhds (x := (1 : ℝ))).sub ((Complex.continuous_re.tendsto _).comp (hc t))
    simpa using this

/-- The limit of the right side of the shifted identity. -/
theorem Mixed.tendsto_shift (H : Mixed J G h M w A) {ι : Type} [Countable ι] {l : Filter ι}
    [l.IsCountablyGenerated] {n0 : Ω → ℤ} (Ψ : ι → Ω → Test U) {g g0 : Ω → ℂ}
    {θ0 : ℤ → Ω → ℝ} {v0 : Ω → ℝ}
    (hmeas : ∀ i, AEStronglyMeasurable (fun x => g x * shiftSum M w A n0 (Ψ i x) x) J)
    (hg1 : ∀ᵐ x ∂J, ‖g x‖ ≤ 1)
    (hv0 : ∀ᵐ x ∂J, Tendsto (fun i => tv (A x) (Ψ i x)) l (𝓝 (v0 x)))
    (hθ : ∀ᵐ x ∂J, ∀ n, w n x ≠ 0 →
      Tendsto (fun i => cis (M n x (Ψ i x) - M (n0 x) x (Ψ i x))) l (𝓝 (cis (θ0 n x))))
    (h0 : ∀ᵐ x ∂J, g x * (∑' n, (w n x : ℂ) *
      (cis (θ0 n x) * (Real.exp (-(v0 x) / 2) : ℂ))) = g0 x) :
    Tendsto (fun i => ∫ x, g x * shiftSum M w A n0 (Ψ i x) x ∂J) l (𝓝 (∫ x, g0 x ∂J)) := by
  have hnn : ∀ᵐ x ∂J, ∀ i, 0 ≤ tv (A x) (Ψ i x) := H.anch.mono fun x hx i => hx.nonneg _
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
    (Eventually.of_forall hmeas) (Eventually.of_forall fun i => ?_) (integrable_const _) ?_
  · filter_upwards [hg1, H.sum, hnn] with x hx hs hn
    rw [norm_mul]
    exact mul_le_one₀ hx (norm_nonneg _)
      (summable_mix hs fun n => norm_cis_exp _ (hn i)).2.2
  · filter_upwards [H.sum, hnn, hv0, hθ, h0] with x hs hn hx hx' hx0
    rw [← hx0]
    refine tendsto_const_nhds.mul (tendsto_mix hs (fun i n => norm_cis_exp _ (hn i))
      fun n hn0 => (hx' n hn0).mul ?_)
    exact (Complex.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp
      (hx.neg.div_const 2))

/-- The fluctuation of the readings about the mean `M n₀`, in units of the period. -/
def fluct (h : Ω → Fld U) (M : ℤ → Ω → Fld U) (T : ℕ → Test U) (κ : ℕ → Ω → ℕ) (n0 : Ω → ℤ)
    (r : ℝ) (k : ℕ) (x : Ω) : ℝ :=
  (h x (T (κ k x)) - M (n0 x) x (T (κ k x))) / r + n0 x

theorem cis_zero' : cis 0 = 1 := by simp [cis]

theorem cis_int (m : ℤ) : cis (2 * π * m) = 1 := by
  unfold cis
  have : ((2 * π * m : ℝ) : ℂ) * Complex.I = m * (2 * π * Complex.I) := by
    push_cast
    ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

theorem Mixed.weight_one (H : Mixed J G h M w A) : ∀ᵐ x ∂J, ∑' n, (w n x : ℂ) = 1 :=
  H.sum.mono fun x hx => by rw [← Complex.ofReal_tsum, hx.2.tsum_eq, Complex.ofReal_one]

theorem Mixed.fluct_meas (H : Mixed J G h M w A) {r : ℝ} (hr : 0 < r) (T : ℕ → Test U)
    (κ : ℕ → Ω → ℕ) (hκ : ∀ k, Measurable[G] (κ k)) (n0 : Ω → ℤ) (hn0 : Measurable[G] n0) (k : ℕ) :
    AEMeasurable (fluct h M T κ n0 r k) J := by
  have hle := H.le
  have hhm : AEMeasurable (fun x => h x (T (κ k x))) J :=
    (aesm_pick (m := mΩ) ((hκ k).mono hle le_rfl) (fun j x => h x (T j))
      (fun j => (H.meas (T j)).aestronglyMeasurable)).aemeasurable
  have hMm : AEMeasurable (fun x => M (n0 x) x (T (κ k x))) J := by
    have := aesm_pick (J := J) (m := G) (ι := ℤ × ℕ) (κ := fun x => (n0 x, κ k x))
      (hn0.prodMk (hκ k)) (fun q x => M q.1 x (T q.2)) (fun q => H.mean q.1 (T q.2))
    exact (this.mono hle).aemeasurable
  have hn0r : AEMeasurable (fun x => (n0 x : ℝ)) J :=
    ((measurable_of_countable (fun n : ℤ => (n : ℝ))).comp (hn0.mono hle le_rfl)).aemeasurable
  exact ((hhm.sub hMm).div_const r).add hn0r

theorem Mixed.fluct_diff (H : Mixed J G h M w A) {r : ℝ} (hr : 0 < r) (T : ℕ → Test U)
    (κ : ℕ → Ω → ℕ) (hκ : ∀ k, Measurable[G] (κ k)) (n0 : Ω → ℤ) (hn0 : Measurable[G] n0)
    (hv : ∀ᵐ x ∂J, Tendsto (fun k => tv (A x) (T (κ k x))) atTop (𝓝 0))
    (hδ : ∀ᵐ x ∂J, ∀ n, w n x ≠ 0 →
      Tendsto (fun k => M n x (T (κ k x)) - M (n0 x) x (T (κ k x))) atTop
        (𝓝 (((n - n0 x : ℤ) : ℝ) * r))) (t : ℝ) :
    Tendsto (fun p : ℕ × ℕ => ∫ x, cis (2 * π * t * (fluct h M T κ n0 r p.1 x -
      fluct h M T κ n0 r p.2 x)) ∂J) atTop (𝓝 1) := by
  have hle := H.le
  have hr0 : r ≠ 0 := hr.ne'
  have htv : ∀ (x : Ω), AnchAt (A x) → ∀ (c : ℝ) (χ : Test U),
      tv (A x) (c • χ) = c ^ 2 * tv (A x) χ := fun x hx c χ => hx.smul c χ
  let Z : ℕ → Ω → ℝ := fluct h M T κ n0 r
  have hZ : ∀ k, AEMeasurable (Z k) J := H.fluct_meas hr T κ hκ n0 hn0
  have hone : AEStronglyMeasurable[G] (fun _ : Ω => (1 : ℂ)) J := aestronglyMeasurable_const
  have hone1 : ∀ᵐ _x ∂J, ‖(1 : ℂ)‖ ≤ 1 := Eventually.of_forall fun _ => norm_one.le
  have hcis0 : cis 0 = 1 := cis_zero'
  have hcis1 : ∀ m : ℤ, cis (2 * π * m) = 1 := cis_int
  have hw1 : ∀ᵐ x ∂J, ∑' n, (w n x : ℂ) = 1 := H.weight_one
  let c : ℝ := 2 * π * t / r
  let Φ : ℕ → Test U := fun m => c • (T m.unpair.1 - T m.unpair.2)
  have hκ2 : ∀ p : ℕ × ℕ, Measurable[G] fun x => Nat.pair (κ p.1 x) (κ p.2 x) := fun p =>
    (measurable_of_countable (fun q : ℕ × ℕ => Nat.pair q.1 q.2)).comp
      ((hκ p.1).prodMk (hκ p.2))
  let Ψ : ℕ × ℕ → Ω → Test U := fun p x => Φ (Nat.pair (κ p.1 x) (κ p.2 x))
  have hΨ : ∀ p x, Ψ p x = c • (T (κ p.1 x) - T (κ p.2 x)) := fun p x => by
    simp only [Ψ, Φ, Nat.unpair_pair]
  have e : ∀ p : ℕ × ℕ, ∫ x, cis (2 * π * t * (Z p.1 x - Z p.2 x)) ∂J
      = ∫ x, (1 : ℂ) * shiftSum M w A n0 (Ψ p x) x ∂J := fun p => by
    refine Eq.trans ?_ (H.shifted Φ (hκ2 p) hn0 hone hone1)
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change _ = 1 * cis (h x (Ψ p x) - M (n0 x) x (Ψ p x))
    rw [one_mul, hΨ]
    congr 1
    simp only [Z, fluct, c, map_smul, map_sub, smul_eq_mul]
    field_simp
    ring
  change Tendsto (fun p : ℕ × ℕ => ∫ x, cis (2 * π * t * (Z p.1 x - Z p.2 x)) ∂J) atTop (𝓝 1)
  simp only [e]
  have h1 : (∫ _x, (1 : ℂ) ∂J) = 1 := by simp
  refine Eq.subst (motive := fun c => Tendsto _ atTop (𝓝 c)) h1 ?_
  refine H.tendsto_shift (g0 := fun _ => 1) (θ0 := fun _ _ => 0) (v0 := fun _ => 0) Ψ (fun p => ?_) hone1 ?_ ?_ ?_
  · exact aestronglyMeasurable_const.mul ((H.shift_aesm Φ (hκ2 p) hn0).mono hle)
  · filter_upwards [hv, H.anch] with x hx hA
    have h2 : Tendsto (fun p : ℕ × ℕ => c ^ 2 *
        (2 * (tv (A x) (T (κ p.1 x)) + tv (A x) (T (κ p.2 x))))) atTop (𝓝 0) := by
      rw [← prod_atTop_atTop_eq]
      have := (((hx.comp tendsto_fst).add (hx.comp tendsto_snd)).const_mul 2).const_mul (c ^ 2)
      simpa only [add_zero, mul_zero, Function.comp_def] using this
    refine squeeze_zero (fun p => hA.nonneg _) (fun p => ?_) h2
    rw [hΨ, htv x hA]
    exact mul_le_mul_of_nonneg_left (hA.tv_sub_le _ _) (sq_nonneg _)
  · filter_upwards [hδ] with x hx n hn
    have h2 : Tendsto (fun p : ℕ × ℕ => M n x (Ψ p x) - M (n0 x) x (Ψ p x)) atTop (𝓝 0) := by
      rw [← prod_atTop_atTop_eq]
      have := (((hx n hn).comp tendsto_fst).sub ((hx n hn).comp tendsto_snd)).const_mul c
      rw [sub_self, mul_zero] at this
      refine this.congr fun p => ?_
      rw [hΨ]
      simp only [Function.comp_def, map_smul, map_sub, smul_eq_mul]
      ring
    exact (continuous_cis'.tendsto 0).comp h2
  · filter_upwards [hw1] with x hx
    simp only [hcis0, neg_zero, zero_div, Real.exp_zero, Complex.ofReal_one, mul_one, one_mul]
    exact hx

theorem Mixed.fluct_one (H : Mixed J G h M w A) {r : ℝ} (hr : 0 < r) (T : ℕ → Test U)
    (κ : ℕ → Ω → ℕ) (hκ : ∀ k, Measurable[G] (κ k)) (n0 : Ω → ℤ) (hn0 : Measurable[G] n0)
    (hv : ∀ᵐ x ∂J, Tendsto (fun k => tv (A x) (T (κ k x))) atTop (𝓝 0))
    (hδ : ∀ᵐ x ∂J, ∀ n, w n x ≠ 0 →
      Tendsto (fun k => M n x (T (κ k x)) - M (n0 x) x (T (κ k x))) atTop
        (𝓝 (((n - n0 x : ℤ) : ℝ) * r))) :
    Tendsto (fun k : ℕ => ∫ x, cis (2 * π * fluct h M T κ n0 r k x) ∂J) atTop (𝓝 1) := by
  have hle := H.le
  have hr0 : r ≠ 0 := hr.ne'
  have htv : ∀ (x : Ω), AnchAt (A x) → ∀ (c : ℝ) (χ : Test U),
      tv (A x) (c • χ) = c ^ 2 * tv (A x) χ := fun x hx c χ => hx.smul c χ
  let Z : ℕ → Ω → ℝ := fluct h M T κ n0 r
  have hZ : ∀ k, AEMeasurable (Z k) J := H.fluct_meas hr T κ hκ n0 hn0
  have hone : AEStronglyMeasurable[G] (fun _ : Ω => (1 : ℂ)) J := aestronglyMeasurable_const
  have hone1 : ∀ᵐ _x ∂J, ‖(1 : ℂ)‖ ≤ 1 := Eventually.of_forall fun _ => norm_one.le
  have hcis0 : cis 0 = 1 := cis_zero'
  have hcis1 : ∀ m : ℤ, cis (2 * π * m) = 1 := cis_int
  have hw1 : ∀ᵐ x ∂J, ∑' n, (w n x : ℂ) = 1 := H.weight_one
  let c : ℝ := 2 * π / r
  let Φ : ℕ → Test U := fun m => c • T m
  let Ψ : ℕ → Ω → Test U := fun k x => Φ (κ k x)
  have e : ∀ k, ∫ x, cis (2 * π * Z k x) ∂J
      = ∫ x, (1 : ℂ) * shiftSum M w A n0 (Ψ k x) x ∂J := fun k => by
    refine Eq.trans ?_ (H.shifted Φ (hκ k) hn0 hone hone1)
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change cis (2 * π * Z k x) = 1 * cis (h x (Φ (κ k x)) - M (n0 x) x (Φ (κ k x)))
    have e1 : 2 * π * Z k x = (h x (Φ (κ k x)) - M (n0 x) x (Φ (κ k x))) + 2 * π * n0 x := by
      simp only [Z, fluct, Φ, c, map_smul, smul_eq_mul]
      field_simp
    rw [one_mul, e1, cis_add', hcis1, mul_one]
  change Tendsto (fun k : ℕ => ∫ x, cis (2 * π * Z k x) ∂J) atTop (𝓝 1)
  simp only [e]
  have h1 : (∫ _x, (1 : ℂ) ∂J) = 1 := by simp
  refine Eq.subst (motive := fun c => Tendsto _ atTop (𝓝 c)) h1 ?_
  refine H.tendsto_shift (g0 := fun _ => 1) (θ0 := fun n x => 2 * π * ((n - n0 x : ℤ) : ℝ))
    (v0 := fun _ => 0) Ψ
    (fun k => ?_) hone1 ?_ ?_ ?_
  · exact aestronglyMeasurable_const.mul ((H.shift_aesm Φ (hκ k) hn0).mono hle)
  · filter_upwards [hv, H.anch] with x hx hA
    have h2 := hx.const_mul (c ^ 2)
    rw [mul_zero] at h2
    exact h2.congr fun k => (htv x hA _ _).symm
  · filter_upwards [hδ] with x hx n hn
    refine (continuous_cis'.tendsto _).comp ?_
    have h2 := (hx n hn).const_mul c
    have e2 : c * (((n - n0 x : ℤ) : ℝ) * r) = 2 * π * ((n - n0 x : ℤ) : ℝ) := by
      simp only [c]
      field_simp
    rw [e2] at h2
    refine h2.congr fun k => ?_
    simp only [Ψ, Φ, map_smul, smul_eq_mul]
    ring
  · filter_upwards [hw1] with x hx
    simp only [hcis1, neg_zero, zero_div, Real.exp_zero, Complex.ofReal_one, mul_one, one_mul]
    exact hx

/-- A sequence whose characteristic functions show that it converges to an integer. -/
theorem exists_integer_limit (Z : ℕ → Ω → ℝ) (hZ : ∀ k, AEMeasurable (Z k) J)
    (F1 : ∀ t : ℝ, Tendsto (fun p : ℕ × ℕ => ∫ x, cis (2 * π * t * (Z p.1 x - Z p.2 x)) ∂J)
      atTop (𝓝 1))
    (F2 : Tendsto (fun k : ℕ => ∫ x, cis (2 * π * Z k x) ∂J) atTop (𝓝 1)) :
    ∃ (N : Ω → ℤ) (σ : ℕ → ℕ), Measurable N ∧ StrictMono σ ∧
      ∀ᵐ x ∂J, Tendsto (fun i => Z (σ i) x) atTop (𝓝 (N x : ℝ)) := by
  -- a subsequence along which the fluctuation converges to an integer
  have Fa : Tendsto (fun p : ℕ × ℕ => ∫ x, fdist (Z p.1 x - Z p.2 x) ∂J) atTop (𝓝 0) :=
    tendsto_fdist (l := (atTop : Filter (ℕ × ℕ))) (fun p x => Z p.1 x - Z p.2 x) (fun p => (hZ p.1).sub (hZ p.2)) F1
  have Fb : Tendsto (fun k => ∫ x, (1 - Real.cos (2 * π * Z k x)) ∂J) atTop (𝓝 0) := by
    simp only [fun k => integral_one_sub_cos (hZ k) (2 * π)]
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub ((Complex.continuous_re.tendsto _).comp F2)
    simpa using this
  have hev : ∀ i : ℕ, ∀ᶠ K in atTop,
      (∀ k ≥ K, ∀ l ≥ K, ∫ x, fdist (Z k x - Z l x) ∂J ≤ (1 / 2) ^ i) ∧
      (∀ k ≥ K, ∫ x, (1 - Real.cos (2 * π * Z k x)) ∂J ≤ (1 / 2) ^ i) := by
    intro i
    have hp : (0 : ℝ) < (1 / 2) ^ i := by positivity
    obtain ⟨p0, h1⟩ := eventually_atTop.1 (Fa.eventually (ge_mem_nhds hp))
    obtain ⟨k0, h2⟩ := eventually_atTop.1 (Fb.eventually (ge_mem_nhds hp))
    refine eventually_atTop.2 ⟨max (max p0.1 p0.2) k0, fun K hK => ⟨fun k hk l hl => ?_,
      fun k hk => h2 k (le_trans (le_trans (le_max_right _ _) hK) hk)⟩⟩
    have a : max p0.1 p0.2 ≤ K := (le_max_left _ _).trans hK
    exact h1 (k, l) ⟨((le_max_left _ _).trans a).trans hk, ((le_max_right _ _).trans a).trans hl⟩
  obtain ⟨σ, hσ, hP⟩ := extraction_forall_of_eventually hev
  have U1 : ∀ᵐ x ∂J, Tendsto (fun i => fdist (Z (σ (i + 1)) x - Z (σ i) x)) atTop (𝓝 0) := by
    refine ae_tendsto_zero_of_integral_le _ (fun i => ?_) (fun i x => fdist_nonneg _) fun i =>
      (hP i).1 _ (hσ.monotone (Nat.le_succ i)) _ le_rfl
    refine Integrable.of_bound (continuous_fdist.comp_aestronglyMeasurable
      ((hZ _).sub (hZ _)).aestronglyMeasurable) 2 (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (fdist_nonneg _)]
    exact fdist_le _
  have U2 : ∀ᵐ x ∂J, Tendsto (fun i => 1 - Real.cos (2 * π * Z (σ i) x)) atTop (𝓝 0) := by
    refine ae_tendsto_zero_of_integral_le _ (fun i => ?_)
      (fun i x => sub_nonneg.2 (Real.cos_le_one _)) fun i => (hP i).2 _ le_rfl
    refine Integrable.of_bound (aemeasurable_const.sub (Real.measurable_cos.comp_aemeasurable
      ((hZ (σ i)).const_mul (2 * π)))).aestronglyMeasurable 2 (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [Real.cos_le_one (2 * π * Z (σ i) x),
      Real.neg_one_le_cos (2 * π * Z (σ i) x)]
  have U3 : ∀ᵐ x ∂J, ∃ n : ℤ, Tendsto (fun i => round (Z (σ i) x)) atTop (𝓝 n) ∧
      Tendsto (fun i => Z (σ i) x) atTop (𝓝 (n : ℝ)) := by
    filter_upwards [U1, U2] with x h1 h2
    refine exists_int_limit ?_ ?_
    · filter_upwards [h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with i hi
      by_contra hc
      exact absurd (half_le_fdist (not_lt.1 hc)) (not_le.2 hi)
    · have := (tendsto_const_nhds (x := (1 : ℝ))).sub h2
      rw [sub_zero] at this
      exact this.congr fun i => by ring
  have hround : ∀ i, AEMeasurable (fun x => round (Z (σ i) x)) J := fun i => by
    simp only [round_eq]
    exact Int.measurable_floor.comp_aemeasurable ((hZ (σ i)).add_const _)
  obtain ⟨N, hN, hNt⟩ := measurable_limit_of_tendsto_metrizable_ae (L := atTop) hround
    (U3.mono fun x ⟨n, hn, _⟩ => ⟨n, hn⟩)
  have hZN : ∀ᵐ x ∂J, Tendsto (fun i => Z (σ i) x) atTop (𝓝 (N x : ℝ)) := by
    filter_upwards [U3, hNt] with x ⟨n, hn, hn'⟩ hx
    rwa [tendsto_nhds_unique hx hn]
  exact ⟨N, σ, hN, hσ, hZN⟩

set_option maxHeartbeats 1000000 in
/-- The mixture identity on the event of one integer. -/
theorem Mixed.fluct_identity (H : Mixed J G h M w A) {r : ℝ} (hr : 0 < r) (T : ℕ → Test U)
    (κ : ℕ → Ω → ℕ) (hκ : ∀ k, Measurable[G] (κ k)) (n0 : Ω → ℤ) (hn0 : Measurable[G] n0)
    (hv : ∀ᵐ x ∂J, Tendsto (fun k => tv (A x) (T (κ k x))) atTop (𝓝 0))
    (hδ : ∀ᵐ x ∂J, ∀ n, w n x ≠ 0 →
      Tendsto (fun k => M n x (T (κ k x)) - M (n0 x) x (T (κ k x))) atTop
        (𝓝 (((n - n0 x : ℤ) : ℝ) * r)))
    (N : Ω → ℤ) (hN : Measurable N) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (hZN : ∀ᵐ x ∂J, Tendsto (fun i => fluct h M T κ n0 r (σ i) x) atTop (𝓝 (N x : ℝ)))
    (n : ℤ) (φ : Test U) (B : Set Ω) (hB : MeasurableSet[G] B) :
    ∫ x in B ∩ N ⁻¹' {n}, cis (h x φ) ∂J =
      ∫ x in B, (w n x : ℂ) * charGaussian (M n x φ) (greenCov (A x) φ φ) ∂J := by
  have hle := H.le
  have hr0 : r ≠ 0 := hr.ne'
  have htv : ∀ (x : Ω), AnchAt (A x) → ∀ (c : ℝ) (χ : Test U),
      tv (A x) (c • χ) = c ^ 2 * tv (A x) χ := fun x hx c χ => hx.smul c χ
  let Z : ℕ → Ω → ℝ := fluct h M T κ n0 r
  have hZ : ∀ k, AEMeasurable (Z k) J := H.fluct_meas hr T κ hκ n0 hn0
  have hone : AEStronglyMeasurable[G] (fun _ : Ω => (1 : ℂ)) J := aestronglyMeasurable_const
  have hone1 : ∀ᵐ _x ∂J, ‖(1 : ℂ)‖ ≤ 1 := Eventually.of_forall fun _ => norm_one.le
  have hcis0 : cis 0 = 1 := cis_zero'
  have hcis1 : ∀ m : ℤ, cis (2 * π * m) = 1 := cis_int
  have hw1 : ∀ᵐ x ∂J, ∑' n, (w n x : ℂ) = 1 := H.weight_one
  have hBm : MeasurableSet B := hle _ hB
  let cm : ℤ → Ω → ℂ := fun m x =>
    (w m x : ℂ) * charGaussian (M m x φ) (greenCov (A x) φ φ)
  have hcm : ∀ m, AEStronglyMeasurable (cm m) J := fun m =>
    (H.term_aesm φ (H.var_aesm φ) m).mono hle
  have hhφ : AEStronglyMeasurable (fun x => cis (h x φ)) J :=
    continuous_cis'.comp_aestronglyMeasurable (H.meas φ).aestronglyMeasurable
  have hNr : Measurable fun x => (N x : ℝ) :=
    (measurable_of_countable (fun n : ℤ => (n : ℝ))).comp hN
  have hfour : ∀ s : ℝ, ∫ x in B, cis (h x φ) * cis (2 * π * s * N x) ∂J
      = ∫ x in B, ∑' m, cm m x * cis (2 * π * s * m) ∂J := by
    intro s
    let c : ℝ := 2 * π * s / r
    let Φ : ℕ → Test U := fun m => φ + c • T m
    let Ψ : ℕ → Ω → Test U := fun i x => Φ (κ (σ i) x)
    let g : Ω → ℂ := fun x =>
      B.indicator (fun _ => 1) x * cis (M (n0 x) x φ + 2 * π * s * n0 x)
    have hg : AEStronglyMeasurable[G] g J := by
      change AEStronglyMeasurable[G] (fun x => B.indicator (fun _ => (1 : ℂ)) x *
        cis (M (n0 x) x φ + 2 * π * s * n0 x)) J
      have h1 : AEStronglyMeasurable[G] (fun x => M (n0 x) x φ) J :=
        aesm_pick (m := G) hn0 (fun m x => M m x φ) (fun m => H.mean m φ)
      have h2 : AEStronglyMeasurable[G] (fun x => 2 * π * s * (n0 x : ℝ)) J :=
        (((measurable_of_countable (fun n : ℤ => (n : ℝ))).comp hn0).const_mul
          (2 * π * s)).aestronglyMeasurable
      have h3 : AEStronglyMeasurable[G] (fun x => B.indicator (fun _ => (1 : ℂ)) x) J :=
        ((@stronglyMeasurable_const Ω ℂ G _ (1 : ℂ)).indicator hB).aestronglyMeasurable
      exact h3.mul (continuous_cis'.comp_aestronglyMeasurable (h1.add h2))
    have hg1 : ∀ᵐ x ∂J, ‖g x‖ ≤ 1 := Eventually.of_forall fun x => by
      simp only [g, norm_mul, norm_cis_one, mul_one]
      exact (norm_indicator_le_norm_self _ _).trans norm_one.le
    let L : ℕ → ℂ := fun i =>
      ∫ x, B.indicator (fun x => cis (h x φ) * cis (2 * π * s * Z (σ i) x)) x ∂J
    have hL1 : Tendsto L atTop
        (𝓝 (∫ x, B.indicator (fun x => cis (h x φ) * cis (2 * π * s * N x)) x ∂J)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun i => ?_)
        (integrable_const _) (fun i => Eventually.of_forall fun x => ?_) ?_
      · exact (hhφ.mul (continuous_cis'.comp_aestronglyMeasurable
          ((hZ _).const_mul _).aestronglyMeasurable)).indicator hBm
      · refine (norm_indicator_le_norm_self _ _).trans ?_
        rw [norm_mul, norm_cis_one, norm_cis_one, one_mul]
      · filter_upwards [hZN] with x hx
        by_cases hxB : x ∈ B
        · simp only [indicator_of_mem hxB]
          exact tendsto_const_nhds.mul ((continuous_cis'.tendsto _).comp (hx.const_mul _))
        · simp only [indicator_of_notMem hxB]
          exact tendsto_const_nhds
    have e : ∀ i, L i = ∫ x, g x * shiftSum M w A n0 (Ψ i x) x ∂J := fun i => by
      refine Eq.trans ?_ (H.shifted Φ (hκ (σ i)) hn0 hg hg1)
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      change B.indicator (fun x => cis (h x φ) * cis (2 * π * s * Z (σ i) x)) x
        = g x * cis (h x (Φ (κ (σ i) x)) - M (n0 x) x (Φ (κ (σ i) x)))
      by_cases hxB : x ∈ B
      · simp only [g, indicator_of_mem hxB, one_mul]
        rw [← cis_add', ← cis_add']
        congr 1
        simp only [Z, fluct, Φ, c, map_add, map_smul, smul_eq_mul]
        field_simp
        ring
      · simp only [g, indicator_of_notMem hxB, zero_mul]
    have hL2 : Tendsto L atTop
        (𝓝 (∫ x, B.indicator (fun x => ∑' m, cm m x * cis (2 * π * s * m)) x ∂J)) := by
      rw [show L = fun i => ∫ x, g x * shiftSum M w A n0 (Ψ i x) x ∂J from funext e]
      refine H.tendsto_shift
        (θ0 := fun m x => M m x φ - M (n0 x) x φ + 2 * π * s * ((m - n0 x : ℤ) : ℝ))
        (v0 := fun x => tv (A x) φ) Ψ (fun i => ?_) hg1 ?_ ?_ ?_
      · exact (hg.mono hle).mul ((H.shift_aesm Φ (hκ (σ i)) hn0).mono hle)
      · filter_upwards [hv, H.anch] with x hx hA
        exact hA.tv_add_smul φ _ c (hx.comp hσ.tendsto_atTop)
      · filter_upwards [hδ] with x hx m hm
        refine (continuous_cis'.tendsto _).comp ?_
        have h2 := (((hx m hm).comp hσ.tendsto_atTop).const_mul c).const_add
          (M m x φ - M (n0 x) x φ)
        have e2 : c * (((m - n0 x : ℤ) : ℝ) * r) = 2 * π * s * ((m - n0 x : ℤ) : ℝ) := by
          simp only [c]
          field_simp
        rw [e2] at h2
        refine h2.congr fun i => ?_
        simp only [Ψ, Φ, Function.comp_def, map_add, map_smul, smul_eq_mul]
        ring
      · refine Eventually.of_forall fun x => ?_
        by_cases hxB : x ∈ B
        · simp only [g, indicator_of_mem hxB, one_mul]
          rw [← tsum_mul_left]
          refine tsum_congr fun m => ?_
          have e3 : M m x φ + 2 * π * s * m = (M (n0 x) x φ + 2 * π * s * n0 x)
              + (M m x φ - M (n0 x) x φ + 2 * π * s * ((m - n0 x : ℤ) : ℝ)) := by
            push_cast
            ring
          have e4 : cis (M m x φ) * cis (2 * π * s * m)
              = cis (M (n0 x) x φ + 2 * π * s * n0 x)
                * cis (M m x φ - M (n0 x) x φ + 2 * π * s * ((m - n0 x : ℤ) : ℝ)) := by
            rw [← cis_add', ← cis_add', ← e3]
          have e5 : greenCov (A x) φ φ = tv (A x) φ := rfl
          simp only [cm, charGaussian_eq, e5]
          linear_combination (-((w m x : ℂ) * (Real.exp (-(tv (A x) φ) / 2) : ℂ))) * e4
        · simp only [g, indicator_of_notMem hxB, zero_mul]
    have := tendsto_nhds_unique hL1 hL2
    rwa [integral_indicator hBm, integral_indicator hBm] at this
  -- Fourier inversion
  set ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1) with hν
  haveI : IsProbabilityMeasure ν := ⟨by simp [hν]⟩
  have horth : ∀ k : ℤ, ∫ s, cis (2 * π * s * k) ∂ν = if k = 0 then 1 else 0 := fun k => by
    rw [hν, ← intervalIntegral.integral_of_le zero_le_one]
    exact integral_cis_int k
  have hsplit : ∀ (s : ℝ) (k : ℤ), cis (2 * π * s * ((k - n : ℤ) : ℝ))
      = cis (2 * π * s * k) * cis (-(2 * π * s * n)) := fun s k => by
    rw [← cis_add']
    congr 1
    push_cast
    ring
  have hmul : ∀ s : ℝ, ∫ x in B, cis (h x φ) * cis (2 * π * s * ((N x - n : ℤ) : ℝ)) ∂J
      = (∫ x in B, ∑' m, cm m x * cis (2 * π * s * m) ∂J) * cis (-(2 * π * s * n)) := by
    intro s
    rw [← hfour s, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change cis (h x φ) * cis (2 * π * s * ((N x - n : ℤ) : ℝ))
      = cis (h x φ) * cis (2 * π * s * N x) * cis (-(2 * π * s * n))
    rw [hsplit]
    exact (mul_assoc _ _ _).symm
  -- the left side
  have hLeft : ∫ s, (∫ x in B, cis (h x φ) * cis (2 * π * s * ((N x - n : ℤ) : ℝ)) ∂J) ∂ν
      = ∫ x in B ∩ N ⁻¹' {n}, cis (h x φ) ∂J := by
    have hm : AEStronglyMeasurable
        (fun q : Ω × ℝ => cis (h q.1 φ) * cis (2 * π * q.2 * ((N q.1 - n : ℤ) : ℝ)))
        ((J.restrict B).prod ν) := by
      have h1 : AEStronglyMeasurable (fun q : Ω × ℝ => cis (h q.1 φ)) ((J.restrict B).prod ν) :=
        (hhφ.restrict).comp_fst
      have h2 : Measurable fun q : Ω × ℝ => 2 * π * q.2 * ((N q.1 - n : ℤ) : ℝ) :=
        (measurable_snd.const_mul _).mul
          ((measurable_of_countable (fun k : ℤ => ((k - n : ℤ) : ℝ))).comp
            (hN.comp measurable_fst))
      exact h1.mul (continuous_cis'.comp_aestronglyMeasurable h2.aestronglyMeasurable)
    have hint : Integrable (Function.uncurry fun (x : Ω) (s : ℝ) =>
        cis (h x φ) * cis (2 * π * s * ((N x - n : ℤ) : ℝ))) ((J.restrict B).prod ν) :=
      Integrable.of_bound hm 1 (Eventually.of_forall fun q => by
        simp only [Function.uncurry, norm_mul, norm_cis_one, mul_one, le_refl])
    rw [← integral_integral_swap hint]
    have e : ∀ x, ∫ s, cis (h x φ) * cis (2 * π * s * ((N x - n : ℤ) : ℝ)) ∂ν
        = (N ⁻¹' {n}).indicator (fun x => cis (h x φ)) x := fun x => by
      rw [integral_const_mul, horth]
      by_cases hx : N x = n
      · rw [indicator_of_mem (by simpa using hx), if_pos (by omega), mul_one]
      · rw [indicator_of_notMem (by simpa using hx), if_neg (by omega), mul_zero]
    simp only [e]
    rw [setIntegral_indicator (hN (measurableSet_singleton n))]
  -- the right side
  have hcb : ∀ᵐ x ∂J, ∀ m, ‖cm m x‖ ≤ w m x :=
    (H.bound φ).mono fun x hx m => hx.1 m
  let am : ℤ → ℂ := fun m => ∫ x in B, cm m x ∂J
  have hsum : ∑' m, ∫⁻ x in B, ‖cm m x‖ₑ ∂J ≠ ∞ := by
    rw [← lintegral_tsum (fun m => (hcm m).restrict.enorm)]
    refine ne_top_of_le_ne_top (b := ∫⁻ _x in B, (1 : ℝ≥0∞) ∂J) (by simp) (lintegral_mono_ae ?_)
    refine ae_restrict_of_ae ?_
    filter_upwards [hcb, H.sum] with x hx hs
    calc ∑' m, ‖cm m x‖ₑ ≤ ∑' m, ENNReal.ofReal (w m x) :=
          ENNReal.tsum_le_tsum fun m => by
            rw [← ofReal_norm_eq_enorm]
            exact ENNReal.ofReal_le_ofReal (hx m)
      _ = 1 := by
        rw [← ENNReal.ofReal_tsum_of_nonneg hs.1 hs.2.summable, hs.2.tsum_eq, ENNReal.ofReal_one]
  have ham : ∑' m, ‖am m‖ₑ ≠ ∞ :=
    ne_top_of_le_ne_top hsum (ENNReal.tsum_le_tsum fun m => enorm_integral_le_lintegral_enorm _)
  have hRight : ∫ s, (∫ x in B, ∑' m, cm m x * cis (2 * π * s * m) ∂J) * cis (-(2 * π * s * n)) ∂ν
      = am n := by
    have e1 : ∀ s : ℝ, (∫ x in B, ∑' m, cm m x * cis (2 * π * s * m) ∂J) * cis (-(2 * π * s * n))
        = ∑' m : ℤ, am m * cis (2 * π * s * ((m - n : ℤ) : ℝ)) := fun s => by
      have hcis : ∀ u : ℝ, ‖cis u‖ₑ = 1 := fun u => by
        rw [← ofReal_norm_eq_enorm, norm_cis_one, ENNReal.ofReal_one]
      rw [integral_tsum (fun m => (hcm m).restrict.mul_const _) (by
        simpa only [enorm_mul, hcis, mul_one] using hsum), ← tsum_mul_right]
      refine tsum_congr fun m => ?_
      rw [integral_mul_const, hsplit, mul_assoc]
    simp only [e1]
    have hc : ∀ m : ℤ, Continuous fun s : ℝ => cis (2 * π * s * ((m - n : ℤ) : ℝ)) := fun m =>
      continuous_cis'.comp (by fun_prop)
    have hcis : ∀ u : ℝ, ‖cis u‖ₑ = 1 := fun u => by
      rw [← ofReal_norm_eq_enorm, norm_cis_one, ENNReal.ofReal_one]
    rw [integral_tsum (μ := ν) (f := fun (m : ℤ) (s : ℝ) => am m * cis (2 * π * s * ((m - n : ℤ) : ℝ)))
      (fun m => (show Continuous fun s : ℝ => am m * cis (2 * π * s * ((m - n : ℤ) : ℝ)) from
        continuous_const.mul (hc m)).aestronglyMeasurable) (by
      simpa only [enorm_mul, hcis, mul_one, lintegral_const, measure_univ] using ham)]
    rw [tsum_eq_single n fun m hm => by
      rw [integral_const_mul, horth, if_neg (sub_ne_zero.2 hm), mul_zero]]
    rw [integral_const_mul, horth, if_pos (sub_self n), mul_one]
  rw [← hLeft, show am n = _ from rfl] at *
  simp only [hmul]
  exact hRight

/-- **The integer of the mixture is a function of the field.** Along tests of
small variance the means differ by `(n - n₀) r`; then there is an integer valued
`N` such that on `N = n` the field is Gaussian with mean `M n`. -/
theorem integer_of_mixture (H : Mixed J G h M w A) {r : ℝ} (hr : 0 < r) (T : ℕ → Test U)
    (κ : ℕ → Ω → ℕ) (hκ : ∀ k, Measurable[G] (κ k)) (n0 : Ω → ℤ) (hn0 : Measurable[G] n0)
    (hv : ∀ᵐ x ∂J, Tendsto (fun k => tv (A x) (T (κ k x))) atTop (𝓝 0))
    (hδ : ∀ᵐ x ∂J, ∀ n, w n x ≠ 0 →
      Tendsto (fun k => M n x (T (κ k x)) - M (n0 x) x (T (κ k x))) atTop
        (𝓝 (((n - n0 x : ℤ) : ℝ) * r))) :
    ∃ N : Ω → ℤ, Measurable N ∧
      (∀ (n : ℤ) (φ : Test U) (B : Set Ω), MeasurableSet[G] B →
        ∫ x in B ∩ N ⁻¹' {n}, cis (h x φ) ∂J =
          ∫ x in B, (w n x : ℂ) * charGaussian (M n x φ) (greenCov (A x) φ φ) ∂J) ∧
      ∀ᵐ x ∂J, w (N x) x ≠ 0  := by
  have hle := H.le
  have hcis0 : cis 0 = 1 := cis_zero'
  obtain ⟨N, σ, hN, hσ, hZN⟩ := exists_integer_limit (J := J) (fluct h M T κ n0 r)
    (H.fluct_meas hr T κ hκ n0 hn0) (H.fluct_diff hr T κ hκ n0 hn0 hv hδ)
    (H.fluct_one hr T κ hκ n0 hn0 hv hδ)
  have main := H.fluct_identity hr T κ hκ n0 hn0 hv hδ N hN σ hσ hZN
  refine ⟨N, hN, main, ?_⟩
  have hz : ∀ n : ℤ, ∀ᵐ x ∂J, N x = n → w n x ≠ 0 := fun n => by
    have hB : MeasurableSet[G] {x | w n x = 0} := H.weight n (measurableSet_singleton 0)
    have h1 := main n 0 _ hB
    have h2 : ∫ x in {x | w n x = 0},
        (w n x : ℂ) * charGaussian (M n x (0 : Test U)) (greenCov (A x) (0 : Test U) (0 : Test U)) ∂J
          = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
      have : w n x = 0 := hx
      simp [this]
    have h3 : ∀ x, cis (h x (0 : Test U)) = 1 := fun x => by rw [map_zero, hcis0]
    rw [h2] at h1
    simp only [h3, setIntegral_const] at h1
    have h4 : J ({x | w n x = 0} ∩ N ⁻¹' {n}) = 0 := by
      have h5 := (smul_eq_zero.1 h1).resolve_right one_ne_zero
      exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h5
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) h4
    simp only [mem_setOf_eq, Classical.not_imp, not_not] at hx
    exact ⟨hx.2, hx.1⟩
  filter_upwards [ae_all_iff.2 hz] with x hx
  exact hx (N x) rfl

end IGBlueprint.PrintedIV
