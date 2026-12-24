import IGBlueprint.Lib.N42_1FinHarm

/-!
# Node 78.1, limit step: the exponential identity for two nested records

Given a record `R₁` and a finer record `R₂` the field is Gaussian with means `E₁, E₂` and variances `v₁ ≥ v₂` on a test `b`. Then
`exp (t (E₂ - E₁) - t² (v₁ - v₂) / 2)` has mean one (`exp_one`). So `(E₂ - E₁)² / W⁴` has a mean bounded by a universal constant
whenever `v₁ - v₂ ≤ W`, `1 ≤ W` almost surely (`second_weight`); nothing is asked about the mean of `W`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mli

open IGBlueprint IGBlueprint.Lib.N42_1Fin

theorem lint_pull {Ω : Type*} {𝒢 mΩ : MeasurableSpace Ω} {P : Measure Ω} (h𝒢 : 𝒢 ≤ mΩ) {f e : Ω → ℝ≥0∞} (hf : AEMeasurable f P)
    (he : AEMeasurable e P) (h : ∀ s, MeasurableSet[𝒢] s → ∫⁻ ω in s, f ω ∂P = ∫⁻ ω in s, e ω ∂P) {g : Ω → ℝ≥0∞} (hg : Measurable[𝒢] g) :
    ∫⁻ ω, f ω * g ω ∂P = ∫⁻ ω, e ω * g ω ∂P := by
  have h1 : (P.withDensity f).trim h𝒢 = (P.withDensity e).trim h𝒢 := by
    refine @Measure.ext _ 𝒢 _ _ fun s hs => ?_
    rw [trim_measurableSet_eq h𝒢 hs, trim_measurableSet_eq h𝒢 hs, withDensity_apply _ (h𝒢 s hs), withDensity_apply _ (h𝒢 s hs), h s hs]
  have hg' : AEMeasurable g P := (hg.mono h𝒢 le_rfl).aemeasurable
  have h2 : ∀ {k : Ω → ℝ≥0∞}, AEMeasurable k P → ∫⁻ ω, k ω * g ω ∂P = ∫⁻ ω, g ω ∂(P.withDensity k).trim h𝒢 := fun {k} hk => by
    rw [lintegral_trim h𝒢 hg, lintegral_withDensity_eq_lintegral_mul₀ hk hg']; rfl
  rw [h2 hf, h2 he, h1]

theorem lint_cond {Ω : Type*} {𝒢 mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] (h𝒢 : 𝒢 ≤ mΩ) {F e : Ω → ℝ} (hF : Integrable F P)
    (hF0 : ∀ ω, 0 ≤ F ω) (he0 : ∀ ω, 0 ≤ e ω) (h : P[F | 𝒢] =ᵐ[P] e) (s : Set Ω) (hs : MeasurableSet[𝒢] s) :
    ∫⁻ ω in s, ENNReal.ofReal (F ω) ∂P = ∫⁻ ω in s, ENNReal.ofReal (e ω) ∂P := by
  have hei : Integrable e P := integrable_condExp.congr h
  rw [← ofReal_integral_eq_lintegral_ofReal hF.integrableOn (Eventually.of_forall hF0),
    ← ofReal_integral_eq_lintegral_ofReal hei.integrableOn (Eventually.of_forall he0), ← setIntegral_condExp h𝒢 hF hs]
  congr 1
  exact setIntegral_congr_ae (h𝒢 s hs) (h.mono fun ω h1 _ => h1)

section Two

variable {P : Measure HField} [IsProbabilityMeasure P] {K₁ K₂ : Type} [MeasurableSpace K₁] [MeasurableSpace K₂] {R₁ : HField → K₁} {R₂ : HField → K₂}
  {A₁ A₂ : HField → Set ℂ}

/-- Gaussian characters given a record. -/
def Chars (P : Measure HField) {K : Type} [MeasurableSpace K] (R : HField → K) (A : HField → Set ℂ) : Prop :=
  Measurable R ∧ (∀ᵐ ω ∂P, IsOpen (A ω) ∧ A ω ⊆ IGBlueprint.H) ∧ (∀ φ : HTest, Integrable (fun h : HField => h φ) P) ∧
    ∀ φ : HTest, P[fun h : HField => cis (h φ) | observed R] =ᵐ[P] fun ω => charGaussian (P[fun h : HField => h φ | observed R] ω) (gc (A ω) φ φ)

theorem cond_exp {K : Type} [MeasurableSpace K] {R : HField → K} {A : HField → Set ℂ} (hC : Chars P R A) (b : HTest) (t : ℝ)
    (hi : Integrable (fun h : HField => Real.exp (t * h b)) P) :
    P[fun h : HField => Real.exp (t * h b) | observed R] =ᵐ[P]
      fun ω => Real.exp (P[fun h : HField => h b | observed R] ω * t + gc (A ω) b b * t ^ 2 / 2) := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  obtain ⟨hR, hA, hint, hG⟩ := hC
  filter_upwards [fib_gauss (P := P) hR measurable_id hA hint hG, hA, integral_fib (P := P) hR (hint b), integral_fib (P := P) hR hi]
    with ω a1 a2 a3 a4
  rw [a3, a4]
  exact exp_moment (LQGMetric.measurable_distOn_apply b).aemeasurable (cov_nonneg a2.1 a2.2 _)
    (law_of_char (LQGMetric.measurable_distOn_apply b).aemeasurable (cov_nonneg a2.1 a2.2 _) fun s => GaussOn.char_smul a1 a2.1 a2.2 _ s) t

/-- **The exponential identity.** -/
theorem exp_one (h1 : Chars P R₁ A₁) (h2 : Chars P R₂ A₂) (hle : observed R₁ ≤ observed R₂) (b : HTest) (t : ℝ)
    (hi : Integrable (fun h : HField => Real.exp (t * h b)) P) {v : HField → ℝ} (hv : Measurable[observed R₁] v)
    (hve : v =ᵐ[P] fun ω => gc (A₁ ω) b b) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (t * (P[fun h : HField => h b | observed R₂] ω - P[fun h : HField => h b | observed R₁] ω)
      - t ^ 2 * (gc (A₁ ω) b b - gc (A₂ ω) b b) / 2)) ∂P = 1 := by
  set E₁ := P[fun h : HField => h b | observed R₁] with hE₁
  set E₂ := P[fun h : HField => h b | observed R₂] with hE₂
  have l1 : observed R₁ ≤ (inferInstance : MeasurableSpace HField) := h1.1.comap_le
  have l2 : observed R₂ ≤ (inferInstance : MeasurableSpace HField) := h2.1.comap_le
  set g : HField → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (-(E₁ ω * t + v ω * t ^ 2 / 2))) with hg
  have hg1 : Measurable[observed R₁] g := by
    have a1 : Measurable[observed R₁] E₁ := stronglyMeasurable_condExp.measurable
    exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ((a1.mul_const t).add ((hv.mul_const _).div_const 2)).neg)
  have c1 := cond_exp h1 b t hi
  have c2 := cond_exp h2 b t hi
  have f0 : AEMeasurable (fun h : HField => ENNReal.ofReal (Real.exp (t * h b))) P := hi.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have m1 := (integrable_condExp.congr c1).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have m2 := (integrable_condExp.congr c2).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have p1 := lint_pull l1 f0 m1 (lint_cond l1 hi (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le) c1) hg1
  have p2 := lint_pull l2 f0 m2 (lint_cond l2 hi (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le) c2) (hg1.mono hle le_rfl)
  rw [p1] at p2
  have q1 : ∫⁻ ω, ENNReal.ofReal (Real.exp (E₁ ω * t + gc (A₁ ω) b b * t ^ 2 / 2)) * g ω ∂P = 1 := by
    rw [lintegral_congr_ae (g := fun _ => 1) ?_, lintegral_one, measure_univ]
    filter_upwards [hve] with ω h
    rw [hg, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, h, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one]
  rw [q1] at p2
  rw [p2]
  refine lintegral_congr_ae ?_
  filter_upwards [hve] with ω h
  rw [hg, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, h]
  congr 2; ring

theorem sq_le_exp (x : ℝ) : x ^ 2 / 2 ≤ Real.exp x + Real.exp (-x) := by
  have h : ∀ y : ℝ, 0 ≤ y → y ^ 2 / 2 ≤ Real.exp y := fun y hy => by have := Real.quadratic_le_exp_of_nonneg hy; linarith
  rcases le_total 0 x with h0 | h0
  · linarith [h x h0, Real.exp_pos (-x)]
  · have := h (-x) (by linarith); rw [neg_sq] at this; linarith [Real.exp_pos x]

/-- The pointwise bound behind `second_weight`. -/
theorem weight_pt {D V W : ℝ} (hW : 1 ≤ W) (hV : V ≤ W) : ∃ n : ℕ, D ^ 2 / W ^ 4 ≤ 8 / (n : ℝ) ^ 2 *
    (Real.exp ((√((n : ℝ) + 1))⁻¹ * D - (√((n : ℝ) + 1))⁻¹ ^ 2 * V / 2) + Real.exp (-(√((n : ℝ) + 1))⁻¹ * D - (-(√((n : ℝ) + 1))⁻¹) ^ 2 * V / 2)) := by
  refine ⟨⌊W⌋₊, ?_⟩
  set n := ⌊W⌋₊ with hn
  have h0 : (n : ℝ) ≤ W := Nat.floor_le (by linarith)
  have h1 : W < (n : ℝ) + 1 := Nat.lt_floor_add_one W
  have h2 : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.one_le_floor_iff W).2 hW
  set t := (√((n : ℝ) + 1))⁻¹ with ht
  have ht2 : t ^ 2 = ((n : ℝ) + 1)⁻¹ := by rw [ht, inv_pow, Real.sq_sqrt (by positivity)]
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h3 : t ^ 2 * V / 2 ≤ 1 / 2 := by
    rw [ht2]
    have : ((n : ℝ) + 1)⁻¹ * V ≤ 1 := by rw [inv_mul_le_iff₀ hn1]; linarith
    linarith
  have he : Real.exp (1 / 2) ≤ 2 := by
    have := Real.exp_one_lt_d9
    have h4 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_pos (1 / 2)]
  have h5 : ∀ s : ℝ, s ^ 2 = t ^ 2 → Real.exp (s * D) ≤ 2 * Real.exp (s * D - s ^ 2 * V / 2) := fun s hs => by
    have : Real.exp (s * D) = Real.exp (s * D - s ^ 2 * V / 2) * Real.exp (s ^ 2 * V / 2) := by rw [← Real.exp_add]; congr 1; ring
    rw [this, mul_comm]
    exact mul_le_mul_of_nonneg_right ((Real.exp_le_exp.2 (by rw [hs]; exact h3)).trans he) (Real.exp_pos _).le
  have h6 := sq_le_exp (t * D)
  rw [mul_pow, ht2] at h6
  have h7 : D ^ 2 ≤ 2 * ((n : ℝ) + 1) * (Real.exp (t * D) + Real.exp (-(t * D))) := by
    have h8 := mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℝ) ≤ 2 * ((n : ℝ) + 1))
    have h9 : 2 * ((n : ℝ) + 1) * (((n : ℝ) + 1)⁻¹ * D ^ 2 / 2) = D ^ 2 := by field_simp
    rwa [h9] at h8
  set X := Real.exp (t * D - t ^ 2 * V / 2) with hX
  set X' := Real.exp (-t * D - (-t) ^ 2 * V / 2) with hX'
  have h10 := h5 t rfl
  have h11 := h5 (-t) (neg_sq t)
  rw [neg_mul] at h11
  have hX'e : Real.exp (-(t * D) - (-t) ^ 2 * V / 2) = X' := by rw [hX', neg_mul]
  rw [hX'e] at h11
  have hS : 0 ≤ X + X' := by positivity
  have h12 : D ^ 2 ≤ 4 * ((n : ℝ) + 1) * (X + X') := by
    refine h7.trans ?_
    have := mul_le_mul_of_nonneg_left (add_le_add h10 h11) (by positivity : (0 : ℝ) ≤ 2 * ((n : ℝ) + 1))
    linarith
  have hW4 : (n : ℝ) ^ 4 ≤ W ^ 4 := by gcongr
  rw [div_le_iff₀ (by positivity)]
  refine h12.trans ?_
  have h13 : 4 * ((n : ℝ) + 1) ≤ 8 / (n : ℝ) ^ 2 * W ^ 4 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hW4 (by positivity))
    have : 8 / (n : ℝ) ^ 2 * (n : ℝ) ^ 4 = 8 * (n : ℝ) ^ 2 := by field_simp
    rw [this]; nlinarith
  calc _ ≤ 8 / (n : ℝ) ^ 2 * W ^ 4 * (X + X') := mul_le_mul_of_nonneg_right h13 hS
    _ = _ := by ring

/-- The universal constant. -/
def c0 : ℝ≥0∞ := ∑' n : ℕ, ENNReal.ofReal (8 / (n : ℝ) ^ 2) * 2

theorem c0_lt : c0 < ⊤ := by
  have h1 : Summable fun n : ℕ => 8 / (n : ℝ) ^ 2 := by
    have := (Real.summable_one_div_nat_pow (p := 2)).2 (by norm_num)
    exact (this.mul_left 8).congr fun n => by ring
  rw [c0, ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) h1]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by norm_num)

/-- **The weighted second moment.** -/
theorem second_weight (h1 : Chars P R₁ A₁) (h2 : Chars P R₂ A₂) (hle : observed R₁ ≤ observed R₂) (b : HTest)
    (hi : ∀ t : ℝ, Integrable (fun h : HField => Real.exp (t * h b)) P) {v : HField → ℝ} (hv : Measurable[observed R₁] v)
    (hve : v =ᵐ[P] fun ω => gc (A₁ ω) b b) (hm : AEMeasurable (fun ω => gc (A₂ ω) b b) P) {W : HField → ℝ} (hW : ∀ᵐ ω ∂P, 1 ≤ W ω)
    (hVW : ∀ᵐ ω ∂P, gc (A₁ ω) b b - gc (A₂ ω) b b ≤ W ω) :
    ∫⁻ ω, ENNReal.ofReal ((P[fun h : HField => h b | observed R₂] ω - P[fun h : HField => h b | observed R₁] ω) ^ 2 / W ω ^ 4) ∂P ≤ c0 := by
  set D : HField → ℝ := fun ω => P[fun h : HField => h b | observed R₂] ω - P[fun h : HField => h b | observed R₁] ω with hD
  set V : HField → ℝ := fun ω => gc (A₁ ω) b b - gc (A₂ ω) b b with hV
  let X : ℝ → HField → ℝ≥0∞ := fun t ω => ENNReal.ofReal (Real.exp (t * D ω - t ^ 2 * V ω / 2))
  have hX : ∀ t, ∫⁻ ω, X t ω ∂P = 1 := fun t => exp_one h1 h2 hle b t (hi t) hv hve
  have hDm : AEMeasurable D P := (integrable_condExp.sub integrable_condExp).aestronglyMeasurable.aemeasurable
  have l1 : observed R₁ ≤ (inferInstance : MeasurableSpace HField) := h1.1.comap_le
  have hVm : AEMeasurable V P := ((hv.mono l1 le_rfl).aemeasurable.congr hve).sub hm
  have hXm : ∀ t, AEMeasurable (X t) P := fun t =>
    (Real.measurable_exp.comp_aemeasurable ((hDm.const_mul t).sub ((hVm.const_mul _).div_const 2))).ennreal_ofReal
  let s : ℕ → ℝ := fun n => (√((n : ℝ) + 1))⁻¹
  have hp : ∀ᵐ ω ∂P, ENNReal.ofReal (D ω ^ 2 / W ω ^ 4) ≤ ∑' n : ℕ, ENNReal.ofReal (8 / (n : ℝ) ^ 2) * (X (s n) ω + X (-s n) ω) := by
    filter_upwards [hW, hVW] with ω a1 a2
    obtain ⟨n, hn⟩ := weight_pt (D := D ω) a1 a2
    refine le_trans ?_ (ENNReal.le_tsum n)
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hn
  refine (lintegral_mono_ae hp).trans ?_
  have hs : ∀ n : ℕ, AEMeasurable (fun ω => ENNReal.ofReal (8 / (n : ℝ) ^ 2) * (X (s n) ω + X (-s n) ω)) P := fun n =>
    ((hXm _).add (hXm _)).const_mul _
  rw [lintegral_tsum hs, c0]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' (hXm _), hX, hX, one_add_one_eq_two]

end Two

end IGBlueprint.Lib.N78_Mli
