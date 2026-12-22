import IGBlueprint.Lib.N40_1FinWeak
import IGBlueprint.Lib.N37_3Given
import IGBlueprint.Lib.N25_2

/-!
# Node 40.1: strong convergence from characters

* `ext_pair`: a finite measure on pairs (marks, field) is given by its characters.
* `orth`: a square integrable `v` with `E[v κ e^{i ξ}] = 0` for all characters `ξ` of `(x, g)` satisfies
  `E[v κ G(x, g)] = 0` for every bounded measurable `G`.
* `l2_limit`: if `Z₀ = κ G(x, g)`, the squares of the bounded `Zₙ` converge to that of `Z₀` in mean and
  the integrals of `Zₙ κ e^{i ξ}` converge to those of `Z₀ κ e^{i ξ}`, then `Zₙ → Z₀` in `L²`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N40_1Fin

open IGBlueprint

theorem mul_le_one_of {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_mul_of_nonneg_right ha hb0).trans (by rw [one_mul]; exact hb)

/-- Finite measures are determined by the characters of a generating family. -/
theorem ext_family {Y ι : Type} [mY : MeasurableSpace Y] {ξ : ι → Y → ℝ}
    (hgen : mY = MeasurableSpace.comap (fun y i => ξ i y) inferInstance) {μ ν : Measure Y}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (S : Finset ι) (c : S → ℝ), ∫ y, cexp (I * ((∑ i : S, c i * ξ i y : ℝ) : ℂ)) ∂μ =
      ∫ y, cexp (I * ((∑ i : S, c i * ξ i y : ℝ) : ℂ)) ∂ν) : μ = ν := by
  classical
  have hm : Measurable fun (y : Y) (i : ι) => ξ i y := by
    rw [measurable_iff_comap_le]
    exact hgen.ge
  have hgen' : mY = MeasurableSpace.generateFrom {s | ∃ t ∈ measurableCylinders (fun _ : ι => ℝ),
      (fun (y : Y) (i : ι) => ξ i y) ⁻¹' t = s} := by
    rw [hgen]
    change MeasurableSpace.comap _ MeasurableSpace.pi = _
    rw [← generateFrom_measurableCylinders, MeasurableSpace.comap_generateFrom]
    rfl
  refine ext_of_generate_finite _ hgen' (isPiSystem_measurableCylinders.comap _) ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨S, B, hB, rfl⟩ := (mem_measurableCylinders t).1 ht
    have hp : Measurable fun (y : Y) (i : S) => ξ i y :=
      Measurable.of_eval fun i => (measurable_pi_apply (i : ι)).comp hm
    have hproj : μ.map (fun (y : Y) (i : S) => ξ i y) = ν.map (fun (y : Y) (i : S) => ξ i y) := by
      refine Measure.ext_of_charFunDual (funext fun L => ?_)
      rw [charFunDual_apply, charFunDual_apply, integral_map hp.aemeasurable (by fun_prop),
        integral_map hp.aemeasurable (by fun_prop)]
      have e : ∀ y, L (fun i : S => ξ i y) =
          ∑ i : S, L (fun j => if i = j then 1 else 0) * ξ i y := fun y => by
        have := LinearMap.pi_apply_eq_sum_univ (L : (S → ℝ) →ₗ[ℝ] ℝ) (fun i : S => ξ i y)
        simp only [ContinuousLinearMap.coe_coe] at this
        rw [this]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_eq_mul, mul_comm]
      simp_rw [e, mul_comm _ I]
      exact h S _
    have e : μ.map (fun (y : Y) (i : S) => ξ i y) B = ν.map (fun (y : Y) (i : S) => ξ i y) B := by
      rw [hproj]
    rw [Measure.map_apply hp hB, Measure.map_apply hp hB] at e
    exact e
  · have e := h ∅ (fun _ => 0)
    simp only [Finset.univ_eq_empty, Finset.sum_empty, ofReal_zero, mul_zero, Complex.exp_zero,
      integral_const, real_smul, mul_one] at e
    have e' : μ.real univ = ν.real univ := by exact_mod_cast e
    rw [measureReal_def, measureReal_def] at e'
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 e'

/-- The arrays of marks. -/
abbrev Mks := Side → ℕ → ℝ

/-- A character of the pair (marks, field). -/
def chr (J : Finset (Side × ℕ)) (b : Side × ℕ → ℝ) (φ : HTest) (p : Mks × HField) : ℝ :=
  p.2 φ + ∑ j ∈ J, b j * p.1 j.1 j.2

theorem measurable_chr (J : Finset (Side × ℕ)) (b : Side × ℕ → ℝ) (φ : HTest) :
    Measurable (chr J b φ) := by
  refine ((LQGMetric.measurable_distOn_apply φ).comp measurable_snd).add
    (Finset.measurable_sum _ fun j _ => Measurable.const_mul ?_ _)
  exact (measurable_pi_apply j.2).comp ((measurable_pi_apply j.1).comp measurable_fst)

theorem ext_pair {μ ν : Measure (Mks × HField)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ J b φ, ∫ p, cexp (I * ((chr J b φ p : ℝ) : ℂ)) ∂μ =
      ∫ p, cexp (I * ((chr J b φ p : ℝ) : ℂ)) ∂ν) : μ = ν := by
  classical
  let ξ : (Side × ℕ) ⊕ HTest → Mks × HField → ℝ := fun i p =>
    Sum.elim (fun j => p.1 j.1 j.2) (fun φ => p.2 φ) i
  refine ext_family (ξ := ξ) ?_ fun S c => ?_
  · refine le_antisymm ?_ ?_
    · set m : MeasurableSpace (Mks × HField) :=
        MeasurableSpace.comap (fun p i => ξ i p) MeasurableSpace.pi with hm
      have h1 : Measurable[m] fun (p : Mks × HField) (i : (Side × ℕ) ⊕ HTest) => ξ i p :=
        comap_measurable _
      have h2 : Measurable[m] fun p : Mks × HField => p.1 :=
        @Measurable.of_eval _ _ _ m _ _ fun s => @Measurable.of_eval _ _ _ m _ _ fun j =>
          (measurable_pi_apply (Sum.inl (s, j))).comp h1
      have h3 : Measurable[m] fun p : Mks × HField => p.2 :=
        (@N25_2.measurable_fld_iff hWin _ m _).2 fun φ => (measurable_pi_apply (Sum.inr φ)).comp h1
      have h4 := @Measurable.prodMk _ m _ _ _ _ _ _ h2 h3
      intro s hs
      exact h4 hs
    · rw [← measurable_iff_comap_le]
      refine Measurable.of_eval fun i => ?_
      cases i with
      | inl j => exact (measurable_pi_apply j.2).comp ((measurable_pi_apply j.1).comp measurable_fst)
      | inr φ => exact (LQGMetric.measurable_distOn_apply φ).comp measurable_snd
  · let c' : (Side × ℕ) ⊕ HTest → ℝ := fun i => if h : i ∈ S then c ⟨i, h⟩ else 0
    have e : ∀ p : Mks × HField, ∑ i : S, c i * ξ i p =
        chr S.toLeft (fun j => c' (.inl j)) (∑ φ ∈ S.toRight, c' (.inr φ) • φ) p := fun p => by
      have e1 : ∑ i : S, c i * ξ i p = ∑ i ∈ S, c' i * ξ i p := by
        rw [← Finset.sum_coe_sort S]
        refine Finset.sum_congr rfl fun i _ => ?_
        have : c' i = c i := dite_eq_left_of_eq_true (eq_true i.2)
        rw [this]
      rw [e1, ← Finset.toLeft_disjSum_toRight (u := S), Finset.sum_disjSum]
      simp only [Finset.toLeft_disjSum, Finset.toRight_disjSum]
      unfold chr
      rw [map_sum, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun φ _ => ?_
      rw [map_smul, smul_eq_mul]
      rfl
    simp_rw [e]
    exact h _ _ _

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem orth {X : Ω → Mks × HField} (hX : AEMeasurable X P) {κ : Ω → ℝ} (hκ : AEMeasurable κ P)
    (hκ0 : ∀ ω, 0 ≤ κ ω) (hκ1 : ∀ ω, κ ω ≤ 1) {v : Ω → ℝ} (hv : MemLp v 2 P)
    (h : ∀ J b φ, ∫ ω, ((v ω * κ ω : ℝ) : ℂ) * cexp (I * ((chr J b φ (X ω) : ℝ) : ℂ)) ∂P = 0)
    {G : Mks × HField → ℝ} (hG : Measurable G) {C : ℝ} (hGb : ∀ p, |G p| ≤ C) :
    ∫ ω, v ω * (κ ω * G (X ω)) ∂P = 0 := by
  have hvi : Integrable v P := hv.integrable one_le_two
  -- the two parts
  have hvk : Integrable (fun ω => v ω * κ ω) P := hvi.mul_bdd hκ.aestronglyMeasurable (c := 1)
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hκ0 ω)]; exact hκ1 ω)
  set f : Ω → ℝ := fun ω => v ω * κ ω with hf
  have hfm : AEMeasurable f P := hvk.aemeasurable
  set μ₁ := P.withDensity fun ω => ENNReal.ofReal (f ω) with hμ₁
  set μ₂ := P.withDensity fun ω => ENNReal.ofReal (-f ω) with hμ₂
  have i₁ : IsFiniteMeasure μ₁ := isFiniteMeasure_withDensity_ofReal hvk.2
  have i₂ : IsFiniteMeasure μ₂ := isFiniteMeasure_withDensity_ofReal hvk.neg.2
  have hX₁ : AEMeasurable X μ₁ := hX.mono_ac (withDensity_absolutelyContinuous _ _)
  have hX₂ : AEMeasurable X μ₂ := hX.mono_ac (withDensity_absolutelyContinuous _ _)
  -- integrals of bounded functions
  have key : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : Ω → E),
      AEStronglyMeasurable u P → ∀ C : ℝ, (∀ ω, ‖u ω‖ ≤ C) →
        ∫ ω, u ω ∂μ₁ - ∫ ω, u ω ∂μ₂ = ∫ ω, f ω • u ω ∂P := fun {E} _ _ u hu C hC => by
    have a1 : ∫ ω, u ω ∂μ₁ = ∫ ω, (max (f ω) 0) • u ω ∂P := by
      rw [hμ₁, integral_withDensity_eq_integral_toReal_smul₀ hfm.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      simp only [ENNReal.toReal_ofReal']
    have a2 : ∫ ω, u ω ∂μ₂ = ∫ ω, (max (-f ω) 0) • u ω ∂P := by
      have hfn : AEMeasurable (fun ω => -f ω) P := hfm.neg
      rw [hμ₂, integral_withDensity_eq_integral_toReal_smul₀ hfn.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      simp only [ENNReal.toReal_ofReal']
    have b1 : Integrable (fun ω => (max (f ω) 0) • u ω) P :=
      hvk.pos_part.smul_bdd C hu (ae_of_all _ hC)
    have b2 : Integrable (fun ω => (max (-f ω) 0) • u ω) P :=
      hvk.neg_part.smul_bdd C hu (ae_of_all _ hC)
    rw [a1, a2, ← integral_sub b1 b2]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only
    rw [← sub_smul]
    congr 1
    rcases le_total 0 (f ω) with h1 | h1
    · rw [max_eq_left h1, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right h1, max_eq_left (by linarith), zero_sub, neg_neg]
  have hmap : μ₁.map X = μ₂.map X := by
    refine ext_pair fun J b φ => ?_
    have hm : AEStronglyMeasurable (fun p : Mks × HField => cexp (I * ((chr J b φ p : ℝ) : ℂ)))
        (P.map X) := (Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp
          (measurable_chr J b φ)).const_mul I)).aestronglyMeasurable
    have hm' : ∀ μ : Measure (Mks × HField),
        AEStronglyMeasurable (fun p : Mks × HField => cexp (I * ((chr J b φ p : ℝ) : ℂ))) μ :=
      fun μ => (Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp
          (measurable_chr J b φ)).const_mul I)).aestronglyMeasurable
    rw [integral_map hX₁ (hm' _), integral_map hX₂ (hm' _), ← sub_eq_zero]
    refine (key (fun ω => cexp (I * ((chr J b φ (X ω) : ℝ) : ℂ))) (hm.comp_aemeasurable hX) 1
      fun ω => N37_3.norm_exp_I_mul_le _).trans ((integral_congr_ae (ae_of_all _ fun ω => ?_)).trans
        (h J b φ))
    simp only [hf, real_smul]
  have h1 : ∫ ω, G (X ω) ∂μ₁ = ∫ ω, G (X ω) ∂μ₂ := by
    rw [← integral_map hX₁ hG.aestronglyMeasurable, hmap,
      integral_map hX₂ hG.aestronglyMeasurable]
  have h2 := key (fun ω => G (X ω)) (hG.comp_aemeasurable hX).aestronglyMeasurable C fun ω => hGb _
  rw [h1, sub_self] at h2
  rw [h2]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [hf, smul_eq_mul]
  ring

omit [IsProbabilityMeasure P] in
theorem integrable_cexp_mul {f g Y : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P)
    (hY : AEMeasurable Y P) :
    Integrable (fun ω => ((f ω * g ω : ℝ) : ℂ) * cexp (I * ((Y ω : ℝ) : ℂ))) P := by
  refine (hf.integrable_mul hg).ofReal.mul_bdd (c := 1) ?_
    (ae_of_all _ fun ω => N37_3.norm_exp_I_mul_le _)
  exact (Complex.measurable_exp.comp_aemeasurable
    ((Complex.measurable_ofReal.comp_aemeasurable hY).const_mul I)).aestronglyMeasurable

/-- **Strong convergence from characters.** -/
theorem l2_limit {X : Ω → Mks × HField} (hX : AEMeasurable X P) {κ : Ω → ℝ} (hκ : AEMeasurable κ P)
    (hκ0 : ∀ ω, 0 ≤ κ ω) (hκ1 : ∀ ω, κ ω ≤ 1) {G : Mks × HField → ℝ} (hG : Measurable G)
    (hGb : ∀ p, |G p| ≤ 1) {Z : ℕ → Ω → ℝ} (hZm : ∀ n, AEMeasurable (Z n) P)
    (hZb : ∀ n ω, |Z n ω| ≤ 1)
    (h1 : Tendsto (fun n => ∫ ω, Z n ω ^ 2 ∂P) atTop (𝓝 (∫ ω, (κ ω * G (X ω)) ^ 2 ∂P)))
    (h2 : ∀ J b φ, Tendsto (fun n => ∫ ω, ((Z n ω * κ ω : ℝ) : ℂ) *
      cexp (I * ((chr J b φ (X ω) : ℝ) : ℂ)) ∂P) atTop
        (𝓝 (∫ ω, ((κ ω * G (X ω) * κ ω : ℝ) : ℂ) * cexp (I * ((chr J b φ (X ω) : ℝ) : ℂ)) ∂P))) :
    Tendsto (fun n => ∫ ω, (Z n ω - κ ω * G (X ω)) ^ 2 ∂P) atTop (𝓝 0) := by
  have hGX : AEMeasurable (fun ω => κ ω * G (X ω)) P := hκ.mul (hG.comp_aemeasurable hX)
  have hκ' : ∀ ω, |κ ω| ≤ 1 := fun ω => by rw [abs_of_nonneg (hκ0 ω)]; exact hκ1 ω
  have hGXb : ∀ ω, |κ ω * G (X ω)| ≤ 1 := fun ω => by
    rw [abs_mul]; exact mul_le_one_of (hκ' ω) (abs_nonneg _) (hGb _)
  have m2 : ∀ {f : Ω → ℝ}, AEMeasurable f P → (∀ ω, |f ω| ≤ 1) → MemLp f 2 P := fun hf hb =>
    MemLp.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ hb)
  have hZ2 : ∀ n, MemLp (Z n) 2 P := fun n => m2 (hZm n) (hZb n)
  have I2 : ∀ {f g : Ω → ℝ}, MemLp f 2 P → MemLp g 2 P → Integrable (fun ω => f ω * g ω) P :=
    fun hf hg => hf.integrable_mul hg
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  -- along the hyperfilter
  obtain ⟨D, hD2, hD⟩ := exists_weak (Z := fun n => Z (ns n)) (P := P) (fun n => hZ2 _) (M := 1)
    fun n => by
      refine (integral_mono (hZ2 _).integrable_sq (integrable_const 1) fun ω => ?_).trans (by simp)
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (hZb _ ω)
  have hle : (hyperfilter ℕ : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hYm : ∀ J b φ, AEMeasurable (fun ω => chr J b φ (X ω)) P := fun J b φ =>
    (measurable_chr J b φ).comp_aemeasurable hX
  -- splitting of the character integrals
  have split : ∀ {f : Ω → ℝ}, MemLp f 2 P → ∀ J b φ,
      ∫ ω, ((f ω * κ ω : ℝ) : ℂ) * cexp (I * ((chr J b φ (X ω) : ℝ) : ℂ)) ∂P =
        ((∫ ω, f ω * (κ ω * Real.cos (chr J b φ (X ω))) ∂P : ℝ) : ℂ) +
          ((∫ ω, f ω * (κ ω * Real.sin (chr J b φ (X ω))) ∂P : ℝ) : ℂ) * I := fun {f} hf J b φ => by
    have hc : MemLp (fun ω => κ ω * Real.cos (chr J b φ (X ω))) 2 P :=
      m2 (hκ.mul (Real.measurable_cos.comp_aemeasurable (hYm J b φ))) fun ω => by
        rw [abs_mul]; exact mul_le_one_of (hκ' ω) (abs_nonneg _) (Real.abs_cos_le_one _)
    have hs : MemLp (fun ω => κ ω * Real.sin (chr J b φ (X ω))) 2 P :=
      m2 (hκ.mul (Real.measurable_sin.comp_aemeasurable (hYm J b φ))) fun ω => by
        rw [abs_mul]; exact mul_le_one_of (hκ' ω) (abs_nonneg _) (Real.abs_sin_le_one _)
    rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_mul_const, ← integral_add
      (I2 hf hc).ofReal ((I2 hf hs).ofReal.mul_const _)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only
    rw [mul_comm I, Complex.exp_mul_I]
    push_cast
    ring
  have hv : MemLp (fun ω => D ω - κ ω * G (X ω)) 2 P := hD2.sub (m2 hGX hGXb)
  have horth : ∀ J b φ, ∫ ω, (((D ω - κ ω * G (X ω)) * κ ω : ℝ) : ℂ) *
      cexp (I * ((chr J b φ (X ω) : ℝ) : ℂ)) ∂P = 0 := fun J b φ => by
    have hc : MemLp (fun ω => κ ω * Real.cos (chr J b φ (X ω))) 2 P :=
      m2 (hκ.mul (Real.measurable_cos.comp_aemeasurable (hYm J b φ))) fun ω => by
        rw [abs_mul]; exact mul_le_one_of (hκ' ω) (abs_nonneg _) (Real.abs_cos_le_one _)
    have hs : MemLp (fun ω => κ ω * Real.sin (chr J b φ (X ω))) 2 P :=
      m2 (hκ.mul (Real.measurable_sin.comp_aemeasurable (hYm J b φ))) fun ω => by
        rw [abs_mul]; exact mul_le_one_of (hκ' ω) (abs_nonneg _) (Real.abs_sin_le_one _)
    have a1 : Tendsto (fun n => ∫ ω, ((Z (ns n) ω * κ ω : ℝ) : ℂ) *
        cexp (I * ((chr J b φ (X ω) : ℝ) : ℂ)) ∂P) (hyperfilter ℕ : Filter ℕ)
        (𝓝 (∫ ω, ((D ω * κ ω : ℝ) : ℂ) * cexp (I * ((chr J b φ (X ω) : ℝ) : ℂ)) ∂P)) := by
      rw [split hD2]
      simp_rw [split (hZ2 _)]
      exact ((continuous_ofReal.tendsto _).comp (hD _ hc)).add
        (((continuous_ofReal.tendsto _).comp (hD _ hs)).mul_const _)
    have a2 := ((h2 J b φ).comp hns).mono_left hle
    have a3 := tendsto_nhds_unique a1 a2
    rw [← sub_eq_zero, ← integral_sub] at a3
    · refine Eq.trans (integral_congr_ae (ae_of_all _ fun ω => ?_)) a3
      simp only
      push_cast
      ring
    · exact integrable_cexp_mul hD2 (m2 hκ hκ') (hYm J b φ)
    · exact integrable_cexp_mul (m2 hGX hGXb) (m2 hκ hκ') (hYm J b φ)
  have h3 := orth hX hκ hκ0 hκ1 hv horth hG hGb
  have hGX2 := m2 hGX hGXb
  have h4 : ∫ ω, D ω * (κ ω * G (X ω)) ∂P = ∫ ω, (κ ω * G (X ω)) ^ 2 ∂P := by
    rw [← sub_eq_zero, ← integral_sub (I2 hD2 hGX2) hGX2.integrable_sq, ← h3]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only
    ring
  have h5 := hD _ hGX2
  rw [h4] at h5
  have h6 : Tendsto (fun n => ∫ ω, (Z (ns n) ω - κ ω * G (X ω)) ^ 2 ∂P) (hyperfilter ℕ : Filter ℕ)
      (𝓝 0) := by
    have h7 := (((h1.comp hns).mono_left hle).sub (h5.const_mul 2)).add_const
      (∫ ω, (κ ω * G (X ω)) ^ 2 ∂P)
    have e0 : ∫ ω, (κ ω * G (X ω)) ^ 2 ∂P - 2 * ∫ ω, (κ ω * G (X ω)) ^ 2 ∂P +
        ∫ ω, (κ ω * G (X ω)) ^ 2 ∂P = 0 := by ring
    rw [e0] at h7
    refine h7.congr fun n => ?_
    simp only [Function.comp_apply]
    have i1 := (hZ2 (ns n)).integrable_sq
    have i2 : Integrable (fun ω => 2 * (Z (ns n) ω * (κ ω * G (X ω)))) P :=
      (I2 (hZ2 _) hGX2).const_mul 2
    have i3 : Integrable (fun ω => Z (ns n) ω ^ 2 - 2 * (Z (ns n) ω * (κ ω * G (X ω)))) P := i1.sub i2
    rw [← integral_const_mul, ← integral_sub i1 i2, ← integral_add i3 hGX2.integrable_sq]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [Pi.sub_apply]
    ring
  have h8 : ∀ k : ℕ, ∃ n, |∫ ω, (Z (ns n) ω - κ ω * G (X ω)) ^ 2 ∂P| < 1 / ((k : ℝ) + 1) :=
    fun k => by
      have h9 := h6.abs
      rw [abs_zero] at h9
      exact (h9.eventually (Iio_mem_nhds (Nat.one_div_pos_of_nat (α := ℝ) (n := k)))).exists
  choose ms hms using h8
  refine ⟨ms, squeeze_zero_norm (fun k => ?_) tendsto_one_div_add_atTop_nhds_zero_nat⟩
  rw [Real.norm_eq_abs]
  exact (hms k).le

end IGBlueprint.Lib.N40_1Fin
