import IGBlueprint.Lib.N21_3FinNoise
import IGBlueprint.Lib.N21_3MomJ

set_option autoImplicit false
noncomputable section

open Complex Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real

/-! # Node 21.3: moments of explicit versions of the conditional means

`rU`, `rX` are the driver and the separator on good rays and `0` elsewhere, so that they are
continuous for every ray. `moments_of_char` turns conditional Gaussian characters into the first
two moment identities of an explicit bounded version of the conditional mean, without
localisation. -/

namespace IGBlueprint.Lib.N21_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3

/-- Continuous rays with separator gap in `[0, 2π]`. -/
def goodRay (e : PlaneRay) : Prop :=
  ((Continuous e.U ∧ Continuous e.η) ∧ Continuous e.X) ∧ ∀ q : ℚ, e.X q ∈ Icc 0 (2 * π)

theorem measurableSet_goodRay : MeasurableSet {e : PlaneRay | goodRay e} := by
  have e : {e : PlaneRay | goodRay e} =
      {e : PlaneRay | (Continuous e.U ∧ Continuous e.η) ∧ Continuous e.X} ∩
        ⋂ q : ℚ, {e : PlaneRay | e.X q ∈ Icc 0 (2 * π)} := by
    ext e; simp [goodRay]
  rw [e]
  refine measurableSet_good.inter (MeasurableSet.iInter fun q => ?_)
  exact ((measurable_pi_apply (q : ℝ)).comp measurable_planeX') measurableSet_Icc

theorem goodRay_mem {e : PlaneRay} (h : goodRay e) (t : ℝ) : e.X t ∈ Icc 0 (2 * π) := by
  have hc : IsClosed {t : ℝ | e.X t ∈ Icc 0 (2 * π)} := isClosed_Icc.preimage h.1.2
  have hd : range ((↑) : ℚ → ℝ) ⊆ {t : ℝ | e.X t ∈ Icc 0 (2 * π)} := by
    rintro _ ⟨q, rfl⟩; exact h.2 q
  have := closure_minimal hd hc
  rw [Rat.denseRange_cast.closure_range] at this
  exact this (mem_univ t)

theorem goodRay_of_admissible {e : PlaneRay} (he : e.admissible) : goodRay e :=
  ⟨N21_3Fin.admissible_cont he, fun q => X_mem he q⟩

open Classical in
/-- The driver of a good ray. -/
def rU (t : ℝ) (e : PlaneRay) : ℝ := if goodRay e then e.U t else 0

open Classical in
/-- The separator gap of a good ray. -/
def rX (t : ℝ) (e : PlaneRay) : ℝ := if goodRay e then e.X t else 0

theorem rU_eq {e : PlaneRay} (h : goodRay e) (t : ℝ) : rU t e = e.U t := ite_eq_left h
theorem rX_eq {e : PlaneRay} (h : goodRay e) (t : ℝ) : rX t e = e.X t := ite_eq_left h

theorem continuous_rU (e : PlaneRay) : Continuous fun t => rU t e := by
  classical
  by_cases h : goodRay e
  · simp only [rU_eq h]; exact h.1.1.1
  · simp only [rU, ite_eq_right h]; exact continuous_const

theorem continuous_rX (e : PlaneRay) : Continuous fun t => rX t e := by
  classical
  by_cases h : goodRay e
  · simp only [rX_eq h]; exact h.1.2
  · simp only [rX, ite_eq_right h]; exact continuous_const

theorem rX_mem (t : ℝ) (e : PlaneRay) : rX t e ∈ Icc 0 (2 * π) := by
  classical
  by_cases h : goodRay e
  · rw [rX_eq h]; exact goodRay_mem h t
  · simp only [rX, ite_eq_right h]; exact ⟨le_rfl, by positivity⟩

theorem measurable_rU (t : ℝ) : Measurable (rU t) :=
  Measurable.ite measurableSet_goodRay ((measurable_pi_apply t).comp measurable_planeU)
    measurable_const

theorem measurable_rX (t : ℝ) : Measurable (rX t) :=
  Measurable.ite measurableSet_goodRay ((measurable_pi_apply t).comp measurable_planeX')
    measurable_const

section Record

variable {p : Seed} {J : Measure (PlanePair p)} (hJ : PlanePrescription p J)
include hJ

theorem ae_goodRay : ∀ᵐ x ∂J, goodRay x.1 := hJ.2.2.1.mono fun _ h => goodRay_of_admissible h

/-- The driver phase and the separator gap are read from the record. -/
theorem measurable_read {s t : ℝ} (hst : s ≤ t) :
    Measurable[recFilt J p.ρ t] fun x : PlanePair p => (cis (rU s x.1), rX s x.1) := by
  have : IsProbabilityMeasure J := hJ.1
  have h1 : Measurable[recFilt J p.ρ t] fun x : PlanePair p => (cis (x.1.U s), x.1.X s) := by
    refine measurable_readSigma J (g := fun y : ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord =>
      ((y.2.1 s).1, (y.2.1 s).2.1)) ?_ ?_ fun x => ?_
    · have h : Measurable fun y : ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord => y.2.1 s :=
        (measurable_pi_apply s).comp (measurable_fst.comp measurable_snd)
      exact (measurable_fst.comp h).prodMk (measurable_fst.comp (measurable_snd.comp h))
    · exact (continuous_cis.measurable.comp (((measurable_pi_apply s).comp
        measurable_planeU).comp measurable_fst)).prodMk
        (((measurable_pi_apply s).comp measurable_planeX').comp measurable_fst)
    · simp [PlaneRay.record, PlaneRay.past, min_eq_left hst]
  refine measurable_readSigma_of_ae J _ ?_ ?_
  · exact (continuous_cis.measurable.comp ((measurable_rU s).comp measurable_fst)).prodMk
      ((measurable_rX s).comp measurable_fst)
  · refine h1.stronglyMeasurable.aestronglyMeasurable.congr ?_
    filter_upwards [ae_goodRay hJ] with x hx
    rw [rU_eq hx, rX_eq hx]

theorem integrable_bdd {f : PlanePair p → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) : Integrable f J := by
  have : IsProbabilityMeasure J := hJ.1
  exact Integrable.of_bound hf.aestronglyMeasurable B
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hB x)

/-- If the integrals of `f` over all `𝓡_s` sets vanish, so do its integrals against bounded
`𝓡_s`-measurable factors. -/
theorem setIntegral_mul_eq_zero {s : ℝ} {f : PlanePair p → ℝ} (hf : Integrable f J)
    (h0 : ∀ A, MeasurableSet[recFilt J p.ρ s] A → ∫ x in A, f x ∂J = 0) {g : PlanePair p → ℝ}
    (hg : AEStronglyMeasurable[recFilt J p.ρ s] g J) {B : ℝ} {A : Set (PlanePair p)}
    (hA : MeasurableSet[recFilt J p.ρ s] A) (hB : ∀ x ∈ A, |g x| ≤ B) :
    ∫ x in A, g x * f x ∂J = 0 := by
  have : IsProbabilityMeasure J := hJ.1
  have hle := (recFilt J p.ρ).le s
  have hAm : MeasurableSet A := hle A hA
  have hc : J[f | recFilt J p.ρ s] =ᵐ[J] fun _ => (0 : ℝ) := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq hle hf (fun _ _ _ => integrableOn_zero)
      (fun S hS _ => ?_) aestronglyMeasurable_const).symm
    rw [h0 S hS, integral_zero]
  have hG : AEStronglyMeasurable[recFilt J p.ρ s] (A.indicator g) J := by
    refine ⟨A.indicator (hg.mk g), hg.stronglyMeasurable_mk.indicator hA, ?_⟩
    filter_upwards [hg.ae_eq_mk] with x hx
    by_cases hxA : x ∈ A
    · rw [indicator_of_mem hxA, indicator_of_mem hxA, hx]
    · rw [indicator_of_notMem hxA, indicator_of_notMem hxA]
  have hGi : Integrable (fun x => A.indicator g x * f x) J := by
    refine hf.bdd_mul (c := max B 0) (hG.mono hle) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    by_cases hxA : x ∈ A
    · rw [indicator_of_mem hxA]; exact (hB x hxA).trans (le_max_left _ _)
    · rw [indicator_of_notMem hxA, abs_zero]; exact le_max_right _ _
  have h1 : ∫ x, A.indicator g x * f x ∂J = 0 := by
    rw [← integral_condExp hle]
    have h2 := condExp_mul_of_aestronglyMeasurable_left (m := recFilt J p.ρ s) hG hGi hf
    have h3 : J[A.indicator g * f | recFilt J p.ρ s] =ᵐ[J] fun _ => (0 : ℝ) := by
      filter_upwards [h2, hc] with x hx hx'
      rw [hx, Pi.mul_apply, hx', mul_zero]
    exact (integral_congr_ae h3).trans (integral_zero _ _)
  rw [← h1, ← integral_indicator hAm]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hxA : x ∈ A
  · simp only [indicator_of_mem hxA]
  · simp only [indicator_of_notMem hxA, zero_mul]

/-- **The moment identities of an explicit version.** The conditional mean `m` moves by
`Pt - Ps` and the conditional variance drops by `D`; all three are bounded, and no bound on `m`
or on the variance is needed. -/
theorem moments_of_char {φ : PlaneTest} (hφ : mass φ = 0) {m V : ℝ → PlanePair p → ℝ} {s t : ℝ}
    (hst : s ≤ t)
    (hchar : ∀ (ξ u : ℝ), u ≤ t →
      J[fun x : PlanePair p => x.2.character (ξ • φ) | recFilt J p.ρ u] =ᵐ[J]
        fun x => charGaussian (ξ * m u x) (ξ ^ 2 * V u x))
    {Ps Pt D : PlanePair p → ℝ} {B : ℝ} (hPs : Measurable[recFilt J p.ρ s] Ps)
    (hPt : Measurable Pt) (hD : Measurable D) (bs : ∀ x, |Ps x| ≤ B) (bt : ∀ x, |Pt x| ≤ B)
    (bD : ∀ x, |D x| ≤ B) (hm : ∀ᵐ x ∂J, m t x - m s x = Pt x - Ps x)
    (hV : ∀ᵐ x ∂J, V s x - V t x = D x) {A : Set (PlanePair p)}
    (hA : MeasurableSet[recFilt J p.ρ s] A) :
    ∫ x in A, (Pt x - Ps x) ∂J = 0 ∧ ∫ x in A, (Pt x ^ 2 - Ps x ^ 2 - D x) ∂J = 0 := by
  have : IsProbabilityMeasure J := hJ.1
  have hle := (recFilt J p.ρ).le s
  have hPs' : Measurable Ps := hPs.mono hle le_rfl
  have hB : ∀ x, 0 ≤ B := fun x => (abs_nonneg _).trans (bs x)
  have hsub := aestronglyMeasurable_sub_of_charGaussian (m := recFilt J p.ρ s) (μ := J)
    (fun ζ => ⟨_, stronglyMeasurable_condExp, (hchar ζ s hst).symm⟩)
  obtain ⟨g₁, hg₁, hge₁⟩ := hsub.1
  obtain ⟨g₂, hg₂, hge₂⟩ := hsub.2
  let L : ℕ → Set (PlanePair p) := fun k => g₁ ⁻¹' Icc (-(k : ℝ)) k ∩ g₂ ⁻¹' Icc (-(k : ℝ)) k
  have hL : ∀ k, MeasurableSet[recFilt J p.ρ s] (L k) := fun k =>
    (hg₁.measurable measurableSet_Icc).inter (hg₂.measurable measurableSet_Icc)
  have hLmono : Monotone L := fun k l hkl x hx => by
    have h : (k : ℝ) ≤ l := by exact_mod_cast hkl
    exact ⟨⟨by linarith [hx.1.1], hx.1.2.trans h⟩, ⟨by linarith [hx.2.1], hx.2.2.trans h⟩⟩
  have hLU : ⋃ k, L k = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨k, hk⟩ := exists_nat_ge (max |g₁ x| |g₂ x|)
    refine mem_iUnion.2 ⟨k, ?_, ?_⟩
    · exact abs_le.1 ((le_max_left _ _).trans hk)
    · exact abs_le.1 ((le_max_right _ _).trans hk)
  -- passing from the localised identity to the full one
  have glue : ∀ f : PlanePair p → ℝ, Integrable f J → ∀ A, MeasurableSet[recFilt J p.ρ s] A →
      (∀ k, ∫ x in A ∩ L k, f x ∂J = 0) → ∫ x in A, f x ∂J = 0 := by
    intro f hf A hA hk
    have h1 := tendsto_setIntegral_of_monotone (μ := J) (f := f) (s := fun k => A ∩ L k)
      (fun k => (hle A hA).inter (hle _ (hL k)))
      (fun k l h => inter_subset_inter_right _ (hLmono h)) hf.integrableOn
    rw [← inter_iUnion, hLU, inter_univ] at h1
    simp only [hk] at h1
    exact (tendsto_nhds_unique h1 tendsto_const_nhds)
  -- shrinking to good points
  have hgood : ∀ᵐ x ∂J, m t x - m s x = Pt x - Ps x ∧ V s x - V t x = D x ∧ m s x = g₁ x ∧
      V s x = g₂ x := by
    filter_upwards [hm, hV, hge₁, hge₂] with x h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
  have hloc : ∀ A, MeasurableSet[recFilt J p.ρ s] A → ∀ k : ℕ, ∃ A' ⊆ A ∩ L k,
      MeasurableSet[recFilt J p.ρ s] A' ∧ A' =ᵐ[J] (A ∩ L k : Set (PlanePair p)) ∧
      (∀ x ∈ A', m t x - m s x = Pt x - Ps x ∧ V s x - V t x = D x ∧ m s x = g₁ x ∧
        V s x = g₂ x) ∧ ∀ x ∈ A', |m t x| ≤ k + 2 * B ∧ |V t x| ≤ k + 2 * B ∧
          |m s x| ≤ k + 2 * B ∧ |V s x| ≤ k + 2 * B := by
    intro A hA k
    obtain ⟨A', h1, h2, h3, h4⟩ := exists_recSet_ae hJ hgood (hA.inter (hL k))
    refine ⟨A', h1, h2, h3, h4, fun x hx => ?_⟩
    obtain ⟨e1, e2, e3, e4⟩ := h4 x hx
    have b1 : |m s x| ≤ k := by rw [e3]; exact abs_le.2 (h1 hx).2.1
    have b2 : |V s x| ≤ k := by rw [e4]; exact abs_le.2 (h1 hx).2.2
    have a1 := abs_le.1 (bs x); have a2 := abs_le.1 (bt x); have a3 := abs_le.1 (bD x)
    have c1 := abs_le.1 b1; have c2 := abs_le.1 b2
    have hB0 := hB x
    refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩,
      b1.trans (by linarith), b2.trans (by linarith)⟩
  have hdi : Integrable (fun x => Pt x - Ps x) J :=
    integrable_bdd hJ (hPt.sub hPs') (B := B + B) fun x =>
      (abs_sub _ _).trans (add_le_add (bt x) (bs x))
  have key : ∀ A, MeasurableSet[recFilt J p.ρ s] A → ∫ x in A, (Pt x - Ps x) ∂J = 0 := by
    intro A hA
    refine glue _ hdi A hA fun k => ?_
    obtain ⟨A', -, h2, h3, h4, h5⟩ := hloc A hA k
    have h := (setIntegral_mean_of_char hJ hφ hchar hst le_rfl h2 h5).1
    rw [← setIntegral_congr_set h3]
    have hA'm := hle _ h2
    have i1 : IntegrableOn (fun x => m s x) A' J := by
      refine Measure.integrableOn_of_bounded (measure_ne_top _ _)
        (hsub.1.mono hle) (M := k + 2 * B) ?_
      exact (ae_restrict_iff' hA'm).2 (Eventually.of_forall fun x hx => (h5 x hx).2.2.1)
    have e : ∀ x ∈ A', m t x = m s x + (Pt x - Ps x) := fun x hx => by
      linarith [(h4 x hx).1]
    rw [setIntegral_congr_fun hA'm e, integral_add i1 hdi.integrableOn] at h
    linarith
  refine ⟨key A hA, ?_⟩
  have hqi : Integrable (fun x => Pt x ^ 2 - Ps x ^ 2 - D x) J := by
    refine integrable_bdd hJ (((hPt.pow_const 2).sub (hPs'.pow_const 2)).sub hD)
      (B := B ^ 2 + B ^ 2 + B) fun x => ?_
    have h1 : |Pt x ^ 2| ≤ B ^ 2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (bt x) 2
    have h2 : |Ps x ^ 2| ≤ B ^ 2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (bs x) 2
    exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h1 h2)) (bD x))
  refine glue _ hqi A hA fun k => ?_
  obtain ⟨A', -, h2, h3, h4, h5⟩ := hloc A hA k
  have h := (setIntegral_mean_of_char hJ hφ hchar hst le_rfl h2 h5).2
  rw [← setIntegral_congr_set h3]
  have hA'm := hle _ h2
  have hκ : AEStronglyMeasurable[recFilt J p.ρ s] (fun x => 2 * (m s x - Ps x)) J :=
    (hsub.1.sub hPs.stronglyMeasurable.aestronglyMeasurable).const_mul 2
  have hz := setIntegral_mul_eq_zero hJ hdi key hκ h2 (B := 2 * (k + 3 * B)) fun x hx => by
    rw [abs_mul, abs_two]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) two_pos.le
    linarith [(h5 x hx).2.2.1, bs x]
  have i1 : IntegrableOn (fun x => m s x ^ 2 + V s x) A' J := by
    refine Measure.integrableOn_of_bounded (measure_ne_top _ _)
      (((hsub.1.mono hle).pow 2).add (hsub.2.mono hle)) (M := (k + 2 * B) ^ 2 + (k + 2 * B)) ?_
    refine (ae_restrict_iff' hA'm).2 (Eventually.of_forall fun x hx => ?_)
    rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans (add_le_add ?_ (h5 x hx).2.2.2)
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (h5 x hx).2.2.1 2
  have i2 : IntegrableOn (fun x => 2 * (m s x - Ps x) * (Pt x - Ps x)) A' J := by
    refine Measure.integrableOn_of_bounded (measure_ne_top _ _)
      ((hκ.mono hle).mul (hPt.sub hPs').aestronglyMeasurable)
      (M := 2 * (k + 3 * B) * (2 * B)) ?_
    refine (ae_restrict_iff' hA'm).2 (Eventually.of_forall fun x hx => ?_)
    have hb := h5 x hx
    have hB0 := hB x
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_two]
    refine mul_le_mul (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) two_pos.le)
      ((abs_sub _ _).trans ?_) (abs_nonneg _) (by positivity)
    · linarith [hb.2.2.1, bs x]
    · linarith [bt x, bs x]
  have e : ∀ x ∈ A', m t x ^ 2 + V t x = (m s x ^ 2 + V s x) +
      (2 * (m s x - Ps x) * (Pt x - Ps x) + (Pt x ^ 2 - Ps x ^ 2 - D x)) := fun x hx => by
    obtain ⟨e1, e2, -, -⟩ := h4 x hx
    have e1' : m t x = m s x + (Pt x - Ps x) := by linarith
    have e2' : V t x = V s x - D x := by linarith
    rw [e1', e2']; ring
  have h6 := integral_add i1 (i2.add hqi.integrableOn)
  have h7 := integral_add i2 hqi.integrableOn
  simp only [Pi.add_apply] at h6
  rw [setIntegral_congr_fun hA'm e, h6, h7, hz] at h
  linarith

end Record

end IGBlueprint.Lib.N21_3Fin
