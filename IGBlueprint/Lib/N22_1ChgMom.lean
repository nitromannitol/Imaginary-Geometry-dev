import IGBlueprint.Lib.N21_3Quart

/-!
# Node 22.1, uniqueness: moments from conditional Gaussian characters

`moments_of_char` of node 21.3 for an arbitrary probability space and two conditioning
σ-algebras `G ≤ G'`, the first of which contains the null sets.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N22_1Chg

open IGBlueprint IGBlueprint.Lib.N21_3

variable {Ω : Type} {G G' : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

theorem integrable_bdd' {f : Ω → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    Integrable f P :=
  Integrable.of_bound hf.aestronglyMeasurable B
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hB x)

/-- If the integrals of `f` over all `G`-sets vanish, so do its integrals against bounded
`G`-measurable factors. -/
theorem setIntegral_mul_eq_zero' (hle : G ≤ mΩ) {f : Ω → ℝ} (hf : Integrable f P)
    (h0 : ∀ A, MeasurableSet[G] A → ∫ x in A, f x ∂P = 0) {g : Ω → ℝ}
    (hg : AEStronglyMeasurable[G] g P) {B : ℝ} {A : Set Ω}
    (hA : MeasurableSet[G] A) (hB : ∀ x ∈ A, |g x| ≤ B) :
    ∫ x in A, g x * f x ∂P = 0 := by
  have hAm : MeasurableSet A := hle A hA
  have hc : P[f | G] =ᵐ[P] fun _ => (0 : ℝ) := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq hle hf (fun _ _ _ => integrableOn_zero)
      (fun S hS _ => ?_) aestronglyMeasurable_const).symm
    rw [h0 S hS, integral_zero]
  have hG : AEStronglyMeasurable[G] (A.indicator g) P := by
    refine ⟨A.indicator (hg.mk g), hg.stronglyMeasurable_mk.indicator hA, ?_⟩
    filter_upwards [hg.ae_eq_mk] with x hx
    by_cases hxA : x ∈ A
    · rw [indicator_of_mem hxA, indicator_of_mem hxA, hx]
    · rw [indicator_of_notMem hxA, indicator_of_notMem hxA]
  have hGi : Integrable (fun x => A.indicator g x * f x) P := by
    refine hf.bdd_mul (c := max B 0) (hG.mono hle) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    by_cases hxA : x ∈ A
    · rw [indicator_of_mem hxA]; exact (hB x hxA).trans (le_max_left _ _)
    · rw [indicator_of_notMem hxA, abs_zero]; exact le_max_right _ _
  have h1 : ∫ x, A.indicator g x * f x ∂P = 0 := by
    rw [← integral_condExp hle]
    have h2 := condExp_mul_of_aestronglyMeasurable_left (m := G) hG hGi hf
    have h3 : P[A.indicator g * f | G] =ᵐ[P] fun _ => (0 : ℝ) := by
      filter_upwards [h2, hc] with x hx hx'
      rw [hx, Pi.mul_apply, hx', mul_zero]
    exact (integral_congr_ae h3).trans (integral_zero _ _)
  rw [← h1, ← integral_indicator hAm]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hxA : x ∈ A
  · simp only [indicator_of_mem hxA]
  · simp only [indicator_of_notMem hxA, zero_mul]

omit [IsProbabilityMeasure P] in
/-- Sets of `G` can be shrunk to good points. -/
theorem exists_set_ae (hnull : ∀ N, MeasurableSet N → P N = 0 → MeasurableSet[G] N) {q : Ω → Prop}
    (hq : ∀ᵐ x ∂P, q x) {A : Set Ω} (hA : MeasurableSet[G] A) :
    ∃ A' ⊆ A, MeasurableSet[G] A' ∧ A' =ᵐ[P] A ∧ ∀ x ∈ A', q x := by
  set N := toMeasurable P {x | ¬ q x}
  have hN0 : P N = 0 := by rw [measure_toMeasurable]; exact ae_iff.1 hq
  refine ⟨A \ N, sdiff_subset, @MeasurableSet.diff _ G _ _ hA
    (hnull N (measurableSet_toMeasurable _ _) hN0), ?_, fun x hx => ?_⟩
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with x hx
    exact propext ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩
  · by_contra h
    exact hx.2 (subset_toMeasurable _ _ h)

/-- **The moment identities of an explicit version.** -/
theorem moments_of_char' (hle : G ≤ mΩ) (hle' : G' ≤ mΩ) (hGG : G ≤ G')
    (hnull : ∀ N, MeasurableSet N → P N = 0 → MeasurableSet[G] N) {Y : ℝ → Ω → ℂ}
    (hY : ∀ ξ, Integrable (Y ξ) P) {ms mt Vs Vt : Ω → ℝ}
    (hcs : ∀ ξ : ℝ, P[Y ξ | G] =ᵐ[P] fun x => charGaussian (ξ * ms x) (ξ ^ 2 * Vs x))
    (hct : ∀ ξ : ℝ, P[Y ξ | G'] =ᵐ[P] fun x => charGaussian (ξ * mt x) (ξ ^ 2 * Vt x))
    {Ps Pt D : Ω → ℝ} {B : ℝ} (hPs : Measurable[G] Ps)
    (hPt : Measurable Pt) (hD : Measurable D) (bs : ∀ x, |Ps x| ≤ B) (bt : ∀ x, |Pt x| ≤ B)
    (bD : ∀ x, |D x| ≤ B) (hm : ∀ᵐ x ∂P, mt x - ms x = Pt x - Ps x)
    (hV : ∀ᵐ x ∂P, Vs x - Vt x = D x) {A : Set Ω} (hA : MeasurableSet[G] A) :
    ∫ x in A, (Pt x - Ps x) ∂P = 0 ∧ ∫ x in A, (Pt x ^ 2 - Ps x ^ 2 - D x) ∂P = 0 := by
  have hPs' : Measurable Ps := hPs.mono hle le_rfl
  have hB : ∀ x, 0 ≤ B := fun x => (abs_nonneg _).trans (bs x)
  have hsub := aestronglyMeasurable_sub_of_charGaussian (m := G) (μ := P)
    (fun ζ => ⟨_, stronglyMeasurable_condExp, (hcs ζ).symm⟩)
  -- the two moments on a set of `G` where all four functions are bounded
  have two : ∀ A, MeasurableSet[G] A → ∀ K : ℝ,
      (∀ x ∈ A, |mt x| ≤ K ∧ |Vt x| ≤ K ∧ |ms x| ≤ K ∧ |Vs x| ≤ K) →
      ∫ x in A, mt x ∂P = ∫ x in A, ms x ∂P ∧
        ∫ x in A, (mt x ^ 2 + Vt x) ∂P = ∫ x in A, (ms x ^ 2 + Vs x) ∂P := by
    intro A hA K hb
    have hAm := hle A hA
    refine setIntegral_eq_of_charGaussian hAm hb
      (fun ξ => (stronglyMeasurable_condExp.aestronglyMeasurable.mono hle').congr (hct ξ))
      (fun ξ => (stronglyMeasurable_condExp.aestronglyMeasurable.mono hle).congr (hcs ξ))
      fun ξ => ?_
    rw [← setIntegral_congr_ae hAm ((hct ξ).mono fun x hx _ => hx),
      ← setIntegral_congr_ae hAm ((hcs ξ).mono fun x hx _ => hx),
      setIntegral_condExp hle' (hY ξ) (hGG A hA), setIntegral_condExp hle (hY ξ) hA]
  obtain ⟨g₁, hg₁, hge₁⟩ := hsub.1
  obtain ⟨g₂, hg₂, hge₂⟩ := hsub.2
  let L : ℕ → Set Ω := fun k => g₁ ⁻¹' Icc (-(k : ℝ)) k ∩ g₂ ⁻¹' Icc (-(k : ℝ)) k
  have hL : ∀ k, MeasurableSet[G] (L k) := fun k =>
    @MeasurableSet.inter _ G _ _ (hg₁.measurable measurableSet_Icc)
      (hg₂.measurable measurableSet_Icc)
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
  have glue : ∀ f : Ω → ℝ, Integrable f P → ∀ A, MeasurableSet[G] A →
      (∀ k, ∫ x in A ∩ L k, f x ∂P = 0) → ∫ x in A, f x ∂P = 0 := by
    intro f hf A hA hk
    have h1 := tendsto_setIntegral_of_monotone (μ := P) (f := f) (s := fun k => A ∩ L k)
      (fun k => (hle A hA).inter (hle _ (hL k)))
      (fun k l h => inter_subset_inter_right _ (hLmono h)) hf.integrableOn
    rw [← inter_iUnion, hLU, inter_univ] at h1
    simp only [hk] at h1
    exact (tendsto_nhds_unique h1 tendsto_const_nhds)
  -- shrinking to good points
  have hgood : ∀ᵐ x ∂P, mt x - ms x = Pt x - Ps x ∧ Vs x - Vt x = D x ∧ ms x = g₁ x ∧
      Vs x = g₂ x := by
    filter_upwards [hm, hV, hge₁, hge₂] with x h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
  have hloc : ∀ A, MeasurableSet[G] A → ∀ k : ℕ, ∃ A' ⊆ A ∩ L k,
      MeasurableSet[G] A' ∧ A' =ᵐ[P] (A ∩ L k : Set Ω) ∧
      (∀ x ∈ A', mt x - ms x = Pt x - Ps x ∧ Vs x - Vt x = D x ∧ ms x = g₁ x ∧
        Vs x = g₂ x) ∧ ∀ x ∈ A', |mt x| ≤ k + 2 * B ∧ |Vt x| ≤ k + 2 * B ∧
          |ms x| ≤ k + 2 * B ∧ |Vs x| ≤ k + 2 * B := by
    intro A hA k
    obtain ⟨A', h1, h2, h3, h4⟩ := exists_set_ae hnull hgood
      (@MeasurableSet.inter _ G _ _ hA (hL k))
    refine ⟨A', h1, h2, h3, h4, fun x hx => ?_⟩
    obtain ⟨e1, e2, e3, e4⟩ := h4 x hx
    have b1 : |ms x| ≤ k := by rw [e3]; exact abs_le.2 (h1 hx).2.1
    have b2 : |Vs x| ≤ k := by rw [e4]; exact abs_le.2 (h1 hx).2.2
    have a1 := abs_le.1 (bs x); have a2 := abs_le.1 (bt x); have a3 := abs_le.1 (bD x)
    have c1 := abs_le.1 b1; have c2 := abs_le.1 b2
    have hB0 := hB x
    refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩,
      b1.trans (by linarith), b2.trans (by linarith)⟩
  have hdi : Integrable (fun x => Pt x - Ps x) P :=
    integrable_bdd' (hPt.sub hPs') (B := B + B) fun x =>
      (abs_sub _ _).trans (add_le_add (bt x) (bs x))
  have key : ∀ A, MeasurableSet[G] A → ∫ x in A, (Pt x - Ps x) ∂P = 0 := by
    intro A hA
    refine glue _ hdi A hA fun k => ?_
    obtain ⟨A', -, h2, h3, h4, h5⟩ := hloc A hA k
    have h := (two A' h2 _ h5).1
    rw [← setIntegral_congr_set h3]
    have hA'm := hle _ h2
    have i1 : IntegrableOn (fun x => ms x) A' P := by
      refine Measure.integrableOn_of_bounded (measure_ne_top _ _)
        (hsub.1.mono hle) (M := k + 2 * B) ?_
      exact (ae_restrict_iff' hA'm).2 (Eventually.of_forall fun x hx => (h5 x hx).2.2.1)
    have e : ∀ x ∈ A', mt x = ms x + (Pt x - Ps x) := fun x hx => by
      linarith [(h4 x hx).1]
    rw [setIntegral_congr_fun hA'm e, integral_add i1 hdi.integrableOn] at h
    linarith
  refine ⟨key A hA, ?_⟩
  have hqi : Integrable (fun x => Pt x ^ 2 - Ps x ^ 2 - D x) P := by
    refine integrable_bdd' (((hPt.pow_const 2).sub (hPs'.pow_const 2)).sub hD)
      (B := B ^ 2 + B ^ 2 + B) fun x => ?_
    have h1 : |Pt x ^ 2| ≤ B ^ 2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (bt x) 2
    have h2 : |Ps x ^ 2| ≤ B ^ 2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (bs x) 2
    exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h1 h2)) (bD x))
  refine glue _ hqi A hA fun k => ?_
  obtain ⟨A', -, h2, h3, h4, h5⟩ := hloc A hA k
  have h := (two A' h2 _ h5).2
  rw [← setIntegral_congr_set h3]
  have hA'm := hle _ h2
  have hκ : AEStronglyMeasurable[G] (fun x => 2 * (ms x - Ps x)) P :=
    (hsub.1.sub hPs.stronglyMeasurable.aestronglyMeasurable).const_mul 2
  have hz := setIntegral_mul_eq_zero' hle hdi key hκ h2 (B := 2 * (k + 3 * B)) fun x hx => by
    rw [abs_mul, abs_two]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) two_pos.le
    linarith [(h5 x hx).2.2.1, bs x]
  have i1 : IntegrableOn (fun x => ms x ^ 2 + Vs x) A' P := by
    refine Measure.integrableOn_of_bounded (measure_ne_top _ _)
      (((hsub.1.mono hle).pow 2).add (hsub.2.mono hle)) (M := (k + 2 * B) ^ 2 + (k + 2 * B)) ?_
    refine (ae_restrict_iff' hA'm).2 (Eventually.of_forall fun x hx => ?_)
    rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans (add_le_add ?_ (h5 x hx).2.2.2)
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (h5 x hx).2.2.1 2
  have i2 : IntegrableOn (fun x => 2 * (ms x - Ps x) * (Pt x - Ps x)) A' P := by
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
  have e : ∀ x ∈ A', mt x ^ 2 + Vt x = (ms x ^ 2 + Vs x) +
      (2 * (ms x - Ps x) * (Pt x - Ps x) + (Pt x ^ 2 - Ps x ^ 2 - D x)) := fun x hx => by
    obtain ⟨e1, e2, -, -⟩ := h4 x hx
    have e1' : mt x = ms x + (Pt x - Ps x) := by linarith
    have e2' : Vt x = Vs x - D x := by linarith
    rw [e1', e2']; ring
  have h6 := integral_add i1 (i2.add hqi.integrableOn)
  have h7 := integral_add i2 hqi.integrableOn
  simp only [Pi.add_apply] at h6
  rw [setIntegral_congr_fun hA'm e, h6, h7, hz] at h
  linarith

end IGBlueprint.Lib.N22_1Chg
