import IGBlueprint.Lib.N22_1FinIdx
import IGBlueprint.Lib.N29_7TerminalLimit

/-!
# Tests of small variance determine a constant

Two Green conditional kernels given one record are given, together with tests along which
the two centred fields differ by the same number.  If the record can find tests of small
variance for both kernels, that number vanishes.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib.N22_1Fin

theorem measurable_fld_eval {U : Window} (φ : Test U) : Measurable fun g : Fld U => g φ :=
  (measurable_pi_apply φ).comp (comap_measurable fun (g : Fld U) (ψ : Test U) => g ψ)

/-- Under a Green conditional kernel the variance of each test is known to the record. -/
theorem var_known {Ω : Type} {G : MeasurableSpace Ω} [MeasurableSpace Ω]
    {P : Measure Ω} {U : Window}
    {h M : Ω → Fld U} {A : Ω → Set ℂ} (hg : GreenGiven P G h M A) (φ : Test U) :
    AEStronglyMeasurable[G] (fun x => greenCov (A x) φ φ) P := by
  refine ⟨fun x => -2 * Real.log ‖(P[fun ω => cis (h ω φ) | G]) x‖, ?_, ?_⟩
  · have key : ∀ g : Ω → ℂ, StronglyMeasurable[G] g →
        StronglyMeasurable[G] fun x => -2 * Real.log ‖g x‖ := fun g hg' => by
      let _ := G
      exact ((Real.measurable_log.comp hg'.measurable.norm).const_mul _).stronglyMeasurable
    exact key _ stronglyMeasurable_condExp
  · filter_upwards [hg.2.2 φ] with x hx
    rw [hx, norm_charGaussian, Real.log_exp]
    ring

/-- The first index of small variance is chosen from the record. -/
theorem pick_small_test {Ω : Type} {G : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω} (f : ℕ → Ω → ℝ)
    (hf : ∀ j, AEStronglyMeasurable[G] (f j) P) {δ : ℝ} (hs : ∀ᵐ x ∂P, ∃ j, f j x < δ) :
    ∃ ix : Ω → ℕ, (∀ j, MeasurableSet[G] (ix ⁻¹' {j})) ∧ ∀ᵐ x ∂P, f (ix x) x < δ := by
  let v : ℕ → Ω → ℝ := fun j => (hf j).mk _
  have hvm : ∀ j, Measurable[G] (v j) := fun j => (hf j).stronglyMeasurable_mk.measurable
  have hve : ∀ᵐ x ∂P, ∀ j, f j x = v j x := ae_all_iff.2 fun j => (hf j).ae_eq_mk
  let Q : Ω → ℕ → Prop := fun x j => v j x < δ ∨ ∀ i, ¬ v i x < δ
  have hQ : ∀ x, ∃ j, Q x j := fun x => by
    by_cases h' : ∃ i, v i x < δ
    · obtain ⟨i, hi⟩ := h'
      exact ⟨i, Or.inl hi⟩
    · exact ⟨0, Or.inr fun i hi => h' ⟨i, hi⟩⟩
  classical
  have hQm : ∀ j, MeasurableSet[G] {x | Q x j} := fun j => by
    let _ := G
    have h1 : ∀ i, MeasurableSet {x | v i x < δ} := fun i =>
      measurableSet_lt (hvm i) measurable_const
    have h2 : {x | Q x j} = {x | v j x < δ} ∪ ⋂ i, {x | v i x < δ}ᶜ := by
      ext x
      simp only [Q, mem_ofPred_eq, mem_union, mem_iInter, mem_compl_iff]
    rw [h2]
    exact (h1 j).union (MeasurableSet.iInter fun i => (h1 i).compl)
  refine ⟨fun x => Nat.find (hQ x), fun j => ?_, ?_⟩
  · let _ := G
    have h2 : (fun x => Nat.find (hQ x)) ⁻¹' {j} = {x | Q x j} ∩ ⋂ i, ⋂ _ : i < j, {x | Q x i}ᶜ := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, Nat.find_eq_iff, mem_inter_iff, mem_ofPred_eq,
        mem_iInter, mem_compl_iff]
    rw [h2]
    exact (hQm j).inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => (hQm i).compl)
  · filter_upwards [hs, hve] with x ⟨j, hj⟩ he
    rcases Nat.find_spec (hQ x) with h' | h'
    · rw [he]; exact h'
    · exact absurd (he j ▸ hj) (h' j)

/-- Characters of the centred field along tests chosen from the record. -/
theorem char_bound {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {U : Window} (hG : G ≤ mΩ) {h M : Ω → Fld U}
    {A : Ω → Set ℂ} (hg : GreenGiven P G h M A)
    (hMG : ∀ φ : Test U, AEStronglyMeasurable[G] (fun x => M x φ) P) (T : ℕ → Test U) (t δ : ℝ) {ix : Ω → ℕ}
    (hix : ∀ j, MeasurableSet[G] (ix ⁻¹' {j}))
    (hsmall : ∀ᵐ x ∂P, greenCov (A x) (T (ix x)) (T (ix x)) < δ) :
    AEStronglyMeasurable (fun x => cis (t * (h x (T (ix x)) - M x (T (ix x))))) P ∧
      ∫ x, (1 - (cis (t * (h x (T (ix x)) - M x (T (ix x))))).re) ∂P ≤
        t ^ 2 * δ / 2 * P.real univ := by
  have hix' : ∀ j, MeasurableSet (ix ⁻¹' {j}) := fun j => hG _ (hix j)
  -- a character with a Gaussian conditional mean is integrable
  have hci : ∀ (s : ℝ) (φ : Test U), AEStronglyMeasurable (fun x => cis (s * h x φ)) P := by
    intro s φ
    rcases eq_or_ne P 0 with hP | hP
    · rw [hP]
      exact aestronglyMeasurable_zero_measure _
    have hcis : (fun x => cis (s * h x φ)) = fun x => cis (h x (s • φ)) :=
      funext fun x => by rw [map_smul, smul_eq_mul]
    rw [hcis]
    by_contra hn
    have h0 : P[fun x => cis (h x (s • φ)) | G] = 0 :=
      condExp_of_not_integrable fun hi => hn hi.aestronglyMeasurable
    have h1 : ∀ᵐ x ∂P, False := by
      filter_upwards [hg.2.2 (s • φ)] with x hx
      rw [h0] at hx
      exact Complex.exp_ne_zero _ hx.symm
    have := ae_neBot.2 hP
    exact h1.exists.elim fun _ hf => hf
  have hsplit : ∀ (φ : Test U) x,
      cis (t * (h x φ - M x φ)) = cis (-(t * M x φ)) * cis (t * h x φ) := fun φ x => by
    rw [mul_sub, cis_sub']
  have hXm : ∀ j, AEStronglyMeasurable (fun x => cis (t * (h x (T j) - M x (T j)))) P := fun j => by
    simp only [hsplit]
    exact (continuous_cis'.comp_aestronglyMeasurable
      (((hMG (T j)).mono hG).const_mul t).neg).mul (hci t (T j))
  have hYm : AEStronglyMeasurable (fun x => cis (t * (h x (T (ix x)) - M x (T (ix x))))) P := by
    have h2 : P = P.restrict (⋃ j, ix ⁻¹' {j}) := by
      have : (⋃ j, ix ⁻¹' {j}) = univ := eq_univ_of_forall fun x => mem_iUnion.2 ⟨ix x, rfl⟩
      rw [this, Measure.restrict_univ]
    rw [h2]
    refine AEStronglyMeasurable.iUnion fun j => ((hXm j).mono_measure Measure.restrict_le_self).congr ?_
    filter_upwards [ae_restrict_mem (hix' j)] with x hx
    rw [show ix x = j from hx]
  refine ⟨hYm, ?_⟩
  have hbdd : ∀ f : Ω → ℝ, AEStronglyMeasurable (fun x => cis (f x)) P →
      Integrable (fun x => cis (f x)) P := fun f hf =>
    Integrable.of_bound hf 1 (Eventually.of_forall fun x => (norm_cis1 _).le)
  have hint : Integrable (fun x => 1 - (cis (t * (h x (T (ix x)) - M x (T (ix x))))).re) P :=
    (integrable_const (1 : ℝ)).sub (hbdd _ hYm).re
  -- on each piece the character has the Gaussian mean
  have piece : ∀ j, ∫ x in ix ⁻¹' {j}, (1 - (cis (t * (h x (T (ix x)) - M x (T (ix x))))).re) ∂P
      ≤ ∫ x in ix ⁻¹' {j}, t ^ 2 * δ / 2 ∂P := fun j => by
    set φ := T j with hφ
    have h1 : P[fun x => cis (t * h x φ) | G] =ᵐ[P]
        fun x => charGaussian (t * M x φ) (t ^ 2 * greenCov (A x) φ φ) := by
      have hcis : (fun x => cis (t * h x φ)) = fun x => cis (h x (t • φ)) :=
        funext fun x => by rw [map_smul, smul_eq_mul]
      rw [hcis]
      refine (hg.2.2 (t • φ)).trans (Eventually.of_forall fun x => ?_)
      have e2 : M x (t • φ) = t * M x φ := by rw [map_smul, smul_eq_mul]
      have e3 : greenCov (A x) (t • φ : Test U) (t • φ : Test U) = t ^ 2 * greenCov (A x) φ φ :=
        IGBlueprint.Lib.N29_7.Limit.zeroGFFTestCov_smul_any _ _ _
      show charGaussian _ _ = charGaussian _ _
      rw [e2, e3]
    set u : Ω → ℂ := fun x => cis (-(t * M x φ)) with hu_def
    have hu : AEStronglyMeasurable[G] u P :=
      continuous_cis'.comp_aestronglyMeasurable (((hMG φ).const_mul t).neg)
    have hc : Integrable (fun x => cis (t * h x φ)) P := hbdd _ (hci t φ)
    have hprod : Integrable (fun x => u x * cis (t * h x φ)) P := by
      refine Integrable.of_bound ((hu.mono hG).mul hc.1) 1 (Eventually.of_forall fun x => ?_)
      rw [norm_mul, hu_def, norm_cis1, norm_cis1, mul_one]
    have hpull : P[fun x => u x * cis (t * h x φ) | G] =ᵐ[P]
        fun x => u x * (P[fun x => cis (t * h x φ) | G]) x :=
      condExp_bilin_of_aestronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) hu hprod hc
    have hch : ∫ x in ix ⁻¹' {j}, cis (t * (h x φ - M x φ)) ∂P
        = ∫ x in ix ⁻¹' {j}, ((Real.exp (-(t ^ 2 * greenCov (A x) φ φ / 2)) : ℝ) : ℂ) ∂P := by
      calc ∫ x in ix ⁻¹' {j}, cis (t * (h x φ - M x φ)) ∂P
          = ∫ x in ix ⁻¹' {j}, u x * cis (t * h x φ) ∂P :=
            integral_congr_ae (Eventually.of_forall fun x => hsplit φ x)
        _ = ∫ x in ix ⁻¹' {j}, (P[fun x => u x * cis (t * h x φ) | G]) x ∂P :=
            (setIntegral_condExp hG hprod (hix j)).symm
        _ = ∫ x in ix ⁻¹' {j}, ((Real.exp (-(t ^ 2 * greenCov (A x) φ φ / 2)) : ℝ) : ℂ) ∂P := by
            refine integral_congr_ae (ae_restrict_of_ae ?_)
            filter_upwards [hpull, h1] with x e1 e2
            rw [e1, e2, hu_def]
            unfold cis charGaussian
            rw [← Complex.exp_add, Complex.ofReal_exp]
            congr 1
            push_cast
            ring
    have hiX : Integrable (fun x => cis (t * (h x φ - M x φ))) P := hbdd _ (hXm j)
    have hie : Integrable (fun x => Real.exp (-(t ^ 2 * greenCov (A x) φ φ / 2))) P := by
      refine (integrable_condExp (μ := P) (m := G) (f := fun x => cis (t * h x φ))).norm.congr ?_
      filter_upwards [h1] with x hx
      rw [hx, norm_charGaussian]
    have h4 : ∫ x in ix ⁻¹' {j}, (1 - (cis (t * (h x (T (ix x)) - M x (T (ix x))))).re) ∂P
        = ∫ x in ix ⁻¹' {j}, (1 - Real.exp (-(t ^ 2 * greenCov (A x) φ φ / 2))) ∂P := by
      have h5 : ∫ x in ix ⁻¹' {j}, (1 - (cis (t * (h x (T (ix x)) - M x (T (ix x))))).re) ∂P
          = ∫ x in ix ⁻¹' {j}, (1 - (cis (t * (h x φ - M x φ))).re) ∂P := by
        refine setIntegral_congr_fun (hix' j) fun x hx => ?_
        simp only [show ix x = j from hx, hφ]
      have h6 : ∫ x in ix ⁻¹' {j}, (cis (t * (h x φ - M x φ))).re ∂P
          = ∫ x in ix ⁻¹' {j}, Real.exp (-(t ^ 2 * greenCov (A x) φ φ / 2)) ∂P := by
        have h7 : ∫ x in ix ⁻¹' {j}, (cis (t * (h x φ - M x φ))).re ∂P
            = (∫ x in ix ⁻¹' {j}, cis (t * (h x φ - M x φ)) ∂P).re :=
          integral_re hiX.integrableOn
        rw [h7, hch, integral_complex_ofReal, Complex.ofReal_re]
      have hre : Integrable (fun x => (cis (t * (h x φ - M x φ))).re) P := hiX.re
      rw [h5, integral_sub (integrable_const _).integrableOn hre.integrableOn,
        integral_sub (integrable_const _).integrableOn hie.integrableOn, h6]
    rw [h4]
    refine setIntegral_mono_on_ae ((integrable_const _).sub hie).integrableOn
      (integrable_const _).integrableOn (hix' j) ?_
    filter_upwards [hsmall] with x hx hxj
    rw [show ix x = j from hxj] at hx
    have h6 := Real.add_one_le_exp (-(t ^ 2 * greenCov (A x) φ φ / 2))
    have h7 : t ^ 2 * greenCov (A x) φ φ ≤ t ^ 2 * δ := mul_le_mul_of_nonneg_left hx.le (sq_nonneg t)
    linarith
  have hsum : ∀ f : Ω → ℝ, Integrable f P →
      HasSum (fun j => ∫ x in ix ⁻¹' {j}, f x ∂P) (∫ x, f x ∂P) := by
    intro f hf
    have hun : (⋃ j, ix ⁻¹' {j}) = univ := eq_univ_of_forall fun x => mem_iUnion.2 ⟨ix x, rfl⟩
    have h2 := hasSum_integral_iUnion (μ := P) (f := f) hix'
      (fun i j hij => Disjoint.preimage _ (disjoint_singleton.2 hij))
      (by rw [hun]; exact hf.integrableOn)
    rwa [hun, setIntegral_univ] at h2
  refine (hasSum_le piece (hsum _ hint) (hsum _ (integrable_const _))).trans_eq ?_
  rw [integral_const, smul_eq_mul, mul_comm]

theorem one_sub_cos_sub_le (a b : ℝ) :
    1 - Real.cos (a - b) ≤ 2 * (1 - Real.cos a) + 2 * (1 - Real.cos b) := by
  rw [Real.cos_sub]
  nlinarith [sq_nonneg (Real.cos a + Real.cos b - 2), sq_nonneg (Real.sin a + Real.sin b),
    Real.sin_sq_add_cos_sq a, Real.sin_sq_add_cos_sq b]

theorem cis_re (a : ℝ) : (cis a).re = Real.cos a := by
  unfold cis
  exact Complex.exp_ofReal_mul_I_re a

/-- A Green conditional kernel stays one on an event known to the record. -/
theorem greenGiven_restrict {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {U : Window} (hG : G ≤ mΩ) {h M : Ω → Fld U}
    {A : Ω → Set ℂ} (hg : GreenGiven P G h M A) {E : Set Ω} (hE : MeasurableSet[G] E) :
    GreenGiven (P.restrict E) G h M A := by
  refine ⟨hg.1.mono_measure Measure.restrict_le_self, fun B hB => ?_, fun φ => ?_⟩
  · obtain ⟨C, hC, h1⟩ := hg.2.1 B hB
    exact ⟨C, hC, ae_restrict_of_ae h1⟩
  · rcases eq_or_ne P 0 with hP | hP
    · have h0 : P.restrict E = 0 := by rw [hP, Measure.restrict_zero]
      rw [h0, ae_zero]
      exact eventually_bot
    have hi : Integrable (fun x => cis (h x φ)) P := by
      by_contra hn
      have h0 : P[fun x => cis (h x φ) | G] = 0 := condExp_of_not_integrable hn
      have h1 : ∀ᵐ x ∂P, False := by
        filter_upwards [hg.2.2 φ] with x hx
        rw [h0] at hx
        exact Complex.exp_ne_zero _ hx.symm
      have := ae_neBot.2 hP
      exact h1.exists.elim fun _ hf => hf
    exact (condExp_restrict_ae_eq_restrict hG hE hi).trans (ae_restrict_of_ae (hg.2.2 φ))

/-- **Tests of small variance determine a constant.**  On an event `E` known to the record, a
number which is the difference of the two centred fields on each test vanishes when some tests
have arbitrarily small variance for both kernels. -/
theorem constant_zero_of_small_tests {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {U : Window} (hG : G ≤ mΩ)
    {h₁ M₁ h₂ M₂ : Ω → Fld U} {A₁ A₂ : Ω → Set ℂ}
    (hg₁ : GreenGiven P G h₁ M₁ A₁) (hg₂ : GreenGiven P G h₂ M₂ A₂)
    (hm₁ : ∀ φ : Test U, AEStronglyMeasurable[G] (fun x => M₁ x φ) P)
    (hm₂ : ∀ φ : Test U, AEStronglyMeasurable[G] (fun x => M₂ x φ) P)
    {E : Set Ω} (hE : MeasurableSet[G] E) (T : ℕ → Test U)
    (hs : ∀ᵐ x ∂P, x ∈ E → ∀ δ : ℝ, 0 < δ →
      ∃ j, greenCov (A₁ x) (T j) (T j) < δ ∧ greenCov (A₂ x) (T j) (T j) < δ)
    (c : Ω → ℝ) (hc : AEMeasurable c P)
    (heq : ∀ᵐ x ∂P, x ∈ E → ∀ j, (h₂ x (T j) - M₂ x (T j)) - (h₁ x (T j) - M₁ x (T j)) = c x) :
    ∀ᵐ x ∂P, x ∈ E → c x = 0 := by
  rw [← ae_restrict_iff' (hG _ hE)]
  replace hs := (ae_restrict_iff' (hG _ hE)).2 hs
  replace heq := (ae_restrict_iff' (hG _ hE)).2 heq
  have k₁ := greenGiven_restrict hG hg₁ hE
  have k₂ := greenGiven_restrict hG hg₂ hE
  have n₁ : ∀ φ : Test U, AEStronglyMeasurable[G] (fun x => M₁ x φ) (P.restrict E) := fun φ => by
    obtain ⟨g, hg, he⟩ := hm₁ φ
    exact ⟨g, hg, ae_restrict_of_ae he⟩
  have n₂ : ∀ φ : Test U, AEStronglyMeasurable[G] (fun x => M₂ x φ) (P.restrict E) := fun φ => by
    obtain ⟨g, hg, he⟩ := hm₂ φ
    exact ⟨g, hg, ae_restrict_of_ae he⟩
  replace hc : AEMeasurable c (P.restrict E) := hc.mono_measure Measure.restrict_le_self
  set μ := P.restrict E with hμ
  have hcos : ∀ t : ℝ, Integrable (fun x => 1 - Real.cos (t * c x)) μ := fun t => by
    refine (integrable_const (1 : ℝ)).sub (Integrable.of_bound
      (Real.continuous_cos.measurable.comp_aemeasurable (hc.const_mul t)).aestronglyMeasurable 1
      (Eventually.of_forall fun x => ?_))
    simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one _
  have hz : ∀ t : ℝ, ∀ᵐ x ∂μ, Real.cos (t * c x) = 1 := fun t => by
    have hbound : ∀ δ : ℝ, 0 < δ →
        ∫ x, (1 - Real.cos (t * c x)) ∂μ ≤ 2 * t ^ 2 * μ.real univ * δ := fun δ hδ => by
      have hsm : ∀ᵐ x ∂μ,
          ∃ j, max (greenCov (A₁ x) (T j) (T j)) (greenCov (A₂ x) (T j) (T j)) < δ :=
        hs.mono fun x hx => (hx δ hδ).imp fun j hj => max_lt hj.1 hj.2
      obtain ⟨ix, hix, hsmall⟩ := pick_small_test
        (fun j x => max (greenCov (A₁ x) (T j) (T j)) (greenCov (A₂ x) (T j) (T j)))
        (fun j => by
          obtain ⟨g₁, sm₁, e₁⟩ := var_known k₁ (T j)
          obtain ⟨g₂, sm₂, e₂⟩ := var_known k₂ (T j)
          refine ⟨fun x => max (g₁ x) (g₂ x), ?_, ?_⟩
          · let _ := G
            exact sm₁.sup sm₂
          · filter_upwards [e₁, e₂] with x h1 h2
            rw [h1, h2]) hsm
      obtain ⟨m1, b1⟩ := char_bound hG k₁ n₁ T t δ hix
        (hsmall.mono fun x hx => (le_max_left _ _).trans_lt hx)
      obtain ⟨m2, b2⟩ := char_bound hG k₂ n₂ T t δ hix
        (hsmall.mono fun x hx => (le_max_right _ _).trans_lt hx)
      have hi : ∀ f : Ω → ℝ, AEStronglyMeasurable (fun x => cis (f x)) μ →
          Integrable (fun x => 1 - (cis (f x)).re) μ := fun f hf =>
        (integrable_const (1 : ℝ)).sub
          (Integrable.of_bound hf 1 (Eventually.of_forall fun x => (norm_cis1 _).le)).re
      have h3 := integral_mono_ae (hcos t) (((hi _ m2).const_mul 2).add ((hi _ m1).const_mul 2)) <| by
        filter_upwards [heq] with x hx
        have h5 := one_sub_cos_sub_le (t * (h₂ x (T (ix x)) - M₂ x (T (ix x))))
          (t * (h₁ x (T (ix x)) - M₁ x (T (ix x))))
        rw [← mul_sub, hx (ix x)] at h5
        simp only [Pi.add_apply, cis_re]
        exact h5
      rw [integral_add' ((hi _ m2).const_mul 2) ((hi _ m1).const_mul 2), integral_const_mul,
        integral_const_mul] at h3
      linarith
    have hnn : 0 ≤ fun x => 1 - Real.cos (t * c x) := fun x => sub_nonneg.2 (Real.cos_le_one _)
    have hle : ∫ x, (1 - Real.cos (t * c x)) ∂μ ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      set K := 2 * t ^ 2 * μ.real univ with hK
      have hK0 : 0 ≤ K := mul_nonneg (mul_nonneg zero_le_two (sq_nonneg t)) measureReal_nonneg
      refine (hbound (ε / (K + 1)) (by positivity)).trans ?_
      rw [zero_add, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    have h0' := (integral_eq_zero_iff_of_nonneg hnn (hcos t)).1
      (le_antisymm hle (integral_nonneg hnn))
    filter_upwards [h0'] with x hx
    simp only [Pi.zero_apply] at hx
    linarith
  have h1 : ∀ᵐ x ∂μ, ∀ N : ℕ, Real.cos ((1 / (N + 1 : ℝ)) * c x) = 1 := ae_all_iff.2 fun N => hz _
  filter_upwards [h1] with x hx
  obtain ⟨N, hN⟩ := exists_nat_gt |c x|
  have hpos : (0 : ℝ) < N + 1 := by positivity
  have h2 : |(1 / (N + 1 : ℝ)) * c x| < 2 * Real.pi := by
    rw [abs_mul, abs_of_pos (one_div_pos.2 hpos), one_div_mul_eq_div]
    have h3 : |c x| / (N + 1) < 1 := by
      rw [div_lt_one hpos]
      linarith
    linarith [Real.pi_gt_three]
  obtain ⟨h3, h4⟩ := abs_lt.1 h2
  exact (mul_eq_zero.1 ((Real.cos_eq_one_iff_of_lt_of_lt h3 h4).1 (hx N))).resolve_left
    (one_div_pos.2 hpos).ne'

end IGBlueprint.PrintedIV
