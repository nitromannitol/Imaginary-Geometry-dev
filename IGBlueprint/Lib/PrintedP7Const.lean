import IGBlueprint.Lib.PrintedP7M0
import IGBlueprint.Lib.N22_1FinIdx
import IGBlueprint.Lib.N29_7TerminalLimit

/-!
On the whole plane the mean observed from the record and the mean that carries the bank
values agree, not only on tests of mass zero.  The two noise clauses are enough: a test of
mass one with small variance off the explored set makes both centred fields small.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib.N22_1Fin

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n}

/-- On the whole plane there is one fixed sequence of tests of mass one such that, almost
surely, some of them have arbitrarily small variance off the explored set. -/
theorem plane_small_tests (P : Measure Ω) (r : SurveyRun d m Ω) (hr : r.legal P) (hU : d.b.U = ⊤) :
    ∃ T : ℕ → Test d.b.U, (∀ j, mass (T j) = 1) ∧
      ∀ᵐ x ∂P.restrict r.positive, ∀ δ : ℝ, 0 < δ →
        ∃ j, greenCov (points (r.complement x)) (T j) (T j) < δ := by
  sorry

private theorem meas_eval {U : Window} (φ : Test U) : Measurable fun g : Fld U => g φ :=
  (measurable_pi_apply φ).comp (comap_measurable fun (g : Fld U) (ψ : Test U) => g ψ)

/-- Under a Green conditional kernel the variance of each test is known to the record. -/
private theorem var_known {Ω : Type} {G : MeasurableSpace Ω} [MeasurableSpace Ω]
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
private theorem pick {Ω : Type} {G : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω} (f : ℕ → Ω → ℝ)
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
      simp only [Q, mem_setOf_eq, mem_union, mem_iInter, mem_compl_iff]
    rw [h2]
    exact (h1 j).union (MeasurableSet.iInter fun i => (h1 i).compl)
  refine ⟨fun x => Nat.find (hQ x), fun j => ?_, ?_⟩
  · let _ := G
    have h2 : (fun x => Nat.find (hQ x)) ⁻¹' {j} = {x | Q x j} ∩ ⋂ i, ⋂ _ : i < j, {x | Q x i}ᶜ := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, Nat.find_eq_iff, mem_inter_iff, mem_setOf_eq,
        mem_iInter, mem_compl_iff]
    rw [h2]
    exact (hQm j).inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => (hQm i).compl)
  · filter_upwards [hs, hve] with x ⟨j, hj⟩ he
    rcases Nat.find_spec (hQ x) with h' | h'
    · rw [he]; exact h'
    · exact absurd (he j ▸ hj) (h' j)

/-- Characters of the centred field along tests chosen from the record. -/
private theorem char_bound {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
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

private theorem one_sub_cos_sub_le (a b : ℝ) :
    1 - Real.cos (a - b) ≤ 2 * (1 - Real.cos a) + 2 * (1 - Real.cos b) := by
  rw [Real.cos_sub]
  nlinarith [sq_nonneg (Real.cos a + Real.cos b - 2), sq_nonneg (Real.sin a + Real.sin b),
    Real.sin_sq_add_cos_sq a, Real.sin_sq_add_cos_sq b]

private theorem cis_re (a : ℝ) : (cis a).re = Real.cos a := by
  unfold cis
  exact Complex.exp_ofReal_mul_I_re a

/-- Two means which agree on tests of mass zero agree, when there are tests of mass one of
small variance. -/
theorem plane_constant_of_small (P : Measure Ω) (r : SurveyRun d m Ω) (hr : r.legal P)
    (M B : Ω → Fld d.b.U) (hM : r.marked P M) (hB : BankMean P r B)
    (h0 : ∀ᵐ x ∂P.restrict r.positive, ∀ φ : Test d.b.U, mass φ = 0 → M x φ = B x φ)
    (T : ℕ → Test d.b.U) (hT : ∀ j, mass (T j) = 1)
    (hs : ∀ᵐ x ∂P.restrict r.positive, ∀ δ : ℝ, 0 < δ →
      ∃ j, greenCov (points (r.complement x)) (T j) (T j) < δ) :
    ∀ᵐ x ∂P.restrict r.positive, M x = B x := by
  have : IsProbabilityMeasure P := hr.1.2.2.2.2.1
  set μ := P.restrict r.positive with hμ
  have hG : readSigma μ r.R ≤ ‹MeasurableSpace Ω› := IGBlueprint.Lib.N21_3.readSigma_le μ r.R
  have hMg : GreenGiven μ (readSigma μ r.R) r.field M (points ∘ r.complement) := hM.2.2.2.2.2.2.1
  have hNg := hB.noise
  have hBm : AEMeasurable B μ := hB.meas
  -- the constant, read on the first test
  set c : Ω → ℝ := fun x => M x (T 0) - B x (T 0) with hc
  have hall : ∀ᵐ x ∂μ, ∀ φ : Test d.b.U, M x φ - B x φ = mass φ * c x := by
    filter_upwards [h0] with x hx φ
    have h1 : mass (φ - mass φ • T 0) = 0 := by
      have hi : ∀ ψ : Test d.b.U, Integrable fun z => ψ z := fun ψ =>
        ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport
      have h3 : ∫ z, T 0 z = 1 := hT 0
      change ∫ z, (φ z - mass φ * T 0 z) = 0
      rw [integral_sub (hi φ) ((hi (T 0)).const_mul _), integral_const_mul, h3, mul_one]
      exact sub_self _
    have h2 := hx _ h1
    simp only [map_sub, map_smul, smul_eq_mul] at h2
    show M x φ - B x φ = mass φ * (M x (T 0) - B x (T 0))
    linarith
  have hcm : AEMeasurable c μ :=
    ((meas_eval (T 0)).comp_aemeasurable hMg.1).sub ((meas_eval (T 0)).comp_aemeasurable hBm)
  have hMG : ∀ φ : Test d.b.U, AEStronglyMeasurable[readSigma μ r.R] (fun x => M x φ) μ := by
    intro φ
    obtain ⟨hR, f, hf, hfe⟩ := hM.2.2.2.2.1
    refine ⟨fun x => f (hR.mk r.R x) φ, ?_, ?_⟩
    · have hm : Measurable[readSigma μ r.R] fun x => f (hR.mk r.R x) φ := fun S hS =>
        mem_readSigma.2 ⟨(meas_eval φ).comp (hf.comp hR.measurable_mk) hS,
          (fun y => f y φ) ⁻¹' S, (meas_eval φ).comp hf hS, hR.ae_eq_mk.mono fun x hx => by
            simp only [mem_preimage, hx]⟩
      let _ := readSigma μ r.R
      exact hm.stronglyMeasurable
    · filter_upwards [hfe, hR.ae_eq_mk] with x h1 h2
      rw [← h1, h2]
  have h0G : ∀ φ : Test d.b.U,
      AEStronglyMeasurable[readSigma μ r.R] (fun _ : Ω => (0 : Fld d.b.U) φ) μ :=
    fun φ => aestronglyMeasurable_const
  have hcos : ∀ t : ℝ, Integrable (fun x => 1 - Real.cos (t * c x)) μ := fun t => by
    refine (integrable_const (1 : ℝ)).sub (Integrable.of_bound
      (Real.continuous_cos.measurable.comp_aemeasurable (hcm.const_mul t)).aestronglyMeasurable 1
      (Eventually.of_forall fun x => ?_))
    simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one _
  have hz : ∀ t : ℝ, ∀ᵐ x ∂μ, Real.cos (t * c x) = 1 := fun t => by
    have hbound : ∀ δ : ℝ, 0 < δ →
        ∫ x, (1 - Real.cos (t * c x)) ∂μ ≤ 2 * t ^ 2 * μ.real univ * δ := fun δ hδ => by
      obtain ⟨ix, hix, hsmall⟩ := pick (fun j x => greenCov (points (r.complement x)) (T j) (T j))
        (fun j => var_known hMg (T j)) (hs.mono fun x hx => hx δ hδ)
      obtain ⟨m1, b1⟩ := char_bound hG hMg hMG T t δ hix hsmall
      obtain ⟨m2, b2⟩ := char_bound hG hNg h0G T t δ hix hsmall
      have hi : ∀ f : Ω → ℝ, AEStronglyMeasurable (fun x => cis (f x)) μ →
          Integrable (fun x => 1 - (cis (f x)).re) μ := fun f hf =>
        (integrable_const (1 : ℝ)).sub
          (Integrable.of_bound hf 1 (Eventually.of_forall fun x => (norm_cis1 _).le)).re
      have h3 := integral_mono_ae (hcos t) (((hi _ m1).const_mul 2).add ((hi _ m2).const_mul 2)) <| by
        filter_upwards [hall] with x hx
        have h4 := hx (T (ix x))
        rw [hT, one_mul] at h4
        have h5 := one_sub_cos_sub_le
          (t * ((r.field x - B x) (T (ix x)) - (0 : Fld d.b.U) (T (ix x))))
          (t * (r.field x (T (ix x)) - M x (T (ix x))))
        have h6 : t * ((r.field x - B x) (T (ix x)) - (0 : Fld d.b.U) (T (ix x)))
            - t * (r.field x (T (ix x)) - M x (T (ix x))) = t * c x := by
          rw [← h4, ContinuousLinearMap.sub_apply, ContinuousLinearMap.zero_apply]
          ring
        rw [h6] at h5
        simp only [Pi.add_apply, cis_re]
        linarith
      rw [integral_add' ((hi _ m1).const_mul 2) ((hi _ m2).const_mul 2), integral_const_mul,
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
  have hc0 : ∀ᵐ x ∂μ, c x = 0 := by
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
  filter_upwards [hall, hc0] with x hx h
  refine ContinuousLinearMap.ext fun φ => ?_
  have := hx φ
  rw [h, mul_zero] at this
  exact sub_eq_zero.1 this

/-- The additive constant vanishes on the whole plane. -/
theorem plane_constant_zero (P : Measure Ω) (r : SurveyRun d m Ω) (hr : r.legal P) (hU : d.b.U = ⊤)
    (M B : Ω → Fld d.b.U) (hM : r.marked P M) (hB : BankMean P r B)
    (h0 : ∀ᵐ x ∂P.restrict r.positive, ∀ φ : Test d.b.U, mass φ = 0 → M x φ = B x φ) :
    ∀ᵐ x ∂P.restrict r.positive, M x = B x := by
  obtain ⟨T, hT, hs⟩ := plane_small_tests P r hr hU
  exact plane_constant_of_small P r hr M B hM hB h0 T hT hs

end IGBlueprint.PrintedIV
