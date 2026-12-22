import IGBlueprint.Lib.N10_7Defs

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Classical

/-! # Measurable coupling of a conditional law with a fixed law (node 10.7). -/

namespace IGBlueprint.Lib.N10_7

open IGBlueprint IGBlueprint.Lib

variable {P : Type} [MeasurableSpace P]

/-- A kernel `d` and a fixed law `e` have a jointly measurable near-identity coupling. -/
theorem exists_glue (d : Kernel P Curve) [IsMarkovKernel d] (e : Measure Curve)
    [IsProbabilityMeasure e] :
    ∃ (K : Kernel (P × Curve) Curve) (β : P → ℝ≥0∞), IsMarkovKernel K ∧ Measurable β ∧
      (∀ p A, MeasurableSet A → ∫⁻ s, K (p,s) A ∂d p = e A) ∧
      (∀ p (F : Curve → Curve → ℝ≥0∞), Measurable (Function.uncurry F) →
        (∀ s s', F s s' ≤ 1) → (∀ᵐ s ∂e, F s s = 0) →
        ∫⁻ s, ∫⁻ s', F s s' ∂K (p,s) ∂d p ≤ β p) ∧
      (∀ p (ε : ℝ≥0∞), (∀ A, MeasurableSet A → d p A ≤ e A + ε) → β p ≤ ε) := by
  set η : Kernel P Curve := d + Kernel.const P e with hη
  set f : P → Curve → ℝ≥0∞ := Kernel.rnDeriv d η with hf
  set g : P → Curve → ℝ≥0∞ := Kernel.rnDeriv (Kernel.const P e) η with hg
  have hfm : Measurable (Function.uncurry f) := Kernel.measurable_rnDeriv _ _
  have hgm : Measurable (Function.uncurry g) := Kernel.measurable_rnDeriv _ _
  have hfm' : ∀ p, Measurable (f p) := fun p => hfm.comp measurable_prodMk_left
  have hgm' : ∀ p, Measurable (g p) := fun p => hgm.comp measurable_prodMk_left
  set m : P → Curve → ℝ≥0∞ := fun p s => min (f p s) (g p s) with hm
  have hmm : Measurable (Function.uncurry m) := hfm.min hgm
  have hmm' : ∀ p, Measurable (m p) := fun p => (hfm' p).min (hgm' p)
  have hdη : ∀ p, (η p).withDensity (f p) = d p := by
    intro p
    have h : d p ≪ η p := by
      rw [hη, Kernel.add_apply]
      exact Measure.AbsolutelyContinuous.rfl.add_right _
    rw [← Kernel.withDensity_apply _ hfm]
    exact Kernel.withDensity_rnDeriv_eq h
  have heη : ∀ p, (η p).withDensity (g p) = e := by
    intro p
    have h : Kernel.const P e p ≪ η p := by
      rw [hη, Kernel.add_apply, add_comm]
      exact Measure.AbsolutelyContinuous.rfl.add_right _
    rw [← Kernel.withDensity_apply _ hgm]
    exact (Kernel.withDensity_rnDeriv_eq h).trans (Kernel.const_apply _ _)
  have hint : ∀ p (φ : Curve → ℝ≥0∞), Measurable φ →
      ∫⁻ s, φ s ∂d p = ∫⁻ s, f p s * φ s ∂η p := by
    intro p φ hφ
    rw [← hdη p, lintegral_withDensity_eq_lintegral_mul _ (hfm' p) hφ]
    rfl
  have hinte : ∀ p (φ : Curve → ℝ≥0∞), Measurable φ →
      ∫⁻ s, φ s ∂e = ∫⁻ s, g p s * φ s ∂η p := by
    intro p φ hφ
    conv_lhs => rw [← heη p]
    rw [lintegral_withDensity_eq_lintegral_mul _ (hgm' p) hφ]
    rfl
  set r : P → Measure Curve := fun p => (η p).withDensity fun s => g p s - m p s with hr
  set β : P → ℝ≥0∞ := fun p => r p univ with hβ
  have hrA : ∀ A, MeasurableSet A → Measurable fun p => r p A := by
    intro A hA
    have h : (fun p => r p A) = fun p => ∫⁻ s, A.indicator (fun s => g p s - m p s) s ∂η p := by
      funext p
      rw [hr, withDensity_apply _ hA, lintegral_indicator hA]
    rw [h]
    refine Measurable.lintegral_kernel_prod_right
      (f := fun p s => A.indicator (fun s => g p s - m p s) s) ?_
    exact Measurable.indicator (hgm.sub hmm) (measurable_snd hA)
  have hβm : Measurable β := hrA univ MeasurableSet.univ
  have hf1 : ∀ p, ∫⁻ s, f p s ∂η p = 1 := fun p => by
    have := hint p (fun _ => 1) measurable_const
    simpa using this.symm
  have hg1 : ∀ p, ∫⁻ s, g p s ∂η p = 1 := fun p => by
    have := hinte p (fun _ => 1) measurable_const
    simpa using this.symm
  have hre : ∀ p, r p ≤ e := fun p => by
    conv_rhs => rw [← heη p]
    exact withDensity_mono (Eventually.of_forall fun s => tsub_le_self)
  have hβ1 : ∀ p, β p ≠ ⊤ := fun p =>
    ne_top_of_le_ne_top (measure_ne_top e univ) (hre p univ)
  set α : P → Curve → ℝ≥0∞ := fun p s => m p s / f p s with hα
  have hαm : Measurable (Function.uncurry α) := hmm.div hfm
  have hα1 : ∀ p s, α p s ≤ 1 := fun p s => ENNReal.div_le_of_le_mul (by
    rw [one_mul]; exact min_le_left _ _)
  have hftop : ∀ p, ∀ᵐ s ∂η p, f p s ≠ ⊤ := fun p =>
    (ae_lt_top (hfm' p) (by rw [hf1]; exact ENNReal.one_ne_top)).mono fun _ h => h.ne
  have hfα : ∀ p, ∀ᵐ s ∂η p, f p s * α p s = m p s := fun p =>
    (hftop p).mono fun s hs => by
      rcases eq_or_ne (f p s) 0 with h | h
      · simp [hm, h]
      · exact ENNReal.mul_div_cancel h hs
  have hfα' : ∀ p, ∀ᵐ s ∂η p, f p s * (1 - α p s) = f p s - m p s := fun p =>
    ((hftop p).and (hfα p)).mono fun s hs => by
      rw [ENNReal.mul_sub (fun _ _ => hs.1), mul_one, hs.2]
  have hmtop : ∀ p, ∫⁻ s, m p s ∂η p ≠ ⊤ := fun p =>
    ne_top_of_le_ne_top (by rw [hf1]; exact ENNReal.one_ne_top)
      (lintegral_mono fun s => min_le_left _ _)
  have hβsum : ∀ p, β p = 1 - ∫⁻ s, m p s ∂η p := by
    intro p
    show r p univ = _
    rw [hr, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_sub (hmm' p) (hmtop p) (Eventually.of_forall fun s => min_le_right _ _), hg1]
  have hβf : ∀ p, ∫⁻ s, (f p s - m p s) ∂η p = β p := by
    intro p
    rw [lintegral_sub (hmm' p) (hmtop p) (Eventually.of_forall fun s => min_le_left _ _), hf1,
      hβsum]
  have h1α : ∀ p, ∫⁻ s, (1 - α p s) ∂d p = β p := by
    intro p
    rw [hint p (fun s => 1 - α p s) (measurable_const.sub (hαm.comp measurable_prodMk_left)),
      lintegral_congr_ae (hfα' p), hβf]
  -- the glued kernel
  set Q : P × Curve → Measure Curve := fun x => if β x.1 = 0 then Measure.dirac x.2 else
    α x.1 x.2 • Measure.dirac x.2 + (1 - α x.1 x.2) • (β x.1)⁻¹ • r x.1 with hQ
  have hQm : Measurable Q := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    have h : (fun x => Q x A) = fun x => if β x.1 = 0 then A.indicator 1 x.2 else
        α x.1 x.2 * A.indicator 1 x.2 + (1 - α x.1 x.2) * ((β x.1)⁻¹ * r x.1 A) := by
      funext x
      simp only [hQ]
      split_ifs
      · exact Measure.dirac_apply' _ hA
      · rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, Measure.smul_apply,
          Measure.dirac_apply' _ hA]
        rfl
    rw [h]
    have hi : Measurable fun x : P × Curve => A.indicator (1 : Curve → ℝ≥0∞) x.2 :=
      (measurable_one.indicator hA).comp measurable_snd
    exact Measurable.ite (measurable_fst (hβm (measurableSet_singleton 0))) hi
      ((hαm.mul hi).add ((measurable_const.sub hαm).mul
        ((hβm.comp measurable_fst).inv.mul ((hrA A hA).comp measurable_fst))))
  have hQp : ∀ x, IsProbabilityMeasure (Q x) := by
    intro x
    constructor
    simp only [hQ]
    split_ifs with h
    · exact measure_univ
    · rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, Measure.smul_apply,
        measure_univ, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one]
      change α x.1 x.2 + (1 - α x.1 x.2) * ((β x.1)⁻¹ * β x.1) = 1
      rw [ENNReal.inv_mul_cancel h (hβ1 _), mul_one, add_tsub_cancel_of_le (hα1 _ _)]
  let K : Kernel (P × Curve) Curve := ⟨Q, hQm⟩
  have hK : IsMarkovKernel K := ⟨hQp⟩
  have hMint : ∀ p (A : Set Curve), MeasurableSet A →
      ∫⁻ s, α p s * A.indicator 1 s ∂d p = ∫⁻ s in A, m p s ∂η p := by
    intro p A hA
    rw [hint p (fun s => α p s * A.indicator 1 s)
      ((hαm.comp measurable_prodMk_left).mul (measurable_one.indicator hA)),
      ← lintegral_indicator hA]
    refine lintegral_congr_ae ((hfα p).mono fun s hs => ?_)
    show f p s * (α p s * A.indicator 1 s) = _
    rw [← mul_assoc, hs]
    by_cases h : s ∈ A <;> simp [h]
  have hrApply : ∀ p (A : Set Curve), MeasurableSet A →
      (∫⁻ s in A, m p s ∂η p) + r p A = e A := by
    intro p A hA
    rw [hr, withDensity_apply _ hA, ← lintegral_add_left (hmm' p)]
    conv_rhs => rw [← heη p, withDensity_apply _ hA]
    exact lintegral_congr fun s => add_tsub_cancel_of_le (min_le_right _ _)
  have hzero : ∀ p, β p = 0 → ∀ᵐ s ∂η p, f p s = m p s := by
    intro p h0
    have h := (lintegral_eq_zero_iff ((hfm' p).sub (hmm' p))).1 ((hβf p).trans h0)
    exact h.mono fun s hs => le_antisymm (tsub_eq_zero_iff_le.1 hs) (min_le_left _ _)
  refine ⟨K, β, hK, hβm, ?_, ?_, ?_⟩
  · intro p A hA
    by_cases h0 : β p = 0
    · have h1 : ∀ s, K (p,s) A = A.indicator 1 s := fun s => by
        show Q (p,s) A = _
        simp only [hQ, if_pos h0]
        exact Measure.dirac_apply' _ hA
      have hr0 : r p A = 0 := measure_mono_null (subset_univ _) h0
      simp only [h1]
      rw [hint p _ (measurable_one.indicator hA), ← hrApply p A hA, hr0, add_zero,
        ← lintegral_indicator hA]
      refine lintegral_congr_ae ((hzero p h0).mono fun s hs => ?_)
      by_cases h : s ∈ A <;> simp [h, hs]
    · have h1 : ∀ s, K (p,s) A = α p s * A.indicator 1 s + (1 - α p s) * ((β p)⁻¹ * r p A) := by
        intro s
        show Q (p,s) A = _
        simp only [hQ, if_neg h0]
        rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, Measure.smul_apply,
          Measure.dirac_apply' _ hA]
        rfl
      simp only [h1]
      have hαp : Measurable (α p) := hαm.comp measurable_prodMk_left
      rw [lintegral_add_left (hαp.fun_mul (measurable_one.indicator hA)),
        lintegral_mul_const _ (measurable_const.fun_sub hαp), h1α, hMint p A hA,
        ← mul_assoc, ENNReal.mul_inv_cancel h0 (hβ1 _), one_mul, hrApply p A hA]
  · intro p F hF hF1 hFs
    have hFm : Measurable fun s => F s s := hF.comp (measurable_id.prodMk measurable_id)
    have hFm' : ∀ s, Measurable (F s) := fun s => hF.comp measurable_prodMk_left
    -- the diagonal part carries nothing
    have hdiag : ∫⁻ s, α p s * F s s ∂d p = 0 := by
      rw [hint p (fun s => α p s * F s s) ((hαm.comp measurable_prodMk_left).mul hFm)]
      have h0 : ∫⁻ s, g p s * F s s ∂η p = 0 := by
        rw [← hinte p _ hFm]
        exact (lintegral_eq_zero_iff hFm).2 hFs
      refine le_antisymm (le_trans (lintegral_mono_ae ((hfα p).mono fun s hs => ?_)) h0.le) zero_le
      rw [← mul_assoc, hs]
      exact mul_le_mul_left (min_le_right _ _) _
    by_cases h0 : β p = 0
    · have h1 : ∀ s, ∫⁻ s', F s s' ∂K (p,s) = F s s := fun s => by
        have hK1 : K (p,s) = Measure.dirac s := by
          show Q (p,s) = _
          simp only [hQ, if_pos h0]
        rw [hK1, lintegral_dirac' _ (hFm' s)]
      simp only [h1]
      have h2 : ∫⁻ s, F s s ∂d p = ∫⁻ s, α p s * F s s ∂d p := by
        rw [hint p _ hFm, hint p (fun s => α p s * F s s)
          ((hαm.comp measurable_prodMk_left).mul hFm)]
        refine lintegral_congr_ae (((hzero p h0).and (hfα p)).mono fun s hs => ?_)
        show f p s * F s s = f p s * (α p s * F s s)
        rw [← mul_assoc, hs.2, ← hs.1]
      rw [h2, hdiag]
      exact zero_le
    · have h1 : ∀ s, ∫⁻ s', F s s' ∂K (p,s) ≤ α p s * F s s + (1 - α p s) := by
        intro s
        have hK1 : K (p,s) = α p s • Measure.dirac s + (1 - α p s) • (β p)⁻¹ • r p := by
          show Q (p,s) = _
          simp only [hQ, if_neg h0]
        rw [hK1, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
          lintegral_smul_measure, lintegral_dirac' _ (hFm' s), smul_eq_mul, smul_eq_mul,
          smul_eq_mul]
        refine add_le_add le_rfl (le_trans (mul_le_mul_right ?_ _) (mul_one _).le)
        refine le_trans (mul_le_mul_right (le_trans (lintegral_mono (hF1 s)) ?_) _)
          (ENNReal.inv_mul_le_one (β p))
        rw [lintegral_one]
      refine (lintegral_mono h1).trans ?_
      have hαp : Measurable (α p) := hαm.comp measurable_prodMk_left
      rw [lintegral_add_left (hαp.fun_mul hFm), hdiag, zero_add, h1α]
  · intro p ε hε
    set A : Set Curve := {s | g p s < f p s} with hAdef
    have hA : MeasurableSet A := measurableSet_lt (hgm' p) (hfm' p)
    have h1 : β p = ∫⁻ s in A, (f p s - g p s) ∂η p := by
      rw [← hβf, ← lintegral_indicator hA]
      refine lintegral_congr fun s => ?_
      by_cases h : s ∈ A
      · rw [indicator_of_mem h]
        have h' : g p s < f p s := h
        simp only [hm, min_eq_right h'.le]
      · rw [indicator_of_notMem h]
        have h' : f p s ≤ g p s := not_lt.1 h
        simp only [hm, min_eq_left h', tsub_self]
    have h2 : d p A = e A + β p := by
      have hdA : d p A = ∫⁻ s in A, f p s ∂η p := by
        conv_lhs => rw [← hdη p, withDensity_apply _ hA]
      have heA : e A = ∫⁻ s in A, g p s ∂η p := by
        conv_lhs => rw [← heη p, withDensity_apply _ hA]
      rw [hdA, heA, h1, ← lintegral_add_left (hgm' p)]
      exact lintegral_congr_ae ((ae_restrict_mem hA).mono fun s (hs : g p s < f p s) =>
        (add_tsub_cancel_of_le hs.le).symm)
    have h3 := hε A hA
    rw [h2] at h3
    exact ENNReal.le_of_add_le_add_left (measure_ne_top e A) h3

theorem couple107 {H P : Type} [MeasurableSpace H] [MeasurableSpace P]
    (μ : Measure H) [IsFiniteMeasure μ] (pj : H → P) (a : H → Curve)
    (κ : P → Measure Curve) (ν : Measure Curve) [IsProbabilityMeasure ν]
    (ha : Given μ pj a κ) (S : Curve → Curve) (hS : Measurable S)
    (G : Set P) (hG : MeasurableSet G) (ε : ℝ≥0∞)
    (h : ∀ p ∈ G, ∀ A : Set Curve, MeasurableSet A → κ p (S ⁻¹' A) ≤ ν (S ⁻¹' A) + ε) :
    ∃ J : Measure (H × Curve), J.map Prod.fst = μ ∧ Given J (fun p => pj p.1) Prod.snd (fun _ => ν) ∧
      J {p | pj p.1 ∈ G ∧ S (a p.1) ≠ S p.2} ≤ ε * μ univ := by
  obtain ⟨hpj, ham, hκ, hκp, hrect⟩ := ha
  haveI : Nonempty Curve := ν.nonempty_of_neZero
  set pj' := hpj.mk pj with hpj'
  set a' := ham.mk a with ha'
  have hpj'm : Measurable pj' := hpj.measurable_mk
  have ha'm : Measurable a' := ham.measurable_mk
  have hmap : μ.map pj = μ.map pj' := Measure.map_congr hpj.ae_eq_mk
  set κ0 := hκ.mk κ with hκ0
  have hκ0m : Measurable κ0 := hκ.measurable_mk
  set κ1 : P → Measure Curve := fun p => if κ0 p univ = 1 then κ0 p else ν with hκ1
  have hκ1m : Measurable κ1 := Measurable.ite
    ((Measure.measurable_coe MeasurableSet.univ).comp hκ0m (measurableSet_singleton 1)) hκ0m
    measurable_const
  have hκ1p : ∀ p, IsProbabilityMeasure (κ1 p) := by
    intro p
    constructor
    simp only [hκ1]
    split_ifs with h1
    exacts [h1, measure_univ]
  have hae : ∀ᵐ p ∂μ.map pj, κ1 p = κ p := by
    filter_upwards [hκ.ae_eq_mk, hκp] with p h1 h2
    have h3 : κ0 p univ = 1 := by
      rw [hκ0, ← h1]; exact measure_univ
    simp only [hκ1, if_pos h3]
    exact h1.symm
  let ks : Kernel P Curve := ⟨κ1, hκ1m⟩
  haveI : IsMarkovKernel ks := ⟨hκ1p⟩
  let d : Kernel P Curve := ks.map S
  haveI : IsMarkovKernel d := Kernel.IsMarkovKernel.map ks hS
  set e := ν.map S with he
  haveI : IsProbabilityMeasure e := (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).2 inferInstance
  have hdp : ∀ p (A : Set Curve), MeasurableSet A → d p A = κ1 p (S ⁻¹' A) := fun p A hA =>
    Kernel.map_apply' ks hS p hA
  obtain ⟨K, β, hK, hβm, hKe, hKd, hKβ⟩ := exists_glue d e
  set cd : Kernel Curve Curve := condDistrib id S ν with hcd
  set K2 : Kernel (P × Curve) Curve := cd ∘ₖ K with hK2
  set Φ : H → P × Curve := fun x => (pj' x, S (a' x)) with hΦ
  have hΦm : Measurable Φ := hpj'm.prodMk (hS.comp ha'm)
  set Kh : Kernel H Curve := K2.comap Φ hΦm with hKh
  haveI : IsMarkovKernel Kh := by rw [hKh]; infer_instance
  set J : Measure (H × Curve) := μ ⊗ₘ Kh with hJ
  -- the joint law of the past and the piece
  have hjoint : μ.map (fun x => (pj' x, a' x)) = (μ.map pj') ⊗ₘ ks := by
    refine Measure.ext_prod fun {A B} hA hB => ?_
    rw [Measure.map_apply (hpj'm.prodMk ha'm) (hA.prod hB), Measure.compProd_apply_prod hA hB,
      setLIntegral_map hA (ks.measurable_coe hB) hpj'm]
    have h1 : μ ((fun x => (pj' x, a' x)) ⁻¹' A ×ˢ B) = μ {x | pj x ∈ A ∧ a x ∈ B} := by
      refine measure_congr ?_
      filter_upwards [hpj.ae_eq_mk, ham.ae_eq_mk] with x h1 h2
      show ((pj' x ∈ A ∧ a' x ∈ B) : Prop) = (pj x ∈ A ∧ a x ∈ B)
      rw [hpj', ha', ← h1, ← h2]
    rw [h1, hrect A B hA hB]
    have h2 : (pj ⁻¹' A : Set H) =ᵐ[μ] (pj' ⁻¹' A : Set H) := by
      filter_upwards [hpj.ae_eq_mk] with x hx
      show (pj x ∈ A) = (pj' x ∈ A)
      rw [hpj', ← hx]
    rw [setLIntegral_congr h2]
    refine setLIntegral_congr_fun_ae (hpj'm hA) ?_
    filter_upwards [ae_of_ae_map hpj hae, hpj.ae_eq_mk] with x h3 h4 _
    show κ (pj x) B = κ1 (pj' x) B
    rw [← h3, hpj', ← h4]
  have hΨ : ∀ φ : P → Curve → ℝ≥0∞, Measurable (Function.uncurry φ) →
      ∫⁻ x, φ (pj' x) (S (a' x)) ∂μ = ∫⁻ p, ∫⁻ s, φ p s ∂d p ∂μ.map pj' := by
    intro φ hφ
    have h1 : ∫⁻ x, φ (pj' x) (S (a' x)) ∂μ =
        ∫⁻ y, φ y.1 (S y.2) ∂μ.map (fun x => (pj' x, a' x)) := by
      rw [lintegral_map (f := fun y : P × Curve => φ y.1 (S y.2))
        (g := fun x => (pj' x, a' x))
        (hφ.comp (measurable_fst.prodMk (hS.comp measurable_snd))) (hpj'm.prodMk ha'm)]
    rw [h1, hjoint, Measure.lintegral_compProd (f := fun y : P × Curve => φ y.1 (S y.2))
      (hφ.comp (measurable_fst.prodMk (hS.comp measurable_snd)))]
    refine lintegral_congr fun p => ?_
    have h2 : d p = (ks p).map S := Kernel.map_apply ks hS p
    have h3 : Measurable (φ p) := hφ.comp measurable_prodMk_left
    rw [h2, lintegral_map h3 hS]
  have hJ1 : J.map Prod.fst = μ := Measure.fst_compProd μ Kh
  have hcdν : ∀ B : Set Curve, MeasurableSet B → ∫⁻ s, cd s B ∂e = ν B := by
    intro B hB
    have h1 := compProd_map_condDistrib (μ := ν) (X := S) (Y := id) hS.aemeasurable aemeasurable_id
    have h2 := congrArg (fun m : Measure (Curve × Curve) => m (univ ×ˢ B)) h1
    beta_reduce at h2
    rw [Measure.compProd_apply_prod MeasurableSet.univ hB, Measure.restrict_univ,
      Measure.map_apply (hS.prodMk measurable_id) (MeasurableSet.univ.prod hB)] at h2
    rw [he, hcd]
    refine h2.trans (congrArg ν ?_)
    ext b
    simp
  have hK2B : ∀ p (B : Set Curve), MeasurableSet B → ∫⁻ s, K2 (p,s) B ∂d p = ν B := by
    intro p B hB
    have h1 : ∀ s, K2 (p,s) B = ∫⁻ s', cd s' B ∂K (p,s) := fun s => by
      rw [hK2, Kernel.comp_apply' _ _ _ hB]
    simp only [h1]
    have h2 : (d p).bind (fun s => K (p,s)) = e := by
      refine Measure.ext fun A hA => ?_
      erw [Measure.bind_apply hA (K.measurable.comp measurable_prodMk_left).aemeasurable]
      exact hKe p A hA
    rw [← hcdν B hB, ← h2]
    erw [Measure.lintegral_bind
      (K.measurable.comp measurable_prodMk_left).aemeasurable
      (cd.measurable_coe hB).aemeasurable]
    rfl
  have hJrect : ∀ (A : Set P) (B : Set Curve), MeasurableSet A → MeasurableSet B →
      J {x | pj' x.1 ∈ A ∧ x.2 ∈ B} = μ (pj' ⁻¹' A) * ν B := by
    intro A B hA hB
    have h1 : {x : H × Curve | pj' x.1 ∈ A ∧ x.2 ∈ B} = (pj' ⁻¹' A) ×ˢ B := rfl
    rw [h1, hJ, Measure.compProd_apply_prod (hpj'm hA) hB, ← lintegral_indicator (hpj'm hA)]
    have h2 : (fun x => (pj' ⁻¹' A).indicator (fun x => Kh x B) x) =
        fun x => (fun p s => A.indicator (fun p => K2 (p,s) B) p) (pj' x) (S (a' x)) := by
      funext x
      by_cases h : pj' x ∈ A
      · rw [indicator_of_mem (show x ∈ pj' ⁻¹' A from h)]
        show _ = A.indicator (fun p => K2 (p, S (a' x)) B) (pj' x)
        rw [indicator_of_mem h, hKh, Kernel.comap_apply]
      · rw [indicator_of_notMem (show x ∉ pj' ⁻¹' A from h)]
        show _ = A.indicator (fun p => K2 (p, S (a' x)) B) (pj' x)
        rw [indicator_of_notMem h]
    rw [h2, hΨ (fun p s => A.indicator (fun p => K2 (p,s) B) p)
      ((K2.measurable_coe hB).indicator (measurable_fst hA))]
    have h3 : ∀ p, ∫⁻ s, A.indicator (fun p => K2 (p,s) B) p ∂d p =
        A.indicator (fun _ => ν B) p := by
      intro p
      by_cases h : p ∈ A
      · simp only [indicator_of_mem h]; exact hK2B p B hB
      · simp only [indicator_of_notMem h, lintegral_zero]
    simp only [h3]
    rw [lintegral_indicator_const hA, Measure.map_apply hpj'm hA, mul_comm]
  have hfstae : (fun x : H × Curve => pj x.1) =ᵐ[J] fun x => pj' x.1 := by
    have h1 : ∀ᵐ y ∂J.map Prod.fst, pj y = pj' y := by
      rw [hJ1]; exact hpj.ae_eq_mk
    exact ae_of_ae_map measurable_fst.aemeasurable h1
  have haae : (fun x : H × Curve => a x.1) =ᵐ[J] fun x => a' x.1 := by
    have h1 : ∀ᵐ y ∂J.map Prod.fst, a y = a' y := by
      rw [hJ1]; exact ham.ae_eq_mk
    exact ae_of_ae_map measurable_fst.aemeasurable h1
  have hJpj : J.map (fun x => pj x.1) = μ.map pj := by
    have h1 : J.map (fun x => pj x.1) = J.map (fun x => pj' x.1) := Measure.map_congr hfstae
    have h2 : J.map (fun x => pj' x.1) = (J.map Prod.fst).map pj' := by
      rw [Measure.map_map hpj'm measurable_fst]; rfl
    rw [h1, h2, hJ1, hmap]
  refine ⟨J, hJ1, ⟨⟨_, hpj'm.comp measurable_fst, hfstae⟩, measurable_snd.aemeasurable,
    aemeasurable_const, Eventually.of_forall fun _ => inferInstance, fun A B hA hB => ?_⟩, ?_⟩
  · have h1 : J {x | pj x.1 ∈ A ∧ x.2 ∈ B} = J {x | pj' x.1 ∈ A ∧ x.2 ∈ B} := by
      refine measure_congr ?_
      filter_upwards [hfstae] with x hx
      show (pj x.1 ∈ A ∧ x.2 ∈ B) = (pj' x.1 ∈ A ∧ x.2 ∈ B)
      rw [hx]
    rw [h1, hJrect A B hA hB, setLIntegral_const]
    have h2 : J ((fun x => pj x.1) ⁻¹' A) = μ (pj' ⁻¹' A) := by
      have h3 : J ((fun x => pj x.1) ⁻¹' A) = J ((pj' ⁻¹' A) ×ˢ univ) := by
        refine measure_congr ?_
        filter_upwards [hfstae] with x hx
        show (pj x.1 ∈ A) = (pj' x.1 ∈ A ∧ x.2 ∈ univ)
        rw [hx]; simp
      rw [h3, hJ, Measure.compProd_apply_prod (hpj'm hA) MeasurableSet.univ]
      simp
    rw [h2, mul_comm]
  · set F : Curve → Curve → ℝ≥0∞ := fun s s' => cd s' {y | s ≠ S y} with hF
    have hT : MeasurableSet {z : Curve × Curve | z.1 ≠ S z.2} :=
      (measurableSet_eq_fun measurable_fst (hS.comp measurable_snd)).compl
    have hFm : Measurable (Function.uncurry F) := by
      have h1 : MeasurableSet {z : (Curve × Curve) × Curve | z.1.1 ≠ S z.2} :=
        (measurableSet_eq_fun (measurable_fst.comp measurable_fst)
          (hS.comp measurable_snd)).compl
      exact Kernel.measurable_kernel_prodMk_left (κ := cd.comap Prod.snd measurable_snd) h1
    have hF1 : ∀ s s', F s s' ≤ 1 := fun s s' => prob_le_one
    have hFd : ∀ᵐ s ∂e, F s s = 0 := by
      have h1 := compProd_map_condDistrib (μ := ν) (X := S) (Y := id) hS.aemeasurable aemeasurable_id
      have h2 := congrArg (fun m : Measure (Curve × Curve) => m {z | z.1 ≠ S z.2}) h1
      beta_reduce at h2
      rw [Measure.compProd_apply hT, Measure.map_apply (hS.prodMk measurable_id) hT] at h2
      have h3 : (fun y => (S y, id y)) ⁻¹' {z : Curve × Curve | z.1 ≠ S z.2} = ∅ := by
        ext y; simp
      rw [h3, measure_empty, ← hcd, ← he] at h2
      exact (lintegral_eq_zero_iff (hFm.comp (measurable_id.prodMk measurable_id))).1 h2
    have hW : Measurable fun x : P × Curve => ∫⁻ s', F x.2 s' ∂K x := by
      refine Measurable.lintegral_kernel_prod_right (f := fun (x : P × Curve) s' => F x.2 s') ?_
      exact hFm.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    have hE : MeasurableSet {x : H × Curve | pj' x.1 ∈ G ∧ S (a' x.1) ≠ S x.2} :=
      (measurable_fst (hpj'm hG)).inter (measurableSet_eq_fun
        (hS.comp (ha'm.comp measurable_fst)) (hS.comp measurable_snd)).compl
    have h1 : J {x | pj x.1 ∈ G ∧ S (a x.1) ≠ S x.2} =
        J {x | pj' x.1 ∈ G ∧ S (a' x.1) ≠ S x.2} := by
      refine measure_congr ?_
      filter_upwards [hfstae, haae] with x hx hy
      show (pj x.1 ∈ G ∧ S (a x.1) ≠ S x.2) = (pj' x.1 ∈ G ∧ S (a' x.1) ≠ S x.2)
      rw [hx, hy]
    have h2 : J {x | pj' x.1 ∈ G ∧ S (a' x.1) ≠ S x.2} =
        ∫⁻ x, (fun p s => G.indicator (fun p => ∫⁻ s', F s s' ∂K (p,s)) p)
          (pj' x) (S (a' x)) ∂μ := by
      rw [hJ, Measure.compProd_apply hE]
      refine lintegral_congr fun x => ?_
      beta_reduce
      by_cases hx : pj' x ∈ G
      · have h3 : Prod.mk x ⁻¹' {x : H × Curve | pj' x.1 ∈ G ∧ S (a' x.1) ≠ S x.2} =
            {y | S (a' x) ≠ S y} := by
          ext y; simp [hx]
        have h4 : MeasurableSet {y : Curve | S (a' x) ≠ S y} :=
          (measurableSet_eq_fun measurable_const hS).compl
        rw [h3, indicator_of_mem hx, hKh, Kernel.comap_apply, hK2,
          Kernel.comp_apply' _ _ _ h4]
      · have h3 : Prod.mk x ⁻¹' {x : H × Curve | pj' x.1 ∈ G ∧ S (a' x.1) ≠ S x.2} = ∅ := by
          ext y; simp [hx]
        rw [h3, measure_empty, indicator_of_notMem hx]
    rw [h1, h2, hΨ (fun p s => G.indicator (fun p => ∫⁻ s', F s s' ∂K (p,s)) p)
      (hW.indicator (measurable_fst hG))]
    have h5 : μ univ = (μ.map pj') univ := by
      rw [Measure.map_apply hpj'm MeasurableSet.univ, preimage_univ]
    rw [h5, ← lintegral_const]
    have hae' : ∀ᵐ p ∂μ.map pj', κ1 p = κ p := hmap ▸ hae
    refine lintegral_mono_ae (hae'.mono fun p hp => ?_)
    by_cases hpG : p ∈ G
    · simp only [indicator_of_mem hpG]
      refine (hKd p F hFm hF1 hFd).trans (hKβ p ε fun A hA => ?_)
      rw [hdp p A hA, hp, he, Measure.map_apply hS hA]
      exact h p hpG A hA
    · simp only [indicator_of_notMem hpG, lintegral_zero]
      exact zero_le

end IGBlueprint.Lib.N10_7
