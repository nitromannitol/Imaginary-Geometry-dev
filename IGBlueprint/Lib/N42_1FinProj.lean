import IGBlueprint.Lib.N42_1FinHarm
import IGBlueprint.Lib.N4_1Proj

/-!
# Node 42.1: events read from the remainder of the field

Let `R` be the remainder of the field after the projection on finitely many orthonormal Dirichlet
directions `v`, with coefficients `X`. Under the law of the field, `X` is standard Gaussian and
independent of `R`. Let `F` be an event known by an observation `d`, on which `X` is still standard
Gaussian given `(d, R)`. Then `F` is known by `R` (`known_remainder`): with `p = P(F | R)`, the
functions `1_F` and `p` have the same integral against every character of the field, so they agree.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N42_1Fin

open IGBlueprint

section Pull

variable {Ω : Type} {J : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- A factor with a constant conditional mean leaves the integral. -/
theorem integral_pull (hJ : J ≤ mΩ) {W Y : Ω → ℂ} (hW : AEStronglyMeasurable[J] W P)
    (hWb : ∀ᵐ ω ∂P, ‖W ω‖ ≤ 1) (hY : Integrable Y P) {c : ℂ} (h : ∀ᵐ ω ∂P, W ω ≠ 0 → P[Y | J] ω = c) :
    ∫ ω, W ω * Y ω ∂P = c * ∫ ω, W ω ∂P := by
  have h1 := condExp_aestronglyMeasurable_bilin_of_bound (ContinuousLinearMap.mul ℝ ℂ) hJ hW hY 1 hWb
  have h2 : ∫ ω, W ω * Y ω ∂P = ∫ ω, P[fun ω => W ω * Y ω | J] ω ∂P := (integral_condExp hJ).symm
  rw [h2, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [h1, h] with ω a1 a2
  refine a1.trans ?_
  show W ω * P[Y | J] ω = c * W ω
  by_cases h0 : W ω = 0
  · rw [h0, zero_mul, mul_zero]
  · rw [a2 h0, mul_comm]

/-- A weight can be replaced by its conditional mean. -/
theorem integral_weight (hJ : J ≤ mΩ) {W : Ω → ℂ} (hW : AEStronglyMeasurable[J] W P)
    (hWb : ∀ᵐ ω ∂P, ‖W ω‖ ≤ 1) {f : Ω → ℝ} (hf : Integrable f P) :
    ∫ ω, (P[f | J] ω : ℂ) * W ω ∂P = ∫ ω, (f ω : ℂ) * W ω ∂P := by
  have h1 := condExp_aestronglyMeasurable_bilin_of_bound (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ).flip
    hJ hW hf 1 hWb
  have h2 : ∫ ω, (f ω : ℂ) * W ω ∂P = ∫ ω, P[fun ω => f ω • W ω | J] ω ∂P := by
    rw [integral_condExp hJ]
    exact integral_congr_ae (Eventually.of_forall fun ω => (Complex.real_smul (x := f ω) (z := W ω)).symm)
  rw [h2]
  refine integral_congr_ae ?_
  filter_upwards [h1] with ω a1
  rw [← Complex.real_smul]
  exact a1.symm

end Pull

section Law

variable {P : Measure HField} [IsProbabilityMeasure P] {m : ℂ → ℝ} {n : ℕ} {v : Fin n → HTest}

omit [IsProbabilityMeasure P] in
/-- Two weights with the same integrals against all characters agree. -/
theorem weight_eq {f g : HField → ℝ} (hf : AEMeasurable f P) (hg : AEMeasurable g P)
    (hf0 : ∀ ω, 0 ≤ f ω) (hg0 : ∀ᵐ ω ∂P, 0 ≤ g ω) (hfi : Integrable f P) (hgi : Integrable g P)
    (h : ∀ ψ : HTest, ∫ ω, (f ω : ℂ) * cis (ω ψ) ∂P = ∫ ω, (g ω : ℂ) * cis (ω ψ) ∂P) : f =ᵐ[P] g := by
  have h1 : ∀ {f : HField → ℝ}, AEMeasurable f P → (∀ᵐ ω ∂P, 0 ≤ f ω) → Integrable f P → ∀ ψ : HTest,
      ∫ T : HField, Complex.exp (Complex.I * (T ψ : ℂ)) ∂P.withDensity (fun ω => ENNReal.ofReal (f ω)) =
        ∫ ω, (f ω : ℂ) * cis (ω ψ) ∂P := by
    intro f hf hf0 hfi ψ
    rw [integral_withDensity_eq_integral_toReal_smul₀ hf.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae ?_
    filter_upwards [hf0] with ω h0
    rw [ENNReal.toReal_ofReal h0, Complex.real_smul, cis, mul_comm Complex.I]
  have i1 := isFiniteMeasure_withDensity_ofReal hfi.2
  have i2 := isFiniteMeasure_withDensity_ofReal hgi.2
  have h2 : P.withDensity (fun ω => ENNReal.ofReal (f ω)) = P.withDensity fun ω => ENNReal.ofReal (g ω) :=
    N37_3.fld_ext fun ψ => by
      rw [h1 hf (Eventually.of_forall hf0) hfi, h1 hg hg0 hgi, h]
  have h3 := (withDensity_eq_iff hf.ennreal_ofReal hg.ennreal_ofReal hfi.lintegral_lt_top.ne).1 h2
  filter_upwards [h3, hg0] with ω a1 a2
  exact (ENNReal.ofReal_eq_ofReal_iff (hf0 ω) a2).1 a1

/-- Every test splits into the coefficients and the remainder. -/
theorem char_split (hmh : InteractingSLE.IsHarmonicDistOn (regular hWin m) IGBlueprint.H) (ψ : HTest) :
    ∃ u : Fin n → ℝ, ∀ ω : HField,
      cis (ω ψ) = cis (remainder v m ω ψ) * cis (∑ i, u i * coefficients v m ω i) := by
  refine ⟨fun i => regular hWin (v i) ψ, fun ω => ?_⟩
  have h1 := N2_2Integrand.sum_add_remainder v m hmh ω (fun i => regular hWin (v i) ψ) ψ
  have h2 : N2_2Integrand.psiT v (fun i => regular hWin (v i) ψ) ψ = ψ := by
    simp [N2_2Integrand.psiT]
  rw [h2] at h1
  rw [← h1, cis, cis, cis, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **An event on which the coefficients are still standard Gaussian is known by the remainder.** -/
theorem known_remainder (hmh : InteractingSLE.IsHarmonicDistOn (regular hWin m) IGBlueprint.H)
    (hv : OrthonormalTests v) {C : Type} [MeasurableSpace C] {d : HField → C} (hd : Measurable d)
    {A : HField → Set ℂ} (h0 : ProjectionTest P ⊥ id m fun _ => IGBlueprint.H)
    (h1 : ProjectionTest P (observed d) id m A) {F : Set HField} (hF : MeasurableSet[observed d] F)
    (hFA : ∀ᵐ ω ∂P, ω ∈ F → ∀ i, tsupport (v i : ℂ → ℝ) ⊆ A ω) :
    Known P (observed (remainder v m)) F := by
  have hRm : Measurable (remainder v m) := N4_1.measurable_remainder v m
  have hRo : observed (remainder v m) ≤ (inferInstance : MeasurableSpace HField) := hRm.comap_le
  have hG : observed d ≤ (inferInstance : MeasurableSpace HField) := hd.comap_le
  have hFm : MeasurableSet F := hG _ hF
  set f : HField → ℝ := F.indicator 1
  have hfm : Measurable f := measurable_one.indicator hFm
  have hf01 : ∀ ω, f ω = 0 ∨ f ω = 1 := fun ω => by
    by_cases h : ω ∈ F
    · exact Or.inr (indicator_of_mem h _)
    · exact Or.inl (indicator_of_notMem h _)
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω => by rcases hf01 ω with h | h <;> rw [h]; exact zero_le_one
  have hf1 : ∀ ω, f ω ≤ 1 := fun ω => by rcases hf01 ω with h | h <;> rw [h]; exact zero_le_one
  have hfi : Integrable f P := (integrable_const 1).indicator hFm
  set p : HField → ℝ := P[f | observed (remainder v m)]
  have hpm : StronglyMeasurable[observed (remainder v m)] p := stronglyMeasurable_condExp
  have hp0 : ∀ᵐ ω ∂P, 0 ≤ p ω := condExp_nonneg (Eventually.of_forall hf0)
  have hp1 : ∀ᵐ ω ∂P, p ω ≤ 1 := by
    filter_upwards [condExp_mono (m := observed (remainder v m)) hfi (integrable_const (1 : ℝ))
      (Eventually.of_forall hf1)] with ω a1
    rw [condExp_const hRo] at a1
    exact a1
  have key : f =ᵐ[P] p := by
    refine weight_eq hfm.aemeasurable (hpm.mono hRo).aestronglyMeasurable.aemeasurable hf0 hp0 hfi
      integrable_condExp fun ψ => ?_
    obtain ⟨u, hu⟩ := char_split (v := v) hmh ψ
    have hcm : ∀ i, Measurable fun ω : HField => coefficients v m ω i := fun i => by
      simp_rw [N2_2Integrand.coefficients_eq v m hmh]
      exact LQGMetric.measurable_distOn_apply _
    have hYi : Integrable (fun ω : HField => cis (∑ i, u i * coefficients v m ω i)) P :=
      integrable_cis (Finset.measurable_sum _ fun i _ => (hcm i).const_mul _).aestronglyMeasurable
    have hRc : Measurable[observed (remainder v m)] fun ω => cis (remainder v m ω ψ) :=
      (measurable_cis.comp (LQGMetric.measurable_distOn_apply ψ)).comp (comap_measurable _)
    have hRb : ∀ ω, ‖cis (remainder v m ω ψ)‖ ≤ 1 := fun ω => (Complex.norm_exp_ofReal_mul_I _).le
    have hfd : Measurable[observed d] f :=
      Measurable.indicator (@measurable_const ℝ HField _ (observed d) 1) hF
    have hj : observed (remainder v m) ≤ observed d ⊔ observed (remainder v m ∘ id) := le_sup_right
    have hj0 : observed (remainder v m) ≤ ⊥ ⊔ observed (remainder v m ∘ id) := le_sup_right
    have w1 : Measurable[observed d ⊔ observed (remainder v m ∘ id)] fun ω =>
        (f ω : ℂ) * cis (remainder v m ω ψ) := by
      have a1 : Measurable[observed d ⊔ observed (remainder v m ∘ id)] f := hfd.mono le_sup_left le_rfl
      have a2 : Measurable[observed d ⊔ observed (remainder v m ∘ id)] fun ω => cis (remainder v m ω ψ) :=
        hRc.mono hj le_rfl
      exact (Complex.measurable_ofReal.comp a1).mul a2
    have w2 : Measurable[⊥ ⊔ observed (remainder v m ∘ id)] fun ω =>
        (p ω : ℂ) * cis (remainder v m ω ψ) :=
      (Complex.measurable_ofReal.comp (hpm.measurable.mono hj0 le_rfl)).mul (hRc.mono hj0 le_rfl)
    have e1 := integral_pull (P := P) (J := observed d ⊔ observed (remainder v m ∘ id)) (sup_le hG hRo)
      (W := fun ω => (f ω : ℂ) * cis (remainder v m ω ψ)) (c := charGaussian 0 (∑ i, u i ^ 2))
      w1.aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hf0 ω)]
        exact (mul_le_mul (hf1 ω) (hRb ω) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)) hYi (by
        filter_upwards [h1 n v hv u, hFA] with ω a1 a2 a3
        refine a1 (a2 ?_)
        by_contra h
        exact a3 (by rw [show f ω = 0 from indicator_of_notMem h _]; simp))
    have e2 := integral_pull (P := P) (J := ⊥ ⊔ observed (remainder v m ∘ id)) (sup_le bot_le hRo)
      (W := fun ω => (p ω : ℂ) * cis (remainder v m ω ψ)) (c := charGaussian 0 (∑ i, u i ^ 2))
      w2.aestronglyMeasurable
      (by
        filter_upwards [hp0, hp1] with ω a1 a2
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg a1]
        exact (mul_le_mul a2 (hRb ω) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)) hYi (by
        filter_upwards [h0 n v hv u] with ω a1 _
        exact a1 fun i => (v i).tsupport_subset)
    have e3 := integral_weight (P := P) hRo hRc.aestronglyMeasurable (Eventually.of_forall hRb) hfi
    have e4 : ∀ g : HField → ℝ, (fun ω : HField => (g ω : ℂ) * cis (ω ψ)) = fun ω =>
        (g ω : ℂ) * cis (remainder v m ω ψ) * cis (∑ i, u i * coefficients v m ω i) := fun g =>
      funext fun ω => by rw [hu, mul_assoc]
    rw [e4 f, e4 p]
    refine e1.trans (Eq.trans ?_ e2.symm)
    exact congrArg _ e3.symm
  refine ⟨p ⁻¹' {1}, hpm.measurable (measurableSet_singleton 1), ?_⟩
  filter_upwards [key] with ω a1
  show ω ∈ F ↔ p ω = 1
  rw [← a1]
  constructor
  · exact fun h => indicator_of_mem h _
  · intro h
    by_contra h2
    rw [show f ω = 0 from indicator_of_notMem h2 _] at h
    exact zero_ne_one h

end Law

end IGBlueprint.Lib.N42_1Fin
