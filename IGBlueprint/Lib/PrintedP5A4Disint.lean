import Mathlib

/-!
# Theorem 1.7 of Imaginary Geometry IV: two facts on conditional expectations

* `prod_cond`: a conditional expectation on a product space, given the first coordinate and a record, is for almost
  every value of the first coordinate the conditional expectation given the record on the second space. It passes the
  statement on the field in a disc, for one mean outside, to the field of the domain.
* `unit_mod`: if the conditional expectation of `r u`, with `‖u‖ = 1` and `r > 0` known, has modulus `r`, then `u` is
  known.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal ComplexConjugate

namespace IGBlueprint.PrintedP5

/-- A countable π-system which generates a countably generated sigma-field and contains the whole space. -/
theorem exists_countable_pi (T : Type) [MeasurableSpace T] [MeasurableSpace.CountablyGenerated T] :
    ∃ Q : Set (Set T), Q.Countable ∧ IsPiSystem Q ∧ univ ∈ Q ∧ (∀ B ∈ Q, MeasurableSet B) ∧
      ‹MeasurableSpace T› = MeasurableSpace.generateFrom Q := by
  set C := MeasurableSpace.countableGeneratingSet T with hC
  set Q : Set (Set T) := (fun c : Set (Set T) => ⋂₀ c) '' {c | c.Finite ∧ c ⊆ C} with hQ
  have hQm : ∀ B ∈ Q, MeasurableSet B := by
    rintro _ ⟨c, ⟨hcf, hcC⟩, rfl⟩
    exact MeasurableSet.sInter hcf.countable fun t ht =>
      MeasurableSpace.measurableSet_countableGeneratingSet (hcC ht)
  refine ⟨Q, (Set.countable_setOf_finite_subset (MeasurableSpace.countable_countableGeneratingSet)).image _,
    ?_, ⟨∅, ⟨finite_empty, empty_subset _⟩, sInter_empty⟩, hQm, le_antisymm ?_ ?_⟩
  · rintro _ ⟨c, ⟨hcf, hcC⟩, rfl⟩ _ ⟨d, ⟨hdf, hdC⟩, rfl⟩ -
    exact ⟨c ∪ d, ⟨hcf.union hdf, union_subset hcC hdC⟩, sInter_union _ _⟩
  · refine (MeasurableSpace.generateFrom_countableGeneratingSet (α := T)).symm.le.trans
      (MeasurableSpace.generateFrom_mono fun t ht => ?_)
    exact ⟨{t}, ⟨finite_singleton t, singleton_subset_iff.2 ht⟩, sInter_singleton t⟩
  · exact MeasurableSpace.generateFrom_le hQm

variable {S X T : Type} [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace T]

/-- **Conditioning on a product space, one value of the first coordinate at a time.** -/
theorem prod_cond [MeasurableSpace.CountablyGenerated T] (μ : Measure S) (ν : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {R : S × X → T} (hR : Measurable R) {F : S × X → ℂ} (hF : Measurable F)
    (hFb : ∀ p, ‖F p‖ ≤ 1) {Φ : S × T → ℂ} (hΦ : Measurable Φ) (hΦb : ∀ q, ‖Φ q‖ ≤ 1)
    (h : (fun p => Φ (p.1, R p)) =ᵐ[μ.prod ν]
      (μ.prod ν)[F | MeasurableSpace.comap (fun p => (p.1, R p)) inferInstance]) :
    ∀ᵐ s ∂μ, (fun x => Φ (s, R (s, x))) =ᵐ[ν]
      ν[fun x => F (s, x) | MeasurableSpace.comap (fun x => R (s, x)) inferInstance] := by
  have hpair : Measurable fun p : S × X => (p.1, R p) := measurable_fst.prodMk hR
  have hm : MeasurableSpace.comap (fun p : S × X => (p.1, R p)) inferInstance ≤
      (inferInstance : MeasurableSpace (S × X)) := hpair.comap_le
  have hGm : Measurable fun p : S × X => Φ (p.1, R p) := hΦ.comp hpair
  have hGi : Integrable (fun p : S × X => Φ (p.1, R p)) (μ.prod ν) :=
    Integrable.of_bound hGm.aestronglyMeasurable 1 (ae_of_all _ fun p => hΦb _)
  have hFi : Integrable F (μ.prod ν) := Integrable.of_bound hF.aestronglyMeasurable 1 (ae_of_all _ hFb)
  set D : S × X → ℂ := fun p => Φ (p.1, R p) - F p with hD
  have hDm : Measurable D := hGm.sub hF
  have hDb : ∀ p, ‖D p‖ ≤ 2 := fun p =>
    (norm_sub_le _ _).trans (by have := hΦb (p.1, R p); have := hFb p; linarith)
  have hDi : Integrable D (μ.prod ν) := hGi.sub hFi
  obtain ⟨Q, hQc, hQpi, hQu, hQm, hQg⟩ := exists_countable_pi T
  have one : ∀ B ∈ Q, ∀ᵐ s ∂μ, ∫ x in (fun x => R (s, x)) ⁻¹' B, D (s, x) ∂ν = 0 := by
    intro B hB
    set E : Set (S × X) := R ⁻¹' B with hE
    have hEm : MeasurableSet E := hR (hQm B hB)
    have hIi : Integrable (E.indicator D) (μ.prod ν) := hDi.indicator hEm
    have e : (fun s => ∫ x in (fun x => R (s, x)) ⁻¹' B, D (s, x) ∂ν) =
        fun s => ∫ x, E.indicator D (s, x) ∂ν := by
      funext s
      refine (integral_indicator (hR.comp measurable_prodMk_left (hQm B hB))).symm.trans ?_
      rfl
    have hgi : Integrable (fun s => ∫ x, E.indicator D (s, x) ∂ν) μ := hIi.integral_prod_left
    have hz : (fun s => ∫ x, E.indicator D (s, x) ∂ν) =ᵐ[μ] 0 := by
      refine hgi.ae_eq_zero_of_forall_setIntegral_eq_zero fun C hC _ => ?_
      have hK : MeasurableSet[MeasurableSpace.comap (fun p : S × X => (p.1, R p)) inferInstance]
          ((fun p : S × X => (p.1, R p)) ⁻¹' (C ×ˢ B)) := ⟨_, hC.prod (hQm B hB), rfl⟩
      have h1 : ∫ p in (fun p : S × X => (p.1, R p)) ⁻¹' (C ×ˢ B), D p ∂(μ.prod ν) = 0 := by
        rw [show D = fun p => Φ (p.1, R p) - F p from rfl, integral_sub hGi.integrableOn hFi.integrableOn,
          sub_eq_zero]
        refine (setIntegral_congr_ae (hm _ hK) (h.mono fun _ hp _ => hp)).trans ?_
        exact setIntegral_condExp hm hFi hK
      rw [← h1, ← integral_indicator hC, ← integral_indicator (hm _ hK),
        integral_prod _ (hDi.indicator (hm _ hK))]
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      by_cases hs : s ∈ C
      · rw [indicator_of_mem hs]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        exact indicator_eq_indicator (show R (s, x) ∈ B ↔ (s, R (s, x)) ∈ C ×ˢ B by simp [hs]) rfl
      · rw [indicator_of_notMem hs]
        symm
        refine integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
        exact indicator_of_notMem (show (s, x) ∉ (fun p : S × X => (p.1, R p)) ⁻¹' (C ×ˢ B) from
          fun hx => hs hx.1) _
    exact hz.mono fun s hs => (congrFun e s).trans hs
  have all : ∀ᵐ s ∂μ, ∀ B ∈ Q, ∫ x in (fun x => R (s, x)) ⁻¹' B, D (s, x) ∂ν = 0 :=
    (ae_ball_iff hQc).2 one
  filter_upwards [all] with s hs
  have hRs : Measurable fun x => R (s, x) := hR.comp measurable_prodMk_left
  have hDs : Integrable (fun x => D (s, x)) ν :=
    Integrable.of_bound (hDm.comp measurable_prodMk_left).aestronglyMeasurable 2 (ae_of_all _ fun x => hDb _)
  have htot : ∫ x, D (s, x) ∂ν = 0 := by
    have := hs univ hQu
    rwa [preimage_univ, setIntegral_univ] at this
  have ext : ∀ B : Set T, MeasurableSet B → ∫ x in (fun x => R (s, x)) ⁻¹' B, D (s, x) ∂ν = 0 := by
    intro B hB
    induction B, hB using MeasurableSpace.induction_on_inter hQg hQpi with
    | empty => simp
    | basic t ht => exact hs t ht
    | compl t ht ih =>
      have := integral_add_compl (hRs ht) hDs
      rw [ih, zero_add, htot] at this
      exact this
    | iUnion f hd hfm ih =>
      rw [preimage_iUnion, integral_iUnion (fun i => hRs (hfm i)) (fun i j hij => (hd hij).preimage _)
        hDs.integrableOn]
      simp only [ih, tsum_zero]
  have hGs : Integrable (fun x => Φ (s, R (s, x))) ν :=
    Integrable.of_bound (hGm.comp measurable_prodMk_left).aestronglyMeasurable 1 (ae_of_all _ fun x => hΦb _)
  have hFs : Integrable (fun x => F (s, x)) ν :=
    Integrable.of_bound (hF.comp measurable_prodMk_left).aestronglyMeasurable 1 (ae_of_all _ fun x => hFb _)
  refine ae_eq_condExp_of_forall_setIntegral_eq hRs.comap_le hFs (fun _ _ _ => hGs.integrableOn) ?_ ?_
  · rintro _ ⟨B, hB, rfl⟩ -
    have := ext B hB
    rwa [show (fun x => D (s, x)) = fun x => Φ (s, R (s, x)) - F (s, x) from rfl,
      integral_sub hGs.integrableOn hFs.integrableOn, sub_eq_zero] at this
  · exact ((hΦ.comp measurable_prodMk_left).comp (comap_measurable _)).aestronglyMeasurable

/-- **A unit variable whose weighted conditional expectation keeps the weight is known.** -/
theorem unit_mod {Ω : Type} {H : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hH : H ≤ mΩ) {u Φ : Ω → ℂ} (hu : AEStronglyMeasurable u P)
    (hu1 : ∀ᵐ x ∂P, ‖u x‖ = 1) {r : Ω → ℝ} (hr : AEStronglyMeasurable[H] r P) (hr0 : ∀ᵐ x ∂P, 0 < r x)
    (hr1 : ∀ᵐ x ∂P, r x ≤ 1) (h : Φ =ᵐ[P] P[fun x => (r x : ℂ) * u x | H])
    (hmod : ∀ᵐ x ∂P, ‖Φ x‖ = r x) : ∀ᵐ x ∂P, Φ x = (r x : ℂ) * u x := by
  set v : Ω → ℂ := P[u | H] with hv
  have hui : Integrable u P := Integrable.of_bound hu 1 (hu1.mono fun _ h => h.le)
  have hrC : AEStronglyMeasurable[H] (fun x => (r x : ℂ)) P :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hr
  have hrui : Integrable (fun x => (r x : ℂ) * u x) P := by
    refine Integrable.of_bound ((hrC.mono hH).mul hu) 1 ?_
    filter_upwards [hr0, hr1, hu1] with x a b c
    rw [norm_mul, c, mul_one, Complex.norm_real, Real.norm_of_nonneg a.le]
    exact b
  have pull : P[fun x => (r x : ℂ) * u x | H] =ᵐ[P] fun x => (r x : ℂ) * v x := by
    have e1 : (fun x => (r x : ℂ) * u x) = r • u := funext fun x => (Complex.real_smul).symm
    have h1 : P[r • u | H] =ᵐ[P] r • v := condExp_smul_of_aestronglyMeasurable_left hr (e1 ▸ hrui) hui
    rw [e1]
    exact h1.trans (ae_of_all _ fun x => Complex.real_smul)
  have hΦv : ∀ᵐ x ∂P, Φ x = (r x : ℂ) * v x := by
    filter_upwards [h, pull] with x a b
    rw [a, b]
  have hv1 : ∀ᵐ x ∂P, ‖v x‖ = 1 := by
    filter_upwards [hΦv, hmod, hr0] with x a b c
    rw [a, norm_mul, Complex.norm_real, Real.norm_of_nonneg c.le] at b
    exact mul_left_cancel₀ c.ne' (b.trans (mul_one _).symm)
  have hvm : AEStronglyMeasurable v P := (stronglyMeasurable_condExp.mono hH).aestronglyMeasurable
  set w : Ω → ℂ := fun x => conj (v x) with hw
  have hwm : AEStronglyMeasurable[H] w P :=
    Complex.continuous_conj.comp_aestronglyMeasurable stronglyMeasurable_condExp.aestronglyMeasurable
  have hwui : Integrable (fun x => w x * u x) P := by
    refine Integrable.of_bound ((hwm.mono hH).mul hu) 1 ?_
    filter_upwards [hu1, hv1] with x a b
    rw [norm_mul, a, mul_one]
    exact (RCLike.norm_conj (v x)).trans_le b.le
  have hwv : ∀ᵐ x ∂P, w x * v x = 1 := by
    filter_upwards [hv1] with x hx
    rw [hw]
    simp only
    rw [mul_comm, Complex.mul_conj']
    rw [hx]
    norm_num
  have hint : ∫ x, w x * u x ∂P = 1 := by
    have h1 : P[fun x => w x * u x | H] =ᵐ[P] fun x => w x * v x :=
      condExp_bilin_of_aestronglyMeasurable_left (f := w) (g := u) (.mul ℝ ℂ) hwm hwui hui
    rw [← integral_condExp hH, integral_congr_ae (h1.trans hwv)]
    simp
  have hre : ∀ᵐ x ∂P, 0 ≤ 1 - (w x * u x).re := by
    filter_upwards [hu1, hv1] with x a b
    have h1 : ‖w x * u x‖ = 1 := by
      rw [norm_mul, a, mul_one]
      exact (RCLike.norm_conj (v x)).trans b
    have := Complex.re_le_norm (w x * u x)
    linarith
  have hri : Integrable (fun x => 1 - (w x * u x).re) P := (integrable_const 1).sub hwui.re
  have hzero : ∫ x, (1 - (w x * u x).re) ∂P = 0 := by
    rw [integral_sub (integrable_const 1) (show Integrable (fun x => (w x * u x).re) P from hwui.re)]
    have h1 : ∫ x, (w x * u x).re ∂P = (∫ x, w x * u x ∂P).re := integral_re hwui
    rw [h1, hint]
    simp
  have hae := (integral_eq_zero_iff_of_nonneg_ae hre hri).1 hzero
  filter_upwards [hae, hu1, hv1, hΦv, hwv] with x a b c d e
  have h1 : ‖w x * u x‖ = 1 := by
    rw [norm_mul, b, mul_one]
    exact (RCLike.norm_conj (v x)).trans c
  have h2 : (w x * u x).re = 1 := by
    have : 1 - (w x * u x).re = 0 := a
    linarith
  have h3 : w x * u x = 1 := by
    have h4 : (w x * u x).im = 0 := by
      have h5 := Complex.sq_norm (w x * u x)
      rw [h1, Complex.normSq_apply, h2] at h5
      exact mul_self_eq_zero.1 (by linarith)
    exact Complex.ext h2 h4
  have h6 : u x = v x := by
    calc u x = (w x * v x) * u x := by rw [e, one_mul]
      _ = v x * (w x * u x) := by ring
      _ = v x := by rw [h3, mul_one]
  rw [d, h6]

end IGBlueprint.PrintedP5
