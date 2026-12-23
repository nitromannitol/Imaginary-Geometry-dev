import Mathlib

/-! Conditional expectations of finite products over an independent family. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
namespace IGBlueprint.Lib.N5_3Fin

variable {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {α β : ι → Type} [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]

/-- **Factors of an independent family are conditioned one at a time.** Each factor `g i (W i)`
has conditional expectation `f i (y i (W i))` given `y i (W i)`; then the product over a finite
set has the product as conditional expectation given the whole family `y i (W i)`. -/
theorem setIntegral_prod_indep {W : ∀ i, Ω → α i} (hW : ∀ i, Measurable (W i))
    (hind : iIndepFun W μ) {y : ∀ i, α i → β i} (hy : ∀ i, Measurable (y i)) (T : Finset ι)
    {g : ∀ i, α i → ℂ} {f : ∀ i, β i → ℂ} (hg : ∀ i, Measurable (g i)) (hf : ∀ i, Measurable (f i))
    (hg1 : ∀ i x, ‖g i x‖ ≤ 1) (hf1 : ∀ i x, ‖f i x‖ ≤ 1)
    (h : ∀ i ∈ T, ∀ A : Set (β i), MeasurableSet A →
      ∫ ω in (fun ω => y i (W i ω)) ⁻¹' A, g i (W i ω) ∂μ =
        ∫ ω in (fun ω => y i (W i ω)) ⁻¹' A, f i (y i (W i ω)) ∂μ)
    {A : Set (∀ i, β i)} (hA : MeasurableSet A) :
    ∫ ω in (fun ω i => y i (W i ω)) ⁻¹' A, ∏ i ∈ T, g i (W i ω) ∂μ =
      ∫ ω in (fun ω i => y i (W i ω)) ⁻¹' A, ∏ i ∈ T, f i (y i (W i ω)) ∂μ := by
  classical
  have hY : Measurable fun (ω : Ω) (i : ι) => y i (W i ω) :=
    measurable_pi_iff.2 fun i => (hy i).comp (hW i)
  have hb : ∀ {γ : ι → Type} (q : ∀ i, γ i → ℂ) (Z : ∀ i, Ω → γ i), (∀ i x, ‖q i x‖ ≤ 1) →
      ∀ ω, ‖∏ i ∈ T, q i (Z i ω)‖ ≤ 1 := fun q Z hq ω => by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => hq i _
  have hG : Integrable (fun ω => ∏ i ∈ T, g i (W i ω)) μ :=
    Integrable.of_bound (Finset.measurable_prod T
      fun i _ => (hg i).comp (hW i)).aestronglyMeasurable 1 (Eventually.of_forall (hb g W hg1))
  have hF : Integrable (fun ω => ∏ i ∈ T, f i (y i (W i ω))) μ :=
    Integrable.of_bound (Finset.measurable_prod T
      fun i _ => (hf i).comp ((hy i).comp (hW i))).aestronglyMeasurable 1
      (Eventually.of_forall (hb f (fun i ω => y i (W i ω)) hf1))
  -- rectangles
  have basic : ∀ B ∈ squareCylinders fun i => {s : Set (β i) | MeasurableSet s},
      ∫ ω in (fun ω i => y i (W i ω)) ⁻¹' B, ∏ i ∈ T, g i (W i ω) ∂μ =
        ∫ ω in (fun ω i => y i (W i ω)) ⁻¹' B, ∏ i ∈ T, f i (y i (W i ω)) ∂μ := by
    rintro B ⟨s, t, ht, rfl⟩
    have ht' : ∀ i, MeasurableSet (t i) := fun i => ht i (mem_univ i)
    have hB : MeasurableSet ((fun ω i => y i (W i ω)) ⁻¹' (s : Set ι).pi t) :=
      hY (MeasurableSet.pi s.countable_toSet fun i _ => ht' i)
    let r := s ∪ T
    let t' : ∀ i, Set (β i) := fun i => if i ∈ s then t i else univ
    have ht'' : ∀ i, MeasurableSet (t' i) := fun i => by
      simp only [t']; split_ifs; exacts [ht' i, MeasurableSet.univ]
    have key : ∀ q : ∀ i, α i → ℂ, (∀ i, Measurable (q i)) →
        ∫ ω in (fun ω i => y i (W i ω)) ⁻¹' (s : Set ι).pi t, ∏ i ∈ T, q i (W i ω) ∂μ =
          ∏ i : r, ∫ ω in (fun ω => y i (W i ω)) ⁻¹' t' i,
            (if (i : ι) ∈ T then q i (W i ω) else 1) ∂μ := by
      intro q hq
      have h1 : ∀ i : r, ∫ ω in (fun ω => y i (W i ω)) ⁻¹' t' i,
          (if (i : ι) ∈ T then q i (W i ω) else 1) ∂μ =
          ∫ ω, ((y i) ⁻¹' t' i).indicator (fun x => if (i : ι) ∈ T then q i x else 1) (W i ω) ∂μ :=
        fun i => by
          have hs : MeasurableSet ((fun ω => y i (W i ω)) ⁻¹' t' i) := ((hy i).comp (hW i)) (ht'' i)
          rw [← integral_indicator hs]
          rfl
      simp only [h1]
      have h2 := (hind.precomp (g := ((↑) : r → ι)) Subtype.val_injective).integral_fun_prod_comp
        (f := fun i : r => ((y i) ⁻¹' t' i).indicator fun x => if (i : ι) ∈ T then q i x else 1)
        (fun i => (hW i).aemeasurable) fun i => (Measurable.indicator (by
          split_ifs; exacts [hq i, measurable_const]) (hy i (ht'' i))).aestronglyMeasurable
      refine Eq.trans ?_ h2
      rw [← integral_indicator hB]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      by_cases hω : ω ∈ (fun ω i => y i (W i ω)) ⁻¹' (s : Set ι).pi t
      · simp only [indicator_of_mem hω]
        have h3 : ∀ i : r, ((y i) ⁻¹' t' i).indicator
            (fun x => if (i : ι) ∈ T then q i x else 1) (W i ω) =
            if (i : ι) ∈ T then q i (W i ω) else 1 := fun i => by
          refine indicator_of_mem ?_ _
          simp only [mem_preimage, t']
          split_ifs with hi
          · exact hω i hi
          · exact mem_univ _
        simp only [h3]
        rw [Finset.prod_coe_sort r fun i => if i ∈ T then q i (W i ω) else 1, Finset.prod_ite_mem,
          Finset.inter_eq_right.2 Finset.subset_union_right]
      · simp only [indicator_of_notMem hω]
        obtain ⟨i, hi, hn⟩ : ∃ i ∈ s, y i (W i ω) ∉ t i := by
          by_contra hc
          push Not at hc
          exact hω fun i hi => hc i hi
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ (⟨i, Finset.mem_union_left T hi⟩ : r)) ?_
        refine indicator_of_notMem ?_ _
        simp only [mem_preimage, t', ite_eq_left hi]
        exact hn
    rw [key g hg, key (fun i x => f i (y i x)) fun i => (hf i).comp (hy i)]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : (i : ι) ∈ T
    · simp only [ite_eq_left hi]
      exact h i hi _ (ht'' i)
    · simp only [ite_eq_right hi]
  refine MeasurableSpace.induction_on_inter
    (C := fun B _ => ∫ ω in (fun ω i => y i (W i ω)) ⁻¹' B, ∏ i ∈ T, g i (W i ω) ∂μ =
        ∫ ω in (fun ω i => y i (W i ω)) ⁻¹' B, ∏ i ∈ T, f i (y i (W i ω)) ∂μ)
    generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet)
      fun _ => MeasurableSet.univ) (by simp) basic ?_ ?_ A hA
  · intro B hB hB'
    have hu := basic univ ⟨∅, fun _ => univ, fun _ _ => MeasurableSet.univ, by simp⟩
    simp only [preimage_univ, setIntegral_univ] at hu
    rw [preimage_compl, setIntegral_compl (hY hB) hG, setIntegral_compl (hY hB) hF, hB', hu]
  · intro B hd hB hB'
    rw [preimage_iUnion, integral_iUnion (fun i => hY (hB i))
      (fun i j hij => (hd hij).preimage _) hG.integrableOn,
      integral_iUnion (fun i => hY (hB i)) (fun i j hij => (hd hij).preimage _) hF.integrableOn]
    exact tsum_congr hB'

end IGBlueprint.Lib.N5_3Fin
