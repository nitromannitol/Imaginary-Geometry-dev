import MoT.POIAB

/-!
# Superposition, images, restriction, existence

Existence: `M` is a sum of finite measures `r_i p_i`, `p_i` a probability; for each `i` take a Poisson number of independent points of law `p_i`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev
open scoped NNReal ENNReal Real

universe u
namespace MoT.POIA

variable {Ω S T : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T] {N : Ω → Measure S} {M : Measure S}
  {P : Measure Ω}

/-- `IsPoisson` depends on the law of `N` only. -/
theorem of_identDistrib {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {N' : Ω' → Measure S} (h : IsPoisson N M P)
    (hi : IdentDistrib N N' P P') : IsPoisson N' M P' := by
  have := prob h
  have hm : ∀ A, MeasurableSet A → AEMeasurable (fun ω => N ω A) P := fun A hA =>
    (Measure.measurable_coe hA).comp_aemeasurable hi.aemeasurable_fst
  have hm' : ∀ A, MeasurableSet A → AEMeasurable (fun ω => N' ω A) P' := fun A hA =>
    (Measure.measurable_coe hA).comp_aemeasurable hi.aemeasurable_snd
  have he : ∀ A, MeasurableSet A → P'.map (fun ω => N' ω A) = P.map fun ω => N ω A := fun A hA =>
    (hi.comp (Measure.measurable_coe hA)).map_eq.symm
  constructor
  · intro A hA hM
    exact ⟨hm' A hA, (he A hA).trans (h.law A hA hM).map_eq⟩
  · intro n A hA hM hd
    have : IsProbabilityMeasure P' := by
      rw [← Measure.isProbabilityMeasure_map_iff hi.aemeasurable_snd, ← hi.map_eq]
      exact (Measure.isProbabilityMeasure_map_iff hi.aemeasurable_fst).2 inferInstance
    rw [iIndepFun_iff_map_fun_eq_pi_map fun i => hm' _ (hA i)]
    have h1 := (iIndepFun_iff_map_fun_eq_pi_map fun i => hm _ (hA i)).1 (h.indep n A hA hM hd)
    have h2 : P.map (fun ω i => N ω (A i)) = P'.map fun ω i => N' ω (A i) :=
      (hi.comp (measurable_pi_iff.2 fun i => Measure.measurable_coe (hA i))).map_eq
    rw [← h2, h1]
    simp_rw [he _ (hA _)]

/-- Restriction. -/
theorem restr (h : IsPoisson N M P) {A : Set S} (hA : MeasurableSet A) :
    IsPoisson (fun ω => (N ω).restrict A) (M.restrict A) P where
  law B hB hM := by
    simp only [Measure.restrict_apply hB] at hM ⊢
    exact h.law _ (hB.inter hA) hM
  indep n B hB hM hd := by
    simp only [Measure.restrict_apply (hB _)] at hM ⊢
    exact h.indep n _ (fun i => (hB i).inter hA) hM fun i j hij => (hd hij).mono inter_subset_left inter_subset_left

/-- Images. -/
theorem image (h : IsPoisson N M P) {φ : S → T} (hφ : Measurable φ) : IsPoisson (fun ω => (N ω).map φ) (M.map φ) P where
  law B hB hM := by
    simp only [Measure.map_apply hφ hB] at hM ⊢
    exact h.law _ (hφ hB) hM
  indep n B hB hM hd := by
    simp only [Measure.map_apply hφ (hB _)] at hM ⊢
    exact h.indep n _ (fun i => hφ (hB i)) hM fun i j hij => (hd hij).preimage φ

theorem aem_int (hN : AEMeasurable N P) {f : S → ℝ≥0∞} (hf : Measurable f) : AEMeasurable (fun ω => ∫⁻ x, f x ∂N ω) P :=
  (Measure.measurable_lintegral hf).comp_aemeasurable hN

/-- Superposition of two. -/
theorem add {N' : Ω → Measure S} {M' : Measure S} [SigmaFinite M] [SigmaFinite M'] (h : IsPoisson N M P)
    (h' : IsPoisson N' M' P) (hN : AEMeasurable N P) (hN' : AEMeasurable N' P) (hi : IndepFun N N' P) :
    IsPoisson (fun ω => N ω + N' ω) (M + M') P := by
  refine of_lap (fun A hA _ => ?_) fun f hf => ?_
  · simp only [Measure.add_apply]
    exact ((Measure.measurable_coe hA).comp_aemeasurable hN).add ((Measure.measurable_coe hA).comp_aemeasurable hN')
  · simp only [lintegral_add_measure, nexp_add]
    have hg : Measurable fun n : Measure S => nexp (∫⁻ x, f x ∂n) := measurable_nexp.comp (Measure.measurable_lintegral hf)
    have := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' (hg.comp_aemeasurable hN) (hg.comp_aemeasurable hN') (hi.comp hg hg)
    simp only [Function.comp] at this
    rw [this, lap h hf, lap h' hf]

/-- Countable superposition. -/
theorem sum {ι : Type*} [Countable ι] {N : ι → Ω → Measure S} {M : ι → Measure S} [∀ i, SigmaFinite (M i)]
    (h : ∀ i, IsPoisson (N i) (M i) P) (hN : ∀ i, AEMeasurable (N i) P) (hi : iIndepFun N P) :
    IsPoisson (fun ω => Measure.sum fun i => N i ω) (Measure.sum M) P := by
  have := hi.isProbabilityMeasure
  refine of_lap (fun A hA _ => ?_) fun f hf => ?_
  · simp only [Measure.sum_apply _ hA]
    exact AEMeasurable.tsum fun i => (Measure.measurable_coe hA).comp_aemeasurable (hN i)
  · simp only [lintegral_sum_measure]
    obtain ⟨F, hF⟩ := exists_seq_tendsto (atTop : Filter (Finset ι))
    have hg : Measurable fun n : Measure S => nexp (∫⁻ x, f x ∂n) := measurable_nexp.comp (Measure.measurable_lintegral hf)
    have h1 : Tendsto (fun n => ∫⁻ ω, nexp (∑ i ∈ F n, ∫⁻ x, f x ∂N i ω) ∂P) atTop
        (𝓝 (∫⁻ ω, nexp (∑' i, ∫⁻ x, f x ∂N i ω) ∂P)) :=
      tendsto_lintegral_nexp (fun n => Finset.aemeasurable_fun_sum _ fun i _ => aem_int (hN i) hf)
        (.of_forall fun ω => ENNReal.summable.hasSum.comp hF)
    have h2 : Tendsto (fun n => nexp (∑ i ∈ F n, ∫⁻ x, (1 - nexp (f x)) ∂M i)) atTop
        (𝓝 (nexp (∑' i, ∫⁻ x, (1 - nexp (f x)) ∂M i))) :=
      (continuous_nexp.tendsto _).comp (ENNReal.summable.hasSum.comp hF)
    refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
    simp_rw [nexp_sum]
    have h3 := lintegral_prod_indep ((hi.comp (fun _ n => nexp (∫⁻ x, f x ∂n)) fun _ => hg).precomp
      (Subtype.val_injective (p := fun i => i ∈ F n))) fun i => hg.comp_aemeasurable (hN i)
    simp only [Function.comp] at h3
    have h4 : ∀ ω, ∏ i ∈ F n, nexp (∫⁻ x, f x ∂N i ω) = ∏ i : {i // i ∈ F n}, nexp (∫⁻ x, f x ∂N i ω) := fun ω =>
      (Finset.prod_coe_sort (F n) fun i => nexp (∫⁻ x, f x ∂N i ω)).symm
    simp_rw [h4]
    rw [h3, ← Finset.prod_coe_sort (F n)]
    exact Finset.prod_congr rfl fun i _ => (lap (h i) hf).symm

/-! ## Construction -/

/-- The point measure of the first `ω.1` points of a sequence. -/
def piece (ω : ℕ × (ℕ → S)) : Measure S := Measure.sum fun j => if j < ω.1 then Measure.dirac (ω.2 j) else 0

theorem measurable_piece : Measurable (piece : ℕ × (ℕ → S) → Measure S) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  simp only [piece, Measure.sum_apply _ hA]
  refine Measurable.tsum fun j => ?_
  have h1 : ∀ ω : ℕ × (ℕ → S), (if j < ω.1 then Measure.dirac (ω.2 j) else 0 : Measure S) A =
      if j < ω.1 then A.indicator 1 (ω.2 j) else 0 := by
    intro ω
    split_ifs <;> simp [Measure.dirac_apply' _ hA]
  simp_rw [h1]
  exact Measurable.ite (measurableSet_lt measurable_const measurable_fst)
    ((measurable_one.indicator hA).comp ((measurable_pi_apply j).comp measurable_snd)) measurable_const

theorem lintegral_piece {f : S → ℝ≥0∞} (hf : Measurable f) (ω : ℕ × (ℕ → S)) :
    ∫⁻ x, f x ∂piece ω = ∑ j ∈ Finset.range ω.1, f (ω.2 j) := by
  rw [piece, lintegral_sum_measure, tsum_eq_sum (s := Finset.range ω.1)]
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [ite_eq_left (Finset.mem_range.1 hj), lintegral_dirac' _ hf]
  · intro j hj
    rw [ite_eq_right fun h => hj (Finset.mem_range.2 h), lintegral_zero_measure]

/-- A Poisson number of independent points. -/
theorem isPoisson_piece (r : ℝ≥0) (p : Measure S) [IsProbabilityMeasure p] :
    IsPoisson piece ((r : ℝ≥0∞) • p) ((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => p)) := by
  refine of_lap (fun A hA _ => ((Measure.measurable_coe hA).comp measurable_piece).aemeasurable) fun f hf => ?_
  have hg : Measurable fun x => nexp (f x) := measurable_nexp.comp hf
  have hm : Measurable fun ω : ℕ × (ℕ → S) => nexp (∫⁻ x, f x ∂piece ω) :=
    (measurable_nexp.comp (Measure.measurable_lintegral hf)).comp measurable_piece
  have hq : ∫⁻ x, nexp (f x) ∂p ≤ 1 := by
    simpa using lintegral_mono (μ := p) fun x => nexp_le_one (f x)
  rw [lintegral_prod _ hm.aemeasurable]
  have h1 : ∀ k : ℕ, ∫⁻ x, nexp (∫⁻ y, f y ∂piece (k, x)) ∂Measure.infinitePi (fun _ : ℕ => p) = (∫⁻ x, nexp (f x) ∂p) ^ k := by
    intro k
    simp_rw [lintegral_piece hf, nexp_sum]
    have h2 := lintegral_prod_eq_prod_lintegral_of_indepFun (Finset.range k) (fun (j : ℕ) (x : ℕ → S) => nexp (f (x j)))
      (iIndepFun_infinitePi (P := fun _ : ℕ => p) (X := fun _ x => nexp (f x)) fun _ => hg) fun j => hg.comp (measurable_pi_apply j)
    rw [h2]
    have h3 : ∀ j : ℕ, ∫⁻ x : ℕ → S, nexp (f (x j)) ∂Measure.infinitePi (fun _ : ℕ => p) = ∫⁻ x, nexp (f x) ∂p := fun j =>
      (measurePreserving_eval_infinitePi (fun _ : ℕ => p) j).lintegral_comp hg
    simp [h3]
  simp_rw [h1]
  rw [lintegral_pow_poisson r hq, lintegral_smul_measure, lintegral_sub hg (ne_top_of_le_ne_top ENNReal.one_ne_top hq)
    (.of_forall fun x => nexp_le_one _)]
  simp [mul_comm]

/-- **The construction**: independent pieces, `i ∈ ℕ`, each with a Poisson number (mean `r i`) of independent points of law `p i`. -/
theorem isPoisson_sample (r : ℕ → ℝ≥0) (p : ℕ → Measure S) [∀ i, IsProbabilityMeasure (p i)] :
    IsPoisson (fun ω : ℕ → ℕ × (ℕ → S) => Measure.sum fun i => piece (ω i)) (Measure.sum fun i => (r i : ℝ≥0∞) • p i)
      (Measure.infinitePi fun i => (poissonMeasure (r i)).prod (Measure.infinitePi fun _ : ℕ => p i)) := by
  have : ∀ i, SigmaFinite ((r i : ℝ≥0∞) • p i) := fun i => by
    have : IsFiniteMeasure ((r i : ℝ≥0∞) • p i) := inferInstanceAs (IsFiniteMeasure (r i • p i))
    infer_instance
  refine sum (N := fun i (ω : ℕ → ℕ × (ℕ → S)) => piece (ω i)) (fun i => ?_)
    (fun i => (measurable_piece.comp (measurable_pi_apply i)).aemeasurable) ?_
  · refine of_identDistrib (isPoisson_piece (r i) (p i)) ⟨measurable_piece.aemeasurable,
      (measurable_piece.comp (measurable_pi_apply i)).aemeasurable, ?_⟩
    have h1 := (measurePreserving_eval_infinitePi
      (fun i => (poissonMeasure (r i)).prod (Measure.infinitePi fun _ : ℕ => p i)) i).map_eq
    conv_lhs => rw [← h1]
    exact Measure.map_map measurable_piece (measurable_pi_apply i)
  · exact iIndepFun_infinitePi (P := fun i => (poissonMeasure (r i)).prod (Measure.infinitePi fun _ : ℕ => p i))
      (X := fun _ => piece) fun _ => measurable_piece

theorem measurable_sample : Measurable fun ω : ℕ → ℕ × (ℕ → S) => (Measure.sum fun i => piece (ω i) : Measure S) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  simp only [Measure.sum_apply _ hA]
  exact Measurable.tsum fun i => (Measure.measurable_coe hA).comp (measurable_piece.comp (measurable_pi_apply i))

/-- **Existence.** -/
theorem exists_aux {S : Type u} [MeasurableSpace S] (M : Measure S) [SigmaFinite M] :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P : Measure Ω') (N : Ω' → Measure S), IsProbabilityMeasure P ∧ Measurable N ∧
      IsPoisson N M P := by
  classical
  rcases isEmpty_or_nonempty S with hS | ⟨⟨s₀⟩⟩
  · refine ⟨PUnit, inferInstance, Measure.dirac PUnit.unit, fun _ => 0, inferInstance, measurable_const, ?_⟩
    refine of_lap (fun A _ _ => by simp) fun f _ => ?_
    rw [Measure.eq_zero_of_isEmpty M]
    simp
  let m : ℕ → Measure S := fun j => M.restrict (disjointed (spanningSets M) j)
  have hm : ∀ j, IsFiniteMeasure (m j) := fun j => ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (disjointed_subset _ j)).trans_lt (measure_spanningSets_lt_top M j)⟩
  let p : ℕ → Measure S := fun j => if m j univ = 0 then Measure.dirac s₀ else (m j univ)⁻¹ • m j
  have hp : ∀ j, IsProbabilityMeasure (p j) := by
    intro j
    simp only [p]
    split_ifs with h
    · infer_instance
    · exact ⟨by simp [ENNReal.inv_mul_cancel h (measure_ne_top _ _)]⟩
  have hsum : (Measure.sum fun j => (((m j univ).toNNReal : ℝ≥0) : ℝ≥0∞) • p j) = M := by
    have h1 : ∀ j, (((m j univ).toNNReal : ℝ≥0) : ℝ≥0∞) • p j = m j := by
      intro j
      rw [ENNReal.coe_toNNReal (measure_ne_top _ _)]
      simp only [p]
      split_ifs with h
      · rw [h, zero_smul, Measure.measure_univ_eq_zero.1 h]
      · rw [smul_smul, ENNReal.mul_inv_cancel h (measure_ne_top _ _), one_smul]
    simp_rw [h1]
    exact sum_restrict_disjointed_spanningSets M M
  have h := isPoisson_sample (fun j => (m j univ).toNNReal) p
  rw [hsum] at h
  exact ⟨_, _, _, _, prob h, measurable_sample, h⟩

end MoT.POIA
