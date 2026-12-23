import IGBlueprint.Fields

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology QuantumZipper
open scoped NNReal ENNReal

/-! The covariance of the zero-boundary field adds over disjoint open sets (`green_hasSum`): the dual Dirichlet norm
of a disjoint union is the sum of the norms. For the chamber decomposition of node 78.1. -/

namespace IGBlueprint.E3Green

/-- Dirichlet energy over the plane. -/
def energyAll (f : ℂ → ℝ) : ℝ := (2 * Real.pi)⁻¹ * ∫ z, ‖fderiv ℝ f z‖ ^ 2

def val (μ : Measure ℂ) (f : ℂ → ℝ) : ℝ≥0∞ := ENNReal.ofReal ((∫ x, f x ∂μ) ^ 2 / energyAll f)

def N (U : Set ℂ) (μ : Measure ℂ) : ℝ≥0∞ := ⨆ f ∈ zeroSpace U, val μ f

theorem energy_eq {U : Set ℂ} {f : ℂ → ℝ} (hf : f ∈ zeroSpace U) : dirichletEnergyOn U f = energyAll f := by
  unfold dirichletEnergyOn energyAll
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro z hz
  have : fderiv ℝ f z = 0 := by
    by_contra h
    exact hz (hf.2.2 (support_fderiv_subset ℝ h))
  simp [this]

theorem energy_nonneg (f : ℂ → ℝ) : 0 ≤ energyAll f :=
  mul_nonneg (inv_nonneg.2 (by positivity)) (integral_nonneg fun _ => by positivity)

theorem dualNormSq_eq (U : Set ℂ) (μ : Measure ℂ) : dualNormSq U (zeroSpace U) μ = N U μ := by
  unfold dualNormSq N
  refine le_antisymm (iSup₂_le fun f hf => ?_) (iSup₂_le fun f hf => ?_)
  · refine le_iSup₂_of_le f hf.1 ?_
    rw [energy_eq hf.1]; rfl
  · rcases (energy_nonneg f).lt_or_eq with h | h
    · refine le_iSup₂_of_le f ⟨hf, by rwa [energy_eq hf]⟩ ?_
      rw [energy_eq hf]; rfl
    · simp [val, ← h]

theorem N_mono {U V : Set ℂ} (h : U ⊆ V) (μ : Measure ℂ) : N U μ ≤ N V μ :=
  iSup₂_le fun f hf => le_iSup₂_of_le f ⟨hf.1, hf.2.1, hf.2.2.trans h⟩ le_rfl

theorem zero_mem (U : Set ℂ) : (0 : ℂ → ℝ) ∈ zeroSpace U :=
  ⟨contDiff_const, HasCompactSupport.zero, by simp [tsupport]⟩

theorem integ {U : Set ℂ} {f : ℂ → ℝ} (hf : f ∈ zeroSpace U) (μ : Measure ℂ) [IsFiniteMeasure μ] :
    Integrable f μ := hf.1.continuous.integrable_of_hasCompactSupport hf.2.1

theorem energy_integrable {U : Set ℂ} {f : ℂ → ℝ} (hf : f ∈ zeroSpace U) :
    Integrable fun z => ‖fderiv ℝ f z‖ ^ 2 := by
  have h1 : Continuous fun z => ‖fderiv ℝ f z‖ ^ 2 := (hf.1.continuous_fderiv (by simp)).norm.pow 2
  refine h1.integrable_of_hasCompactSupport ?_
  exact (hf.2.1.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℝ => ‖L‖ ^ 2) (by simp)

/-- A function with no energy vanishes. -/
theorem zero_of_energy {U : Set ℂ} {f : ℂ → ℝ} (hf : f ∈ zeroSpace U) (h : energyAll f = 0) : f = 0 := by
  have h1 : ∫ z, ‖fderiv ℝ f z‖ ^ 2 = 0 := by
    have hp : (2 * Real.pi)⁻¹ ≠ (0 : ℝ) := inv_ne_zero (by positivity)
    exact (mul_eq_zero.1 h).resolve_left hp
  have h2 : (fun z => ‖fderiv ℝ f z‖ ^ 2) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => by positivity) (energy_integrable hf)).1 h1
  have h3 : (fun z => ‖fderiv ℝ f z‖ ^ 2) = fun _ => 0 :=
    ((hf.1.continuous_fderiv (by simp)).norm.pow 2).ae_eq_iff_eq volume continuous_const |>.1 h2
  have h4 : ∀ z, fderiv ℝ f z = 0 := fun z => by
    have := congrFun h3 z
    simpa using this
  have h5 := is_const_of_fderiv_eq_zero (hf.1.differentiable (by simp)) h4
  have h6 : ∃ z, f z = 0 := by
    by_contra hc
    push Not at hc
    have : tsupport f = univ := eq_univ_of_forall fun z => subset_tsupport f (hc z)
    have hK : IsCompact (univ : Set ℂ) := this ▸ hf.2.1
    exact noncompact_univ ℂ hK
  obtain ⟨z, hz⟩ := h6
  funext w
  rw [h5 w z, hz]
  rfl

/-- The part of a test function in one of two disjoint open sets. -/
theorem part_mem {A B : Set ℂ} (hA : IsOpen A) (hB : IsOpen B) (hd : Disjoint A B) {f : ℂ → ℝ}
    (hf : f ∈ zeroSpace (A ∪ B)) : A.indicator f ∈ zeroSpace A := by
  have hK : IsCompact (tsupport f \ B) := hf.2.1.isCompact.diff hB
  have hKA : tsupport f \ B ⊆ A := fun z hz => (hf.2.2 hz.1).resolve_right hz.2
  have hsup : Function.support (A.indicator f) ⊆ tsupport f \ B := by
    intro z hz
    rw [Set.support_indicator] at hz
    exact ⟨subset_tsupport f hz.2, Set.disjoint_left.1 hd hz.1⟩
  have hts : tsupport (A.indicator f) ⊆ tsupport f \ B := closure_minimal hsup hK.isClosed
  refine ⟨?_, hK.of_isClosed_subset (isClosed_tsupport _) hts, hts.trans hKA⟩
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : z ∈ A
  · exact hf.1.contDiffAt.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hA.mem_nhds hz) fun w hw => indicator_of_mem hw f)
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    refine notMem_tsupport_iff_eventuallyEq.1 fun h => hz (hKA (hts h))

theorem part_add {A B : Set ℂ} (hA : IsOpen A) (hB : IsOpen B) (hd : Disjoint A B) {f : ℂ → ℝ}
    (hf : f ∈ zeroSpace (A ∪ B)) (μ : Measure ℂ) [IsFiniteMeasure μ] :
    (∫ x, f x ∂μ) = (∫ x, A.indicator f x ∂μ) + (∫ x, B.indicator f x ∂μ) ∧
      energyAll f = energyAll (A.indicator f) + energyAll (B.indicator f) := by
  have ha := part_mem hA hB hd hf
  have hb := part_mem hB hA hd.symm (union_comm A B ▸ hf)
  have hsum : f = A.indicator f + B.indicator f := by
    funext z
    rw [Pi.add_apply, ← congrFun (indicator_union_of_disjoint hd f) z]
    exact (indicator_apply_eq_self.2 fun hz =>
      image_eq_zero_of_notMem_tsupport fun h' => hz (hf.2.2 h')).symm
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [hsum]
    exact integral_add (integ ha μ) (integ hb μ)
  have hpt : ∀ z, ‖fderiv ℝ f z‖ ^ 2 = ‖fderiv ℝ (A.indicator f) z‖ ^ 2 + ‖fderiv ℝ (B.indicator f) z‖ ^ 2 := by
    intro z
    have hda : DifferentiableAt ℝ (A.indicator f) z := (ha.1.differentiable (by simp)).differentiableAt
    have hdb : DifferentiableAt ℝ (B.indicator f) z := (hb.1.differentiable (by simp)).differentiableAt
    have h1 : fderiv ℝ f z = fderiv ℝ (A.indicator f) z + fderiv ℝ (B.indicator f) z := by
      conv_lhs => rw [hsum]
      exact fderiv_add hda hdb
    have h2 : fderiv ℝ (A.indicator f) z = 0 ∨ fderiv ℝ (B.indicator f) z = 0 := by
      by_contra hc
      rw [not_or] at hc
      exact Set.disjoint_left.1 hd (ha.2.2 (support_fderiv_subset ℝ hc.1))
        (hb.2.2 (support_fderiv_subset ℝ hc.2))
    rcases h2 with h | h <;> rw [h1, h] <;> simp
  unfold energyAll
  rw [← mul_add, ← integral_add (energy_integrable ha) (energy_integrable hb)]
  exact congrArg _ (integral_congr_ae (Eventually.of_forall hpt))

theorem titu {a b c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (ha : c = 0 → a = 0) (hb : d = 0 → b = 0) :
    (a + b) ^ 2 / (c + d) ≤ a ^ 2 / c + b ^ 2 / d := by
  rcases hc.lt_or_eq with hc' | hc'
  · rcases hd.lt_or_eq with hd' | hd'
    · rw [div_add_div _ _ hc'.ne' hd'.ne', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (a * d - b * c)]
    · simp [← hd', hb hd'.symm]
  · simp [← hc', ha hc'.symm]

theorem N_union {A B : Set ℂ} (hA : IsOpen A) (hB : IsOpen B) (hd : Disjoint A B) (μ : Measure ℂ)
    [IsFiniteMeasure μ] : N (A ∪ B) μ = N A μ + N B μ := by
  refine le_antisymm (iSup₂_le fun f hf => ?_) ?_
  · have ha := part_mem hA hB hd hf
    have hb := part_mem hB hA hd.symm (union_comm A B ▸ hf)
    obtain ⟨h1, h2⟩ := part_add hA hB hd hf μ
    refine le_trans ?_ (add_le_add (le_iSup₂_of_le _ ha le_rfl) (le_iSup₂_of_le _ hb le_rfl))
    unfold val
    rw [h1, h2, ← ENNReal.ofReal_add (div_nonneg (sq_nonneg _) (energy_nonneg _))
      (div_nonneg (sq_nonneg _) (energy_nonneg _))]
    refine ENNReal.ofReal_le_ofReal (titu (energy_nonneg _) (energy_nonneg _) (fun h => ?_) (fun h => ?_))
    · rw [zero_of_energy ha h]; simp
    · rw [zero_of_energy hb h]; simp
  · unfold N
    refine ENNReal.biSup_add_biSup_le ⟨0, zero_mem A⟩ ⟨0, zero_mem B⟩ fun f hf g hg => ?_
    set a := ∫ x, f x ∂μ with ha
    set b := ∫ x, g x ∂μ with hb
    set c := a / energyAll f with hc
    set d := b / energyAll g with hd'
    set k : ℂ → ℝ := c • f + d • g with hk
    have hkm : k ∈ zeroSpace (A ∪ B) := by
      have hsm : ∀ (t : ℝ) {V : Set ℂ} {u : ℂ → ℝ}, u ∈ zeroSpace V → V ⊆ A ∪ B → t • u ∈ zeroSpace (A ∪ B) :=
        fun t V u hu hV => ⟨hu.1.const_smul t, hu.2.1.smul_left (f := fun _ => t),
          (closure_mono (Function.support_const_smul_subset t u)).trans (hu.2.2.trans hV)⟩
      have h1 := hsm c hf subset_union_left
      have h2 := hsm d hg subset_union_right
      exact ⟨h1.1.add h2.1, h1.2.1.add h2.2.1,
        (tsupport_add _ _).trans (union_subset h1.2.2 h2.2.2)⟩
    refine le_iSup₂_of_le k hkm ?_
    have hfa : A.indicator k = c • f := by
      funext z
      by_cases hz : z ∈ A
      · have : g z = 0 := image_eq_zero_of_notMem_tsupport fun h => Set.disjoint_left.1 hd hz (hg.2.2 h)
        simp [hk, indicator_of_mem hz, this]
      · have : f z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (hf.2.2 h)
        simp [indicator_of_notMem hz, this]
    have hgb : B.indicator k = d • g := by
      funext z
      by_cases hz : z ∈ B
      · have : f z = 0 := image_eq_zero_of_notMem_tsupport fun h => Set.disjoint_left.1 hd (hf.2.2 h) hz
        simp [hk, indicator_of_mem hz, this]
      · have : g z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (hg.2.2 h)
        simp [indicator_of_notMem hz, this]
    obtain ⟨h1, h2⟩ := part_add hA hB hd hkm μ
    have hsc : ∀ (t : ℝ) (u : ℂ → ℝ), (∫ x, (t • u) x ∂μ) = t * ∫ x, u x ∂μ := fun t u => by
      simp only [Pi.smul_apply, smul_eq_mul]
      exact integral_const_mul _ _
    have hen : ∀ (t : ℝ) (u : ℂ → ℝ), Differentiable ℝ u → energyAll (t • u) = t ^ 2 * energyAll u := by
      intro t u hu
      unfold energyAll
      have : ∀ z, ‖fderiv ℝ (t • u) z‖ ^ 2 = t ^ 2 * ‖fderiv ℝ u z‖ ^ 2 := fun z => by
        rw [fderiv_const_smul (hu z), norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      simp only [this, integral_const_mul]
      ring
    rw [hfa, hgb, hsc, hsc, ← ha, ← hb] at h1
    rw [hfa, hgb, hen c f (hf.1.differentiable (by simp)), hen d g (hg.1.differentiable (by simp))] at h2
    unfold val
    rw [h1, h2, ← ha, ← hb, ← ENNReal.ofReal_add (div_nonneg (sq_nonneg _) (energy_nonneg _))
      (div_nonneg (sq_nonneg _) (energy_nonneg _))]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have key : ∀ (x e : ℝ), (x / e) * x = x ^ 2 / e ∧ (x / e) ^ 2 * e = x ^ 2 / e := by
      intro x e
      rcases eq_or_ne e 0 with h | h
      · simp [h]
      · constructor <;> field_simp
    rw [hc, hd', (key a _).1, (key b _).1, (key a _).2, (key b _).2]
    generalize a ^ 2 / energyAll f = s
    generalize b ^ 2 / energyAll g = t
    rcases eq_or_ne (s + t) 0 with h | h
    · simp [h]
    · field_simp

theorem N_finset {ι : Type} (U : ι → Set ℂ) (hU : ∀ i, IsOpen (U i))
    (hd : Pairwise (Function.onFun Disjoint U)) (μ : Measure ℂ) [IsFiniteMeasure μ] (s : Finset ι) :
    N (⋃ i ∈ s, U i) μ = ∑ i ∈ s, N (U i) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, Finset.sum_empty]
    refine le_antisymm (iSup₂_le fun f hf => ?_) zero_le
    have : f = 0 := by
      funext z
      exact image_eq_zero_of_notMem_tsupport fun h => hf.2.2 h
    simp [val, this]
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha, ← ih]
    refine N_union (hU a) (isOpen_biUnion fun i _ => hU i) ?_ μ
    exact disjoint_iUnion₂_right.2 fun i hi => hd fun h => ha (h ▸ hi)

theorem N_iUnion {ι : Type} (U : ι → Set ℂ) (hU : ∀ i, IsOpen (U i))
    (hd : Pairwise (Function.onFun Disjoint U)) (μ : Measure ℂ) [IsFiniteMeasure μ] :
    N (⋃ i, U i) μ = ∑' i, N (U i) μ := by
  refine le_antisymm (iSup₂_le fun f hf => ?_) ?_
  · obtain ⟨s, hs⟩ := hf.2.1.isCompact.elim_finite_subcover U hU hf.2.2
    refine le_trans (le_iSup₂_of_le (f := fun g (_ : g ∈ zeroSpace (⋃ i ∈ s, U i)) => val μ g) f
      ⟨hf.1, hf.2.1, hs⟩ le_rfl) ?_
    change N (⋃ i ∈ s, U i) μ ≤ _
    rw [N_finset U hU hd μ s]
    exact ENNReal.sum_le_tsum s
  · refine ENNReal.summable.tsum_le_of_sum_le fun s => ?_
    rw [← N_finset U hU hd μ s]
    exact N_mono (iUnion₂_subset fun i _ => subset_iUnion U i) μ

theorem N_add_lt {U : Set ℂ} {μ ν : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμ : N U μ < ⊤)
    (hν : N U ν < ⊤) : N U (μ + ν) < ⊤ := by
  refine lt_of_le_of_lt (b := 2 * N U μ + 2 * N U ν) (iSup₂_le fun f hf => ?_) ?_
  swap
  · exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by simp) hμ, ENNReal.mul_lt_top (by simp) hν⟩
  have h1 : val μ f ≤ N U μ := le_iSup₂_of_le f hf le_rfl
  have h2 : val ν f ≤ N U ν := le_iSup₂_of_le f hf le_rfl
  refine le_trans ?_ (add_le_add (mul_le_mul_right h1 2) (mul_le_mul_right h2 2))
  unfold val
  rw [integral_add_measure (integ hf μ) (integ hf ν), show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul zero_le_two,
    ← ENNReal.ofReal_add (mul_nonneg zero_le_two (div_nonneg (sq_nonneg _) (energy_nonneg _)))
      (mul_nonneg zero_le_two (div_nonneg (sq_nonneg _) (energy_nonneg _)))]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (energy_nonneg _)
  nlinarith [sq_nonneg ((∫ x, f x ∂μ) - ∫ x, f x ∂ν)]

/-- The dual covariance adds over disjoint open sets. -/
theorem dualCov_hasSum {ι : Type} [Countable ι] (U : ι → Set ℂ) (hU : ∀ i, IsOpen (U i))
    (hd : Pairwise (Function.onFun Disjoint U)) (μ ν : Measure ℂ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : N (⋃ i, U i) μ < ⊤) (hν : N (⋃ i, U i) ν < ⊤) :
    HasSum (fun i => dualCov (U i) (zeroSpace (U i)) μ ν) (dualCov (⋃ i, U i) (zeroSpace (⋃ i, U i)) μ ν) := by
  have key : ∀ (κ : Measure ℂ) [IsFiniteMeasure κ], N (⋃ i, U i) κ < ⊤ →
      HasSum (fun i => (N (U i) κ).toReal) (N (⋃ i, U i) κ).toReal := by
    intro κ _ hκ
    have h := N_iUnion U hU hd κ
    have h' : ∑' i, N (U i) κ ≠ ⊤ := h ▸ hκ.ne
    rw [h, ENNReal.tsum_toReal_eq fun i => ENNReal.ne_top_of_tsum_ne_top h' i]
    exact (ENNReal.summable_toReal h').hasSum
  simp only [dualCov, dualNormSq_eq]
  exact (((key _ (N_add_lt hμ hν)).sub (key μ hμ)).sub (key ν hν)).div_const 2

/-- The covariance of the zero-boundary field adds over disjoint open sets. -/
theorem green_hasSum {ι : Type} [Countable ι] (U : ι → Set ℂ) (hU : ∀ i, IsOpen (U i))
    (hd : Pairwise (Function.onFun Disjoint U)) (ρ σ : ℂ → ℝ)
    [IsFiniteMeasure (testMeasPos ρ)] [IsFiniteMeasure (testMeasNeg ρ)]
    [IsFiniteMeasure (testMeasPos σ)] [IsFiniteMeasure (testMeasNeg σ)]
    (h1 : N (⋃ i, U i) (testMeasPos ρ) < ⊤) (h2 : N (⋃ i, U i) (testMeasNeg ρ) < ⊤)
    (h3 : N (⋃ i, U i) (testMeasPos σ) < ⊤) (h4 : N (⋃ i, U i) (testMeasNeg σ) < ⊤) :
    HasSum (fun i => zeroGFFTestCov (U i) ρ σ) (zeroGFFTestCov (⋃ i, U i) ρ σ) :=
  (((dualCov_hasSum U hU hd _ _ h1 h3).sub (dualCov_hasSum U hU hd _ _ h1 h4)).sub
    (dualCov_hasSum U hU hd _ _ h2 h3)).add (dualCov_hasSum U hU hd _ _ h2 h4)

end IGBlueprint.E3Green
