import IGBlueprint.Lib.N4_1DiffInt

/-! # Node 4.1, fact 5: the mean of one side as a limit of active means at protected stops

`σ` is a stop, `φ` a test, `m` the tested mean at `σ` (`HasMean`, here in the form `hm`). At level `k`
the test is a finite sum of pieces `ψ k i` without cancellation, each with a stop `T k i ≤ σ` that
protects it. If every point of the support which is not swallowed at a time `u < σ` is in the end only
in pieces that are stopped after `u`, then the sum of the active means at the stops tends to `m` in
measure (`tendsto_sum_cmT`).

By `prot_cmT_eq` and `si_cut` the difference is the integral of `integrandₖ = ∫ ρₖ P_u`, where
`ρₖ = φ - ∑ ψ k i 1{u < T k i}` tends to zero pointwise off the swallowed points and is dominated by
`|φ|`; the isometry and dominated convergence (`tendsto_energy`) finish. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Function ProbabilityTheory
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N4_1Diff

open IGBlueprint IGBlueprint.Lib.N2_2Green IGBlueprint.Lib.N2_2Adapt IGBlueprint.Lib.N2_2Ito
  IGBlueprint.Lib.N2_2Integrand QuantumZipper InteractingSLE InteractingSLE.Coupling InteractingSLE.Ito

/-- A test is dominated by a nonnegative test on the same window. -/
theorem exists_dom {V : Window} (φ : Test V) : ∃ φ' : Test V, ∀ z, |φ z| ≤ φ' z := by
  have hK : IsCompact (tsupport φ) := φ.hasCompactSupport
  obtain ⟨O, hO, hKO, hOV, hOc⟩ := exists_open_between_and_isCompact_closure hK V.isOpen
    φ.tsupport_subset
  obtain ⟨χ, hχ, hχr, hχs, hχ1⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hO
    (isClosed_tsupport φ) hKO
  have hcs : HasCompactSupport χ := by
    rw [HasCompactSupport, tsupport, hχs]; exact hOc
  obtain ⟨C, hC⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
  have h0 : ∀ z, 0 ≤ χ z := fun z => (hχr ⟨z, rfl⟩).1
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  let g : Test V := ⟨χ, hχ, hcs, by rw [tsupport, hχs]; exact hOV⟩
  refine ⟨C • g, fun z => ?_⟩
  show |φ z| ≤ C * χ z
  by_cases hz : z ∈ tsupport φ
  · rw [(hχ1 z).1 hz, mul_one]; exact hC z
  · rw [image_eq_zero_of_notMem_tsupport hz, abs_zero]
    exact mul_nonneg hC0 (h0 z)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ}

/-- The Poisson factor of a good path has a sign. -/
theorem pkW_nonpos (hC : Ev q w P F X B) {ω : Ω} (hω : ω ∈ goodSet P X) {u : ℝ} (hu : 0 ≤ u) (z : ℂ) :
    pkW (drvW X) (drvζ X) (goodSet P X) u (z, ω) ≤ 0 := by
  obtain ⟨hgen, hcont, hW0⟩ := (goodSet_spec hC).2.2 ω hω
  by_cases hc : ω ∈ goodSet P X ∧ ENNReal.ofReal u < drvζ X ω ∧ z ∈ QuantumZipper.H
  · obtain ⟨r, hr1, hr2⟩ := exists_between_life (d := u.toNNReal) (T := (X ω).life) hc.2.1
    obtain ⟨W', η', T', htT', hg, heq, -⟩ :=
      InteractingSLE.IsGeneratingTrace.exists_genTrace hgen hcont hW0 hr2
    have huT : u < T' := by
      refine lt_trans ?_ htT'
      have := NNReal.coe_lt_coe.2 hr1
      rwa [Real.coe_toNNReal u hu] at this
    have h1 := chordPoisson_eq_pkW X (goodSet P X) hω hu z
    rw [chordPoisson_eq heq hu huT hc.2.1 hc.2.2, neg_inj] at h1
    rw [← h1]
    exact pk_nonpos hg.1 hc.2.2 hu
  · refine le_of_eq ?_
    unfold pkW
    exact if_neg hc

/-- The integrand of a dominating test is the integral of the absolute values. -/
theorem integral_abs_le (hC : Ev q w P F X B) {ω : Ω} (hω : ω ∈ goodSet P X) {u : ℝ} (hu : 0 ≤ u)
    {φ φ' : HTest} (h : ∀ z, |φ z| ≤ φ' z)
    (i1 : Integrable fun z => φ z * pkW (drvW X) (drvζ X) (goodSet P X) u (z, ω))
    (i2 : Integrable fun z => φ' z * pkW (drvW X) (drvζ X) (goodSet P X) u (z, ω)) :
    ∫ z, |φ z * pkW (drvW X) (drvζ X) (goodSet P X) u (z, ω)| ≤ integrand P X φ' ω u := by
  simp only [integrand, testPk]
  rw [← integral_neg]
  refine integral_mono i1.abs i2.neg fun z => ?_
  have hp := pkW_nonpos hC hω hu z
  simp only
  rw [abs_mul, abs_of_nonpos hp, ← mul_neg]
  exact mul_le_mul_of_nonneg_right (h z) (by linarith)

/-- **The energy of the remainder tends to zero.** -/
theorem tendsto_energy (hC : Ev q w P F X B) {σ : Ω → ℝ≥0} (hσ : Measurable (stopE σ)) {φ : HTest}
    {ι : ℕ → Type} [∀ k, Fintype (ι k)] {ψ : ∀ k, ι k → HTest} {T : ∀ k, ι k → Ω → ℝ≥0}
    (hsum : ∀ k z, ∑ i, ψ k i z = φ z) (habs : ∀ k z, ∑ i, |ψ k i z| ≤ |φ z|)
    (hT : ∀ k i, IsStoppingTime (filt F P) (stopE (T k i)))
    (hex : ∀ᵐ ω ∂P, ∀ u : ℝ, 0 < u → u < σ ω → ∀ z, φ z ≠ 0 →
      pkW (drvW X) (drvζ X) (goodSet P X) u (z, ω) ≠ 0 →
      ∀ᶠ k in atTop, ∀ i, ψ k i z ≠ 0 → u < T k i ω) :
    Tendsto (fun k => ∫ ω, N2_2Ito.Qf (fun ω u => integrand P X φ ω u +
      -∑ i, cutG (integrand P X (ψ k i)) (T k i) ω u) (stopE σ) ω ∂P) atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := hC.1
  obtain ⟨φ', hφ'⟩ := exists_dom φ
  set H : ℕ → Ω → ℝ → ℝ := fun k ω u => integrand P X φ ω u +
      -∑ i, cutG (integrand P X (ψ k i)) (T k i) ω u with hH
  have hint : ∀ k, ∃ K, IsIntegrand (filt F P) (H k) K := fun k => by
    have hs : ∀ s : Finset (ι k), ∃ K, IsIntegrand (filt F P)
        (fun ω u => ∑ i ∈ s, cutG (integrand P X (ψ k i)) (T k i) ω u) K := fun s => by
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact ⟨_, isIntegrand_zero⟩
      | insert i s hi ih =>
        obtain ⟨K, hK⟩ := ih
        simp only [Finset.sum_insert hi]
        exact ⟨_, isIntegrand_add (isIntegrand_cutG hC (hT k i) (ψ k i)) hK⟩
    obtain ⟨K, hK⟩ := hs Finset.univ
    exact ⟨_, isIntegrand_add (isIntegrand_coupling hC φ) (isIntegrand_neg hK)⟩
  have hmeas : ∀ k, Measurable fun p : ℝ × Ω => H k p.2 p.1 := fun k => by
    refine (measurable_integrand_uncurry hC φ).add (Finset.measurable_sum _ fun i _ => ?_).neg
    have hTm : Measurable (T k i) := by
      have := ((hT k i).measurable').ennreal_toNNReal
      simpa [stopE] using this
    exact (measurable_integrand_uncurry hC (ψ k i)).indicator
      (measurableSet_lt measurable_fst (measurable_subtype_coe.comp (hTm.comp measurable_snd)))
  have hB' := isIntegrand_coupling hC φ'
  -- pointwise facts at almost every time
  have hpt : ∀ᵐ ω ∂P, ∀ᵐ u ∂(volume.restrict (below (stopE σ) ω ∩ Ioi 0)),
      (∀ k, |H k ω u| ≤ integrand P X φ' ω u) ∧ Tendsto (fun k => H k ω u) atTop (𝓝 0) := by
    have hg : ∀ᵐ ω ∂P, ω ∈ goodSet P X := ae_iff.2 (goodSet_spec hC).2.1
    filter_upwards [hg, hex] with ω hω hexω
    have hsub : below (stopE σ) ω ∩ Ioi 0 ⊆ Ioi 0 := inter_subset_right
    have a1 : ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))), ∀ k i,
        Integrable (fun z => ψ k i z * pkW (drvW X) (drvζ X) (goodSet P X) u (z, ω)) :=
      ae_all_iff.2 fun k => ae_all_iff.2 fun i => ae_integrable_testPk hC hω (ψ k i)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub a1,
      ae_restrict_of_ae_restrict_of_subset hsub (ae_integrable_testPk hC hω φ),
      ae_restrict_of_ae_restrict_of_subset hsub (ae_integrable_testPk hC hω φ'),
      ae_restrict_mem ((measurableSet_below _ ω).inter measurableSet_Ioi)] with u i1 i2 i3 hu
    have hu0 : 0 < u := hu.2
    have huσ : u < σ ω := by
      have := max_lt_of_ofReal_lt (s := σ ω) hu.1
      rwa [max_eq_left hu0.le] at this
    set p : ℂ → ℝ := fun z => pkW (drvW X) (drvζ X) (goodSet P X) u (z, ω) with hp
    set ρ : ℕ → ℂ → ℝ := fun k z => φ z - ∑ i, if u < T k i ω then ψ k i z else 0 with hρ
    have e1 : ∀ k, H k ω u = -∫ z, ρ k z * p z := by
      intro k
      have e2 : ∀ i, cutG (integrand P X (ψ k i)) (T k i) ω u =
          -∫ z, (if u < T k i ω then ψ k i z else 0) * p z := fun i => by
        by_cases hc : u < T k i ω
        · simp only [cutG, indicator_of_mem (show u ∈ Iio (T k i ω : ℝ) from hc), hc, ite_true]
          rfl
        · simp only [cutG, indicator_of_notMem (show u ∉ Iio (T k i ω : ℝ) from hc), hc, ite_false,
            zero_mul, integral_zero, neg_zero]
      have i4 : ∀ i, Integrable fun z => (if u < T k i ω then ψ k i z else 0) * p z := fun i => by
        by_cases hc : u < T k i ω
        · simp only [hc, ite_true]; exact i1 k i
        · simp only [hc, ite_false, zero_mul]; exact integrable_zero _ _ _
      simp only [hH, hρ, sub_mul, Finset.sum_mul]
      rw [integral_sub i2 (integrable_finsetSum _ fun i _ => i4 i), integral_finsetSum _ fun i _ => i4 i]
      simp only [e2, Finset.sum_neg_distrib, neg_neg]
      simp only [integrand, testPk]
      ring
    have hρle : ∀ k z, |ρ k z| ≤ |φ z| := fun k z => by
      have : ρ k z = ∑ i, if u < T k i ω then 0 else ψ k i z := by
        simp only [hρ]
        rw [← hsum k z, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
      rw [this]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans (habs k z))
      split_ifs
      · rw [abs_zero]; exact abs_nonneg _
      · exact le_rfl
    refine ⟨fun k => ?_, ?_⟩
    · rw [e1, abs_neg]
      refine (abs_integral_le_integral_abs).trans (le_trans ?_ (integral_abs_le hC hω hu0.le hφ' i2 i3))
      refine integral_mono_of_nonneg (Eventually.of_forall fun z => abs_nonneg _) i2.abs
        (Eventually.of_forall fun z => ?_)
      simp only [abs_mul]
      exact mul_le_mul_of_nonneg_right (hρle k z) (abs_nonneg _)
    · simp only [e1]
      rw [← neg_zero, ← integral_zero ℂ ℝ]
      refine (tendsto_integral_of_dominated_convergence (fun z => |φ z * p z|) (fun k => ?_) i2.abs
        (fun k => Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)).neg
      · have i4 : ∀ i, Integrable fun z => (if u < T k i ω then ψ k i z else 0) * p z := fun i => by
          by_cases hc : u < T k i ω
          · simp only [hc, ite_true]; exact i1 k i
          · simp only [hc, ite_false, zero_mul]; exact integrable_zero _ _ _
        simp only [hρ, sub_mul, Finset.sum_mul]
        exact (i2.sub (integrable_finsetSum _ fun i _ => i4 i)).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right (hρle k z) (abs_nonneg _)
      · by_cases hφz : φ z = 0
        · have : ∀ k, ρ k z * p z = 0 := fun k => by
            have := hρle k z
            rw [hφz, abs_zero] at this
            rw [abs_nonpos_iff.1 this, zero_mul]
          simp only [this]; exact tendsto_const_nhds
        by_cases hpz : p z = 0
        · simp only [hpz, mul_zero]; exact tendsto_const_nhds
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hexω u hu0 huσ z hφz hpz] with k hk
        have : ρ k z = 0 := by
          simp only [hρ]
          rw [← hsum k z, ← Finset.sum_sub_distrib]
          refine Finset.sum_eq_zero fun i _ => ?_
          by_cases h0 : ψ k i z = 0
          · simp [h0]
          · simp [hk i h0]
        rw [this, zero_mul]
  -- dominated convergence in time, then on the sample space
  have hset : ∀ ω, MeasurableSet (below (stopE σ) ω ∩ Ioi 0) := fun ω =>
    (measurableSet_below _ ω).inter measurableSet_Ioi
  have i5 : ∀ ω, Integrable (fun u => integrand P X φ' ω u ^ 2)
      (volume.restrict (below (stopE σ) ω ∩ Ioi 0)) := fun ω =>
    (hB'.memLp ω).integrable_sq.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)
  have hbd : ∀ᵐ ω ∂P, ∀ k, N2_2Ito.Qf (H k) (stopE σ) ω ≤ greenCov (points hWin) φ' φ' := by
    filter_upwards [hpt] with ω hω k
    refine le_trans ?_ (hB'.bound ω)
    refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun u => sq_nonneg _) (i5 ω) ?_)
      (setIntegral_mono_set (hB'.memLp ω).integrable_sq (Eventually.of_forall fun u => sq_nonneg _)
        (Eventually.of_forall fun u hu => hu.2))
    filter_upwards [hω] with u hu
    exact sq_le_sq.2 ((hu.1 k).trans (le_abs_self _))
  rw [← integral_zero Ω ℝ (μ := P)]
  refine tendsto_integral_of_dominated_convergence (fun _ => greenCov (points hWin) φ' φ')
    (fun k => (measurable_Qf (hmeas k) hσ).aestronglyMeasurable) (integrable_const _)
    (fun k => ?_) ?_
  · filter_upwards [hbd] with ω hω
    have h0 : 0 ≤ N2_2Ito.Qf (H k) (stopE σ) ω := setIntegral_nonneg (hset ω) fun u _ => sq_nonneg _
    exact (Real.norm_of_nonneg h0).le.trans (hω k)
  · filter_upwards [hpt] with ω hω
    rw [← integral_zero ℝ ℝ (μ := volume.restrict (below (stopE σ) ω ∩ Ioi 0))]
    refine tendsto_integral_of_dominated_convergence (fun u => integrand P X φ' ω u ^ 2)
      (fun k => ?_) (i5 ω) (fun k => ?_) ?_
    · obtain ⟨K, hK⟩ := hint k
      exact ((hK.memLp ω).integrable_sq.mono_measure
        (Measure.restrict_mono inter_subset_right le_rfl)).aestronglyMeasurable
    · filter_upwards [hω] with u hu
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact sq_le_sq.2 ((hu.1 k).trans (le_abs_self _))
    · filter_upwards [hω] with u hu
      simpa using hu.2.pow 2

end IGBlueprint.Lib.N4_1Diff
