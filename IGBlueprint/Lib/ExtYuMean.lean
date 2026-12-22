import IGBlueprint.Lib.ExtYuLeft
import InteractingSLE.WangWu.PrefixLocalMean

/-!
# The local-set mean read from the conditional law given a coarser record

If the field given a record `L₁` of the marks is Gaussian off `Λ` with an explicit mean and the covariance of the
zero-boundary field, then that mean is the local-set mean of `Λ` (`isMeanGiven_of_char`): the conditional
characteristic functions given the germs and given the record have the same modulus, so the first is constant
given the record.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open QuantumZipper (H Hbar chiC zeroGFFTestCov)
open LQGMetric (DistOn TestOn)
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.ExtYu

open InteractingSLE InteractingSLE.LocalSets InteractingSLE.WholeField InteractingSLE.WangWu

/-- Two conditional values of equal modulus given nested σ-algebras agree. -/
theorem ae_cos_eq_one {Ω : Type} {m₁ 𝒢 mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (h₁ : m₁ ≤ 𝒢) (h𝒢 : 𝒢 ≤ mΩ) {f : Ω → ℂ} (hf : Integrable f P) {E : Set Ω} (hE : MeasurableSet[m₁] E)
    {n G D : Ω → ℝ} (hn : Measurable[m₁] n) (hD : ∀ ω, 0 < D ω)
    (hA : ∀ᵐ ω ∂P, ω ∈ E → (P[f|𝒢]) ω = Complex.exp (Complex.I * (G ω : ℂ)) * (D ω : ℂ))
    (hB : ∀ᵐ ω ∂P, ω ∈ E → (P[f|m₁]) ω = Complex.exp (Complex.I * (n ω : ℂ)) * (D ω : ℂ)) :
    ∀ᵐ ω ∂P, ω ∈ E → Real.cos (G ω - n ω) = 1 := by
  have h1 : m₁ ≤ mΩ := h₁.trans h𝒢
  set W : Ω → ℂ := E.indicator fun ω => Complex.exp (Complex.I * ((-n ω : ℝ) : ℂ)) with hW
  have hWm : StronglyMeasurable[m₁] W := by
    refine StronglyMeasurable.indicator ?_ hE
    exact (@GFF.measurable_exp_I_mul Ω m₁ _ hn.neg).stronglyMeasurable
  have hWb : ∀ ω, ‖W ω‖ ≤ 1 := fun ω => by
    by_cases hω : ω ∈ E
    · rw [hW, indicator_of_mem hω, Complex.norm_exp_I_mul_ofReal]
    · rw [hW, indicator_of_notMem hω, norm_zero]; exact zero_le_one
  have pull : ∀ {m : MeasurableSpace Ω} (hm : m ≤ mΩ), StronglyMeasurable[m] W →
      ∫ ω, W ω * (P[f|m]) ω ∂P = ∫ ω, W ω * f ω ∂P := by
    intro m hm hWm'
    have e := condExp_stronglyMeasurable_bilin_of_bound (μ := P) (ContinuousLinearMap.mul ℝ ℂ) hm hWm' hf 1
      (Eventually.of_forall hWb)
    have e2 := integral_condExp (μ := P) hm (f := fun ω => ContinuousLinearMap.mul ℝ ℂ (W ω) (f ω))
    rw [integral_congr_ae e] at e2
    exact e2
  have int : ∀ {m : MeasurableSpace Ω}, StronglyMeasurable[m] W → m ≤ mΩ →
      Integrable (fun ω => W ω * (P[f|m]) ω) P := fun hWm' hm =>
    integrable_condExp.bdd_mul (hWm'.mono hm).aestronglyMeasurable (Eventually.of_forall hWb)
  have hW𝒢 : StronglyMeasurable[𝒢] W := hWm.mono h₁
  have hz : ∫ ω, (W ω * (P[f|m₁]) ω - W ω * (P[f|𝒢]) ω) ∂P = 0 := by
    rw [integral_sub (int hWm h1) (int hW𝒢 h𝒢), pull h1 hWm, pull h𝒢 hW𝒢, sub_self]
  have hIi := (int hWm h1).sub (int hW𝒢 h𝒢)
  have hval : ∀ᵐ ω ∂P, (W ω * (P[f|m₁]) ω - W ω * (P[f|𝒢]) ω).re =
      E.indicator (fun ω => D ω * (1 - Real.cos (G ω - n ω))) ω := by
    filter_upwards [hA, hB] with ω h2 h3
    by_cases hω : ω ∈ E
    · rw [h2 hω, h3 hω, indicator_of_mem hω, hW, indicator_of_mem hω, ← mul_assoc, ← mul_assoc,
        ← Complex.exp_add, ← Complex.exp_add]
      have e1 : Complex.I * ((-n ω : ℝ) : ℂ) + Complex.I * (n ω : ℂ) = 0 := by push_cast; ring
      have e2 : Complex.I * ((-n ω : ℝ) : ℂ) + Complex.I * (G ω : ℂ) = ((G ω - n ω : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [e1, e2, Complex.exp_zero, one_mul, Complex.sub_re, Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re,
        Complex.ofReal_re]
      ring
    · rw [indicator_of_notMem hω, hW, indicator_of_notMem hω]; simp
  have hre : ∫ ω, E.indicator (fun ω => D ω * (1 - Real.cos (G ω - n ω))) ω ∂P = 0 := by
    rw [← integral_congr_ae hval]
    have := integral_re hIi
    simp only [RCLike.re_eq_complex_re] at this
    rw [show (fun ω => (W ω * (P[f|m₁]) ω - W ω * (P[f|𝒢]) ω).re) = fun ω =>
      (((fun ω => W ω * (P[f|m₁]) ω) - fun ω => W ω * (P[f|𝒢]) ω) ω).re from rfl, this]
    simp only [Pi.sub_apply]
    rw [hz, Complex.zero_re]
  have hnn : 0 ≤ᵐ[P] E.indicator fun ω => D ω * (1 - Real.cos (G ω - n ω)) :=
    Eventually.of_forall fun ω => indicator_nonneg
      (fun ω _ => mul_nonneg (hD ω).le (sub_nonneg.2 (Real.cos_le_one _))) ω
  have hint : Integrable (E.indicator fun ω => D ω * (1 - Real.cos (G ω - n ω))) P :=
    (hIi.re).congr hval
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnn hint).1 hre] with ω h4 hω
  rw [indicator_of_mem hω, Pi.zero_apply, mul_eq_zero] at h4
  rcases h4 with h4 | h4
  · exact absurd h4 (hD ω).ne'
  · linarith

variable {Ω : Type} {ℋL : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : Ω → DistOn upperHalfPlaneOpens} {u : ℂ → ℝ} {Λ : Ω → Set ℂ}

theorem eq_of_forall_cos {x : ℝ} (h : ∀ n : ℕ, Real.cos ((1 / ((n : ℝ) + 1)) * x) = 1) : x = 0 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (|x| / (2 * π))
  have hπ := Real.pi_pos
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : |(1 / ((n : ℝ) + 1)) * x| < 2 * π := by
    rw [abs_mul, abs_of_pos (by positivity), one_div, inv_mul_lt_iff₀ hn1]
    rw [div_lt_iff₀ (by positivity)] at hn
    nlinarith
  have h2 := (Real.cos_eq_one_iff_of_lt_of_lt (abs_lt.1 h1).1 (abs_lt.1 h1).2).1 (h n)
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact absurd h3 (by positivity)
  · exact h3

/-- **The local-set mean from the law given a record.** -/
theorem isMeanGiven_of_char {S : Type} [MeasurableSpace S] {L₁ : Ω → S} (hL₁ : Measurable[ℋL] L₁)
    (hX0 : LQGMetric.IsZeroBoundaryGFF upperHalfPlaneOpens X P) (hΛ : MarkedSet ℋL P X Λ)
    (hu : InnerProductSpace.HarmonicOnNhd u H) {N : S → ℂ → ℝ}
    (hNm : ∀ φ : TestOn upperHalfPlaneOpens, Measurable fun c => ∫ z, (N c z - u z) * φ z)
    (hN : ∀ᵐ ω ∂P, InnerProductSpace.HarmonicOnNhd (N (L₁ ω)) (H \ Λ ω))
    {T : ℂ → ℝ → Set S} (hT : ∀ z r, MeasurableSet (T z r))
    (hTΛ : ∀ᵐ ω ∂P, ∀ z r, closedBall z r ⊆ H → (L₁ ω ∈ T z r ↔ closedBall z r ⊆ H \ Λ ω))
    (hchar : ∀ φ : TestOn upperHalfPlaneOpens, ∀ᵐ ω ∂P, ∀ z₀ ∈ H \ Λ ω,
      tsupport φ ⊆ connectedComponentIn (H \ Λ ω) z₀ →
      (P[fun ω' => Complex.exp (Complex.I * (X ω' φ : ℂ)) | MeasurableSpace.comap L₁ inferInstance]) ω =
        Complex.exp (Complex.I * ((∫ z, (N (L₁ ω) z - u z) * φ z : ℝ) : ℂ)) *
          ((Real.exp (-(1 / 2) * zeroGFFTestCov (connectedComponentIn (H \ Λ ω) z₀) φ φ) : ℝ) : ℂ)) :
    IsMeanGiven P X Λ u fun ω => N (L₁ ω) := by
  have hΛm : Measurable[mΩ, hittingSigma] Λ := hΛ.meas.mono hΛ.le le_rfl
  have hloc : IsLocalSet Λ X P :=
    ((isLocalSet_tfae hX0 hΛm (Eventually.of_forall hΛ.reg)).out 1 4).1 hΛ.loc.isAvoidanceLocal
  obtain ⟨g, hg⟩ := IsLocalSet.exists_isLocalSetMean hX0 hΛm hloc
  have hgerm : germSigma Λ X ≤ mΩ := germSigma_le hΛm hX0.measurable
  -- on the event that a closed ball is free, the bump at its centre has the right mean
  have key : ∀ (z : ℂ) (r : ℝ) (hr : 0 < r) (hB : closedBall z r ⊆ H), ∀ᵐ ω ∂P, closedBall z r ⊆ H \ Λ ω →
      g ω (GFF.bumpTest z hr hB) = ∫ y, (N (L₁ ω) y - u y) * GFF.bumpTest (D := upperHalfPlaneOpens) z hr hB y := by
    intro z r hr hB
    set φ : TestOn upperHalfPlaneOpens := GFF.bumpTest z hr hB with hφ
    have hsupp : ∀ a : ℝ, tsupport (a • φ : TestOn upperHalfPlaneOpens) ⊆ closedBall z r := fun a =>
      (closure_mono (Function.support_const_smul_subset a φ)).trans (GFF.tsupport_bumpFun_subset hr)
    have h1 : ∀ n : ℕ, ∀ᵐ ω ∂P, closedBall z r ⊆ H \ Λ ω →
        Real.cos (g ω ((1 / ((n : ℝ) + 1)) • φ) - ∫ y, (N (L₁ ω) y - u y) *
          ((1 / ((n : ℝ) + 1)) • φ : TestOn upperHalfPlaneOpens) y) = 1 := by
      intro n
      set ψ : TestOn upperHalfPlaneOpens := (1 / ((n : ℝ) + 1)) • φ with hψ
      have hc := Sec6.ae_condExp_exp_eq_of_component_marked hX0 hΛm hloc hΛ.le hΛ.loc hg ψ
      have hcomp : ∀ {ω}, closedBall z r ⊆ H \ Λ ω → closedBall z r ⊆ connectedComponentIn (H \ Λ ω) z := fun h =>
        (convex_closedBall z r).isPreconnected.subset_connectedComponentIn (mem_closedBall_self hr.le) h
      have h2 := ae_cos_eq_one (P := P) (m₁ := MeasurableSpace.comap L₁ inferInstance)
        (𝒢 := germSigma Λ X ⊔ ℋL) (E := L₁ ⁻¹' T z r) (n := fun ω => ∫ y, (N (L₁ ω) y - u y) * ψ y)
        (G := fun ω => g ω ψ) (D := fun ω => Real.exp (-(1 / 2) * zeroGFFTestCov (connectedComponentIn (H \ Λ ω) z) ψ ψ))
        (hL₁.comap_le.trans le_sup_right) (sup_le hgerm hΛ.le)
        (GFF.integrable_exp_I_mul ((LQGMetric.measurable_distOn_apply ψ).comp hX0.measurable))
        ⟨T z r, hT z r, rfl⟩ ((hNm ψ).comp (comap_measurable L₁)) (fun _ => Real.exp_pos _)
        (by
          filter_upwards [hc, hTΛ] with ω h3 h4 h5
          have h6 := (h4 z r hB).1 h5
          exact h3 z (h6 (mem_closedBall_self hr.le)) ((hsupp _).trans (hcomp h6)))
        (by
          filter_upwards [hchar ψ, hTΛ] with ω h3 h4 h5
          have h6 := (h4 z r hB).1 h5
          exact h3 z (h6 (mem_closedBall_self hr.le)) ((hsupp _).trans (hcomp h6)))
      filter_upwards [h2, hTΛ] with ω h3 h4 h5
      exact h3 ((h4 z r hB).2 h5)
    filter_upwards [ae_all_iff.2 h1] with ω h2 h3
    refine sub_eq_zero.1 (eq_of_forall_cos fun n => ?_)
    refine (congrArg Real.cos ?_).trans (h2 n h3)
    rw [show g ω ((1 / ((n : ℝ) + 1)) • φ) = (1 / ((n : ℝ) + 1)) * g ω φ from (g ω).map_smul _ _,
      mul_sub, ← integral_const_mul]
    refine congrArg (fun r : ℝ => (1 / ((n : ℝ) + 1)) * g ω φ - r) ?_
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    show 1 / ((n : ℝ) + 1) * ((N (L₁ ω) y - u y) * φ y) = (N (L₁ ω) y - u y) * ((1 / ((n : ℝ) + 1)) * φ y)
    ring
  refine ⟨g, hg, ?_⟩
  have hall : ∀ᵐ ω ∂P, ∀ q : (ℚ × ℚ) × ℚ, ∀ (hr : 0 < (q.2 : ℝ))
      (hB : closedBall (ratPt q.1.1 q.1.2) (q.2 : ℝ) ⊆ H), closedBall (ratPt q.1.1 q.1.2) (q.2 : ℝ) ⊆ H \ Λ ω →
      g ω (GFF.bumpTest _ hr hB) = ∫ y, (N (L₁ ω) y - u y) *
        GFF.bumpFun (ratPt q.1.1 q.1.2) (q.2 : ℝ) y :=
    ae_all_iff.2 fun q => ae_all_iff.2 fun hr => ae_all_iff.2 fun hB => key _ _ hr hB
  filter_upwards [hall, hN, hg.2.1] with ω h1 h2 h3
  refine ⟨h2, ?_⟩
  obtain ⟨v, hv, hvrep⟩ := h3
  have hO : IsOpen (H \ Λ ω) := (hΛ.reg ω).2
  have hw : InnerProductSpace.HarmonicOnNhd (fun z => N (L₁ ω) z - u z) (H \ Λ ω) := fun z hz =>
    (h2 z hz).sub (hu z hz.1)
  have hcont : ∀ {f : ℂ → ℝ} {V : Set ℂ}, InnerProductSpace.HarmonicOnNhd f V → ContinuousOn f V :=
    fun hf z hz => (hf z hz).1.continuousAt.continuousWithinAt
  have heq : EqOn v (fun z => N (L₁ ω) z - u z) (H \ Λ ω) := by
    have hrat : EqOn v (fun z => N (L₁ ω) z - u z) ((H \ Λ ω) ∩ range fun q : ℚ × ℚ => ratPt q.1 q.2) := by
      rintro _ ⟨hz, q, rfl⟩
      change ratPt q.1 q.2 ∈ _ at hz
      change v (ratPt q.1 q.2) = N (L₁ ω) (ratPt q.1 q.2) - u (ratPt q.1 q.2)
      obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hO _ hz
      obtain ⟨r, hr0, hrε⟩ := exists_rat_btwn hε
      have hr : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr0
      have hB : closedBall (ratPt q.1 q.2) (r : ℝ) ⊆ H \ Λ ω := (closedBall_subset_ball hrε).trans hεO
      have hBH : closedBall (ratPt q.1 q.2) (r : ℝ) ⊆ H := hB.trans sdiff_subset
      have e : g ω (GFF.bumpTest (ratPt q.1 q.2) hr hBH) = ∫ y, (N (L₁ ω) y - u y) *
          GFF.bumpFun (ratPt q.1 q.2) (r : ℝ) y := h1 (q, r) hr hBH hB
      have e' : g ω (GFF.bumpTest (ratPt q.1 q.2) hr hBH) =
          ∫ y, v y * GFF.bumpFun (ratPt q.1 q.2) (r : ℝ) y :=
        hvrep _ ((GFF.tsupport_bumpFun_subset hr).trans hB)
      rw [e',
        GFF.integral_mul_bumpFun_of_harmonic hO hv hr hB, GFF.integral_mul_bumpFun_of_harmonic hO hw hr hB] at e
      have hpos : 0 < (r : ℝ) ^ 2 * GFF.bumpMass := by have := GFF.bumpMass_pos; positivity
      exact mul_right_cancel₀ hpos.ne' e
    exact EqOn.of_subset_closure hrat (hcont hv) (hcont hw) inter_subset_left
      (WangWu.denseRange_ratPt.open_subset_closure_inter hO)
  intro φ hφ
  rw [hvrep φ hφ]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ tsupport φ
  · simp only; rw [heq (hφ hz)]
  · simp [image_eq_zero_of_notMem_tsupport hz]

end IGBlueprint.Lib.ExtYu
