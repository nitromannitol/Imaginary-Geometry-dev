import IGBlueprint.Lib.N22_1FinGreen
import IGBlueprint.Lib.N22_1FinLocalB

/-!
# Node 22.1: Riesz vectors of plane tests

On an open set `A` with an anchor every test function `φ` on the plane, also one crossing the
boundary of `A`, has a Riesz vector `rz A φ` in the energy space `H₀(A)`:
`⟪rz A φ, ∇f⟫ = ∫ f φ` for `f ∈ C_c^∞(A)`. The Green form `greenCov A` is the Gram form of these
vectors, and `rz A (φ + Lθ) = rz A φ + ∇θ` for `θ ∈ C_c^∞(A)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped Real ENNReal RealInnerProductSpace

namespace IGBlueprint.Lib.N22_1Fin

open IGBlueprint LQGMetric QuantumZipper QuantumZipper.K3 LQGMetric.MarkovZB LQGMetric.MarkovNorm

variable {A B : Opens ℂ}

/-- the energy space -/
abbrev HE (A : Opens ℂ) := gradClosure (A : Set ℂ) (zeroSpace (A : Set ℂ))

theorem anch_adm (hA : Anch A) {g : ℂ → ℝ} (hg : Continuous g) (hg0 : ∀ z, 0 ≤ g z)
    (hgc : HasCompactSupport g) {μ : Measure ℂ} (hμ : IsFiniteMeasure μ)
    (hK : μ (tsupport g)ᶜ = 0) (hμg : ∀ f : ℂ → ℝ, ∫ z, f z ∂μ = ∫ z, g z * f z) :
    IsAdmissibleDual A (zeroSpace A) (μ.restrict A) := by
  refine ⟨inferInstance, ⟨tsupport g ∩ closure (A : Set ℂ), hgc.isCompact.inter_right
    isClosed_closure, inter_subset_right, ?_⟩, ?_⟩
  · rw [Measure.restrict_apply' A.isOpen.measurableSet]
    exact measure_mono_null (fun z hz hzK => hz.1 ⟨hzK, subset_closure hz.2⟩) hK
  · obtain ⟨R, hR⟩ := hgc.isCompact.isBounded.subset_closedBall (0 : ℂ)
    obtain ⟨C, hC, hb⟩ := hA.local_bound R
    set V := ∫ z, g z ^ 2 with hV
    have hV0 : 0 ≤ V := integral_nonneg fun _ => sq_nonneg _
    refine lt_of_le_of_lt (iSup₂_le fun f hf => ENNReal.ofReal_le_ofReal (q := C * V) ?_)
      ENNReal.ofReal_lt_top
    obtain ⟨hf, hE⟩ := hf
    rw [div_le_iff₀ hE]
    have hvan : ∀ z ∉ (A : Set ℂ), f z = 0 := fun z hz =>
      image_eq_zero_of_notMem_tsupport fun hs => hz (hf.2.2 hs)
    have e1 : ∫ z in (A : Set ℂ), f z ∂μ = ∫ z in Metric.closedBall (0 : ℂ) R, g z * f z := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hvan, hμg]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
        rw [show g z = 0 from image_eq_zero_of_notMem_tsupport fun h => hz (hR h),
          zero_mul]).symm
    have hc : IsCompact (Metric.closedBall (0 : ℂ) R) := isCompact_closedBall _ _
    have h2 := MarkovVer2.sq_integral_mul_le (μ := volume.restrict (Metric.closedBall (0 : ℂ) R))
      ((hg.pow 2).continuousOn.integrableOn_compact hc)
      ((hf.1.continuous.pow 2).continuousOn.integrableOn_compact hc)
      ((hg.mul hf.1.continuous).continuousOn.integrableOn_compact hc)
    rw [e1]
    have h3 : ∫ z in Metric.closedBall (0 : ℂ) R, g z ^ 2 = V :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
        rw [show g z = 0 from image_eq_zero_of_notMem_tsupport fun h => hz (hR h), sq, mul_zero]
    rw [h3] at h2
    calc _ ≤ V * ∫ z in Metric.closedBall (0 : ℂ) R, f z ^ 2 := h2
      _ ≤ V * (C * En A f) := mul_le_mul_of_nonneg_left (hb f hf) hV0
      _ = C * V * En A f := by ring

theorem anch_pos (hA : Anch A) (φ : TestC) :
    IsAdmissibleDual A (zeroSpace A) ((testMeasPos φ).restrict A) := by
  have hc : Continuous fun z => max (φ z) 0 := φ.continuous.max continuous_const
  have hs : HasCompactSupport fun z => max (φ z) 0 :=
    φ.hasCompactSupport.comp_left (g := fun x : ℝ => max x 0) (max_self 0)
  refine anch_adm hA hc (fun z => le_max_right _ _) hs ?_ ?_
    fun f => integral_testMeasPos_K3 φ.continuous.measurable f
  · refine ⟨?_⟩
    show (volume.withDensity _) univ < ⊤
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have := (hc.integrable_of_hasCompactSupport (μ := volume) hs).hasFiniteIntegral
    refine lt_of_le_of_lt (lintegral_mono fun z => ?_) this
    show ENNReal.ofReal (φ z) ≤ ‖max (φ z) 0‖ₑ
    rw [Real.enorm_eq_ofReal (le_max_right _ _)]
    exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  · refine K3.withDensity_compl_null (isClosed_tsupport _).measurableSet fun z hz => ?_
    have h := image_eq_zero_of_notMem_tsupport hz
    show ENNReal.ofReal (φ z) = 0
    exact ENNReal.ofReal_eq_zero.2 (by rw [← h]; exact le_max_left _ _)

theorem testMeasNeg_neg (φ : TestC) : testMeasNeg φ = testMeasPos (-φ : TestC) := rfl

theorem anch_neg (hA : Anch A) (φ : TestC) :
    IsAdmissibleDual A (zeroSpace A) ((testMeasNeg φ).restrict A) := anch_pos hA (-φ)

/-- **The Riesz vector of a plane test.** -/
def rz (A : Opens ℂ) (φ : TestC) : HE A :=
  ⟨rieszVec A (zeroSpace A) ((testMeasPos φ).restrict A) -
    rieszVec A (zeroSpace A) ((testMeasNeg φ).restrict A), sub_mem rieszVec_mem rieszVec_mem⟩

theorem gc_eq (hA : Anch A) (φ ψ : TestC) : greenCov A φ ψ = ⟪rz A φ, rz A ψ⟫ := by
  have hV := isDNSpace_zeroSpace (A : Set ℂ)
  haveI := fun φ : TestC => (anch_pos hA φ).1
  have hfin : ∀ φ : TestC, IsFiniteMeasure (testMeasPos φ) := fun φ => by
    have hi := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport (μ := volume)
    exact isFiniteMeasure_withDensity_ofReal hi.2
  haveI := hfin φ
  haveI := hfin ψ
  haveI : IsFiniteMeasure (testMeasNeg φ) := hfin (-φ)
  haveI : IsFiniteMeasure (testMeasNeg ψ) := hfin (-ψ)
  show QuantumZipper.zeroGFFTestCov A φ ψ = ⟪(rz A φ).1, (rz A ψ).1⟫
  unfold zeroGFFTestCov rz
  rw [dualCov_zeroSpace_restrict A.isOpen (μ := testMeasPos φ) (ν := testMeasPos ψ),
    dualCov_zeroSpace_restrict A.isOpen (μ := testMeasPos φ) (ν := testMeasNeg ψ),
    dualCov_zeroSpace_restrict A.isOpen (μ := testMeasNeg φ) (ν := testMeasPos ψ),
    dualCov_zeroSpace_restrict A.isOpen (μ := testMeasNeg φ) (ν := testMeasNeg ψ),
    dualCov_eq_inner_rieszVec hV (anch_pos hA φ) (anch_pos hA ψ),
    dualCov_eq_inner_rieszVec hV (anch_pos hA φ) (anch_neg hA ψ),
    dualCov_eq_inner_rieszVec hV (anch_neg hA φ) (anch_pos hA ψ),
    dualCov_eq_inner_rieszVec hV (anch_neg hA φ) (anch_neg hA ψ)]
  simp only [inner_sub_left, inner_sub_right]
  ring

theorem inner_rz (hA : Anch A) (hne : (A : Set ℂ).Nonempty) (φ : TestC) (f : zsSub (A : Set ℂ)) :
    ⟪rz A φ, gradLin A f⟫ = ∫ z, f.1 z * φ z := by
  have hV := isDNSpace_zeroSpace (A : Set ℂ)
  have hpos := exists_pos_energy_zeroSpace_m7d A.isOpen hne
  show ⟪(rz A φ).1, gradFeat A f.1⟫ = _
  unfold rz
  rw [inner_sub_left, pair_rieszVec hV (anch_pos hA φ) hpos f.1 f.2,
    pair_rieszVec hV (anch_neg hA φ) hpos f.1 f.2]
  have hvan : ∀ z ∉ (A : Set ℂ), f.1 z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun hs => hz (f.2.2.2 hs)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hvan,
    setIntegral_eq_integral_of_forall_compl_eq_zero hvan]
  exact integral_mul_test_eq φ ⟨f.2.1, f.2.2.1, subset_univ _⟩

theorem he_ext {v w : HE A} (h : ∀ f : zsSub (A : Set ℂ), ⟪v, gradLin A f⟫ = ⟪w, gradLin A f⟫) :
    v = w :=
  Subtype.ext (LQGMetric.eq_of_mem_gradClosure v.2 w.2 fun f hf => h ⟨f, hf⟩)

theorem ngl (f : zsSub (A : Set ℂ)) : ‖gradLin A f‖ ^ 2 = En A f.1 :=
  norm_gradFeat_sq ((isDNSpace_zeroSpace _).smooth f.1 f.2) ((isDNSpace_zeroSpace _).energy f.1 f.2)

variable (hA : Anch A) (hne : (A : Set ℂ).Nonempty)
include hA hne

theorem rz_add (φ ψ : TestC) : rz A (φ + ψ) = rz A φ + rz A ψ := he_ext fun f => by
  rw [inner_add_left, inner_rz hA hne, inner_rz hA hne, inner_rz hA hne, ← integral_add]
  · exact integral_congr_ae (Eventually.of_forall fun z => mul_add _ _ _)
  · exact (f.2.1.continuous.mul φ.continuous).integrable_of_hasCompactSupport f.2.2.1.mul_right
  · exact (f.2.1.continuous.mul ψ.continuous).integrable_of_hasCompactSupport f.2.2.1.mul_right

theorem rz_smul (c : ℝ) (φ : TestC) : rz A (c • φ) = c • rz A φ := he_ext fun f => by
  have e : ⟪c • rz A φ, gradLin A f⟫ = c * ⟪rz A φ, gradLin A f⟫ :=
    real_inner_smul_left (rz A φ).1 (gradLin A f).1 c
  rw [e, inner_rz hA hne, inner_rz hA hne, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show f.1 z * (c * φ z) = c * (f.1 z * φ z)
  ring

theorem rz_neg (φ : TestC) : rz A (-φ) = -rz A φ := by
  rw [← neg_one_smul ℝ φ, rz_smul hA hne]
  exact Subtype.ext (neg_one_smul ℝ (rz A φ).1)

theorem rz_sub (φ ψ : TestC) : rz A (φ - ψ) = rz A φ - rz A ψ := by
  rw [sub_eq_add_neg, rz_add hA hne, rz_neg hA hne, sub_eq_add_neg]

theorem rz_lap (θ : zsSub (A : Set ℂ)) : rz A (lapT θ) = gradLin A θ := he_ext fun f => by
  obtain ⟨Ω, mΩ, P, hP, h, hh⟩ := GFFExist.exists_normalizedWPGFF
  rw [inner_rz hA hne]
  exact (integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)).trans
    (MarkovHarm.inner_gradLin hh.1 θ f).symm

omit hne in
theorem gc_self (φ : TestC) : greenCov A φ φ = ‖rz A φ‖ ^ 2 := by
  rw [gc_eq hA, real_inner_self_eq_norm_sq]

theorem sq_int_le (φ : TestC) (f : zsSub (A : Set ℂ)) :
    (∫ z, f.1 z * φ z) ^ 2 ≤ greenCov A φ φ * En A f.1 := by
  rw [gc_self hA, ← inner_rz hA hne]
  have h : ‖gradLin A f‖ ^ 2 = En A f.1 := ngl f
  rw [← h, ← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2

/-- The Green form is at most any constant that bounds the pairing. -/
theorem gc_le {φ : TestC} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ f : zsSub (A : Set ℂ), (∫ z, f.1 z * φ z) ^ 2 ≤ c * En A f.1) :
    greenCov A φ φ ≤ c := by
  rw [gc_self hA]
  have hd := denseRange_gradLin A
  have h1 : ∀ v : HE A, ⟪rz A φ, v⟫ ≤ √c * ‖v‖ := fun v => by
    refine hd.induction_on v ?_ fun f => ?_
    · exact isClosed_le (continuous_const.inner continuous_id)
        (continuous_const.mul continuous_norm)
    · rw [inner_rz hA hne]
      have h2 := h f
      rw [show En A f.1 = ‖gradLin A f‖ ^ 2 from (ngl f).symm] at h2
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [mul_pow, Real.sq_sqrt hc]
      exact h2
  have h3 := h1 (rz A φ)
  rw [real_inner_self_eq_norm_sq] at h3
  have h4 : ‖rz A φ‖ ≤ √c := by
    rcases (norm_nonneg (rz A φ)).lt_or_eq with hp | h0
    · nlinarith
    · rw [← h0]; exact Real.sqrt_nonneg _
  calc _ ≤ √c ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h4 2
    _ = c := Real.sq_sqrt hc

theorem gc_add_lap (χ : TestC) (θ : zsSub (A : Set ℂ)) :
    greenCov A (χ + lapT θ : TestC) (χ + lapT θ : TestC) =
      greenCov A χ χ + 2 * (∫ z, θ.1 z * χ z) + En A θ.1 := by
  rw [gc_self hA, gc_self hA, rz_add hA hne, rz_lap hA hne, norm_add_sq_real, ngl,
    inner_rz hA hne]

theorem gc_lap (θ : zsSub (A : Set ℂ)) (φ : TestC) :
    greenCov A (lapT θ) φ = ∫ z, θ.1 z * φ z := by
  rw [gc_eq hA, rz_lap hA hne, real_inner_comm, inner_rz hA hne]

omit hne in
theorem exists_grad_approx (v : HE A) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : zsSub (A : Set ℂ), ‖v - gradLin A g‖ < ε := by
  obtain ⟨g, hg⟩ := (denseRange_gradLin A).exists_dist_lt v hε
  exact ⟨g, by rwa [← dist_eq_norm]⟩

theorem gc_nonneg (φ : TestC) : 0 ≤ greenCov A φ φ := by
  rw [gc_self hA]; exact sq_nonneg _

theorem gc_abs_le (φ ψ : TestC) :
    |greenCov A φ ψ| ≤ √(greenCov A φ φ) * √(greenCov A ψ ψ) := by
  rw [gc_eq hA, gc_self hA, gc_self hA, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  exact abs_real_inner_le_norm _ _

theorem gc_mono {B : Opens ℂ} (hB : Anch B) (hBA : B ≤ A) (hBne : (B : Set ℂ).Nonempty)
    (φ : TestC) : greenCov B φ φ ≤ greenCov A φ φ :=
  gc_le hB hBne (gc_nonneg hA hne φ) fun f => by
    have h := sq_int_le hA hne φ ⟨f.1, zs_mono hBA f.2⟩
    rwa [show En A f.1 = En B f.1 by
      rw [en_eq_grad (zs_mono hBA f.2), en_eq_grad f.2]] at h

theorem gc_add_le (φ ψ : TestC) :
    greenCov A (φ + ψ : TestC) (φ + ψ : TestC) ≤ 2 * greenCov A φ φ + 2 * greenCov A ψ ψ := by
  rw [gc_self hA, gc_self hA, gc_self hA, rz_add hA hne]
  nlinarith [norm_add_le (rz A φ) (rz A ψ), norm_nonneg (rz A φ + rz A ψ),
    sq_nonneg (‖rz A φ‖ - ‖rz A ψ‖), norm_nonneg (rz A φ), norm_nonneg (rz A ψ)]

theorem gc_neg (φ : TestC) : greenCov A (-φ : TestC) (-φ : TestC) = greenCov A φ φ := by
  rw [gc_self hA, gc_self hA, rz_neg hA hne, norm_neg]

/-- The form is a square norm on differences. -/
theorem gc_sub_lap (φ : TestC) (g : zsSub (A : Set ℂ)) :
    greenCov A (φ - lapT g : TestC) (φ - lapT g : TestC) = ‖rz A φ - gradLin A g‖ ^ 2 := by
  rw [gc_self hA, rz_sub hA hne, rz_lap hA hne]

/-- **Tests of vanishing variance at the origin.** -/
theorem gc_near {K : Set ℂ} (hKc : IsClosed K) (hK : IsConnected K) (h0 : (0 : ℂ) ∈ K) {R : ℝ}
    (hR0 : 0 < R) (hR : ∃ z ∈ K, R ≤ ‖z‖) (hKA : (A : Set ℂ) = Kᶜ) {n : ℕ}
    (hn : 2 ≤ 4 ^ n * R ^ 2) :
    greenCov A (nearTest n) (nearTest n) ≤ (4 ^ n : ℝ)⁻¹ * (8 * π ^ 3 * bcost) := by
  have hpi := Real.pi_pos
  have hb : 0 ≤ bcost := integral_nonneg fun _ => sq_nonneg _
  refine gc_le hA hne (by positivity) fun f => ?_
  have h := nearTest_bound hK h0 hR0 hR hn (f.2.1.of_le (by simp)) f.2.2.1 fun z hz =>
    image_eq_zero_of_notMem_tsupport fun hs => by
      have := f.2.2.2 hs
      rw [hKA] at this
      exact this hz
  rwa [en_eq_univ f.2] at h

end IGBlueprint.Lib.N22_1Fin
