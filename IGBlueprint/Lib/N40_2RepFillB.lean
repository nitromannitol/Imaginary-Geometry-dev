import IGBlueprint.Lib.N40_2RepFill
import LQGMetric.Field.MarkovFinal

/-!
# Node 40.2, repaired form: the field in the disk fills the centre

`ae_fills`: almost every field with the law of a word in the disk is the limit of its cutoffs at the centre. The plane
field is constructed as `∂_re ∂_im` of a continuous field, and the disk field is its restriction minus a harmonic function.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real RealInnerProductSpace

namespace IGBlueprint.Lib.N40_2Rep
open IGBlueprint IGBlueprint.Lib
open LQGMetric
open LQGMetric.GFFExist

theorem integral_d12 (T : TestC) : ∫ z, d12 T z = 0 := by
  have hc : ContDiff ℝ 1 (dIm T) := (dIm T).contDiff.of_le (by simp)
  obtain ⟨C, hC⟩ := hc.lipschitzWith_of_hasCompactSupport (dIm T).hasCompactSupport (by simp)
  have h := LipschitzWith.integral_lineDeriv_mul_eq (μ := volume)
    (LipschitzWith.const (1:ℝ) : LipschitzWith 0 fun _ : ℂ => (1:ℝ)) hC (dIm T).hasCompactSupport (-1 : ℂ)
  have hl : ∀ x : ℂ, lineDeriv ℝ (fun _ : ℂ => (1:ℝ)) x (-1) = 0 := fun x => by simp [lineDeriv]
  simp only [hl, zero_mul, integral_zero, neg_neg, mul_one] at h
  rw [h]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show d12 T z = lineDeriv ℝ (dIm T) z 1
  rw [d12_apply]
  exact ((diffT (dIm T) z).lineDeriv_eq_fderiv).symm

/-- The parts at the centre against the derivative of a continuous function. -/
theorem cap_anti (F : C(ℂ, ℝ)) (φ : DiskTest) :
    Tendsto (fun n => antiDist F (asTest ⊤ (capT φ n))) atTop (𝓝 0) := by
  have hcoe : ∀ n, (asTest ⊤ (capT φ n : ℂ → ℝ) : ℂ → ℝ) = capT φ n := fun n =>
    N2_3.coe_asTest _ fun _ _ => trivial
  have hf : (asTest ⊤ (φ : ℂ → ℝ) : ℂ → ℝ) = φ := N2_3.coe_asTest _ fun _ _ => trivial
  obtain ⟨C, hC0, hC⟩ := exists_d12_bound (asTest ⊤ (φ : ℂ → ℝ))
  have hT : ∀ n z, asTest ⊤ (capT φ n : ℂ → ℝ) z = asTest ⊤ (φ : ℂ → ℝ) z * bumpT ((2:ℂ)^n*z) := fun n z => by
    rw [hcoe, hf, capT_apply]; rfl
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hF⟩ := Metric.continuousAt_iff.1 (F.continuous.continuousAt (x := (0:ℂ))) (ε / (C * 4 * π + 1))
    (by have := Real.pi_pos; positivity)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (radius_tendsto.eventually (gt_mem_nhds hδ))
  refine ⟨N, fun n hn => ?_⟩
  set T : TestC := asTest ⊤ (capT φ n : ℂ → ℝ) with hTd
  set R : ℝ := 2 * ((2:ℝ)^n)⁻¹ with hR
  have hR0 : 0 < R := by positivity
  have hz : ∀ z, R < ‖z‖ → d12 T z = 0 := by
    intro z hz
    refine image_eq_zero_of_notMem_tsupport fun h => ?_
    have h1 : tsupport (d12 T : ℂ → ℝ) ⊆ tsupport (T : ℂ → ℝ) := by
      have e1 : (dIm T : ℂ → ℝ) = fun z => fderiv ℝ T z Complex.I := funext (dIm_apply T)
      have e2 : (d12 T : ℂ → ℝ) = fun z => fderiv ℝ (dIm T) z 1 := funext (d12_apply T)
      rw [e2]
      refine (tsupport_fderiv_apply_subset ℝ (1:ℂ)).trans ?_
      rw [e1]
      exact tsupport_fderiv_apply_subset ℝ Complex.I
    have h2 := h1 h
    rw [hTd, hcoe] at h2
    exact absurd (mem_closedBall_zero_iff.1 (tsupport_capT φ n h2)) (not_le.2 hz)
  have h1 : antiDist F T = ∫ z in closedBall (0:ℂ) R, d12 T z * (F z - F 0) := by
    rw [antiDist_apply, setIntegral_eq_integral_of_forall_compl_eq_zero]
    · have hi : Integrable (d12 T : ℂ → ℝ) := (d12 T).continuous.integrable_of_hasCompactSupport
        (d12 T).hasCompactSupport
      have hi2 : Integrable fun z => d12 T z * F z :=
        ((d12 T).continuous.mul F.continuous).integrable_of_hasCompactSupport (d12 T).hasCompactSupport.mul_right
      simp only [mul_sub]
      rw [integral_sub hi2 (hi.mul_const _), integral_mul_const, integral_d12, zero_mul, sub_zero]
    · intro z hz'
      rw [mem_closedBall_zero_iff, not_le] at hz'
      rw [hz z hz', zero_mul]
  have hK : 0 < C * 4 * π + 1 := by have := Real.pi_pos; positivity
  have h2 : ‖∫ z in closedBall (0:ℂ) R, d12 T z * (F z - F 0)‖ ≤
      (C * 4^n * (ε / (C * 4 * π + 1))) * (volume (closedBall (0:ℂ) R)).toReal := by
    refine norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top fun z hz' => ?_
    rw [norm_mul]
    refine mul_le_mul (hC n T (hT n) z) ?_ (norm_nonneg _) (by positivity)
    rw [← dist_eq_norm]
    refine (hF ?_).le
    rw [dist_zero_right]
    exact (mem_closedBall_zero_iff.1 hz').trans_lt (hN n hn)
  have h3 : (volume (closedBall (0:ℂ) R)).toReal = R^2 * π := by
    rw [Complex.volume_closedBall]
    simp [ENNReal.toReal_mul, hR0.le]
  have h4 : R^2 * 4^n = 4 := by
    rw [hR, show (4:ℝ)^n = 2^n * 2^n by rw [← mul_pow]; norm_num]
    field_simp; norm_num
  rw [dist_zero_right, h1]
  refine h2.trans_lt ?_
  rw [h3, show C * 4^n * (ε / (C * 4 * π + 1)) * (R^2 * π) = (C * (R^2 * 4^n) * π) * (ε / (C * 4 * π + 1)) by ring, h4,
    mul_div_assoc', div_lt_iff₀ hK]
  nlinarith

/-- A normalized plane field whose paths are derivatives of continuous functions. -/
theorem exists_anti_GFF : ∃ (P : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P) (h : (ℕ → ℝ) → DistC),
    IsNormalizedWPGFF h P ∧ ∀ ω, ∃ (F : C(ℂ, ℝ)) (c : ℝ), h ω = addConst (antiDist F) c := by
  obtain ⟨W, hW⟩ := WhiteNoise.exists_isWhiteNoise
  have hP := hW.isProbabilityMeasure
  obtain ⟨Y, hYc, hYm, hYW⟩ := exists_continuous_rectField hW
  have hae : ∀ φ : TestC, (fun ω => gffOf Y hYc ω φ) =ᵐ[LQGDimension.ExistAsm.stdP]
      W (testL2 φ) := fun φ => by
    simpa only [gffOf_apply] using ae_integral_d12_mul_eq hW hYc hYm hYW φ
  have hmean : ∀ φ : TestC, ∫ ω, gffOf Y hYc ω φ ∂LQGDimension.ExistAsm.stdP = 0 := fun φ => by
    rw [integral_congr_ae (hae φ),
      QuantumZipper.GFFExist.gs_integral_eq_zero (hW.hasLaw_single _)]
  have hh : IsWholePlaneGFF (gffOf Y hYc) LQGDimension.ExistAsm.stdP := by
    refine ⟨measurable_gffOf Y hYc hYm, ?_, fun φ => hmean φ.1, ?_⟩
    · exact (hW.isGaussianProcess_comp (fun φ : TestC0 => testL2 φ.1)).congr
        (fun φ => (hae φ.1).symm)
    · intro φ ψ
      have hm1 := (wn_memLp hW (testL2 φ.1)).ae_eq (hae φ.1).symm
      have hm2 := (wn_memLp hW (testL2 ψ.1)).ae_eq (hae ψ.1).symm
      rw [covariance_eq_sub hm1 hm2, hmean φ.1, zero_mul, sub_zero,
        integral_congr_ae ((hae φ.1).mul (hae ψ.1))]
      have := wn_integral_mul hW (testL2 φ.1) (testL2 ψ.1)
      simp only [Pi.mul_apply]
      rw [this, inner_testL2_testL2 φ.1 ψ.1 φ.2 ψ.2]
  have hc : Measurable fun ω => -circleAvg (gffOf Y hYc ω) 1 0 :=
    ((measurable_circleAvg_left 1 0).comp hh.measurable).neg
  refine ⟨LQGDimension.ExistAsm.stdP, hP, fun ω => addConst (gffOf Y hYc ω) (-circleAvg (gffOf Y hYc ω) 1 0),
    ⟨hh.addConst hc, ?_⟩, fun ω => ⟨⟨fun x => Y x ω, hYc ω⟩, _, rfl⟩⟩
  filter_upwards [CircleAvg.ae_circleAvg_addConst_one_zero hh] with ω hω
  rw [hω, add_neg_cancel]

/-- A property of the values of a random variable holds almost surely for its law. -/
theorem ae_map_standard {Ω X : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace X]
    [StandardBorelSpace X] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → X} (hZ : Measurable Z)
    {Q : X → Prop} (h : ∀ᵐ ω ∂P, Q (Z ω)) : ∀ᵐ x ∂P.map Z, Q x := by
  obtain ⟨A, hA, hAm, hA0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have hu : UMeasurableSet (Z '' Aᶜ) := UMeasurableSet.image hZ hAm.compl
  have hp : IsProbabilityMeasure (P.map Z) := (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).2 inferInstance
  have h0 : P.map Z (Z '' Aᶜ)ᶜ = 0 := by
    rw [Measure.map_apply₀ hZ.aemeasurable (hu.nullMeasurableSet _).compl]
    refine measure_mono_null (fun ω hω => ?_) hA0
    by_contra hn
    exact hω ⟨ω, hn, rfl⟩
  refine measure_mono_null (fun x hx => ?_) h0
  rintro ⟨ω, hω, rfl⟩
  exact hω (hA hx)

/-- The unit disk as an open set of the library. -/
theorem dWin_disjoint : Disjoint ((dWin : TopologicalSpace.Opens ℂ) : Set ℂ) (Metric.sphere (0 : ℂ) 1) := by
  have h : ((dWin : TopologicalSpace.Opens ℂ) : Set ℂ) = ball 0 1 := points_dWin
  rw [h]
  exact Metric.sphere_disjoint_ball.symm

theorem fills_regular {m : ℂ → ℝ} (hm : ContinuousOn m (points dWin)) : Fills (regular dWin m) := by
  refine fills_iff.2 fun φ => ?_
  rw [points_dWin] at hm
  have hcb : closedBall (0:ℂ) (1/2) ⊆ D := closedBall_subset_ball (by norm_num)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0:ℂ) (1/2)).exists_bound_of_continuousOn (hm.mono hcb)
  have h1 := cap_integral (u := m) (B := B) (fun z hz => hB z (ball_subset_closedBall hz)) φ
  have h2 : LocallyIntegrableOn m (points dWin) := by
    rw [points_dWin]; exact hm.locallyIntegrableOn Metric.isOpen_ball.measurableSet
  simpa only [N25_2.regular_apply h2] using h1

/-- A zero-boundary field on the disk with paths which fill the centre. -/
theorem exists_fill_GFF : ∃ (P : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P) (Z : (ℕ → ℝ) → DiskField),
    IsZeroBoundaryGFF dWin Z P ∧ ∀ᵐ ω ∂P, Fills (Z ω) := by
  obtain ⟨P, hP, h, hh, hF⟩ := exists_anti_GFF
  obtain ⟨hr, hz, hsum, hharm, -, -, hzb, -, -⟩ := MarkovFinal.lmLem2_1 P h hh dWin dWin_disjoint
  refine ⟨P, hP, fun ω => restrictTo dWin (hz ω), hzb, ?_⟩
  filter_upwards [hharm] with ω hω
  obtain ⟨g, hg, hgr⟩ := hω
  obtain ⟨F, c, hFc⟩ := hF ω
  have hgc : ContinuousOn g (points dWin) := fun x hx => (hg x hx).1.continuousAt.continuousWithinAt
  have hcl : LocallyIntegrableOn (fun _ : ℂ => c) (points dWin) :=
    continuousOn_const.locallyIntegrableOn dWin.isOpen.measurableSet
  have hgl : LocallyIntegrableOn g (points dWin) := hgc.locallyIntegrableOn dWin.isOpen.measurableSet
  refine fills_iff.2 fun φ => ?_
  have e : ∀ ψ : DiskTest, restrictTo dWin (hz ω) ψ =
      antiDist F (asTest ⊤ ψ) + regular dWin (fun _ => c) ψ - regular dWin g ψ := by
    intro ψ
    have h1 : restrictTo dWin (h ω) ψ = restrictTo dWin (hr ω) ψ + restrictTo dWin (hz ω) ψ := by
      rw [hsum ω]; rfl
    have h2 : restrictTo dWin (h ω) ψ = antiDist F (asTest ⊤ ψ) + regular dWin (fun _ => c) ψ := by
      have e0 : TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := dWin) (Ω₂ := ⊤) ψ = asTest ⊤ ψ := by
        refine TestFunction.ext fun z => ?_
        rw [N2_3.asTest_val (U := ⊤) ψ (fun _ _ => trivial)]
        simp [TestFunction.monoCLM_apply]
      show h ω (TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := dWin) (Ω₂ := ⊤) ψ) = _
      rw [e0, hFc, GFFInv.addConst_apply, N25_2.regular_apply hcl]
      congr 1
      rw [integral_const_mul, mul_comm]
      simp only [N2_3.asTest_val (U := ⊤) ψ (fun _ _ => trivial)]
    rw [N25_2.regular_apply hgl, ← hgr ψ]
    linarith
  simp only [e]
  simpa using ((cap_anti F φ).add (fills_iff.1 (fills_regular continuousOn_const) φ)).sub
    (fills_iff.1 (fills_regular hgc) φ)

/-- **Almost every field of a word in the disk fills the centre.** -/
theorem ae_fills (p : Seed) (a : CircleWord) : ∀ᵐ g ∂fieldLaw p a, Fills g := by
  obtain ⟨P, hP, Z, hZ, hF⟩ := exists_fill_GFF
  have hc := contOn_harmonic a p.q p.C
  have hm : LocallyIntegrableOn (a.harmonic p.q p.C) (points dWin) := hc.locallyIntegrableOn dWin.isOpen.measurableSet
  have hg := N25_2.isZeroBoundaryGFF_gffLaw N21_1Pair.diskWin_admissible hm
  have h1 : ∀ᵐ k ∂P.map Z, Fills k := by
    have hs : StandardBorelSpace DiskField := LQGMetric.standardBorelSpace_distOn dWin
    exact ae_map_standard hZ.measurable hF
  rw [hZ.map_eq hg] at h1
  filter_upwards [ae_of_ae_map hg.measurable.aemeasurable h1] with T hT
  have := hT.add (fills_regular hc)
  rwa [sub_add_cancel] at this

end IGBlueprint.Lib.N40_2Rep
