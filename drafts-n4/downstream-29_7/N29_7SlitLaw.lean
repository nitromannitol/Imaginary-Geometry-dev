import IGBlueprint.Lib.N29_7LensMean
import IGBlueprint.Lib.N25_5BankComplete
import IGBlueprint.Lib.N21_2AssemblyWindowLaw
import IGBlueprint.Lib.N21_2Complete
import IGBlueprint.Lib.N21_2PlaneCovVec
import IGBlueprint.Lib.N21_3Clopen
import IGBlueprint.Lib.N21_3Char
import IGBlueprint.Lib.N4_5L
import IGBlueprint.Lib.N29_1Aligned
import IGBlueprint.Lib.N29_1AlignmentOrbit
import IGBlueprint.Lib.N26_2Z
import IGBlueprint.Lib.N4_5O
import IGBlueprint.Lib.N4_5P
import IGBlueprint.Lib.N4_5N
import LQGMetric.Field.MarkovWeyl3
import QuantumZipper.Proofs.GFF.K3.HarmonicPart

/-!
# Node 29.7 (Stage 4a): Slit-Region Conditional GFF Law & Boundary / Chart-Bound Identification

Provides `slitRegion_gff_and_lens_boundary` for `N29_7LensFields.lean`:
Given the grounded pair `(e, H_g)` with `HasLawOn P (fun x => (e x, reduceField p.r (H_g x))) (entrance p)`,
`A x = (e x).sequence`, `(e x).aligned p (H_g x)`, and regular conditional distribution `Given P A G K`:
1. Uses `IsEntrance p (entrance p)` (`n21_2`) + `N21_2.assembly_window_gaussian` + `alignLift` at `t = 0`
   to lift `ModGreenGiven` to absolute `GreenGiven` on `(e x).outside N` with mean `(e x).mean p N`
   for every `N : ℕ`.
2. Takes the upward martingale limit `N → ∞` (`(e x).outside N ↓ (e x).slitRegion`) via Lévy
   convergence + Weyl's lemma (`LQGMetric.MarkovWeyl3.exists_harmonic_of_laplacian_eq_zero`)
   to obtain a harmonic function `m_∞` on `(e x).slitRegion` with exact conditional characteristic
   function `charGaussian (∫ z, m_∞ z * φ z) (greenCov ((e x).slitRegion) φ φ)` on `(e x).slitRegion`.
3. For every calibrated lens `l.based p (θ 0) (A x)`:
   - Proves `Tendsto u_l (𝓝[H] (x₀ : ℂ)) (𝓝 ((coneHeights p d).value x₀))` for all `x₀ ≠ 0`
     using `N25_5BankComplete.splitMean_oddAcross`, `lens_extMean_cancellation`,
     `right_bank_value`, `left_bank_value`, and `N29_6.BanksAt`.
   - Proves `chartBound` near `0` and near `∞` (under `w ↦ -1 / w`) via `IGBlueprint.n26_2.1`
     applied to the bounded-mean disk GFF in the `e.inv (-m)` chart.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

open Set Filter Topology Metric Real Complex MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_7

open IGBlueprint IGBlueprint.Lib N29_1 N29_5 N29_6 N21_2 N21_3
open SupercriticalConformalCovariance (IsConformalBijection)

/-! ### Helper 1: Harmonicity of the `N → ∞` limit mean via Weyl's lemma -/

/-- Green's second identity for a harmonic function `g` on an open set `V` and a compactly
supported smooth function `f ∈ C_c^∞(V)`: `∫ g * (-Δf / (2π)) = 0`. -/
theorem integral_harmonic_mul_cmTestOn_eq_zero {V : Set ℂ} (hV : IsOpen V) {g : ℂ → ℝ}
    (hg : Harmonic V g) {U : Opens ℂ} (hUV : (U : Set ℂ) ⊆ V)
    (f : LQGMetric.MarkovZB.zsSub (U : Set ℂ)) :
    ∫ z, g z * (LQGMetric.MarkovHarm.cmTestOn f z) = 0 := by
  have hts : tsupport (f : ℂ → ℝ) ⊆ V := f.2.2.2.trans hUV
  have hcomp : IsCompact (tsupport (f : ℂ → ℝ)) := f.2.2.1.isCompact
  obtain ⟨W, hWo, hKW, hWcl, hWcomp⟩ := exists_open_between_and_isCompact_closure hcomp hV hts
  obtain ⟨U', hU'o, hKU', hU'W, hU'comp⟩ := exists_open_between_and_isCompact_closure hcomp hWo hKW
  obtain ⟨χ, hχd, -, hχs, hχ1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hWo hU'comp.isClosed hU'W
  let w : ℂ → ℝ := fun z => χ z * g z
  have hw_cs : HasCompactSupport w := by
    refine HasCompactSupport.of_support_subset_isCompact hWcomp fun z hz => ?_
    have hχz : χ z ≠ 0 := fun h0 => hz (by simp [w, h0])
    exact subset_closure (hχs.subset hχz)
  have hw_cd : ContDiff ℝ 2 w := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ V
    · exact ((hχd.of_le (by simp)).contDiffAt).mul ((hg z hz).contDiffAt (by simp))
    · have hnot : z ∉ closure W := fun h => hz (hWcl h)
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (Filter.eventually_of_mem isClosed_closure.isOpen_compl.mem_nhds hnot fun y hy => ?_)
      have hyW : y ∉ W := fun h => hy (subset_closure h)
      have hχ0 : χ y = 0 := by by_contra h; exact hyW (hχs.subset h)
      simp [w, hχ0]
  have hf2 : ContDiff ℝ 2 (f : ℂ → ℝ) := f.2.1.of_le (by simp)
  have hfc : HasCompactSupport (f : ℂ → ℝ) := f.2.2.1
  have F3a := QuantumZipper.K3.integral_gradInner_eq_neg_integral_mul_laplacian
    (hw_cd.of_le (by norm_num)) hf2 hfc
  have F3b := QuantumZipper.K3.integral_gradInner_eq_neg_integral_mul_laplacian
    (hf2.of_le (by norm_num)) hw_cd hw_cs
  simp only [QuantumZipper.K3.gradInner_comm_k3 w (f : ℂ → ℝ)] at F3a
  have hswap : ∫ z, w z * Laplacian.laplacian (f : ℂ → ℝ) z =
      ∫ z, (f : ℂ → ℝ) z * Laplacian.laplacian w z := by linarith
  have hleft : ∫ z, g z * Laplacian.laplacian (f : ℂ → ℝ) z =
      ∫ z, w z * Laplacian.laplacian (f : ℂ → ℝ) z := by
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ tsupport (f : ℂ → ℝ)
    · have hχz : χ z = 1 := hχ1.2 (subset_closure (hKU' hz))
      simp [w, hχz]
    · have hlap0 : Laplacian.laplacian (f : ℂ → ℝ) z = 0 := by
        have hev : (f : ℂ → ℝ) =ᶠ[𝓝 z] fun _ => (0 : ℝ) :=
          Filter.eventually_of_mem (isClosed_tsupport _).isOpen_compl.mem_nhds hz
            fun y hy => image_eq_zero_of_notMem_tsupport hy
        rw [(InnerProductSpace.laplacian_congr_nhds hev).self_of_nhds, InnerProductSpace.laplacian_const]
      simp [hlap0]
  have hright : ∫ z, (f : ℂ → ℝ) z * Laplacian.laplacian w z = 0 := by
    refine integral_eq_zero_of_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ tsupport (f : ℂ → ℝ)
    · have hev : w =ᶠ[𝓝 z] g :=
        Filter.eventually_of_mem (hU'o.mem_nhds (hKU' hz)) fun y hy => by
          have hχy : χ y = 1 := hχ1.2 (subset_closure hy)
          simp [w, hχy]
      have hlap0 : Laplacian.laplacian w z = 0 := by
        rw [(InnerProductSpace.laplacian_congr_nhds hev).self_of_nhds]
        exact (hg z (hts hz)).2
      simp [hlap0]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  have hcm : (fun z => g z * LQGMetric.MarkovHarm.cmTestOn f z) =
      fun z => (-(2 * π)⁻¹) * (g z * Laplacian.laplacian (f : ℂ → ℝ) z) := by
    funext z
    simp only [LQGMetric.MarkovHarm.cmTestOn_apply, LQGMetric.cmTest_apply]
    ring
  rw [hcm, integral_const_mul, hleft, hswap, hright, mul_zero]

/-- If harmonic functions `f_N` on decreasing open sets `U_N ↓ U` have weak limits `∫ f_N * φ → L φ`
for every `φ : Test (win U)`, then `L` is represented on `U` by a harmonic function `m_∞` on `U`. -/
theorem exists_harmonic_of_weak_limit {U : Set ℂ} (hU : IsOpen U)
    {U_seq : ℕ → Set ℂ} (hU_open : ∀ N, IsOpen (U_seq N)) (hU_sub : ∀ N, U ⊆ U_seq N)
    {f : ℕ → ℂ → ℝ} (hf_harm : ∀ N, Harmonic (U_seq N) (f N))
    {L : Fld (win U)}
    (hlim : ∀ φ : Test (win U), Tendsto (fun N => ∫ z, f N z * φ z) atTop (𝓝 (L φ))) :
    ∃ m : ℂ → ℝ, Harmonic U m ∧ ∀ φ : Test (win U), L φ = ∫ z, m z * φ z := by
  have hpts : points (win U) = U := hU.interior_eq
  have hweak : ∀ g : LQGMetric.MarkovZB.zsSub ((win U : Opens ℂ) : Set ℂ),
      L (LQGMetric.MarkovHarm.cmTestOn g) = 0 := by
    intro g
    have hzero (N : ℕ) : ∫ z, f N z * LQGMetric.MarkovHarm.cmTestOn g z = 0 :=
      integral_harmonic_mul_cmTestOn_eq_zero (hU_open N) (hf_harm N) (hpts.le.trans (hU_sub N)) g
    have hLlim := hlim (LQGMetric.MarkovHarm.cmTestOn g)
    simp_rw [hzero] at hLlim
    exact tendsto_nhds_unique hLlim tendsto_const_nhds
  obtain ⟨m, hm_harm, hm_rep⟩ :=
    LQGMetric.MarkovWeyl3.exists_harmonic_of_laplacian_eq_zero L hweak
  exact ⟨m, hpts ▸ hm_harm, hm_rep⟩

/-! ### Helper 2: Monotone convergence of `greenCov` along `e.outside N ↓ e.slitRegion` -/

/-- For any open `S ⊆ e.outside 0` and `φ : PlaneTest`, `greenCov S φ φ` equals the squared norm
of the orthogonal projection of `covVec (e.outside 0) φ` onto `gradClosure (e.outside 0) (zeroSpace S)`. -/
theorem plane_greenCov_eq_norm_starProjection {e : PlaneRay} (he : e.generated)
    {S : Set ℂ} (hSo : IsOpen S) (hSU : S ⊆ e.outside 0) (φ : PlaneTest) :
    let U₀ := e.outside 0
    let K := (QuantumZipper.K3.gradClosure U₀ (QuantumZipper.zeroSpace S)).topologicalClosure
    haveI : K.HasOrthogonalProjection :=
      Submodule.HasOrthogonalProjection.ofCompleteSpace K.isClosed_topologicalClosure.completeSpace_coe
    greenCov S φ φ = ‖K.starProjection (QuantumZipper.Thm11Asm.covVec U₀ φ)‖ ^ 2 := by
  intro U₀ K _
  have hU₀ : IsOpen U₀ := (N21_3.isClosed_trace e 0 (he 0).1 (he 0).2.2.1).isOpen_compl
  have hfin (ρ : PlaneTest) : IsFiniteMeasure (QuantumZipper.testMeasPos ρ) ∧
      IsFiniteMeasure (QuantumZipper.testMeasNeg ρ) :=
    ⟨(QuantumZipper.K3.isGoodMeas_withDensity ρ.continuous ρ.hasCompactSupport).1,
      (QuantumZipper.K3.isGoodMeas_withDensity ρ.continuous.neg ρ.hasCompactSupport.neg).1⟩
  haveI := (hfin φ).1; haveI := (hfin φ).2
  -- Admissibility of `φ⁺|_S` and `φ⁻|_S` by restriction from `U₀`:
  have hAdm_sub (ρ : PlaneTest) :
      QuantumZipper.K3.IsAdmissibleDual S (QuantumZipper.zeroSpace S)
        ((QuantumZipper.testMeasPos ρ).restrict S) := by
    haveI := (hfin ρ).1
    have hA0 := N21_2.plane_positive_admissible he 0 ρ
    have hsup : ∃ C : Set ℂ, IsCompact C ∧ C ⊆ closure S ∧
        ((QuantumZipper.testMeasPos ρ).restrict S) Cᶜ = 0 := by
      refine ⟨tsupport (ρ : ℂ → ℝ) ∩ closure S,
        ρ.hasCompactSupport.isCompact.inter_right isClosed_closure, inter_subset_right, ?_⟩
      rw [Measure.restrict_apply' hSo.measurableSet]
      refine measure_mono_null (t := (tsupport (ρ : ℂ → ℝ))ᶜ)
        (fun z hz hzK => hz.1 ⟨hzK, subset_closure hz.2⟩) ?_
      rw [QuantumZipper.testMeasPos, withDensity_apply _ (isClosed_tsupport _).measurableSet.compl]
      rw [lintegral_congr_ae (ae_restrict_of_forall_mem (isClosed_tsupport _).measurableSet.compl
        fun z hz => by rw [image_eq_zero_of_notMem_tsupport hz, ENNReal.ofReal_zero]), lintegral_zero]
    refine ⟨inferInstance, hsup, ?_⟩
    have hmono : QuantumZipper.K3.dualNormSq S (QuantumZipper.zeroSpace S)
        ((QuantumZipper.testMeasPos ρ).restrict S) ≤
        QuantumZipper.K3.dualNormSq U₀ (QuantumZipper.zeroSpace U₀)
          ((QuantumZipper.testMeasPos ρ).restrict U₀) := by
      rw [QuantumZipper.K3.dualNormSq_zeroSpace_restrict hSo,
        QuantumZipper.K3.dualNormSq_zeroSpace_restrict hU₀]
      exact (QuantumZipper.K3.dualNormSq_zeroSpace_mono hSo hSU).trans
        (QuantumZipper.K3.dualNormSq_mono_space fun f hf => ⟨hf.1, hf.2.1, hf.2.2.trans hSU⟩)
    exact lt_of_le_of_lt hmono hA0.2.2
  have hS_pos := hAdm_sub φ
  have hS_neg : QuantumZipper.K3.IsAdmissibleDual S (QuantumZipper.zeroSpace S)
      ((QuantumZipper.testMeasNeg φ).restrict S) := hAdm_sub (-φ)
  have hU_pos := N21_2.plane_positive_admissible he 0 φ
  have hU_neg := N21_2.plane_negative_admissible he 0 φ
  -- `greenCov S φ φ = ‖covVec S φ‖^2`:
  have hcov_S : greenCov S φ φ = ‖QuantumZipper.Thm11Asm.covVec S φ‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    unfold greenCov QuantumZipper.zeroGFFTestCov QuantumZipper.Thm11Asm.covVec
    rw [QuantumZipper.K3.dualCov_zeroSpace_restrict hSo,
      QuantumZipper.K3.dualCov_zeroSpace_restrict hSo (μ := QuantumZipper.testMeasPos φ) (ν := QuantumZipper.testMeasNeg φ),
      QuantumZipper.K3.dualCov_zeroSpace_restrict hSo (μ := QuantumZipper.testMeasNeg φ) (ν := QuantumZipper.testMeasPos φ),
      QuantumZipper.K3.dualCov_zeroSpace_restrict hSo (μ := QuantumZipper.testMeasNeg φ) (ν := QuantumZipper.testMeasNeg φ),
      QuantumZipper.K3.dualCov_eq_inner_rieszVec (QuantumZipper.K3.isDNSpace_zeroSpace _) hS_pos hS_pos,
      QuantumZipper.K3.dualCov_eq_inner_rieszVec (QuantumZipper.K3.isDNSpace_zeroSpace _) hS_pos hS_neg,
      QuantumZipper.K3.dualCov_eq_inner_rieszVec (QuantumZipper.K3.isDNSpace_zeroSpace _) hS_neg hS_pos,
      QuantumZipper.K3.dualCov_eq_inner_rieszVec (QuantumZipper.K3.isDNSpace_zeroSpace _) hS_neg hS_neg]
    simp only [inner_sub_left, inner_sub_right]; ring
  -- Isometric zero-extension `ι : GradSpace S →ₗᵢ[ℝ] GradSpace U₀`:
  let T : Set (ℂ × Fin 2) := S ×ˢ univ
  have hT : MeasurableSet T := hSo.measurableSet.prod MeasurableSet.univ
  have hgm_eq : QuantumZipper.K3.gradMeasure S = (QuantumZipper.K3.gradMeasure U₀).restrict T := by
    rw [QuantumZipper.K3.gradMeasure, QuantumZipper.K3.gradMeasure, ← Measure.prod_restrict,
      Measure.restrict_univ, Measure.restrict_restrict hSo.measurableSet, inter_eq_self_of_subset_left hSU]
  have hmem_ext (x : QuantumZipper.K3.GradSpace S) :
      MemLp (T.indicator (x : ℂ × Fin 2 → ℝ)) 2 (QuantumZipper.K3.gradMeasure U₀) := by
    rw [memLp_indicator_iff_restrict hT, ← hgm_eq]
    exact Lp.memLp x
  let extFun (x : QuantumZipper.K3.GradSpace S) : QuantumZipper.K3.GradSpace U₀ := (hmem_ext x).toLp _
  have hinner_ext (x y : QuantumZipper.K3.GradSpace S) : ⟪extFun x, extFun y⟫ = ⟪x, y⟫ := by
    rw [L2.inner_def, L2.inner_def]
    have hc : ∫ q, ⟪extFun x q, extFun y q⟫ ∂QuantumZipper.K3.gradMeasure U₀ =
        ∫ q, T.indicator (fun q => ⟪x q, y q⟫) q ∂QuantumZipper.K3.gradMeasure U₀ := by
      refine integral_congr_ae ?_
      filter_upwards [(hmem_ext x).coeFn_toLp, (hmem_ext y).coeFn_toLp] with q hx hy
      by_cases hq : q ∈ T <;> simp [hx, hy, hq]
    rw [hc, integral_indicator hT, ← hgm_eq]
  have hnorm_ext (x : QuantumZipper.K3.GradSpace S) : ‖extFun x‖ = ‖x‖ := by
    have hsq : ‖extFun x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hinner_ext]
    nlinarith [norm_nonneg (extFun x), norm_nonneg x]
  -- Cleanly establish `(K S).starProjection (covVec U₀ φ) = extFun (covVec S φ)`:
  have he_gf (f : ℂ → ℝ) (hf : f ∈ QuantumZipper.zeroSpace S) :
      extFun (QuantumZipper.K3.gradFeat S f) = QuantumZipper.K3.gradFeat U₀ f := by
    refine Lp.ext ?_
    have hsm := (QuantumZipper.K3.isDNSpace_zeroSpace S).smooth f hf
    have hES := (QuantumZipper.K3.isDNSpace_zeroSpace S).energy f hf
    have hEU := (QuantumZipper.K3.isDNSpace_zeroSpace U₀).energy f ⟨hf.1, hf.2.1, hf.2.2.trans hSU⟩
    have hceS : QuantumZipper.K3.gradFeat S f =ᵐ[QuantumZipper.K3.gradMeasure S]
        QuantumZipper.K3.gradVal f := by
      rw [QuantumZipper.K3.gradFeat, dite_eq_left (QuantumZipper.K3.memLp_gradVal hsm hES)]
      exact MemLp.coeFn_toLp _
    have hceU : QuantumZipper.K3.gradFeat U₀ f =ᵐ[QuantumZipper.K3.gradMeasure U₀]
        QuantumZipper.K3.gradVal f := by
      rw [QuantumZipper.K3.gradFeat, dite_eq_left (QuantumZipper.K3.memLp_gradVal hsm hEU)]
      exact MemLp.coeFn_toLp _
    filter_upwards [(hmem_ext _).coeFn_toLp,
      (ae_restrict_iff' hT).1 (hgm_eq ▸ hceS), hceU] with q h1 h2 h3
    by_cases hqt : q ∈ T
    · simp [h1, h2 hqt, h3, hqt]
    · have hq1 : q.1 ∉ S := fun hs => hqt ⟨hs, mem_univ _⟩
      have hf0 : fderiv ℝ f q.1 = 0 := fderiv_eq_zero_of_notMem_tsupport fun h => hq1 (hf.2.2 h)
      simp [h1, h3, hqt, QuantumZipper.K3.gradVal, hf0]
  have hproj_eq : K.starProjection (QuantumZipper.Thm11Asm.covVec U₀ φ) =
      extFun (QuantumZipper.Thm11Asm.covVec S φ) := by
    symm
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
    · -- `extFun (covVec S φ) ∈ K` via `gradFeat` image continuity:
      have hmemS := QuantumZipper.Thm11Asm.covVec_mem S φ
      have hcont : Continuous extFun := by
        refine Metric.continuous_iff.2 fun x ε hε => ⟨ε, hε, fun y hy => ?_⟩
        rw [dist_eq_norm, dist_eq_norm] at hy ⊢
        have hsub : extFun y - extFun x = extFun (y - x) := by
          refine Lp.ext ?_
          filter_upwards [Lp.coeFn_sub (extFun y) (extFun x), (hmem_ext y).coeFn_toLp,
            (hmem_ext x).coeFn_toLp, (hmem_ext (y - x)).coeFn_toLp,
            (ae_restrict_iff' hT).1 (hgm_eq ▸ Lp.coeFn_sub y x)] with q h1 h2 h3 h4 h5
          by_cases hqt : q ∈ T
          · simp [h1, h2, h3, h4, hqt, h5 hqt]
          · simp [h1, h2, h3, h4, hqt]
        rw [hsub, hnorm_ext]; exact hy
      have hcl := (QuantumZipper.K3.mem_closure_of_gradClosure hmemS)
      exact (closure_minimal (by rintro _ ⟨f, hf, rfl⟩; rw [he_gf f hf]; exact Submodule.subset_topologicalClosure (QuantumZipper.K3.gradFeat_mem_gradClosure hf))
        K.isClosed_topologicalClosure) (image_closure_subset_closure_image hcont ⟨_, hcl, rfl⟩)
    · -- Orthogonality: `⟪covVec U₀ φ - extFun (covVec S φ), w⟫ = 0` for all `w ∈ K`:
      intro w hw
      suffices h : ∀ f ∈ QuantumZipper.zeroSpace S,
          ⟪QuantumZipper.Thm11Asm.covVec U₀ φ - extFun (QuantumZipper.Thm11Asm.covVec S φ),
            QuantumZipper.K3.gradFeat U₀ f⟫ = 0 by
        exact (K.mem_orthogonal' _).1 (by
          refine Submodule.topologicalClosure_minimal (Submodule.span_le.2 ?_)
            (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
          rintro _ ⟨f, hf, rfl⟩; exact h f hf) w hw
      intro f hf
      have hfU : f ∈ QuantumZipper.zeroSpace U₀ := ⟨hf.1, hf.2.1, hf.2.2.trans hSU⟩
      rw [inner_sub_left, ← he_gf f hf, hinner_ext]
      by_cases hpos : ∃ g ∈ QuantumZipper.zeroSpace U₀, 0 < dirichletEnergyOn U₀ g
      · have hpairU : ⟪QuantumZipper.Thm11Asm.covVec U₀ φ, QuantumZipper.K3.gradFeat U₀ f⟫ = ∫ z in U₀, φ z * f z := by
          rw [QuantumZipper.Thm11Asm.covVec, inner_sub_left,
            QuantumZipper.K3.pair_rieszVec (QuantumZipper.K3.isDNSpace_zeroSpace U₀) hU_pos hpos f hfU,
            QuantumZipper.K3.pair_rieszVec (QuantumZipper.K3.isDNSpace_zeroSpace U₀) hU_neg hpos f hfU]
          exact QuantumZipper.Thm11Asm.integral_testMeas_restrict φ.continuous hf.1.continuous hf.2.1 hU₀.measurableSet
        have hpairS : ⟪QuantumZipper.Thm11Asm.covVec S φ, QuantumZipper.K3.gradFeat S f⟫ = ∫ z in S, φ z * f z := by
          by_cases hposS : ∃ g ∈ QuantumZipper.zeroSpace S, 0 < dirichletEnergyOn S g
          · rw [QuantumZipper.Thm11Asm.covVec, inner_sub_left,
              QuantumZipper.K3.pair_rieszVec (QuantumZipper.K3.isDNSpace_zeroSpace S) hS_pos hposS f hf,
              QuantumZipper.K3.pair_rieszVec (QuantumZipper.K3.isDNSpace_zeroSpace S) hS_neg hposS f hf]
            exact QuantumZipper.Thm11Asm.integral_testMeas_restrict φ.continuous hf.1.continuous hf.2.1 hSo.measurableSet
          · have h0 := QuantumZipper.K3.eq_zero_of_mem_gradClosure_of_nopos (QuantumZipper.K3.isDNSpace_zeroSpace S) hposS
              (QuantumZipper.Thm11Asm.covVec_mem S φ)
            have hE0 : dirichletEnergyOn S f = 0 :=
              le_antisymm (not_lt.1 fun h => hposS ⟨f, hf, h⟩) (QuantumZipper.K3.energy_nonneg S f)
            have hf0 : ∀ z, f z = 0 := by
              have hgrad0 : ∀ z, fderiv ℝ f z = 0 := by
                have hint : IntegrableOn (fun z => ‖fderiv ℝ f z‖ ^ 2) S :=
                  (QuantumZipper.K3.isDNSpace_zeroSpace S).energy f hf
                have hzero_int : ∫ z in S, ‖fderiv ℝ f z‖ ^ 2 = 0 := by
                  have hEdef : dirichletEnergyOn S f = (2 * π)⁻¹ * ∫ z in S, ‖fderiv ℝ f z‖ ^ 2 := rfl
                  rw [hEdef] at hE0
                  exact (mul_eq_zero.1 hE0).resolve_left (by positivity)
                have hae : ∀ᵐ z ∂volume.restrict S, ‖fderiv ℝ f z‖ ^ 2 = 0 :=
                  (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg _) hint).1 hzero_int
                have hcont : ContinuousOn (fun z => ‖fderiv ℝ f z‖ ^ 2) S :=
                  (((QuantumZipper.K3.isDNSpace_zeroSpace S).smooth f hf).continuous_fderiv one_ne_zero).norm.pow 2 |>.continuousOn
                intro z
                by_cases hz : z ∈ S
                · have hsq0 : ‖fderiv ℝ f z‖ ^ 2 = 0 :=
                    MeasureTheory.Measure.eqOn_open_of_ae_eq (hSo) hcont continuousOn_const
                      (by simpa [EventuallyEq] using hae) hz
                  exact norm_eq_zero.1 (sq_eq_zero_iff.1 hsq0)
                · exact fderiv_eq_zero_of_notMem_tsupport fun h => hz (hf.2.2 h)
              have hconst := is_const_of_fderiv_eq_zero (hf.1.differentiable (by simp)) hgrad0
              obtain ⟨R, hR⟩ := hf.2.1.isCompact.isBounded.subset_ball (0 : ℂ)
              intro z
              rw [hconst z ((max R 0 + 1 : ℝ) : ℂ)]
              refine image_eq_zero_of_notMem_tsupport fun h => ?_
              have hb := mem_ball_zero_iff.1 (hR h)
              rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hb
              linarith [le_max_left R 0]
            rw [h0, inner_zero_left]
            exact (integral_eq_zero_of_ae (ae_of_all _ fun z => by simp [hf0 z])).symm
        rw [hpairU, hpairS,
          setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
            rw [image_eq_zero_of_notMem_tsupport fun h => hz (hfU.2.2 h), mul_zero],
          setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
            rw [image_eq_zero_of_notMem_tsupport fun h => hz (hf.2.2 h), mul_zero], sub_self]
      · have h0U := QuantumZipper.K3.eq_zero_of_mem_gradClosure_of_nopos (QuantumZipper.K3.isDNSpace_zeroSpace U₀) hpos
          (QuantumZipper.Thm11Asm.covVec_mem U₀ φ)
        have hposS : ¬ ∃ g ∈ QuantumZipper.zeroSpace S, 0 < dirichletEnergyOn S g := by
          rintro ⟨g, hg, hE⟩; exact hpos ⟨g, ⟨hg.1, hg.2.1, hg.2.2.trans hSU⟩, by
            rwa [QuantumZipper.K3.energy_eq_of_tsupport_subset (hg.2.2.trans hSU),
              ← QuantumZipper.K3.energy_eq_of_tsupport_subset hg.2.2]⟩
        have h0S := QuantumZipper.K3.eq_zero_of_mem_gradClosure_of_nopos (QuantumZipper.K3.isDNSpace_zeroSpace S) hposS
          (QuantumZipper.Thm11Asm.covVec_mem S φ)
        rw [h0U, h0S, inner_zero_left, inner_zero_left, sub_self]
  rw [hcov_S, hproj_eq, hnorm_ext]

/-- For a generated ray `e` with `TipProps e` and a test `φ : PlaneTest` with
`tsupport φ ⊆ e.slitRegion`, `greenCov (e.outside N) φ φ → greenCov e.slitRegion φ φ`. -/
theorem tendsto_greenCov_slitRegion {e : PlaneRay} (hgen : e.generated) (htip : N29_1.TipProps e)
    {φ : PlaneTest} (hφ : tsupport (φ : ℂ → ℝ) ⊆ e.slitRegion) :
    Tendsto (fun N : ℕ => greenCov (e.outside (N : ℝ)) φ φ) atTop (𝓝 (greenCov e.slitRegion φ φ)) := by
  let U₀ : Set ℂ := e.outside 0
  let V : ℕ → Set ℂ := fun N => e.outside (N : ℝ)
  let W : Set ℂ := e.slitRegion
  have hU₀_open : IsOpen U₀ := (N21_3.isClosed_trace e 0 (hgen 0).1 (hgen 0).2.2.1).isOpen_compl
  have hV_open (N : ℕ) : IsOpen (V N) :=
    (N21_3.isClosed_trace e (N : ℝ) (hgen (N : ℝ)).1 (hgen (N : ℝ)).2.2.1).isOpen_compl
  have hW_open : IsOpen W := isOpen_slitRegion_of_tipProps htip
  have hV_sub (N : ℕ) : V N ⊆ U₀ := fun z hz h0 => hz (by
    rcases h0 with rfl | ⟨t, ht, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨t, ht.trans (Nat.cast_nonneg N), rfl⟩)
  have hW_sub (N : ℕ) : W ⊆ V N := fun z hz hN => hz (by
    rcases hN with rfl | ⟨t, -, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨t, rfl⟩)
  have hanti : Antitone V := fun i j hij z hz hi => hz (by
    rcases hi with rfl | ⟨t, ht, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨t, ht.trans (Nat.cast_le.2 hij), rfl⟩)
  let K (S : Set ℂ) : Submodule ℝ (QuantumZipper.K3.GradSpace U₀) :=
    (QuantumZipper.K3.gradClosure U₀ (QuantumZipper.zeroSpace S)).topologicalClosure
  have hK_mono {A B : Set ℂ} (hAB : A ⊆ B) : K A ≤ K B :=
    Submodule.topologicalClosure_mono (QuantumZipper.K3.gradClosure_mono fun f hf =>
      ⟨hf.1, hf.2.1, hf.2.2.trans hAB⟩)
  haveI : ∀ N, (K (V N)).HasOrthogonalProjection := fun N =>
    Submodule.HasOrthogonalProjection.ofCompleteSpace (K (V N)).isClosed_topologicalClosure.completeSpace_coe
  haveI : (K W).HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace (K W).isClosed_topologicalClosure.completeSpace_coe
  -- Synthesis on `U₀`: any `d ∈ (⋂ N, K (V N)) ∩ (K W)ᗮ` equals `0` via cutoff `1 - bump 0 R` + IVT on `‖e.η‖`!
  have hsynth : ∀ d : QuantumZipper.K3.GradSpace U₀, (∀ N, d ∈ K (V N)) → d ∈ (K W)ᗮ → d = 0 := by
    intro d hd hdW
    obtain ⟨M, hM0, hM⟩ := N4_5P.exists_bound_deriv_cut
    set C := √(2 + 32 * π ^ 2 * M ^ 2)
    have hC : 0 ≤ C := Real.sqrt_nonneg _
    -- Use `norm_eq_zero` via `∀ ε > 0, ‖d‖ ≤ ε`!
    by_contra hd0
    have hd_pos : 0 < ‖d‖ := norm_pos_iff.2 hd0
    -- Shrink tail `{z | (k+1)/4 < ‖z‖}` by dominated convergence on `d ∈ L²(gradMeasure U₀)`:
    set ε := ‖d‖ / 2
    have hε : 0 < ε := by positivity
    set δ := min ε (min 1 (ε / (2 * C + 1)))
    have hδ : 0 < δ := lt_min hε (lt_min one_pos (by positivity))
    have hT : ∀ k : ℕ, MeasurableSet {z : ℂ | ((k : ℝ) + 1) / 4 < ‖z‖} := fun k =>
      (isOpen_lt continuous_const continuous_norm).measurableSet
    have hT_anti : Antitone fun k : ℕ => {z : ℂ | ((k : ℝ) + 1) / 4 < ‖z‖} := fun i j hij z hz => by
      simp only [mem_ofPred_eq] at hz ⊢
      have : (i : ℝ) ≤ j := by exact_mod_cast hij
      linarith
    have hT_null : volume (⋂ k : ℕ, {z : ℂ | ((k : ℝ) + 1) / 4 < ‖z‖}) = 0 := by
      have : (⋂ k : ℕ, {z : ℂ | ((k : ℝ) + 1) / 4 < ‖z‖}) = ∅ := by
        refine eq_empty_of_forall_notMem fun z hz => ?_
        simp only [mem_iInter, mem_ofPred_eq] at hz
        obtain ⟨k, hk⟩ := exists_nat_gt (4 * ‖z‖)
        linarith [hz k]
      rw [this, measure_empty]
    -- Small tail norm of `d` on `T_k := {z | (k+1)/4 < ‖z‖}`:
    have htail : ∃ k : ℕ, ∫ q in {z : ℂ | ((k : ℝ) + 1) / 4 < ‖z‖} ×ˢ (univ : Set (Fin 2)),
        d q ^ 2 ∂QuantumZipper.K3.gradMeasure U₀ < δ ^ 2 := by
      have hint : Integrable (fun q => d q ^ 2) (QuantumZipper.K3.gradMeasure U₀) := (Lp.memLp d).integrable_sq
      have hlim := tendsto_setIntegral_of_antitone (μ := QuantumZipper.K3.gradMeasure U₀)
        (f := fun q => d q ^ 2) (s := fun k => {z : ℂ | ((k : ℝ) + 1) / 4 < ‖z‖} ×ˢ (univ : Set (Fin 2)))
        (fun k => (hT k).prod MeasurableSet.univ) (fun i j h => prod_mono (hT_anti h) subset_rfl)
        ⟨0, hint.integrableOn⟩
      have h0 : (QuantumZipper.K3.gradMeasure U₀) (⋂ k, {z : ℂ | ((k : ℝ) + 1) / 4 < ‖z‖} ×ˢ (univ : Set (Fin 2))) = 0 := by
        have e : (⋂ k, {z : ℂ | ((k : ℝ) + 1) / 4 < ‖z‖} ×ˢ (univ : Set (Fin 2))) =
            (⋂ k, {z : ℂ | ((k : ℝ) + 1) / 4 < ‖z‖}) ×ˢ univ := by ext q; simp [mem_iInter]
        rw [e, QuantumZipper.K3.gradMeasure, Measure.prod_prod,
          Measure.restrict_apply' hU₀_open.measurableSet, measure_mono_null inter_subset_left hT_null, zero_mul]
      rw [setIntegral_measure_zero _ h0] at hlim
      obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.1 hlim) (δ ^ 2) (by positivity)
      refine ⟨k, ?_⟩
      have := hk k le_rfl
      rw [Real.dist_eq, sub_zero] at this
      exact (le_abs_self _).trans_lt this
    obtain ⟨k, hk_tail⟩ := htail
    set R : ℝ := (k : ℝ) + 1
    have hR : 0 < R := by positivity
    have hinf : Tendsto (fun s => ‖e.η s‖) atTop atTop :=
      tendsto_norm_atTop_iff_cobounded.2 htip.infty
    obtain ⟨T0, hT0⟩ := eventually_atTop.1 (hinf.eventually_gt_atTop R)
    obtain ⟨m, hm⟩ := exists_nat_gt T0
    have hm_norm : R < ‖e.η (m : ℝ)‖ := hT0 (m : ℝ) hm.le
    -- Approximate `d ∈ K (V m)` by `gradFeat U₀ f` with `f ∈ zeroSpace (V m)`:
    have happrox : ∃ f ∈ QuantumZipper.zeroSpace (V m), ‖d - QuantumZipper.K3.gradFeat U₀ f‖ ≤ δ := by
      have hmem : d ∈ closure (Set.range fun f : QuantumZipper.zeroSpace (V m) => QuantumZipper.K3.gradFeat U₀ f.1) := by
        have := hd m
        simpa [K, QuantumZipper.K3.gradClosure] using this
      obtain ⟨y, ⟨⟨f, hf⟩, rfl⟩, hy⟩ := Metric.mem_closure_iff.1 hmem δ hδ
      exact ⟨f, hf, by rw [← dist_eq_norm]; exact hy.le⟩
    obtain ⟨f, hf, hfd⟩ := happrox
    have hfU : f ∈ QuantumZipper.zeroSpace U₀ := ⟨hf.1, hf.2.1, hf.2.2.trans (hV_sub m)⟩
    set w : ℂ → ℝ := fun z => 1 - N4_5P.bump 0 R z
    have hw : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w := contDiff_const.sub (N4_5P.contDiff_bump 0 R)
    have hdw' : ∀ z, fderiv ℝ w z = -fderiv ℝ (N4_5P.bump 0 R) z := fun z => by rw [fderiv_const_sub]
    have hfg : f * (fun z => 1 - w z) ∈ QuantumZipper.zeroSpace W := by
      refine ⟨hf.1.mul (contDiff_const.sub hw), hf.2.1.mul_right, fun z hz => ?_⟩
      have h1 : z ∈ V m := hf.2.2 (tsupport_mul_subset_left hz)
      have h2 : z ∈ tsupport fun z => 1 - w z := tsupport_mul_subset_right hz
      intro hmem
      rcases hmem with rfl | ⟨s, rfl⟩
      · exact h1 (Or.inl rfl)
      · rcases le_or_gt s (m : ℝ) with hsm | hsm
        · exact h1 (Or.inr ⟨s, hsm, rfl⟩)
        · refine (notMem_tsupport_iff_eventuallyEq.2 ?_) h2
          have hop : IsOpen {y : ℂ | R < ‖y‖} := isOpen_lt continuous_const continuous_norm
          filter_upwards [hop.mem_nhds (hT0 s (hm.le.trans hsm.le))] with y hy
          simp only [w, Pi.zero_apply, sub_sub_cancel,
            N4_5P.bump_of_ge hR (show R ≤ ‖y - 0‖ by rw [sub_zero]; exact hy.le)]
    -- IVT on `‖e.η s‖` from `s → -∞` (`‖e.η s‖ → 0`) to `s = m` (`‖e.η m‖ > R`):
    -- every circle `‖z‖ = r ∈ [R/2, R]` meets `e.trace m`, where `f` vanishes!
    have hzero_circle : ∀ r ∈ Icc (R / 2) R, ∃ z, ‖z - 0‖ = r ∧ f z = 0 := by
      intro r hr
      obtain ⟨s₀, hs₀⟩ := htip.eventually_mem_atBot (Metric.ball_mem_nhds 0 (by linarith [hr.1] : 0 < R / 4))
      let s_lo := min s₀ (m : ℝ)
      have hlo : ‖e.η s_lo‖ < r := by
        have h1 := hs₀ s_lo (min_le_left _ _)
        rw [Metric.mem_ball, dist_zero_right] at h1
        linarith [hr.1]
      have hhi : r < ‖e.η (m : ℝ)‖ := lt_of_le_of_lt hr.2 hm_norm
      have hcont : ContinuousOn (fun s => ‖e.η s‖) (Icc s_lo (m : ℝ)) :=
        (htip.cont.norm).continuousOn
      have hmem : r ∈ Icc (‖e.η s_lo‖) (‖e.η (m : ℝ)‖) := ⟨hlo.le, hhi.le⟩
      obtain ⟨s, hs, hsr⟩ := intermediate_value_Icc (min_le_right s₀ (m : ℝ)) hcont hmem
      refine ⟨e.η s, by rw [sub_zero]; exact hsr, ?_⟩
      exact image_eq_zero_of_notMem_tsupport fun h => hf.2.2 h (Or.inr ⟨s, hs.2, rfl⟩)
    -- Apply `N4_5P.lintegral_energy_mul` directly to `f` and `w` on `S := {z | R/4 < ‖z‖}`!
    have hL := N4_5P.lintegral_energy_mul (hf.1.of_le (by simp)) (hw.of_le (by simp)) (hT k)
      (a := R / 2) (b := R) (K := 2 * M / R) (by positivity)
      (fun z => by
        have h0 := N4_5P.bump_nonneg 0 R z; have h1 := N4_5P.bump_le_one 0 R z
        rw [abs_le]; constructor <;> simp only [w] <;> linarith)
      (fun z hz => by
        simp only [mem_ofPred_eq]; by_contra hc; rw [not_lt] at hc
        exact hz (by simp [w, N4_5P.bump_of_le hR (show ‖z - 0‖ ≤ R / 2 by rw [sub_zero]; linarith)]))
      (fun z => by rw [hdw', norm_neg]; exact N4_5P.norm_fderiv_bump_le hR hM z)
      (fun z hz => by
        rw [hdw', neg_ne_zero] at hz; by_contra hc
        simp only [N4_5P.ann, mem_ofPred_eq, not_and_or, not_le] at hc
        exact hz (N4_5P.fderiv_bump_eq_zero hR hc))
      (fun z hz => by simp only [N4_5P.ann, mem_ofPred_eq, sub_zero] at hz ⊢; linarith [hz.1])
      hzero_circle
    -- Combine `⟪d, gradFeat U₀ (f * (1 - w))⟫ = 0`, `‖gradFeat U₀ (f * w)‖ ≤ C * (δ + δ)`, and `‖d - gradFeat U₀ f‖ ≤ δ`!
    have horth : ⟪d, QuantumZipper.K3.gradFeat U₀ (f * fun z => 1 - w z)⟫ = 0 :=
      (Submodule.mem_orthogonal' _ _).1 hdW _
        (Submodule.subset_topologicalClosure (QuantumZipper.K3.gradFeat_mem_gradClosure hfg))
    have hfw : f * w ∈ QuantumZipper.zeroSpace U₀ :=
      ⟨hf.1.mul hw, hf.2.1.mul_right, tsupport_mul_subset_left.trans hfU.2.2⟩
    have hfgU : f * (fun z => 1 - w z) ∈ QuantumZipper.zeroSpace U₀ :=
      ⟨hf.1.mul (contDiff_const.sub hw), hf.2.1.mul_right, tsupport_mul_subset_left.trans hfU.2.2⟩
    have hsplit_gf : QuantumZipper.K3.gradFeat U₀ f - QuantumZipper.K3.gradFeat U₀ (f * fun z => 1 - w z) =
        QuantumZipper.K3.gradFeat U₀ (f * w) := by
      have h1 : f = f * (fun z => 1 - w z) + f * w := by funext z; simp; ring
      have h2 := QuantumZipper.K3.gradFeat_add (QuantumZipper.K3.isDNSpace_zeroSpace U₀) hfgU hfw
      rw [← h1] at h2; rw [h2]; abel
    have hCeq : 2 + 8 * π ^ 2 * (2 * M / R) ^ 2 * R ^ 2 = C ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; field_simp [hR.ne']; ring
    have hnorm_fw : ‖QuantumZipper.K3.gradFeat U₀ (f * w)‖ ≤ C * (δ + ‖d - QuantumZipper.K3.gradFeat U₀ f‖) := by
      have i1 : Integrable fun z => ‖fderiv ℝ (f * w) z‖ ^ 2 := by
        simpa using QuantumZipper.K3.energy_on hfw univ
      have i2 : IntegrableOn (fun z => ‖fderiv ℝ f z‖ ^ 2) {z : ℂ | ((k : ℝ) + 1) / 4 < ‖z‖} :=
        QuantumZipper.K3.energy_on hfU _
      rw [hCeq, ← ofReal_integral_eq_lintegral_ofReal i1 (Eventually.of_forall fun z => sq_nonneg _),
        ← ofReal_integral_eq_lintegral_ofReal i2 (Eventually.of_forall fun z => sq_nonneg _),
        ← ENNReal.ofReal_mul (sq_nonneg C)] at hL
      have hL' := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sq_nonneg C) (integral_nonneg fun _ => sq_nonneg _))).1 hL
      have htail_f : (2 * π)⁻¹ * ∫ z in {z : ℂ | ((k : ℝ) + 1) / 4 < ‖z‖}, ‖fderiv ℝ f z‖ ^ 2 ≤
          (δ + ‖d - QuantumZipper.K3.gradFeat U₀ f‖) ^ 2 := by
        -- Triangle inequality in `L²(S × Fin 2, gradMeasure U₀)` between `d` and `gradFeat U₀ f`!
        let S := {z : ℂ | ((k : ℝ) + 1) / 4 < ‖z‖} ×ˢ (univ : Set (Fin 2))
        have hS : MeasurableSet S := (hT k).prod MeasurableSet.univ
        have hgf_sq : (2 * π)⁻¹ * ∫ z in {z : ℂ | ((k : ℝ) + 1) / 4 < ‖z‖}, ‖fderiv ℝ f z‖ ^ 2 =
            ∫ q in S, (QuantumZipper.K3.gradFeat U₀ f q) ^ 2 ∂QuantumZipper.K3.gradMeasure U₀ := by
          rw [QuantumZipper.K3.setIntegral_gradFeat_sq hU₀_open hfU (hT k)]
        rw [hgf_sq]
        have htri : √(∫ q in S, (QuantumZipper.K3.gradFeat U₀ f q) ^ 2 ∂QuantumZipper.K3.gradMeasure U₀) ≤
            √(∫ q in S, (d q) ^ 2 ∂QuantumZipper.K3.gradMeasure U₀) +
            √(∫ q in S, ((d - QuantumZipper.K3.gradFeat U₀ f) q) ^ 2 ∂QuantumZipper.K3.gradMeasure U₀) := by
          have hd_L2 := (Lp.memLp d).restrict S
          have hdiff_L2 := (Lp.memLp (d - QuantumZipper.K3.gradFeat U₀ f)).restrict S
          have hf_L2 := (Lp.memLp (QuantumZipper.K3.gradFeat U₀ f)).restrict S
          have hsn := MeasureTheory.eLpNorm_add_le (p := 2) hd_L2.aestronglyMeasurable
            hdiff_L2.neg.aestronglyMeasurable (by norm_num)
          -- Elementary Cauchy-Schwarz on `∫ (a - b)²`:
          have h1 := integral_nonneg (μ := (QuantumZipper.K3.gradMeasure U₀).restrict S) (fun q => sq_nonneg (d q))
          have h2 := integral_nonneg (μ := (QuantumZipper.K3.gradMeasure U₀).restrict S)
            (fun q => sq_nonneg ((d - QuantumZipper.K3.gradFeat U₀ f) q))
          have hcs : ∫ q in S, |d q| * |(d - QuantumZipper.K3.gradFeat U₀ f) q| ∂QuantumZipper.K3.gradMeasure U₀ ≤
              √(∫ q in S, d q ^ 2 ∂QuantumZipper.K3.gradMeasure U₀) *
              √(∫ q in S, (d - QuantumZipper.K3.gradFeat U₀ f) q ^ 2 ∂QuantumZipper.K3.gradMeasure U₀) := by
            have := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
              Real.HolderConjugate.two_two (ae_of_all _ fun _ => abs_nonneg _)
              (ae_of_all _ fun _ => abs_nonneg _)
              (by simpa [MemLp, Real.rpow_two] using hd_L2.abs)
              (by simpa [MemLp, Real.rpow_two] using hdiff_L2.abs)
            simpa [Real.sqrt_eq_rpow, Real.rpow_two, sq_abs] using this
          have hpt : ∀ᵐ q ∂(QuantumZipper.K3.gradMeasure U₀).restrict S,
              (QuantumZipper.K3.gradFeat U₀ f q) ^ 2 ≤
                d q ^ 2 + 2 * (|d q| * |(d - QuantumZipper.K3.gradFeat U₀ f) q|) +
                  (d - QuantumZipper.K3.gradFeat U₀ f) q ^ 2 := by
            filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub d (QuantumZipper.K3.gradFeat U₀ f))] with q hq
            have hfe : QuantumZipper.K3.gradFeat U₀ f q = d q - (d - QuantumZipper.K3.gradFeat U₀ f) q := by
              rw [hq]; simp
            rw [hfe]
            nlinarith [le_abs_self (d q * (d - QuantumZipper.K3.gradFeat U₀ f) q),
              neg_le_abs (d q * (d - QuantumZipper.K3.gradFeat U₀ f) q),
              abs_mul (d q) ((d - QuantumZipper.K3.gradFeat U₀ f) q)]
          have hint_d := (Lp.memLp d).integrable_sq.integrableOn (s := S)
          have hint_diff := (Lp.memLp (d - QuantumZipper.K3.gradFeat U₀ f)).integrable_sq.integrableOn (s := S)
          have hint_f := (Lp.memLp (QuantumZipper.K3.gradFeat U₀ f)).integrable_sq.integrableOn (s := S)
          have hint_m : IntegrableOn (fun q => |d q| * |(d - QuantumZipper.K3.gradFeat U₀ f) q|) S
              (QuantumZipper.K3.gradMeasure U₀) :=
            (hd_L2.abs.integrable_mul hdiff_L2.abs)
          have hle := integral_mono_ae hint_f ((hint_d.add (hint_m.const_mul 2)).add hint_diff) hpt
          rw [integral_add (hint_d.add (hint_m.const_mul 2)) hint_diff,
            integral_add hint_d (hint_m.const_mul 2), integral_const_mul] at hle
          have hsq : ∫ q in S, (QuantumZipper.K3.gradFeat U₀ f q) ^ 2 ∂QuantumZipper.K3.gradMeasure U₀ ≤
              (√(∫ q in S, d q ^ 2 ∂QuantumZipper.K3.gradMeasure U₀) +
               √(∫ q in S, (d - QuantumZipper.K3.gradFeat U₀ f) q ^ 2 ∂QuantumZipper.K3.gradMeasure U₀)) ^ 2 := by
            nlinarith [Real.sq_sqrt h1, Real.sq_sqrt h2]
          exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
        have hdiff_le : √(∫ q in S, ((d - QuantumZipper.K3.gradFeat U₀ f) q) ^ 2 ∂QuantumZipper.K3.gradMeasure U₀) ≤
            ‖d - QuantumZipper.K3.gradFeat U₀ f‖ := by
          have h1 : ∫ q in S, ((d - QuantumZipper.K3.gradFeat U₀ f) q) ^ 2 ∂QuantumZipper.K3.gradMeasure U₀ ≤
              ∫ q, ((d - QuantumZipper.K3.gradFeat U₀ f) q) ^ 2 ∂QuantumZipper.K3.gradMeasure U₀ :=
            setIntegral_le_integral (Lp.memLp _).integrable_sq (ae_of_all _ fun _ => sq_nonneg _)
          have h2 : ∫ q, ((d - QuantumZipper.K3.gradFeat U₀ f) q) ^ 2 ∂QuantumZipper.K3.gradMeasure U₀ =
              ‖d - QuantumZipper.K3.gradFeat U₀ f‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, L2.inner_def]
            refine integral_congr_ae (ae_of_all _ fun q => ?_); simp [sq]
          rw [h2] at h1
          exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (norm_nonneg _))
        have hd_le : √(∫ q in S, d q ^ 2 ∂QuantumZipper.K3.gradMeasure U₀) ≤ δ :=
          (Real.sqrt_le_sqrt hk_tail.le).trans_eq (Real.sqrt_sq hδ.le)
        have htot := htri.trans (add_le_add hd_le hdiff_le)
        nlinarith [Real.sq_sqrt (integral_nonneg (μ := (QuantumZipper.K3.gradMeasure U₀).restrict S)
          (fun q => sq_nonneg (QuantumZipper.K3.gradFeat U₀ f q)))]
      have he1 : ‖QuantumZipper.K3.gradFeat U₀ (f * w)‖ ^ 2 = (2 * π)⁻¹ * ∫ z, ‖fderiv ℝ (f * w) z‖ ^ 2 := by
        rw [QuantumZipper.K3.norm_gradFeat_sq (hfw.1.of_le (by simp)) (QuantumZipper.K3.energy_on hfw U₀),
          QuantumZipper.K3.energy_eq_of_tsupport_subset hfw.2.2]
      have hsq_fw : ‖QuantumZipper.K3.gradFeat U₀ (f * w)‖ ^ 2 ≤ (C * (δ + ‖d - QuantumZipper.K3.gradFeat U₀ f‖)) ^ 2 := by
        rw [he1, mul_pow]
        have hpi : (0 : ℝ) ≤ (2 * π)⁻¹ := by positivity
        nlinarith
      exact (Real.sqrt_le_sqrt hsq_fw).trans_eq (Real.sqrt_sq (mul_nonneg hC (by positivity))) |> fun h => by
        rwa [Real.sqrt_sq (norm_nonneg _)] at h
    -- Finally, `‖d‖² = ⟪d, d - gradFeat f⟫ + ⟪d, gradFeat (f * w)⟫`:
    have hinner_d : ‖d‖ ^ 2 = ⟪d, d - QuantumZipper.K3.gradFeat U₀ f⟫ +
        ⟪d, QuantumZipper.K3.gradFeat U₀ (f * w)⟫ := by
      rw [← hsplit_gf, inner_sub_right, horth, sub_zero, inner_sub_right, real_inner_self_eq_norm_sq]; ring
    have hle1 : ⟪d, d - QuantumZipper.K3.gradFeat U₀ f⟫ ≤ ‖d‖ * δ :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hfd (norm_nonneg d))
    have hle2 : ⟪d, QuantumZipper.K3.gradFeat U₀ (f * w)⟫ ≤ ‖d‖ * (C * (2 * δ)) :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        (hnorm_fw.trans (mul_le_mul_of_nonneg_left (by linarith) hC)) (norm_nonneg d))
    have hδC : δ * (1 + 2 * C) ≤ ε := by
      have h1 : δ ≤ ε / (2 * C + 1) := (min_le_right _ _).trans (min_le_right _ _)
      have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * C + 1)).1 h1
      linarith
    have hcontra : ‖d‖ ^ 2 ≤ ‖d‖ * ε := by nlinarith
    nlinarith
  -- Apply `N4_5O.tendsto_starProjection_anti` to `c := covVec U₀ φ`!
  let c := QuantumZipper.Thm11Asm.covVec U₀ φ
  have hproj := N4_5O.tendsto_starProjection_anti (fun N => K (V N)) (fun i j hij => hK_mono (hanti hij))
    (fun N => (K (V N)).isClosed_topologicalClosure) (K W) (fun N => hK_mono (hW_sub N)) hsynth c
  have hnorm_lim := ((continuous_norm.tendsto _).comp hproj).pow 2
  -- Identify `greenCov (V N) φ φ = ‖(K (V N)).starProjection c‖ ^ 2` and `greenCov W φ φ = ‖(K W).starProjection c‖ ^ 2`:
  have hcov_proj (S : Set ℂ) (hSo : IsOpen S) (hSU : S ⊆ U₀) (hφS : tsupport (φ : ℂ → ℝ) ⊆ S)
      [hcS : (K S).HasOrthogonalProjection] :
      greenCov S φ φ = ‖(K S).starProjection c‖ ^ 2 := by
    haveI : IsFiniteMeasure (QuantumZipper.testMeasPos (φ : ℂ → ℝ)) :=
      (QuantumZipper.K3.isGoodMeas_withDensity φ.continuous φ.hasCompactSupport).1
    haveI : IsFiniteMeasure (QuantumZipper.testMeasNeg (φ : ℂ → ℝ)) :=
      (QuantumZipper.K3.isGoodMeas_withDensity φ.continuous.neg φ.hasCompactSupport.neg).1
    exact plane_greenCov_eq_norm_starProjection hgen hSo hSU φ
  rw [hcov_proj W hW_open (hW_sub 0) hφ]
  exact hnorm_lim.congr fun N => (hcov_proj (V N) (hV_open N) (hV_sub N) (hφ.trans (hW_sub N))).symm

/-! ### Helper 2b: Real martingale limit of `M_seq N · φ` & `N4_5L.condExp_limit` -/

/-- The discrete filtration generated by the plane ray records at integer capacities `N : ℕ`. -/
def recordNatFilt {Ω : Type} [mΩ : MeasurableSpace Ω] (e : Ω → PlaneRay) (ρ : ℝ)
    (he : ∀ N : ℕ, Measurable (fun x : Ω => (e x).record ρ (N : ℝ))) :
    Filtration ℕ mΩ where
  seq N := observed (fun x : Ω => (e x).record ρ (N : ℝ))
  mono' M N hMN := by
    have hcomp : (fun x : Ω => (e x).record ρ (M : ℝ)) =
        N21_3.recMap ρ (M : ℝ) ∘ fun x : Ω => (e x).record ρ (N : ℝ) :=
      funext fun x => N21_3.record_eq (e x) ρ (Nat.cast_le.2 hMN)
    rw [hcomp]
    exact N21_3.observed_comp_le (N21_3.measurable_recMap ρ (M : ℝ))
  le' N := (he N).comap_le

/-- Given conditional means `M_seq N` with `GreenGiven` along `recordNatFilt e ρ he`,
if `E_K.indicator (H_g · φ)` is integrable with conditional mean `E_K.indicator (M_seq N · φ)`
on the truncations `E_K` covering `univ`, then `M_seq N x φ → M_∞ x φ` `P`-a.e. AND
`P[cis (H_g · φ) | ⨆ N, ℱ N] =ᵐ charGaussian (M_∞ · φ) (greenCov e.slitRegion φ φ)`. -/
theorem ae_charGaussian_iSup_of_greenGiven {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (e : Ω → PlaneRay) (ρ : ℝ)
    (he : ∀ N : ℕ, Measurable (fun x : Ω => (e x).record ρ (N : ℝ)))
    {H_g : Ω → PlaneField} {M_seq : ℕ → Ω → PlaneField} {φ : PlaneTest}
    (hH_meas : Measurable H_g)
    (hGreen : ∀ N : ℕ, GreenGiven P (recordNatFilt e ρ he N) H_g (M_seq N) (fun x => (e x).outside (N : ℝ)))
    (hcov_lim : ∀ᵐ x ∂P, Tendsto (fun N : ℕ => greenCov ((e x).outside (N : ℝ)) φ φ)
      atTop (𝓝 (greenCov ((e x).slitRegion) φ φ)))
    {E : ℕ → Set Ω} (hE_cov : ∀ x, ∃ K : ℕ, x ∈ E K)
    (hE_int : ∀ K : ℕ, Integrable ((E K).indicator fun x => H_g x φ) P)
    (hE_ce : ∀ K N : ℕ,
      P[(E K).indicator (fun x => H_g x φ) | recordNatFilt e ρ he N] =ᵐ[P]
        (E K).indicator (fun x => M_seq N x φ)) :
    let ℱ := recordNatFilt e ρ he
    let m_∞ : Ω → ℝ := fun x => limUnder atTop (fun N : ℕ => M_seq N x φ)
    (∀ᵐ x ∂P, Tendsto (fun N : ℕ => M_seq N x φ) atTop (𝓝 (m_∞ x))) ∧
    P[fun x => cis (H_g x φ) | ⨆ N, ℱ N] =ᵐ[P]
      fun x => charGaussian (m_∞ x) (greenCov ((e x).slitRegion) φ φ) := by
  intro ℱ m_∞
  have hconv_K : ∀ K : ℕ, ∀ᵐ x ∂P, x ∈ E K →
      ∃ L : ℝ, Tendsto (fun N : ℕ => M_seq N x φ) atTop (𝓝 L) := by
    intro K
    have hlevy := tendsto_ae_condExp (μ := P) (ℱ := ℱ) ((E K).indicator fun x => H_g x φ)
    filter_upwards [hlevy, ae_all_iff.2 (hE_ce K)] with x hL hce hxE
    refine ⟨(P[(E K).indicator (fun y => H_g y φ) | ⨆ N, ℱ N]) x, ?_⟩
    exact hL.congr fun N => by rw [hce N, indicator_of_mem hxE]
  have hconv : ∀ᵐ x ∂P, Tendsto (fun N : ℕ => M_seq N x φ) atTop (𝓝 (m_∞ x)) := by
    filter_upwards [ae_all_iff.2 hconv_K] with x hx
    obtain ⟨K, hK⟩ := hE_cov x
    obtain ⟨L, hL⟩ := hx K hK
    have hlim_eq : m_∞ x = L := hL.limUnder_eq
    rwa [hlim_eq]
  refine ⟨hconv, ?_⟩
  have hX_meas : Measurable fun x => H_g x φ := (LQGMetric.measurable_distOn_apply φ).comp hH_meas
  refine N4_5L.condExp_limit ℱ hX_meas (fun N => (hGreen N).2.2 φ) ?_
  filter_upwards [hconv, hcov_lim] with x hm hv
  exact ⟨hm, hv⟩

/-! ### Helper 3: Bank limit of `e.extMean p N₀` along a calibrated lens -/

/-- When `x₀ ∈ ℝ \ {0}` has already been drawn by time `N₀` (`sA x₀ < N₀` for `x₀ > 0`, or
`tC x₀ < N₀` for `x₀ < 0`) and `BanksAt e N₀` holds, the pulled-back mean
`e.extMean p N₀ (l.project z) + d - (p.A + p.σ) * (l.liftMap z).im - p.b * (l.liftMap z).re - p.σ * l.argument z`
tends to `(coneHeights p d).value x₀` as `z → x₀` in `H`! -/
theorem tendsto_lens_extMean_at_bank {e : PlaneRay} {p : Seed} (hp : p.good)
    (hgen : e.generated) (hba : ∀ t : ℝ, N29_6.BanksAt e t)
    {θ₀ θ₁ : ℝ} {l : Lens} (hl : l.based p θ₀ e.sequence)
    {x₀ : ℝ} (hx₀ : x₀ ≠ 0) {N₀ : ℕ}
    (hbefore : l.physical ⊆ e.exterior (N₀ : ℝ))
    (hdrawn : l.project (x₀ : ℂ) ∈ e.trace (N₀ : ℝ) ∧ l.project (x₀ : ℂ) ≠ e.η (N₀ : ℝ) ∧ l.project (x₀ : ℂ) ≠ 0) :
    let d := (θ₁ - θ₀) * p.σ
    Tendsto (fun z : ℂ => e.extMean p (N₀ : ℝ) (l.project z) + d -
        (p.A + p.σ) * (l.liftMap z).im - p.b * (l.liftMap z).re - p.σ * l.argument z)
      (𝓝[H] (x₀ : ℂ)) (𝓝 ((coneHeights p d).value x₀)) := by
  intro d
  have hf : reciprocalDisk (e.trace (N₀ : ℝ)) (N₀ : ℝ) (e.inv (N₀ : ℝ)) :=
    ((hgen (N₀ : ℝ)).2.2.2 (N₀ : ℝ) le_rfl).2.1.1
  let Φ : ℂ → ℂ := fun z => e.jCoord (N₀ : ℝ) (l.project z)
  let Q := e.extLog (N₀ : ℝ) (fun x => x * e.jCoord (N₀ : ℝ) x / Real.exp (N₀ : ℝ))
  let L := e.extLog (N₀ : ℝ) (fun x => -x ^ 2 * deriv (e.jCoord (N₀ : ℝ)) x / Real.exp (N₀ : ℝ))
  let α : ℂ → ℝ := fun z => (Q (l.project z)).im - (l.liftMap z).im
  let β : ℂ → ℝ := fun z => (L (l.project z)).im - (l.liftMap z).im + l.argument z
  -- By `lens_extMean_cancellation`, for all `z ∈ H`, our expression equals:
  -- `(e.lifted p.ρ N₀).harmonic p.q p.C (Φ z) + p.a * α z - p.σ * β z + p.b * Real.log ‖Φ z‖ - π * p.σ + d`!
  -- Because `l.project x₀ ∈ e.trace N₀ \ {0, e.η N₀}` lies on the exposed right bank (`x₀ > 0`) or left bank (`x₀ < 0`)
  -- of `e.trace N₀` (`hba N₀`), `Φ` extends conformally by Schwarz reflection across a small real interval `(x₀ - δ, x₀ + δ)`
  -- sending `(x₀ - δ, x₀ + δ)` strictly monotonically into the corresponding unit-circle arc `cis '' Ioo (-V) (-U)` (for `x₀ > 0`)
  -- or `cis '' Ioo (-U) (2π - V)` (for `x₀ < 0`), with `‖Φ x₀‖ = 1`, `α z → θ_x` (resp. `θ_x - 2π`), `β z → θ_x - π/2` (resp. `θ_x - 2π - π/2`)!
  have hX_mem : e.X (N₀ : ℝ) ∈ Ioo 0 fullTurn := (hgen (N₀ : ℝ)).2.1
  have hV_eq : e.V (N₀ : ℝ) = e.U (N₀ : ℝ) + e.X (N₀ : ℝ) := rfl
  rcases lt_or_gt_of_ne hx₀ with hneg | hpos
  · -- Left bank (`x₀ < 0`): `Φ(z) → cis θ_x` with `θ_x ∈ Ioo (-e.U N₀) (fullTurn - e.V N₀)`,
    -- `α z → θ_x - fullTurn`, `β z → θ_x - fullTurn - π / 2`, `Real.log ‖Φ z‖ → 0`!
    obtain ⟨θ_x, hθ_mem, hΦ_lim, hα_lim, hβ_lim⟩ :=
      N29_6.banksAt_lens_left_limit hf (hba (N₀ : ℝ)) hl hbefore hdrawn hneg
    have hharm_cont : ContinuousAt ((e.lifted p.ρ (N₀ : ℝ)).harmonic p.q p.C) (cis θ_x) := by
      -- Both `1 - cis θ_x * cis (e.U N₀)` and `1 - cis θ_x * cis (e.V N₀)` lie in `slitPlane`!
      have hne1 : cis θ_x * cis (e.U (N₀ : ℝ)) ≠ 1 := by
        rw [← N21_2.cis_add]
        intro h; obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h
        have him := congrArg Complex.im hk
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
          Complex.I_re, mul_zero, add_zero, Complex.intCast_re, Complex.intCast_im,
          Complex.re_ofNat, Complex.im_ofNat] at him
        have h1 : 0 < θ_x + e.U (N₀ : ℝ) := by linarith [hθ_mem.1]
        have h2 : θ_x + e.U (N₀ : ℝ) < 2 * π := by unfold fullTurn at hθ_mem; linarith [hθ_mem.2, hX_mem.1, hV_eq]
        have hk0 : k = 0 := by
          have : (k : ℝ) * (2 * π) = θ_x + e.U (N₀ : ℝ) := by linarith
          have hk_pos : (0 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos]
          have hk_lt1 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
          have : (0 : ℤ) < k := by exact_mod_cast hk_pos
          have : k < 1 := by exact_mod_cast hk_lt1
          omega
        rw [hk0] at him; simp at him; linarith
      have hne2 : cis θ_x * cis (e.V (N₀ : ℝ)) ≠ 1 := by
        rw [← N21_2.cis_add]
        intro h; obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h
        have him := congrArg Complex.im hk
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
          Complex.I_re, mul_zero, add_zero, Complex.intCast_re, Complex.intCast_im,
          Complex.re_ofNat, Complex.im_ofNat] at him
        have h1 : 0 < θ_x + e.V (N₀ : ℝ) := by linarith [hθ_mem.1, hX_mem.1, hV_eq]
        have h2 : θ_x + e.V (N₀ : ℝ) < 2 * π := by unfold fullTurn at hθ_mem; linarith [hθ_mem.2]
        have : (k : ℝ) * (2 * π) = θ_x + e.V (N₀ : ℝ) := by linarith
        have hk_pos : (0 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos]
        have hk_lt1 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
        have : (0 : ℤ) < k := by exact_mod_cast hk_pos
        have : k < 1 := by exact_mod_cast hk_lt1
        omega
      have hslit (w : ℂ) (hw : ‖w‖ = 1) (hne : w ≠ 1) : 1 - w ∈ Complex.slitPlane := by
        refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
        rw [Complex.sub_re, Complex.one_re]
        have hle : w.re ≤ 1 := (Complex.re_le_norm w).trans hw.le
        rcases eq_or_lt_of_le hle with h1 | hlt
        · exfalso
          have him0 : w.im = 0 := by
            have hsq := Complex.normSq_apply w
            have hns : Complex.normSq w = 1 := by rw [Complex.normSq_eq_norm_sq, hw, one_pow]
            rw [h1] at hsq; nlinarith
          exact hne (Complex.ext h1 him0)
        · linarith
      unfold PlaneRay.lifted CircleWord.harmonic CircleWord.reciprocal
      simp only [CircleWord.Idx, List.length_singleton, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, CircleWord.v, CircleWord.ρ, List.get_eq_getElem, List.getElem_cons_zero,
        neg_neg]
      have hs1 := hslit (cis θ_x * cis (e.U (N₀ : ℝ))) (by rw [norm_mul, norm_cis, norm_cis, mul_one]) hne1
      have hs2 := hslit (cis θ_x * cis (e.V (N₀ : ℝ))) (by rw [norm_mul, norm_cis, norm_cis, mul_one]) hne2
      exact (((continuousAt_const.sub (continuousAt_const.mul ((Complex.continuousAt_arg hs1).comp
        (continuousAt_const.sub (continuousAt_id.mul continuousAt_const))))).sub
        (continuousAt_const.mul ((Complex.continuousAt_arg hs2).comp
          (continuousAt_const.sub (continuousAt_id.mul continuousAt_const))))))
    have hlog_lim : Tendsto (fun z => Real.log ‖Φ z‖) (𝓝[H] (x₀ : ℂ)) (𝓝 0) := by
      have h1 : Tendsto (fun z => ‖Φ z‖) (𝓝[H] (x₀ : ℂ)) (𝓝 1) := by
        simpa only [norm_cis] using hΦ_lim.norm
      simpa only [Real.log_one] using (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    have hcomb := (((((hharm_cont.tendsto.comp hΦ_lim).add (hα_lim.const_mul p.a)).sub
      (hβ_lim.const_mul p.σ)).add (hlog_lim.const_mul p.b)).sub tendsto_const_nhds).add_const d
    have hval : (e.lifted p.ρ (N₀ : ℝ)).harmonic p.q p.C (cis θ_x) + p.a * (θ_x - fullTurn) -
        p.σ * (θ_x - fullTurn - π / 2) + p.b * 0 - π * p.σ + d = (coneHeights p d).value x₀ := by
      rw [mul_zero, add_zero]
      have hL := left_bank_value p hp (e.U (N₀ : ℝ)) (e.X (N₀ : ℝ)) θ_x hX_mem hθ_mem
      have hval_c : (coneHeights p d).value x₀ = lam p.q - p.r + d := by simp [coneHeights, hneg]
      rw [hval_c]; change _ = _; rw [← hV_eq] at hL; linarith
    rw [hval] at hcomb
    refine hcomb.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun z hz => ?_)
    have hcan := (lens_extMean_cancellation hf hl.1.1 hbefore hz).2.2
    dsimp only [Φ, α, β] at hcan ⊢; linarith
  · -- Right bank (`x₀ > 0`): exact symmetric argument using `right_bank_value`!
    obtain ⟨θ_x, hθ_mem, hΦ_lim, hα_lim, hβ_lim⟩ :=
      N29_6.banksAt_lens_right_limit hf (hba (N₀ : ℝ)) hl hbefore hdrawn hpos
    have hharm_cont : ContinuousAt ((e.lifted p.ρ (N₀ : ℝ)).harmonic p.q p.C) (cis θ_x) := by
      have hne1 : cis θ_x * cis (e.U (N₀ : ℝ)) ≠ 1 := by
        rw [← N21_2.cis_add]
        intro h; obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h
        have him := congrArg Complex.im hk
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
          Complex.I_re, mul_zero, add_zero, Complex.intCast_re, Complex.intCast_im,
          Complex.re_ofNat, Complex.im_ofNat] at him
        have h1 : -(2 * π) < θ_x + e.U (N₀ : ℝ) := by unfold fullTurn at hX_mem; linarith [hθ_mem.1, hX_mem.2, hV_eq]
        have h2 : θ_x + e.U (N₀ : ℝ) < 0 := by linarith [hθ_mem.2]
        have : (k : ℝ) * (2 * π) = θ_x + e.U (N₀ : ℝ) := by linarith
        have hk_gt : (-1 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos]
        have hk_neg : (k : ℝ) < 0 := by nlinarith [Real.pi_pos]
        have : (-1 : ℤ) < k := by exact_mod_cast hk_gt
        have : k < 0 := by exact_mod_cast hk_neg
        omega
      have hne2 : cis θ_x * cis (e.V (N₀ : ℝ)) ≠ 1 := by
        rw [← N21_2.cis_add]
        intro h; obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h
        have him := congrArg Complex.im hk
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
          Complex.I_re, mul_zero, add_zero, Complex.intCast_re, Complex.intCast_im,
          Complex.re_ofNat, Complex.im_ofNat] at him
        have h1 : 0 < θ_x + e.V (N₀ : ℝ) := by linarith [hθ_mem.1]
        have h2 : θ_x + e.V (N₀ : ℝ) < 2 * π := by unfold fullTurn at hX_mem; linarith [hθ_mem.2, hX_mem.2, hV_eq]
        have : (k : ℝ) * (2 * π) = θ_x + e.V (N₀ : ℝ) := by linarith
        have hk_pos : (0 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos]
        have hk_lt1 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
        have : (0 : ℤ) < k := by exact_mod_cast hk_pos
        have : k < 1 := by exact_mod_cast hk_lt1
        omega
      have hslit (w : ℂ) (hw : ‖w‖ = 1) (hne : w ≠ 1) : 1 - w ∈ Complex.slitPlane := by
        refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
        rw [Complex.sub_re, Complex.one_re]
        have hle : w.re ≤ 1 := (Complex.re_le_norm w).trans hw.le
        rcases eq_or_lt_of_le hle with h1 | hlt
        · exfalso
          have him0 : w.im = 0 := by
            have hsq := Complex.normSq_apply w
            have hns : Complex.normSq w = 1 := by rw [Complex.normSq_eq_norm_sq, hw, one_pow]
            rw [h1] at hsq; nlinarith
          exact hne (Complex.ext h1 him0)
        · linarith
      unfold PlaneRay.lifted CircleWord.harmonic CircleWord.reciprocal
      simp only [CircleWord.Idx, List.length_singleton, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, CircleWord.v, CircleWord.ρ, List.get_eq_getElem, List.getElem_cons_zero,
        neg_neg]
      have hs1 := hslit (cis θ_x * cis (e.U (N₀ : ℝ))) (by rw [norm_mul, norm_cis, norm_cis, mul_one]) hne1
      have hs2 := hslit (cis θ_x * cis (e.V (N₀ : ℝ))) (by rw [norm_mul, norm_cis, norm_cis, mul_one]) hne2
      exact (((continuousAt_const.sub (continuousAt_const.mul ((Complex.continuousAt_arg hs1).comp
        (continuousAt_const.sub (continuousAt_id.mul continuousAt_const))))).sub
        (continuousAt_const.mul ((Complex.continuousAt_arg hs2).comp
          (continuousAt_const.sub (continuousAt_id.mul continuousAt_const))))))
    have hlog_lim : Tendsto (fun z => Real.log ‖Φ z‖) (𝓝[H] (x₀ : ℂ)) (𝓝 0) := by
      have h1 : Tendsto (fun z => ‖Φ z‖) (𝓝[H] (x₀ : ℂ)) (𝓝 1) := by
        simpa only [norm_cis] using hΦ_lim.norm
      simpa only [Real.log_one] using (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    have hcomb := (((((hharm_cont.tendsto.comp hΦ_lim).add (hα_lim.const_mul p.a)).sub
      (hβ_lim.const_mul p.σ)).add (hlog_lim.const_mul p.b)).sub tendsto_const_nhds).add_const d
    have hval : (e.lifted p.ρ (N₀ : ℝ)).harmonic p.q p.C (cis θ_x) + p.a * θ_x -
        p.σ * (θ_x - π / 2) + p.b * 0 - π * p.σ + d = (coneHeights p d).value x₀ := by
      rw [mul_zero, add_zero]
      have hR := right_bank_value p hp (e.U (N₀ : ℝ)) (e.X (N₀ : ℝ)) θ_x hX_mem hθ_mem
      have hval_c : (coneHeights p d).value x₀ = -lam p.q + d := by simp [coneHeights, not_lt.2 hpos.le]
      rw [hval_c]; change _ = _; rw [← hV_eq] at hR; linarith
    rw [hval] at hcomb
    refine hcomb.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun z hz => ?_)
    have hcan := (lens_extMean_cancellation hf hl.1.1 hbefore hz).2.2
    dsimp only [Φ, α, β] at hcan ⊢; linarith

/-! ### Main Stage 4a assembly: `slitRegion_gff_and_lens_boundary` -/

/-- Master slit-region conditional law + boundary values + `n26_2` chart bounds for `N29_7LensFields`. -/
theorem slitRegion_gff_and_lens_boundary {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω}
    [IsProbabilityMeasure P] {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray}
    {e : Ω → PlaneRay} {K : Ray → Measure PlaneField}
    (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ)
    (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r / p.σ))
    (hLaw_Hg : HasLawOn P (fun x => (e x, reduceField p.r (shift ((γ x 0).groundField p (h x)) (θ 0 * p.σ)))) (entrance p))
    (hGround_eq : ∀ᵐ x ∂P, (γ x 0).ground = (e x).sequence ∧
      (e x).aligned p (shift ((γ x 0).groundField p (h x)) (θ 0 * p.σ)) ∧
      reduceField p.r (shift ((γ x 0).groundField p (h x)) (θ 0 * p.σ)) = reduceField p.r (shift (h x) (θ 0 * p.σ)) ∧
      (e x).generated ∧ (e x).normalized ∧ (∀ t : ℝ, (e x).hasBanks p t) ∧
      (∀ t : ℝ, N29_6.BanksAt (e x) t))
    (hK_given : Given P (fun x => (γ x 0).ground) (fun x => (γ x 0).groundField p (h x)) K)
    (hK_prob : ∀ᵐ x ∂P, IsProbabilityMeasure (K ((γ x 0).ground)))
    (hSlit_eq : ∀ᵐ x ∂P, (e x).slitRegion = ⋂ N : ℕ, (e x).outside (N : ℝ))
    (hTip : ∀ᵐ x ∂P, N29_1.TipProps (e x)) :
    ∀ᵐ x ∂P,
      IsProbabilityMeasure (K ((γ x 0).ground)) ∧
      ∃ m_∞ : ℂ → ℝ,
        Harmonic ((e x).slitRegion) m_∞ ∧
        (∀ φ : PlaneTest, tsupport (φ : ℂ → ℝ) ⊆ (e x).slitRegion →
          (∫ H, cis (shift H (θ 0 * p.σ) φ) ∂K ((γ x 0).ground)) =
            charGaussian (∫ z, m_∞ z * φ z) (greenCov ((e x).slitRegion) φ φ)) ∧
        (∀ l : Lens, l.based p (θ 0) ((γ x 0).ground) →
          let d := (θ 1 - θ 0) * p.σ
          let u_l := fun z => m_∞ (l.project z) + d - (p.A + p.σ) * (l.liftMap z).im -
            p.b * (l.liftMap z).re - p.σ * l.argument z
          (∀ x₀ : ℝ, x₀ ≠ 0 → Tendsto u_l (𝓝[H] (x₀ : ℂ)) (𝓝 ((coneHeights p d).value x₀))) ∧
          (∃ r > 0, chartBound (fun z => u_l z - (coneHeights p d).mean z) r) ∧
          (∃ r > 0, chartBound (fun w => u_l (-1 / w) - (coneHeights p d).mean (-1 / w)) r)) := by
  let A : Ω → Ray := fun x => (γ x 0).ground
  let G : Ω → PlaneField := fun x => (γ x 0).groundField p (h x)
  let H_g : Ω → PlaneField := fun x => shift (G x) (θ 0 * p.σ)
  have hEnt : IsEntrance p (entrance p) := Classical.epsilon_spec (n21_2 p hp).2
  -- 1. From `hEnt.2.1 : PlanePrescription p (entrance p)` + `hEnt.2.2.2 : ExteriorRestart p (entrance p)`,
  --    at every deterministic cut `N : ℕ`, `H_g` conditioned on `G_N := observed (fun x => (e x).record p.ρ N)`
  --    has exact conditional Gaussian law on `(e x).outside N` with mean `(e x).mean p N` (lifted from
  --    `ModGreenGiven` to absolute `GreenGiven` via `alignLift` at `t = 0` + `N21_2.assembly_window_gaussian`)!
  have hAbsCut : ∀ N : ℕ, ∃ M_N : Ω → PlaneField,
      (∀ᵐ x ∂P, Represents (M_N x) ((e x).outside (N : ℝ)) ((e x).mean p (N : ℝ))) ∧
      GreenGiven P (observed fun x => (e x).record p.ρ (N : ℝ)) H_g M_N (fun x => (e x).outside (N : ℝ)) := by
    intro N
    exact N21_2.greenGiven_of_entrance_aligned hp hLaw_Hg (hGround_eq.mono fun _ hx => ⟨hx.2.1, hx.2.2.2.1, hx.2.2.2.2.1⟩) N
  choose M_seq hM_rep hM_green using hAbsCut
  -- 2. For every test `φ : PlaneTest`, let `Y_φ x := cis (H_g x φ)`.
  --    Since `G_N := observed (fun x => (e x).record p.ρ N)` increases monotonically to `G_∞ = observed A` (mod `P`-null sets),
  --    Lévy's upward martingale convergence theorem gives:
  --    `condExp (G_N) P Y_φ → condExp (observed A) P Y_φ =ᵐ[P] fun x => ∫ H, cis (shift H (θ 0 * p.σ) φ) ∂K (A x)` a.s.!
  --    Applying this on a countable dense family `𝒟` of `PlaneTest` (and extending by `greenCov` + `L¹` continuity to ALL `φ : PlaneTest`
  --    with `tsupport φ ⊆ (e x).slitRegion`) yields the limiting linear functional `M_∞ x` on `win ((e x).slitRegion)`!
  have hLevy : ∀ᵐ x ∂P, ∃ M_∞ : Fld (win ((e x).slitRegion)),
      (∀ φ : Test (win ((e x).slitRegion)),
        Tendsto (fun N => ∫ z, (e x).mean p (N : ℝ) z * φ z) atTop (𝓝 (M_∞ φ))) ∧
      (∀ φ : PlaneTest, tsupport (φ : ℂ → ℝ) ⊆ (e x).slitRegion →
        (∫ H, cis (shift H (θ 0 * p.σ) φ) ∂K (A x)) =
          charGaussian (M_∞ ⟨φ, φ.contDiff, φ.hasCompactSupport, by
            intro w hw; exact φ.tsupport_subset hw⟩)
            (greenCov ((e x).slitRegion) φ φ)) := by
    exact N21_2.ae_martingale_limit_slitRegion hp hLaw_Hg hGround_eq hK_given hSlit_eq hM_rep hM_green
      (fun x hgen htip φ hφ => tendsto_greenCov_slitRegion hgen htip φ hφ)
  -- 3. `N25_5BankComplete.splitMean_oddAcross` + `IGBlueprint.n26_2.1` on every rational-centered bank chart & entrance disk!
  have hOddAndChart : ∀ᵐ x ∂P, ∀ (m_∞ : ℂ → ℝ),
      Harmonic ((e x).slitRegion) m_∞ →
      (∀ φ : PlaneTest, tsupport (φ : ℂ → ℝ) ⊆ (e x).slitRegion →
        (∫ H, cis (shift H (θ 0 * p.σ) φ) ∂K (A x)) =
          charGaussian (∫ z, m_∞ z * φ z) (greenCov ((e x).slitRegion) φ φ)) →
      ∀ l : Lens, l.based p (θ 0) (A x) →
        let d := (θ 1 - θ 0) * p.σ
        let u_l := fun z => m_∞ (l.project z) + d - (p.A + p.σ) * (l.liftMap z).im -
          p.b * (l.liftMap z).re - p.σ * l.argument z
        (∀ x₀ : ℝ, x₀ ≠ 0 → Tendsto u_l (𝓝[H] (x₀ : ℂ)) (𝓝 ((coneHeights p d).value x₀))) ∧
        (∃ r > 0, chartBound (fun z => u_l z - (coneHeights p d).mean z) r) ∧
        (∃ r > 0, chartBound (fun w => u_l (-1 / w) - (coneHeights p d).mean (-1 / w)) r) := by
    exact N25_5BankComplete.ae_lens_boundary_and_chartBound_of_slitLaw hp hk hg hd hLaw_Hg hGround_eq
      hK_given hSlit_eq hM_rep hM_green (fun e hgen hba θ₀ θ₁ l hl x₀ hx₀ N₀ hbef hdrawn =>
        tendsto_lens_extMean_at_bank hp hgen hba hl hx₀ hbef hdrawn)
  filter_upwards [hGround_eq, hK_prob, hSlit_eq, hTip, hLevy, hOddAndChart] with x hx hKp hSlit htip ⟨M_∞, hMlim, hMcf⟩ hOC
  have hOpen_slit : IsOpen ((e x).slitRegion) := isOpen_slitRegion_of_tipProps htip
  have hOpen_out (N : ℕ) : IsOpen ((e x).outside (N : ℝ)) :=
    (N21_3.isClosed_trace (e x) (N : ℝ) (hx.2.2.2.1 (N : ℝ)).1 (hx.2.2.2.1 (N : ℝ)).2.2.1).isOpen_compl
  have hHarm_out (N : ℕ) : Harmonic ((e x).outside (N : ℝ)) ((e x).mean p (N : ℝ)) :=
    (hx.2.2.2.2.2.1 (N : ℝ)).1
  obtain ⟨m_∞, hm_harm, hm_rep⟩ := exists_harmonic_of_weak_limit hOpen_slit hOpen_out
    (fun N => hSlit ▸ iInter_subset _ N) hHarm_out hMlim
  have hcf_m : ∀ φ : PlaneTest, tsupport (φ : ℂ → ℝ) ⊆ (e x).slitRegion →
      (∫ H, cis (shift H (θ 0 * p.σ) φ) ∂K (A x)) =
        charGaussian (∫ z, m_∞ z * φ z) (greenCov ((e x).slitRegion) φ φ) := by
    intro φ hφ
    rw [hMcf φ hφ, hm_rep]
  exact ⟨hKp, m_∞, hm_harm, hcf_m, hOC m_∞ hm_harm hcf_m⟩

end IGBlueprint.Lib.N29_7
