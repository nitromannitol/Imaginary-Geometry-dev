import IGBlueprint.Lib.N24_1ChordalMart
import IGBlueprint.Lib.N24_1ReferenceGraph
import IGBlueprint.Lib.N24_1PlaneWindows
import IGBlueprint.Lib.N2_2PTest3
import IGBlueprint.Lib.N5_2U
import IGBlueprint.Lib.N6_1Curve
import IGBlueprint.Lib.N4_1FiniteCurve
import InteractingSLE.Spec.Restart.StoppedK2Dyadic
import InteractingSLE.Spec.Restart.StoppedK2ClauseLaw
import InteractingSLE.Spec.Restart.StoppedK2ClauseLocal
import InteractingSLE.Spec.Restart.Aux54Loc
import InteractingSLE.Spec.Restart.FlowStopIdentGRule

/-! # Node 24.1: Stopped coupling assembly, Aux. lemma 54 extension, and `o.graph q b C J`

Assembles the complete strict proof of `diskGraph_of_diskSurvival : DiskSurvival q b C o.a J → o.graph q b C J`:
1. `isProjIndepMeasure_of_projectionTest`: upgrades `ProjectionTest` at a single normalized Dirichlet
   direction `f ∈ zsSub V` to `Coupling.IsProjIndepMeasure V`.
2. `isGeneratingTrace_openingChordalTrace`: proves that `s ↦ o.inv (r.tip (tauCh o s r))` is a
   generating trace (`IsGeneratingTrace`) of `drvM o r` on `[0, stopCap o r]`.
3. `openingExitRule` & `openingAnnRule`: Galmarino exit rule `hitRule (histTrace 0) {‖z‖ ≥ o.R}` and
   its radial-radius announcing sequence `σ_k < stopCap`, `σ_k ↑ stopCap`.
4. `diskGraph_of_diskSurvival`: assembles `StoppedExtend.IsStoppedHullCoupling` via `StoppedK2`,
   extends via `Aux54.stoppedHullExtendRStatement hq` + `Aux54.isRegularStop_of_frozen`, identifies
   `Q.map (o.cut, o.localField q b C) = o.reference q` via `Determination.exists_common_graph`, and
   transfers `o.Law q` from `Q` to `J` via `N24_1ReferenceGraph.law_of_equivalent`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical RealInnerProductSpace

namespace IGBlueprint.Lib.N24_1

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.SW IGBlueprint.Lib.ChartPath
  IGBlueprint.Lib.WinDet IGBlueprint.Lib.GapPath IGBlueprint.Lib.ChartAC
  InteractingSLE InteractingSLE.Coupling InteractingSLE.LocalSets InteractingSLE.Restart
  InteractingSLE.Restart.FlowStopIdentG InteractingSLE.Restart.StoppedK2
  InteractingSLE.Restart.Aux54 InteractingSLE.Restart.DomainMarkov
  QuantumZipper.K3 QuantumZipper.Thm11Asm LQGMetric

/-! ### Bridge from `ProjectionTest` to `Coupling.IsProjIndepMeasure` -/

set_option maxHeartbeats 800000 in
/-- One-direction `ProjectionTest` implies `Coupling.IsProjIndepMeasure` on any `G`-measurable event `B`
whose surviving open set `A ω` contains `V` a.e. -/
theorem isProjIndepMeasure_of_projectionTest {Ω : Type} {G : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] (hG : G ≤ mΩ) {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → HField} (hh : Measurable h) {m : ℂ → ℝ} (hmh : IsHarmonicDistOn (regular hWin m) QuantumZipper.H)
    {A : Ω → Set ℂ} (hPT : ProjectionTest P G h m A)
    {V : TopologicalSpace.Opens ℂ} (hVH : (V : Set ℂ) ⊆ QuantumZipper.H)
    {B : Set Ω} (hB : MeasurableSet[G] B) (hBA : ∀ᵐ ω ∂P, ω ∈ B → (V : Set ℂ) ⊆ A ω) :
    IsProjIndepMeasure V ((P.restrict B).map (fun ω => h ω - regular hWin m)) := by
  let X : Ω → HField := fun ω => h ω - regular hWin m
  have hXm : Measurable X := N25_2.measurable_sub_fld _ |>.comp hh
  intro f Ξ
  rw [integral_map hXm.aemeasurable (GFF.measurable_exp_I_mul (measurable_distOn_apply _)).aestronglyMeasurable,
    integral_map hXm.aemeasurable (GFF.measurable_exp_I_mul (measurable_distOn_apply _)).aestronglyMeasurable]
  set c : ℝ := ‖gradFeat (V : Set ℂ) f.1‖ with hc_def
  by_cases hc0 : c = 0
  · -- `gradFeat V f.1 = 0` implies `f.1 = 0` everywhere!
    have hf0 : ∀ z, f.1 z = 0 := by
      have hgn : gradFeat (V : Set ℂ) f.1 = 0 := norm_eq_zero.1 hc0
      have hgrad0 : ∀ z, fderiv ℝ f.1 z = 0 := by
        have hsq : ∫ z, ‖fderiv ℝ f.1 z‖ ^ 2 = 0 := by
          have h1 : ‖gradFeat (V : Set ℂ) f.1‖ ^ 2 = (2 * π)⁻¹ * ∫ z in (V : Set ℂ), ‖fderiv ℝ f.1 z‖ ^ 2 := by
            have := QuantumZipper.K3.norm_gradFeat_sq ((isDNSpace_zeroSpace (V : Set ℂ)).smooth f.1 f.2)
              ((isDNSpace_zeroSpace (V : Set ℂ)).energy f.1 f.2)
            unfold QuantumZipper.dirichletEnergyOn at this
            exact this
          rw [hgn, norm_zero, zero_pow two_ne_zero] at h1
          have hV0 : ∫ z in (V : Set ℂ), ‖fderiv ℝ f.1 z‖ ^ 2 = 0 :=
            (mul_eq_zero.1 h1.symm).resolve_left (inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero))
          rw [← hV0]; refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_).symm
          have hnot : z ∉ tsupport f.1 := fun hm => hz (f.2.2.2 hm)
          have hev : f.1 =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 hnot
          have hfd : fderiv ℝ f.1 z = 0 := by rw [hev.fderiv_eq]; simp
          simp [hfd]
        have hcont : Continuous (fun z => ‖fderiv ℝ f.1 z‖ ^ 2) :=
          ((f.2.1.continuous_fderiv (by simp)).norm).pow 2
        have hint : Integrable (fun z => ‖fderiv ℝ f.1 z‖ ^ 2) volume :=
          hcont.integrable_of_hasCompactSupport ((f.2.2.1.fderiv ℝ).norm.comp_left (g := fun r : ℝ => r ^ 2) (by norm_num))
        have hae := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hint).1 hsq
        intro z
        by_contra hne
        have hpos : 0 < ‖fderiv ℝ f.1 z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hne)
        have hopen : IsOpen {w | 0 < ‖fderiv ℝ f.1 w‖ ^ 2} := isOpen_lt continuous_const hcont
        have hmeas_pos : 0 < volume {w | 0 < ‖fderiv ℝ f.1 w‖ ^ 2} := hopen.measure_pos volume ⟨z, hpos⟩
        have hnull : volume {w | 0 < ‖fderiv ℝ f.1 w‖ ^ 2} = 0 :=
          measure_mono_null (fun w hw => ne_of_gt hw) (ae_iff.1 hae)
        exact hmeas_pos.ne' hnull
      have hconst : ∀ z w : ℂ, f.1 z = f.1 w := fun z w =>
        is_const_of_fderiv_eq_zero (f.2.1.differentiable (by simp)) hgrad0 z w
      obtain ⟨M, hM⟩ := f.2.2.1.isCompact.isBounded.subset_closedBall (0 : ℂ)
      let M' : ℝ := max M 0
      have hzero_far : f.1 ((M' + 1 : ℝ) : ℂ) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm => by
          have h1 := mem_closedBall_zero_iff.1 (hM hm)
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [le_max_right M 0])] at h1
          linarith [le_max_left M 0]
      intro z; rw [hconst z ((M' + 1 : ℝ) : ℂ), hzero_far]
    have hlap0 : lapTest V f = 0 := by
      ext z; rw [coe_lapTest (show V ≤ upperHalfPlaneOpens from hVH), cmTest_apply]
      have h0 : (⇑(MarkovZB.zsTest f.2) : ℂ → ℝ) = fun _ => 0 := funext hf0
      rw [h0, InnerProductSpace.laplacian_const]
      simp
    have hpf1 : projFactor V f Ξ = 1 := by
      have hgn : gradFeat (V : Set ℂ) f.1 = 0 := norm_eq_zero.1 hc0
      unfold projFactor; rw [hgn, norm_zero, inner_zero_left]; simp
    rw [hlap0, zero_add, hpf1, one_mul]
  · have hc_pos : 0 < c := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hc0)
    let fH : HTest := ⟨f.1, f.2.1, f.2.2.1, f.2.2.2.trans hVH⟩
    let v₀ : HTest := c⁻¹ • fH
    let v : Fin 1 → HTest := fun _ => v₀
    have hlap_eq : lapTest V f = dirTest fH := by
      ext z; rw [coe_lapTest (show V ≤ upperHalfPlaneOpens from hVH), cmTest_apply, N4_1.dirTest_apply',
        N2_2Integrand.negLap_eq (fH.contDiff.of_le (by simp))]; rfl
    have hnorm_fH : ‖gradFeat QuantumZipper.H fH‖ = c := by
      have := norm_gradFeat_eq hVH f.2
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by simpa [fH, hc_def] using this)
    have hdir_fH : dirPair QuantumZipper.H fH fH = c ^ 2 := by
      have h1 := N2_2Integrand.inner_covVec_dirTest QuantumZipper.isOpen_H subset_rfl fH.tsupport_subset fH.tsupport_subset
      rw [show points hWin = QuantumZipper.H from rfl] at h1
      rw [← h1, real_inner_self_eq_norm_sq, ← hlap_eq,
        covVec_lapTest (show V ≤ upperHalfPlaneOpens from hVH) QuantumZipper.isOpen_H subset_rfl hVH f,
        norm_gradFeat_eq hVH f.2]
    have hv_orth : OrthonormalTests v := fun i j => by
      fin_cases i; fin_cases j; simp only [v, ↓reduceIte]
      have hlin : dirPair QuantumZipper.H (c⁻¹ • fH) (c⁻¹ • fH) = c⁻¹ ^ 2 * dirPair QuantumZipper.H fH fH := by
        have h1 := N2_2Integrand.inner_covVec_dirTest QuantumZipper.isOpen_H subset_rfl (c⁻¹ • fH).tsupport_subset (c⁻¹ • fH).tsupport_subset
        have h2 := N2_2Integrand.inner_covVec_dirTest QuantumZipper.isOpen_H subset_rfl fH.tsupport_subset fH.tsupport_subset
        rw [show points hWin = QuantumZipper.H from rfl] at h1 h2
        change dirPair QuantumZipper.H ⇑(c⁻¹ • fH) ⇑(c⁻¹ • fH) = _
        rw [← h1, ← h2]
        have hdt_smul : dirTest (c⁻¹ • fH) = c⁻¹ • dirTest fH := by
          ext z
          rw [N4_1.dirTest_apply', N2_2Integrand.negLap_eq ((c⁻¹ • fH).contDiff.of_le (by simp))]
          change -(2 * π)⁻¹ * Laplacian.laplacian (c⁻¹ • (fH : ℂ → ℝ)) z = c⁻¹ * dirTest fH z
          rw [InnerProductSpace.laplacian_smul c⁻¹ ((fH.contDiff.of_le (by simp)).contDiffAt),
            N4_1.dirTest_apply', N2_2Integrand.negLap_eq (fH.contDiff.of_le (by simp)), smul_eq_mul]
          ring
        have hcov_smul : QuantumZipper.Thm11Asm.covVec QuantumZipper.H ⇑(c⁻¹ • dirTest fH) =
            c⁻¹ • QuantumZipper.Thm11Asm.covVec QuantumZipper.H (dirTest fH) := by
          have h := congrArg (fun x => (x : _)) ((N2_2Integrand.covL QuantumZipper.isOpen_H subset_rfl).map_smul c⁻¹ (dirTest fH))
          exact (N2_2Integrand.covL_apply QuantumZipper.isOpen_H subset_rfl (c⁻¹ • dirTest fH)).symm.trans
            (h.trans (congrArg (c⁻¹ • ·) (N2_2Integrand.covL_apply QuantumZipper.isOpen_H subset_rfl (dirTest fH))))
        rw [hdt_smul, hcov_smul, inner_smul_left, inner_smul_right]
        simp [sq]; ring
      change dirPair QuantumZipper.H (c⁻¹ • fH) (c⁻¹ • fH) = 1
      rw [hlin, hdir_fH]; field_simp [hc0]
    let α : ℝ := regular hWin v₀ Ξ
    have hα_eq : α = c⁻¹ * ⟪gradFeat (V : Set ℂ) f.1, covVec (V : Set ℂ) Ξ⟫ := by
      have h1 := N2_2Integrand.inner_covVec_dirTest_left V.isOpen hVH (by
        have : tsupport (v₀ : ℂ → ℝ) ⊆ tsupport (fH : ℂ → ℝ) :=
          tsupport_mul_subset_right (f := fun _ => c⁻¹) (g := (fH : ℂ → ℝ))
        exact this.trans f.2.2.2) Ξ
      have hdt_smul : dirTest v₀ = c⁻¹ • lapTest V f := by
        rw [hlap_eq]; ext z
        rw [N4_1.dirTest_apply', N2_2Integrand.negLap_eq (v₀.contDiff.of_le (by simp))]
        change -(2 * π)⁻¹ * Laplacian.laplacian (c⁻¹ • (fH : ℂ → ℝ)) z = c⁻¹ * dirTest fH z
        rw [InnerProductSpace.laplacian_smul c⁻¹ ((fH.contDiff.of_le (by simp)).contDiffAt),
          N4_1.dirTest_apply', N2_2Integrand.negLap_eq (fH.contDiff.of_le (by simp)), smul_eq_mul]
        ring
      have hcov_smul : QuantumZipper.Thm11Asm.covVec (V : Set ℂ) ⇑(c⁻¹ • lapTest V f) =
          c⁻¹ • QuantumZipper.Thm11Asm.covVec (V : Set ℂ) (lapTest V f) := by
        have h := congrArg (fun x => (x : _)) ((N2_2Integrand.covL V.isOpen hVH).map_smul c⁻¹ (lapTest V f))
        exact (N2_2Integrand.covL_apply V.isOpen hVH (c⁻¹ • lapTest V f)).symm.trans
          (h.trans (congrArg (c⁻¹ • ·) (N2_2Integrand.covL_apply V.isOpen hVH (lapTest V f))))
      rw [show α = ∫ z, v₀ z * Ξ z from N2_2Integrand.regular_test v₀ Ξ, ← h1, hdt_smul,
        hcov_smul, inner_smul_left, covVec_lapTest_self hVH f]
      simp
    -- Algebra: `X ω Ξ = α * coeff + R_Ξ ω` and `X ω (lapTest V f + Ξ) = (c + α) * coeff + R_Ξ ω`!
    let R_Ξ : Ω → ℝ := fun ω => (remainder v m (h ω) - regular hWin m) Ξ
    let Jsig : MeasurableSpace Ω := G ⊔ observed (remainder v m ∘ h)
    letI : MeasurableSpace Ω := mΩ
    have hJ_le : Jsig ≤ mΩ := sup_le hG ((N4_1.measurable_remainder v m).comp hh).comap_le
    have hR_m : Measurable[Jsig] R_Ξ := by
      have hm1 : Measurable[observed (remainder v m ∘ h)] (fun ω => remainder v m (h ω) Ξ) :=
        (N25_2.measurable_eval Ξ).comp (Measurable.of_comap_le le_rfl)
      exact (hm1.mono le_sup_right le_rfl).sub measurable_const
    have hR_cis_m : StronglyMeasurable[Jsig] (fun ω => cis (R_Ξ ω)) :=
      ((by change Measurable (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)); fun_prop : Measurable cis).comp hR_m).stronglyMeasurable
    have hX_Ξ : ∀ ω, X ω Ξ = α * coefficients v m (h ω) 0 + R_Ξ ω := fun ω => by
      dsimp only [X, R_Ξ, remainder, α]
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, ContinuousLinearMap.coe_smul',
        Pi.smul_apply, smul_eq_mul, v]
      ring
    have hX_add : ∀ ω, X ω (lapTest V f + Ξ) = (c + α) * coefficients v m (h ω) 0 + R_Ξ ω := fun ω => by
      have hcoef : X ω (lapTest V f) = c * coefficients v m (h ω) 0 := by
        have hdt : lapTest V f = c • dirTest v₀ := by
          rw [hlap_eq]; ext z
          change dirTest fH z = c * dirTest v₀ z
          rw [N4_1.dirTest_apply', N2_2Integrand.negLap_eq (fH.contDiff.of_le (by simp)),
            N4_1.dirTest_apply', N2_2Integrand.negLap_eq (v₀.contDiff.of_le (by simp))]
          change -(2 * π)⁻¹ * Laplacian.laplacian (fH : ℂ → ℝ) z = c * (-(2 * π)⁻¹ * Laplacian.laplacian (c⁻¹ • (fH : ℂ → ℝ)) z)
          rw [InnerProductSpace.laplacian_smul c⁻¹ ((fH.contDiff.of_le (by simp)).contDiffAt), smul_eq_mul]
          field_simp [hc0]
        rw [hdt, map_smul, smul_eq_mul]; rfl
      rw [map_add, hcoef, hX_Ξ ω]; ring
    have hPT_u : ∀ u : ℝ, ∀ᵐ ω ∂P, ω ∈ B →
        condExp Jsig P (fun y => cis (u * coefficients v m (h y) 0)) ω = charGaussian 0 (u ^ 2) := by
      intro u
      have h1 := hPT 1 v hv_orth (fun _ => u)
      filter_upwards [h1, hBA] with ω hω hsub hωB
      have hvA : ∀ i : Fin 1, tsupport (v i : ℂ → ℝ) ⊆ A ω := fun i =>
        (tsupport_mul_subset_right (f := fun _ => c⁻¹) (g := (fH : ℂ → ℝ))).trans (f.2.2.2.trans (hsub hωB))
      simpa [Finset.univ_unique, Fin.default_eq_zero] using hω hvA
    have hInt_u : ∀ u : ℝ,
        ∫ ω in B, Complex.exp (Complex.I * ((u * coefficients v m (h ω) 0 + R_Ξ ω : ℝ) : ℂ)) ∂P =
        charGaussian 0 (u ^ 2) * ∫ ω in B, cis (R_Ξ ω) ∂P := by
      intro u
      have hsplit : (fun ω => Complex.exp (Complex.I * ((u * coefficients v m (h ω) 0 + R_Ξ ω : ℝ) : ℂ))) =
          fun ω => cis (R_Ξ ω) * cis (u * coefficients v m (h ω) 0) := funext fun ω => by
        unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hsplit]
      have hY_int : Integrable (fun ω => cis (u * coefficients v m (h ω) 0)) P :=
        (integrable_const (1 : ℝ)).mono' ((by change Measurable (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)); fun_prop : Measurable cis).comp
          (measurable_const.mul (((measurable_pi_apply 0).comp (N4_1.measurable_coefficients v m)).comp hh))).aestronglyMeasurable
          (ae_of_all _ fun _ => by simp only [norm_cis]; exact le_rfl)
      have hprod_int : Integrable (fun ω => cis (R_Ξ ω) * cis (u * coefficients v m (h ω) 0)) P :=
        (integrable_const (1 : ℝ)).mono'
          ((hR_cis_m.mono hJ_le).aestronglyMeasurable.mul hY_int.aestronglyMeasurable)
          (ae_of_all _ fun _ => by rw [norm_mul, norm_cis, norm_cis, mul_one])
      have hB_J : MeasurableSet[Jsig] B := (le_sup_left : G ≤ Jsig) _ hB
      rw [← setIntegral_condExp hJ_le hprod_int hB_J]
      have hpull := condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) hR_cis_m hprod_int hY_int
      calc ∫ ω in B, condExp Jsig P (fun y => cis (R_Ξ y) * cis (u * coefficients v m (h y) 0)) ω ∂P
          = ∫ ω in B, cis (R_Ξ ω) * condExp Jsig P (fun y => cis (u * coefficients v m (h y) 0)) ω ∂P :=
            setIntegral_congr_ae (hG _ hB) (hpull.mono fun ω hω _ => hω)
        _ = ∫ ω in B, cis (R_Ξ ω) * charGaussian 0 (u ^ 2) ∂P :=
            setIntegral_congr_ae (hG _ hB) ((hPT_u u).mono fun ω hω hωB => by rw [hω hωB])
        _ = charGaussian 0 (u ^ 2) * ∫ ω in B, cis (R_Ξ ω) ∂P := by
            rw [integral_mul_const, mul_comm]
    simp_rw [hX_add, hX_Ξ]
    rw [hInt_u (c + α), hInt_u α, ← mul_assoc]
    congr 1
    unfold projFactor charGaussian
    rw [← Complex.exp_add]
    congr 1
    have hca : c * α = ⟪gradFeat (V : Set ℂ) f.1, covVec (V : Set ℂ) Ξ⟫ := by
      rw [hα_eq]; field_simp [hc0]
    push_cast
    have : ((c + α) ^ 2 : ℂ) = (c : ℂ) ^ 2 + 2 * (c : ℂ) * (α : ℂ) + (α : ℂ) ^ 2 := by ring
    rw [this, mul_assoc (2 : ℂ), ← Complex.ofReal_mul, hca, hc_def]
    ring

/-! ### Chordal generating trace and Galmarino exit / announcing rules -/

/-- The opening chordal trace `s ↦ o.inv (r.tip (tauCh o s r))` on `ℝ≥0`. -/
def openingChordalTrace (o : Opening) (r : Radial) (s : ℝ≥0) : ℂ :=
  o.inv (r.tip (tauCh o s r))

/-- On a regular radial path `r`, `openingChordalTrace o r` is a generating trace of `drvM o r` up to `stopCap o r`,
stays strictly inside `ball 0 o.R` before `stopCap o r`, and hits `‖·‖ = o.R` at `stopCap o r > 0`. -/
theorem isGeneratingTrace_openingChordalTrace {o : Opening} (hv : o.valid) {r : Radial}
    (hval : r.valid) (hlife : r.life = ⊤) (hWc : Continuous r.W) (hVc : ∀ i, Continuous (r.V i))
    (hW0 : r.W 0 = o.a.w) :
    let W := fun s : ℝ≥0 => drvM o r s
    let S := stopCap o r
    0 < S ∧
    IsGeneratingTrace W (S : ℝ≥0∞) (openingChordalTrace o r) ∧
    (∀ s : ℝ≥0, s < S → ‖openingChordalTrace o r s‖ < o.R) ∧
    ‖openingChordalTrace o r S‖ = o.R := by
  have hR : 0 < o.R := hv.2.1
  have hz : 8 * o.R < o.z.im := hv.2.2.1
  have hz_pos : 0 < o.z.im := by linarith
  have hε := openingEps_pos hz_pos
  have hεπ := openingEps_lt_pi hz_pos
  have hw_eq : wSafe o r = r.W := funext fun u => by unfold wSafe; rw [if_pos ⟨⟨hWc, hVc⟩, hW0⟩]
  have htm_eq : timeM o r = o.time r := timeM_eq hR hz hval hlife hWc hW0
  have hck_eq : clockM o r = openingClock o r := funext fun u => by unfold clockM openingClock; simp [hw_eq]
  have hT_nn : 0 ≤ (o.time r : ℝ) := (o.time r).2
  have hw' := hWc.comp continuous_real_toNNReal
  have huc : ContinuousOn (openingClock o r) (Icc 0 (o.time r : ℝ)) := fun v hv' =>
    (hasDerivWithinAt_up hw' hε hεπ hT_nn hv').continuousWithinAt
  have hum : StrictMonoOn (openingClock o r) (Icc 0 (o.time r : ℝ)) :=
    (up_strictMonoOn (A0 := o.z.im) (y0 := o.pivot) hw' hε hεπ hz_pos).mono Icc_subset_Ici_self
  have hstop_eq : (stopCap o r : ℝ) = openingClock o r (o.time r : ℝ) := by
    unfold stopCap; rw [hck_eq, htm_eq]; unfold openingClock
    exact Real.coe_toNNReal _ (up_nonneg hw' hε hεπ hz_pos hT_nn)
  have hexit := opening_exit_norm hR hz hval hlife hWc hW0
  have htip0 : r.tip 0 = cis o.a.w := by
    have hgen := hval.2 0 (by rw [hlife]; exact ENNReal.coe_lt_top)
    have hinv0_D : ∀ z ∈ D, r.inv 0 z = z := fun z hzD => by
      have hsol : DiskSol r.W 0 z (fun _ => z) :=
        ⟨rfl, fun _ _ => hzD, fun v hv' => by
          have := le_antisymm hv'.2 hv'.1; subst this; simp only [NNReal.coe_zero, Icc_self]
          rw [hasDerivWithinAt_iff_tendsto_slope, Set.sdiff_self, nhdsWithin_empty]; exact tendsto_bot⟩
      have hg0 : radialMap r.W 0 z = z := (Classical.epsilon_spec (p := DiskSol r.W 0 z) ⟨_, hsol⟩).1
      calc radialInv r.W 0 z = radialInv r.W 0 (radialMap r.W 0 z) := by rw [hg0]
        _ = z := (RadGen.invOn_radial hw'.continuousOn).2 ⟨_, hsol⟩
    have h1' : Tendsto (r.inv 0) (𝓝[D] (cis (r.W 0))) (𝓝 (cis (r.W 0))) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).congr'
        (Eventually.mono self_mem_nhdsWithin fun z hzD => (hinv0_D z hzD).symm)
    have h2' : Tendsto (r.inv 0) (𝓝[D] (cis (r.W 0))) (𝓝 (r.inv 0 (cis (r.W 0)))) :=
      (hgen.1 _ (by rw [D, closure_ball (0 : ℂ) one_ne_zero, mem_closedBall, dist_zero_right, norm_cis])).tendsto.mono_left
        (nhdsWithin_mono _ subset_closure)
    haveI : (𝓝[D] (cis (r.W 0))).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, D, closure_ball (0 : ℂ) one_ne_zero, mem_closedBall, dist_zero_right, norm_cis]
    have hEq : r.inv 0 (cis (r.W 0)) = cis (r.W 0) := tendsto_nhds_unique h2' h1'
    change r.inv 0 (cis (r.W 0)) = cis o.a.w
    rw [hEq, hW0]
  have hinv_zero : o.inv (r.tip 0) = 0 := by
    rw [htip0]; unfold Opening.inv Opening.poleImage
    have hz0 : o.z ≠ 0 := fun h => by rw [h, Complex.zero_im] at hz_pos; exact lt_irrefl _ hz_pos
    have hne_p : cis o.a.w - cis o.a.w * star o.z / o.z ≠ 0 := by
      intro h; have h2 : cis o.a.w * (o.z - star o.z) = 0 := by
        have := congrArg (· * o.z) h; field_simp [hz0] at this; linear_combination this
      rcases mul_eq_zero.1 h2 with hc | hs
      · exact absurd hc (Complex.exp_ne_zero _)
      · have := congrArg Complex.im (sub_eq_zero.1 hs); simp at this; linarith
    field_simp [hz0, hne_p]; ring
  have htime_pos : 0 < o.time r := by
    by_contra h0; push_neg at h0
    have h0' : o.time r = 0 := le_antisymm h0 (bot_le)
    have h1 := hexit.1; rw [h0', hinv_zero, norm_zero] at h1; linarith
  have hS_pos : 0 < stopCap o r := by
    rw [← NNReal.coe_pos, hstop_eq, ← show openingClock o r 0 = 0 from up_zero]
    exact hum (left_mem_Icc.2 hT_nn) (right_mem_Icc.2 hT_nn) (NNReal.coe_pos.2 htime_pos)
  have htau_0 : tauCh o 0 r = 0 := by
    have hinv0 : invClock (openingClock o r) (o.time r : ℝ) 0 = 0 := by
      have := invClock_clock hT_nn huc hum up_zero (left_mem_Icc.2 hT_nn)
      rwa [show openingClock o r 0 = 0 from up_zero] at this
    unfold tauCh; rw [hck_eq, htm_eq, NNReal.coe_zero, hinv0, min_eq_right hT_nn, max_self, Real.toNNReal_zero]
  have htau_S : tauCh o (stopCap o r) r = o.time r := by
    have hinvT : invClock (openingClock o r) (o.time r : ℝ) (openingClock o r (o.time r : ℝ)) = (o.time r : ℝ) :=
      invClock_clock hT_nn huc hum up_zero (right_mem_Icc.2 hT_nn)
    unfold tauCh; rw [hck_eq, htm_eq, hstop_eq, hinvT, min_self, max_eq_right hT_nn, Real.toNNReal_coe]
  have htau_strict : StrictMonoOn (fun s : ℝ≥0 => tauCh o s r) (Iic (stopCap o r)) := fun s1 hs1 s2 hs2 hlt => by
    set uC : ℝ → ℝ := openingClock o r
    set TC : ℝ := (o.time r : ℝ)
    set s1R : ℝ := (s1 : ℝ)
    set s2R : ℝ := (s2 : ℝ)
    have hinv1 := invClock_spec hT_nn huc up_zero (show s1R ∈ Icc 0 (uC TC) from ⟨s1.2, hstop_eq ▸ NNReal.coe_le_coe.2 hs1⟩)
    have hinv2 := invClock_spec hT_nn huc up_zero (show s2R ∈ Icc 0 (uC TC) from ⟨s2.2, hstop_eq ▸ NNReal.coe_le_coe.2 hs2⟩)
    have h1 : (tauCh o s1 r : ℝ) = invClock uC TC s1R := by
      unfold tauCh; rw [hck_eq, htm_eq, Real.coe_toNNReal _ (le_max_left _ _)]
      exact (by rw [min_eq_right hinv1.1.2, max_eq_right hinv1.1.1] : max 0 (min TC (invClock uC TC s1R)) = invClock uC TC s1R)
    have h2 : (tauCh o s2 r : ℝ) = invClock uC TC s2R := by
      unfold tauCh; rw [hck_eq, htm_eq, Real.coe_toNNReal _ (le_max_left _ _)]
      exact (by rw [min_eq_right hinv2.1.2, max_eq_right hinv2.1.1] : max 0 (min TC (invClock uC TC s2R)) = invClock uC TC s2R)
    rw [← NNReal.coe_lt_coe, h1, h2]
    exact strictMono_invClock hT_nn huc hum up_zero (NNReal.coe_lt_coe.2 hlt)
  have htau_cont : Continuous (fun s : ℝ≥0 => tauCh o s r) := by
    unfold tauCh; rw [hck_eq, htm_eq]
    exact continuous_real_toNNReal.comp (continuous_const.max (continuous_const.min
      ((continuous_invClock hT_nn huc hum up_zero).comp NNReal.continuous_coe)))
  have hne_pole : ∀ v ≤ o.time r, r.tip v ≠ o.poleImage := fun v hv hp => by
    have htip_c : ContinuousOn r.tip (Icc 0 (o.time r)) :=
      hval.1.mono fun x _ => by rw [hlife]; exact ENNReal.coe_lt_top
    let Bad : Set ℝ≥0 := {x ∈ Icc 0 (o.time r) | r.tip x = o.poleImage}
    have hBad_cl : IsClosed Bad := htip_c.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    let u₀ := sInf Bad
    have hu₀_mem : u₀ ∈ Bad := hBad_cl.csInf_mem ⟨v, ⟨bot_le, hv⟩, hp⟩ (OrderBot.bddBelow _)
    have hu₀_pos : 0 < u₀ := by
      by_contra h0; push_neg at h0
      have h0' : u₀ = 0 := le_antisymm h0 (bot_le)
      have h1 := hu₀_mem.2; rw [h0', htip0] at h1; unfold Opening.poleImage at h1
      have hz0 : o.z ≠ 0 := fun h => by rw [h, Complex.zero_im] at hz_pos; exact lt_irrefl _ hz_pos
      have h2 : o.z = star o.z := by
        have h3 : cis o.a.w * o.z = cis o.a.w * star o.z := by
          have := congrArg (· * o.z) h1
          rwa [div_mul_cancel₀ _ hz0] at this
        exact mul_left_cancel₀ (Complex.exp_ne_zero _) h3
      have := congrArg Complex.im h2; simp at this; linarith
    have hnum_ne : o.poleImage * star o.z - o.poleImage * o.z ≠ 0 := by
      rw [show o.poleImage * star o.z - o.poleImage * o.z = o.poleImage * (star o.z - o.z) by ring]
      have hz0 : o.z ≠ 0 := fun h => by rw [h, Complex.zero_im] at hz_pos; exact lt_irrefl _ hz_pos
      refine mul_ne_zero (by unfold Opening.poleImage; exact div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (star_ne_zero.2 hz0)) hz0) ?_
      intro h; have := congrArg Complex.im h; simp at this; linarith
    have hlim_tip : Tendsto r.tip (𝓝[<] u₀) (𝓝 o.poleImage) := by
      rw [← hu₀_mem.2]
      exact (htip_c u₀ hu₀_mem.1).tendsto.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.2
        (mem_of_superset (Ioo_mem_nhdsLT hu₀_pos) fun x hx => ⟨hx.1.le, hx.2.le.trans hu₀_mem.1.2⟩)))
    have hnum_pos : 0 < ‖o.poleImage * star o.z - o.poleImage * o.z‖ := norm_pos_iff.2 hnum_ne
    have hnum_half : ‖o.poleImage * star o.z - o.poleImage * o.z‖ / 2 < ‖o.poleImage * star o.z - o.poleImage * o.z‖ :=
      half_lt_self hnum_pos
    have hev1 := (((hlim_tip.mul tendsto_const_nhds).sub tendsto_const_nhds).norm).eventually (Ioi_mem_nhds hnum_half)
    have hev2 := (by simpa only [sub_self, norm_zero] using (hlim_tip.sub (tendsto_const_nhds (x := o.poleImage))).norm :
        Tendsto (fun x => ‖r.tip x - o.poleImage‖) (𝓝[<] u₀) (𝓝 0)).eventually
      (Iio_mem_nhds (by positivity : 0 < ‖o.poleImage * star o.z - o.poleImage * o.z‖ / (4 * o.R)))
    haveI : (𝓝[<] u₀).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hu₀_pos⟩
    obtain ⟨x, ⟨hxlt, hx1⟩, hx2⟩ :=
      (((Filter.eventually_of_mem self_mem_nhdsWithin fun _ hx => hx).and hev1).and hev2).exists
    have hx_ne : r.tip x ≠ o.poleImage := fun h => not_lt_of_ge (csInf_le (OrderBot.bddBelow Bad)
      ⟨⟨bot_le, hxlt.le.trans hu₀_mem.1.2⟩, h⟩) hxlt
    have hbig : o.R < ‖o.inv (r.tip x)‖ := by
      unfold Opening.inv; rw [norm_div, lt_div_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hx_ne))]
      have := mul_lt_mul_of_pos_left hx2 hR
      have hsimp : o.R * (‖o.poleImage * star o.z - o.poleImage * o.z‖ / (4 * o.R)) =
          ‖o.poleImage * star o.z - o.poleImage * o.z‖ / 4 := by field_simp [hR.ne']
      linarith
    linarith [hexit.2 x (hxlt.trans_le hu₀_mem.1.2)]
  have htr_cont : ContinuousOn (openingChordalTrace o r) {s : ℝ≥0 | (s : ℝ≥0∞) ≤ stopCap o r} := fun s hs => by
    have hs_le : s ≤ stopCap o r := ENNReal.coe_le_coe.1 hs
    have htau_le : tauCh o s r ≤ o.time r := htm_eq ▸ tauCh_le_timeM o s r
    have hinv_c : ContinuousAt o.inv (r.tip (tauCh o s r)) := by
      unfold Opening.inv
      exact ((continuousAt_id.mul continuousAt_const).sub continuousAt_const).div
        (continuousAt_id.sub continuousAt_const) (sub_ne_zero.2 (hne_pole _ htau_le))
    have htip_c : ContinuousAt r.tip (tauCh o s r) :=
      (hval.1 (tauCh o s r) (by rw [hlife]; exact ENNReal.coe_lt_top)).continuousAt
        ((isOpen_Iio.preimage ENNReal.continuous_coe).mem_nhds
          (show (tauCh o s r : ℝ≥0∞) < r.life by rw [hlife]; exact ENNReal.coe_lt_top))
    have hcomp : ContinuousAt (fun u : ℝ≥0 => o.inv (r.tip (tauCh o u r))) s :=
      ContinuousAt.comp (g := o.inv ∘ r.tip) (f := fun u : ℝ≥0 => tauCh o u r)
        (hinv_c.comp htip_c) (htau_cont.continuousAt (x := s))
    exact hcomp.continuousWithinAt
  refine ⟨hS_pos, ⟨by unfold openingChordalTrace; rw [htau_0, hinv_zero], htr_cont, fun s hs => ?_⟩,
    fun s hs => by
      unfold openingChordalTrace
      exact hexit.2 (tauCh o s r) (htau_S ▸ htau_strict (show s ≤ stopCap o r from hs.le) (show stopCap o r ≤ stopCap o r from le_rfl) hs),
    by unfold openingChordalTrace; rw [htau_S]; exact hexit.1⟩
  -- Prove `IsFilling (fwdHull (fun u => drvM o r u.toNNReal) s) (openingChordalTrace o r '' Icc 0 s)`!
  have hs_lt : s < stopCap o r := ENNReal.coe_lt_coe.1 hs
  have htau_le : tauCh o s r ≤ o.time r := htm_eq ▸ tauCh_le_timeM o s r
  have hclock_tau : openingClock o r (tauCh o s r) = (s : ℝ) := by
    set uC : ℝ → ℝ := openingClock o r
    set TC : ℝ := (o.time r : ℝ)
    set sR : ℝ := (s : ℝ)
    have hinv := invClock_spec hT_nn huc up_zero (show sR ∈ Icc 0 (uC TC) from ⟨s.2, hstop_eq ▸ (NNReal.coe_lt_coe.2 hs_lt).le⟩)
    have h1 : (tauCh o s r : ℝ) = invClock uC TC sR := by
      unfold tauCh; rw [hck_eq, htm_eq, Real.coe_toNNReal _ (le_max_left _ _)]
      exact (by rw [min_eq_right hinv.1.2, max_eq_right hinv.1.1] : max 0 (min TC (invClock uC TC sR)) = invClock uC TC sR)
    change uC (tauCh o s r : ℝ) = sR
    rw [h1, hinv.2]
  have hdrv_eq : drvM o r = openingChordalDriver o r :=
    drvM_eq_openingChordalDriver hR hz hval hlife hWc hVc hW0
  have hwpath_eq : (fun u : ℝ => drvM o r (u.toNNReal : ℝ)) = openingChordalDriver o r :=
    wpath_drvM_eq_openingChordalDriver hR hz hval hlife hWc hVc hW0
  have hH_eq : QuantumZipper.H \ QuantumZipper.fwdHull (fun u : ℝ => drvM o r u.toNNReal) s =
      QuantumZipper.H ∩ o.f ⁻¹' (r.dom (tauCh o s r)) := by
    ext z; simp only [mem_diff, mem_inter_iff, mem_preimage, hwpath_eq, ← hclock_tau]
    exact ⟨fun ⟨hzH, hnh⟩ => ⟨hzH, ((opening_fwdMap_chart hR hz hval hlife hWc hW0 htau_le).1 z hzH).2 hnh⟩,
      fun ⟨hzH, hzd⟩ => ⟨hzH, ((opening_fwdMap_chart hR hz hval hlife hWc hW0 htau_le).1 z hzH).1 hzd⟩⟩
  have hf_inv_eq : ∀ v : ℂ, v ≠ o.poleImage → o.f (o.inv v) = v := fun v hne_p => by
    have hz0 : o.z ≠ 0 := fun h => by rw [h, Complex.zero_im] at hz_pos; exact lt_irrefl _ hz_pos
    have hdiff_ne : o.z - star o.z ≠ 0 := fun h => by
      have := congrArg Complex.im h; simp at this; linarith
    have hpo_ne : o.poleImage ≠ 0 := by
      unfold Opening.poleImage
      exact div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (star_ne_zero.2 hz0)) hz0
    have hden1 : v - o.poleImage ≠ 0 := sub_ne_zero.2 hne_p
    have hden2 : o.inv v - star o.z ≠ 0 := by
      intro h
      have h1 : v * star o.z - o.poleImage * o.z = star o.z * (v - o.poleImage) := by
        have h' : (v * star o.z - o.poleImage * o.z) / (v - o.poleImage) = star o.z := sub_eq_zero.1 h
        rwa [div_eq_iff hden1] at h'
      have h2 : o.poleImage * (star o.z - o.z) = 0 := by linear_combination h1
      exact mul_ne_zero hpo_ne (fun hh => hdiff_ne (by linear_combination -hh)) h2
    have hmul : v * (o.inv v - star o.z) = o.poleImage * (o.inv v - o.z) := by
      have h1 : o.inv v * (v - o.poleImage) = v * star o.z - o.poleImage * o.z :=
        div_mul_cancel₀ _ hden1
      linear_combination h1
    unfold Opening.f
    exact (div_eq_iff hden2).2 hmul.symm
  have hIm_eq : o.f '' (openingChordalTrace o r '' Icc 0 s) = r.trace (tauCh o s r) := by
    ext w; simp only [mem_image, mem_Icc, exists_exists_and_eq_and, openingChordalTrace, Radial.trace]
    constructor
    · rintro ⟨u, ⟨_, hus⟩, rfl⟩
      have hu_le : tauCh o u r ≤ tauCh o s r := by
        rcases hus.eq_or_lt with rfl | hult
        · exact le_rfl
        · exact (htau_strict (show u ≤ stopCap o r from hus.trans hs_lt.le) (show s ≤ stopCap o r from hs_lt.le) hult).le
      rw [hf_inv_eq _ (hne_pole _ (hu_le.trans htau_le))]
      exact ⟨tauCh o u r, ⟨bot_le, hu_le⟩, rfl⟩
    · rintro ⟨v, ⟨_, hv_le⟩, rfl⟩
      have hv_ot : v ≤ o.time r := hv_le.trans htau_le
      let u : ℝ≥0 := (openingClock o r v).toNNReal
      have hu_coe : (u : ℝ) = openingClock o r v :=
        Real.coe_toNNReal _ (up_nonneg hw' hε hεπ hz_pos v.2)
      have hu_le_s : u ≤ s := by
        rw [← NNReal.coe_le_coe, hu_coe, ← hclock_tau]
        exact hum.monotoneOn ⟨v.2, NNReal.coe_le_coe.2 hv_ot⟩ ⟨(tauCh o s r).2, NNReal.coe_le_coe.2 htau_le⟩
          (NNReal.coe_le_coe.2 hv_le)
      have htau_u : tauCh o u r = v := by
        set uC : ℝ → ℝ := openingClock o r
        set TC : ℝ := (o.time r : ℝ)
        have h1 : invClock uC TC (uC (v : ℝ)) = (v : ℝ) :=
          invClock_clock hT_nn huc hum up_zero ⟨v.2, NNReal.coe_le_coe.2 hv_ot⟩
        unfold tauCh; rw [hck_eq, htm_eq, hu_coe]
        change (max 0 (min TC (invClock uC TC (uC (v : ℝ))))).toNNReal = v
        rw [h1, min_eq_right (NNReal.coe_le_coe.2 hv_ot), max_eq_right (show (0 : ℝ) ≤ (v : ℝ) from v.2), Real.toNNReal_coe]
      exact ⟨u, ⟨bot_le, hu_le_s⟩, by rw [htau_u, hf_inv_eq _ (hne_pole _ hv_ot)]⟩
  -- `o.f` is a homeomorphism `H ↔ D` sending `H \ trace` onto `D \ r.trace`, and `o.z ↦ 0`!
  have hcomp_eq : connectedComponentIn (QuantumZipper.H \ (openingChordalTrace o r '' Icc 0 s)) o.z =
      QuantumZipper.H \ QuantumZipper.fwdHull (fun u : ℝ => drvM o r u.toNNReal) s := by
    have hdom_cc : r.dom (tauCh o s r) = connectedComponentIn (D \ r.trace (tauCh o s r)) 0 :=
      (hval.2 (tauCh o s r) (by rw [hlife]; exact ENNReal.coe_lt_top)).2.2.2.2.2
    have h0_mem_dom : (0 : ℂ) ∈ r.dom (tauCh o s r) :=
      RadGen.zero_mem_radialDomain (hWc.comp continuous_real_toNNReal).continuousOn
    have h0_mem_diff : (0 : ℂ) ∈ D \ r.trace (tauCh o s r) :=
      connectedComponentIn_subset _ _ (hdom_cc ▸ h0_mem_dom)
    have ho := opening_full_disk o hz_pos
    have hinv_maps : ∀ y ∈ D, o.inv y ∈ QuantumZipper.H ∧ o.f (o.inv y) = y := fun y hyD => by
      have hy_win : y ∈ points dWin := by
        change y ∈ interior D; rwa [show D = Metric.ball 0 1 from rfl, isOpen_ball.interior_eq]
      obtain ⟨u, huH, rfl⟩ := ho.2.surjOn hy_win
      rw [(N28_3.opening_inv_f_inside o hz_pos huH).2]
      exact ⟨huH, rfl⟩
    have hinv_cont : ContinuousOn o.inv D := fun y hyD => by
      unfold Opening.inv
      refine (((continuousAt_id.mul continuousAt_const).sub continuousAt_const).div
        (continuousAt_id.sub continuousAt_const) (sub_ne_zero.2 fun h => ?_)).continuousWithinAt
      have h1 : ‖y‖ < 1 := by simpa [D, Metric.mem_ball] using hyD
      have h2 : ‖o.poleImage‖ = 1 := by
        unfold Opening.poleImage
        have hz0 : o.z ≠ 0 := fun hz0 => by rw [hz0, Complex.zero_im] at hz_pos; exact lt_irrefl _ hz_pos
        rw [norm_div, norm_mul, norm_cis, one_mul, norm_star, div_self (norm_ne_zero_iff.2 hz0)]
      have h3 : ‖y‖ = 1 := by rw [← h2]; exact congrArg norm h
      linarith
    have h0_fz : o.f o.z = 0 := by unfold Opening.f; simp
    have hpre_sub : QuantumZipper.H \ (openingChordalTrace o r '' Icc 0 s) =
        QuantumZipper.H ∩ o.f ⁻¹' (D \ r.trace (tauCh o s r)) := by
      ext w; simp only [mem_diff, mem_inter_iff, mem_preimage]
      constructor
      · rintro ⟨hwH, hwnt⟩
        refine ⟨hwH, by
          have hm := ho.2.mapsTo hwH; change o.f w ∈ interior D at hm
          rwa [show D = Metric.ball 0 1 from rfl, isOpen_ball.interior_eq] at hm, fun htr => hwnt ?_⟩
        rw [← hIm_eq] at htr; obtain ⟨y, hy, hyf⟩ := htr
        have hinj : y = w := by
          have hne_sz : ∀ u : ℂ, u ≠ star o.z → o.f u = o.f w → u = w := fun u hu hEq => by
            have hw_ne : w ≠ star o.z := fun h => by
              have := congrArg Complex.im h; simp at this; linarith [show 0 < w.im from hwH]
            have hpo_ne : o.poleImage ≠ 0 := by
              unfold Opening.poleImage
              have hz0 : o.z ≠ 0 := fun h => by rw [h, Complex.zero_im] at hz_pos; exact lt_irrefl _ hz_pos
              exact div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (star_ne_zero.2 hz0)) hz0
            unfold Opening.f at hEq
            have hEq' := mul_left_cancel₀ hpo_ne (by
              have : o.poleImage * ((u - o.z) / (u - star o.z)) = o.poleImage * ((w - o.z) / (w - star o.z)) := by
                simpa [mul_div_assoc] using hEq
              exact this)
            rw [div_eq_div_iff (sub_ne_zero.2 hu) (sub_ne_zero.2 hw_ne)] at hEq'
            have hdiff : (u - w) * (o.z - star o.z) = 0 := by linear_combination hEq'
            rcases mul_eq_zero.1 hdiff with h1 | h2
            · exact sub_eq_zero.1 h1
            · have := congrArg Complex.im h2; simp at this; linarith
          obtain ⟨u, hu, rfl⟩ := hy
          have hnorm_y : ‖openingChordalTrace o r u‖ ≤ o.R := by
            unfold openingChordalTrace
            have hle : tauCh o u r ≤ o.time r := htm_eq ▸ tauCh_le_timeM o u r
            rcases hle.eq_or_lt with heq | hlt
            · rw [heq]; exact hexit.1.le
            · exact (hexit.2 _ hlt).le
          have hne_sz_y : openingChordalTrace o r u ≠ star o.z := fun h => by
            have h1 : o.z.im ≤ ‖star o.z‖ := by rw [norm_star]; exact (le_abs_self _).trans (Complex.abs_im_le_norm o.z)
            rw [← h] at h1; linarith
          exact hne_sz _ hne_sz_y hyf
        rwa [← hinj]
      · rintro ⟨hwH, _, hnt⟩
        exact ⟨hwH, fun hm => hnt (hIm_eq ▸ mem_image_of_mem o.f hm)⟩
    rw [hH_eq, hdom_cc, hpre_sub]
    refine Subset.antisymm ?_ ?_
    · intro w hw
      have hw_mem := connectedComponentIn_subset _ _ hw
      refine ⟨hw_mem.1, ?_⟩
      have hconn_im : IsPreconnected (o.f '' connectedComponentIn (QuantumZipper.H ∩ o.f ⁻¹' (D \ r.trace (tauCh o s r))) o.z) :=
        isPreconnected_connectedComponentIn.image _ (ho.1.continuousOn.mono fun y hy => (connectedComponentIn_subset _ _ hy).1)
      have hsub_im : o.f '' connectedComponentIn (QuantumZipper.H ∩ o.f ⁻¹' (D \ r.trace (tauCh o s r))) o.z ⊆ D \ r.trace (tauCh o s r) := by
        rintro _ ⟨y, hy, rfl⟩; exact (connectedComponentIn_subset _ _ hy).2
      have h0_in : (0 : ℂ) ∈ o.f '' connectedComponentIn (QuantumZipper.H ∩ o.f ⁻¹' (D \ r.trace (tauCh o s r))) o.z := by
        refine ⟨o.z, mem_connectedComponentIn ⟨hz_pos, by change o.f o.z ∈ D \ _; rw [h0_fz]; exact h0_mem_diff⟩, h0_fz⟩
      exact hconn_im.subset_connectedComponentIn h0_in hsub_im (mem_image_of_mem o.f hw)
    · intro w ⟨hwH, hwd⟩
      have hconn_pre : IsPreconnected (o.inv '' connectedComponentIn (D \ r.trace (tauCh o s r)) 0) :=
        isPreconnected_connectedComponentIn.image _ (hinv_cont.mono fun y hy => (connectedComponentIn_subset _ _ hy).1)
      have hsub_pre : o.inv '' connectedComponentIn (D \ r.trace (tauCh o s r)) 0 ⊆ QuantumZipper.H ∩ o.f ⁻¹' (D \ r.trace (tauCh o s r)) := by
        rintro _ ⟨y, hy, rfl⟩
        have hyD : y ∈ D := (connectedComponentIn_subset _ _ hy).1
        exact ⟨(hinv_maps y hyD).1, by
          show o.f (o.inv y) ∈ D \ r.trace (tauCh o s r)
          rw [(hinv_maps y hyD).2]; exact connectedComponentIn_subset _ _ hy⟩
      have hz_in : o.z ∈ o.inv '' connectedComponentIn (D \ r.trace (tauCh o s r)) 0 :=
        ⟨0, mem_connectedComponentIn (by
            have hm := ho.2.mapsTo hz_pos; change o.f o.z ∈ interior D at hm
            rw [show D = Metric.ball 0 1 from rfl, isOpen_ball.interior_eq] at hm
            exact ⟨h0_fz ▸ hm, h0_mem_diff.2⟩),
          by rw [← h0_fz, (N28_3.opening_inv_f_inside o hz_pos hz_pos).2]⟩
      have hw_in : w ∈ o.inv '' connectedComponentIn (D \ r.trace (tauCh o s r)) 0 :=
        ⟨o.f w, hwd, (N28_3.opening_inv_f_inside o hz_pos hwH).2⟩
      exact hconn_pre.subset_connectedComponentIn hz_in hsub_pre hw_in
  refine ⟨⟨o.z, ?_, hcomp_eq⟩, ?_⟩
  · rw [hH_eq]; refine ⟨hz_pos, ?_⟩
    have h0_fz : o.f o.z = 0 := by unfold Opening.f; simp
    change o.f o.z ∈ r.dom (tauCh o s r)
    rw [h0_fz]
    exact RadGen.zero_mem_radialDomain (hWc.comp continuous_real_toNNReal).continuousOn
  · -- `H \ fwdHull` is unbounded since `fwdHull ⊆ closedBall 0 o.R`!
    intro hbdd
    obtain ⟨M, hM⟩ := hbdd.subset_closedBall (0 : ℂ)
    let w_big : ℂ := ((max M o.R + 1 : ℝ) : ℂ) * Complex.I
    have hwH : w_big ∈ QuantumZipper.H := by show 0 < w_big.im; simp [w_big]; positivity
    have hw_norm : o.R < ‖w_big‖ := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith [le_max_right M o.R]
    have hch := opening_chordal_window hR hz hval hlife hWc hW0
    have hw_not_hull : w_big ∉ QuantumZipper.fwdHull (fun u : ℝ => drvM o r u.toNNReal) s := fun hm => by
      rw [hwpath_eq, ← hclock_tau] at hm
      have h1 := (hch.2.2.2 (tauCh o s r) htau_le).1 hm
      linarith [mem_closedBall_zero_iff.1 h1]
    have hleM := mem_closedBall_zero_iff.1 (hM ⟨hwH, hw_not_hull⟩)
    have hgtM : M < ‖w_big‖ := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith [le_max_left M o.R]
    linarith

/-- Galmarino exit rule: first hit of `{z : ℂ | o.R ≤ ‖z‖}` read off the killed history via `histTrace 0`. -/
def openingExitRule (o : Opening) :
    LawUnique.HistorySpace o.word.left.length o.word.right.length → ℝ≥0∞ :=
  hitRule (histTrace 0) {z : ℂ | o.R ≤ ‖z‖}

/-- Announcing Galmarino rules at concentric radii `o.R * (k + 1) / (k + 2) < o.R`. -/
def openingAnnRule (o : Opening) (k : ℕ) :
    LawUnique.HistorySpace o.word.left.length o.word.right.length → ℝ≥0∞ :=
  hitRule (histTrace 0) {z : ℂ | o.R * ((k : ℝ) + 1) / ((k : ℝ) + 2) ≤ ‖z‖}

theorem measurable_openingExitRule (o : Opening) : Measurable (openingExitRule o) :=
  measurable_hitRule (fun p => measurable_histTrace 0 (LawUnique.dyadicTime p)) _

theorem isHistGalmarino_openingExitRule (o : Opening) : StoppedExtendWF.IsHistGalmarino (openingExitRule o) :=
  (isStrongGalmarino_hitRule (isNonAnticipating_histTrace 0) _).isHistGalmarino

theorem measurable_openingAnnRule (o : Opening) (k : ℕ) : Measurable (openingAnnRule o k) :=
  measurable_hitRule (fun p => measurable_histTrace 0 (LawUnique.dyadicTime p)) _

theorem isHistGalmarino_openingAnnRule (o : Opening) (k : ℕ) : StoppedExtendWF.IsHistGalmarino (openingAnnRule o k) :=
  (isStrongGalmarino_hitRule (isNonAnticipating_histTrace 0) _).isHistGalmarino

/-! ### Stopped path equals segment on first exit -/

private def psiELocal (s : ℝ≥0) (v : unitInterval) : unitInterval :=
  ⟨(v : ℝ) / (1 + s * (1 - v)), by
    have hv0 := v.2.1; have hv1 := v.2.2; have hs := s.2
    have hd : 0 < 1 + (s : ℝ) * (1 - v) := by nlinarith
    exact ⟨div_nonneg hv0 hd.le, (div_le_one hd).2 (by nlinarith)⟩⟩

private def segRawLocal (a : Stage) (hc : Continuous a.η) (s : ℝ≥0) : RawCurve :=
  ⟨fun u => pt (a.η ((s : ℝ) * u).toNNReal), (OnePoint.continuous_coe (X := ℂ)).comp (hc.comp
    (continuous_real_toNNReal.comp (continuous_const.mul continuous_subtype_val)))⟩

private theorem through_eq_segment_local {a : Stage} (ha : a ∈ PathMeasurable.good) {U : Set Sph} {s : ℝ≥0}
    (hsU : pt (a.η s) ∈ U) (hbefore : ∀ r < s, pt (a.η r) ∉ U) :
    a.path.through U = a.segment s := by
  have hs0 : (0 : ℝ) ≤ s := s.2
  have h1s : (0 : ℝ) < 1 + s := by linarith
  set τ : unitInterval := ⟨(s : ℝ) / (1 + s), div_nonneg hs0 h1s.le,
    (div_le_one h1s).2 (by linarith)⟩ with hτdef
  have hτ1 : (τ : ℝ) < 1 := (div_lt_one h1s).2 (by linarith)
  have htime : ∀ u : unitInterval, (u : ℝ) ≤ τ → (u : ℝ) < 1 ∧ ((u : ℝ) / (1 - u)).toNNReal ≤ s := fun u hu => by
    have hu1 : (u : ℝ) < 1 := lt_of_le_of_lt hu hτ1
    refine ⟨hu1, Real.toNNReal_le_iff_le_coe.2 ((div_le_iff₀ (by linarith)).2 ?_)⟩
    have h1 := (le_div_iff₀ h1s).1 hu; nlinarith
  have hτs : ((τ : ℝ) / (1 - τ)).toNNReal = s := by
    have e : (τ : ℝ) / (1 - τ) = s := by show (s : ℝ) / (1 + s) / (1 - s / (1 + s)) = s; field_simp; ring
    rw [e, Real.toNNReal_coe]
  have hA : ∀ u : unitInterval, u < τ → PathMeasurable.raw a u ∉ U := fun u hu => by
    obtain ⟨hu1, hus⟩ := htime u hu.le
    rw [PathMeasurable.raw_apply, if_pos ha, N6_1.fromTime_lt a hu1]
    refine hbefore _ (lt_of_le_of_ne hus fun he => ?_)
    have h1 : (u : ℝ) / (1 - u) = s := by rw [← he, Real.coe_toNNReal _ (div_nonneg u.2.1 (by linarith))]
    have hne : (1 : ℝ) - u ≠ 0 := by linarith
    rw [div_eq_iff hne] at h1
    exact (ne_of_lt hu) (Subtype.ext ((eq_div_iff h1s.ne').2 (by linarith)))
  have hB : PathMeasurable.raw a τ ∈ U := by
    rw [PathMeasurable.raw_apply, if_pos ha, N6_1.fromTime_lt a hτ1, hτs]; exact hsU
  rw [PathMeasurable.path_eq_raw ha, N6_1.through_ofRaw _ hA (Or.inl hB)]
  have hseg : a.segment s = Curve.ofRaw (segRawLocal a ha.1 s) := N1_2.ofFun_eq_ofRaw fun _ => rfl
  have hψc : Continuous (psiELocal s) := Continuous.subtype_mk
    (Continuous.div continuous_subtype_val
      (continuous_const.add (continuous_const.mul (continuous_const.sub continuous_subtype_val)))
      fun v => by have hv1 : (v : ℝ) ≤ 1 := v.2.2; have hs0 : (0 : ℝ) ≤ s := s.2; exact (by nlinarith : (0 : ℝ) < 1 + (s : ℝ) * (1 - v)).ne') _
  have hψm : Monotone (psiELocal s) := fun v w hvw => by
    show (v : ℝ) / (1 + s * (1 - v)) ≤ (w : ℝ) / (1 + s * (1 - w))
    have hv1 := v.2.2; have hw1 := w.2.2; have hs' := s.2
    rw [div_le_div_iff₀ (by nlinarith) (by nlinarith)]
    have : (v : ℝ) ≤ w := hvw; nlinarith
  have hcut : N6_1C.cut.curry (PathMeasurable.raw a, τ) = N6_1.compRaw (segRawLocal a ha.1 s) hψc := by
    ext v
    show PathMeasurable.raw a (N6_1C.tmul τ v) = pt (a.η ((s : ℝ) * (psiELocal s v : ℝ)).toNNReal)
    have htv1 : ((N6_1C.tmul τ v : unitInterval) : ℝ) < 1 := lt_of_le_of_lt (N6_1.tmul_le τ v) hτ1
    rw [PathMeasurable.raw_apply, if_pos ha, N6_1.fromTime_lt a htv1]
    congr 3
    show s / (1 + s) * (v : ℝ) / (1 - s / (1 + s) * v) = s * ((v : ℝ) / (1 + s * (1 - v)))
    have hv1 := v.2.2; have hs' := s.2
    have hd : 0 < 1 + (s : ℝ) * (1 - v) := by nlinarith
    have hd' : (1 : ℝ) - s / (1 + s) * v ≠ 0 := by
      rw [div_mul_eq_mul_div, one_sub_div h1s.ne']; exact div_ne_zero (by nlinarith) h1s.ne'
    rw [div_mul_eq_mul_div, one_sub_div h1s.ne', div_div_div_cancel_right₀ h1s.ne', mul_div_assoc']
    congr 1; ring
  rw [hcut, N6_1.ofRaw_compRaw hψc hψm (Subtype.ext (by simp [psiELocal])) (Subtype.ext (by simp [psiELocal])), hseg]

theorem through_eq_segment_of_good {a : Stage} (ha : a ∈ PathMeasurable.good)
    {U : Set Sph} {s : ℝ≥0} (hsU : pt (a.η s) ∈ U)
    (hbefore : ∀ r < s, pt (a.η r) ∉ U) :
    a.path.through U = a.segment s :=
  through_eq_segment_local ha hsU hbefore

/-! ### Main Theorem: `DiskSurvival q b C o.a J → o.graph q b C J` -/

set_option maxHeartbeats 800000 in
/-- **Main Node 24.1 theorem (disk survival implies opening boundary chart graph)**:
for every `0 < q`, valid opening `o`, and `DiskSurvival q b C o.a J`, `o.graph q b C J` holds. -/
theorem diskGraph_of_diskSurvival {q b C : ℝ} (hq : 0 < q) {o : Opening} (hv : o.valid)
    {J : Measure DiskPair} (hDS : DiskSurvival q b C o.a J) : o.graph q b C J := by
  haveI : IsProbabilityMeasure J := hDS.1
  have hR : 0 < o.R := hv.2.1
  have hz : 8 * o.R < o.z.im := hv.2.2.1
  have hz_pos : 0 < o.z.im := by linarith
  have hleg : o.word.legal := opening_word_legal hv
  have hord : IsOrderedForceWord o.word.xL o.word.xR := hleg.1
  have hPath_J : ∀ᵐ x ∂J,
      x.1.life = ⊤ ∧ x.1.valid ∧ Continuous x.1.W ∧ (∀ i, Continuous (x.1.V i)) ∧
      x.1.W 0 = o.a.w ∧ (∀ i : o.a.Idx, x.1.V i.val 0 = o.a.v i) := by
    have hrad := ae_of_ae_map measurable_fst.aemeasurable
      (hDS.2.1.1.symm ▸ ae_radial_solves_all (μ := b / Real.sqrt q) hq hv.1)
    filter_upwards [hDS.2.2.1, hrad] with x hl hr
    exact ⟨hl, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1⟩
  -- Clause 1 of `o.graph`: `‖o.inv (x.1.tip (o.time x.1))‖ = o.R` `J`-a.e.!
  have hExit_J : ∀ᵐ x ∂J, ‖o.inv (x.1.tip (o.time x.1))‖ = o.R := by
    filter_upwards [hPath_J] with x hpx
    exact (opening_exit_norm hR hz hpx.2.1 hpx.1 hpx.2.2.1 hpx.2.2.2.2.1).1
  refine ⟨hExit_J, ?_⟩
  -- Step 1: Tilt `J` to `Q ~ J` with `Q.map h' = o.word.field q` and `ProjectionTest` + `dirTest` law!
  obtain ⟨Q, hQP, hEquiv, hQ_law, hQ_all⟩ := exists_tilted_measure hq hv hDS
  let hQ_proj := fun τ hτ => (hQ_all τ hτ).1
  let hQ_dir := fun τ hτ => (hQ_all τ hτ).2
  haveI : IsProbabilityMeasure Q := hQP
  let h' : DiskPair → HField := tiltedField o q b C hz_pos
  have hh'_m : Measurable h' := measurable_tiltedField o q b C hz_pos
  -- Step 2: Obtain the stopped chordal evolution `(Ω₀, P₀, 𝓦, B)` on `DiskPair × Ω₀` under `P = Q.prod P₀`!
  let 𝓕 := chordalFiltration hq hv hDS hEquiv
  obtain ⟨Ω₀, m₀, P₀, hP₀, 𝓦, B, hEv⟩ :=
    exists_isSLEEvolutionUpTo_opening hq hv hDS hEquiv hQ_law hQ_dir
  letI : MeasurableSpace Ω₀ := m₀
  haveI : IsProbabilityMeasure P₀ := hP₀
  haveI : Nonempty Ω₀ := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hm := hP₀.measure_univ
    rw [eq_empty_of_isEmpty (univ : Set Ω₀), measure_empty] at hm
    exact zero_ne_one hm
  let P : Measure (DiskPair × Ω₀) := Q.prod P₀
  let 𝓖 := WholeField.prodFiltration 𝓕 𝓦
  let W : ℝ≥0 → DiskPair × Ω₀ → ℝ := fun s p => drvM o p.1.1 s
  let VL : Fin o.word.left.length → ℝ≥0 → DiskPair × Ω₀ → ℝ := fun j s p => VLm o j s p.1.1
  let VR : Fin o.word.right.length → ℝ≥0 → DiskPair × Ω₀ → ℝ := fun j s p => VRm o j s p.1.1
  let V : DiskPair × Ω₀ → ℝ≥0∞ := fun p => (stopCap o p.1.1 : ℝ≥0∞)
  let hP : DiskPair × Ω₀ → DistOn upperHalfPlaneOpens := fun p => h' p.1
  have hhP_m : Measurable hP := hh'_m.comp measurable_fst
  have hP_fst : P.map Prod.fst = Q := by rw [Measure.map_fst_prod]; simp
  have hPath_Q : ∀ᵐ x ∂Q,
      x.1.life = ⊤ ∧ x.1.valid ∧ Continuous x.1.W ∧ (∀ i, Continuous (x.1.V i)) ∧
      x.1.W 0 = o.a.w ∧ (∀ i : o.a.Idx, x.1.V i.val 0 = o.a.v i) :=
    hEquiv.1.ae_le hPath_J
  have hPath_P : ∀ᵐ p ∂P,
      p.1.1.life = ⊤ ∧ p.1.1.valid ∧ Continuous p.1.1.W ∧ (∀ i, Continuous (p.1.1.V i)) ∧
      p.1.1.W 0 = o.a.w ∧ (∀ i : o.a.Idx, p.1.1.V i.val 0 = o.a.v i) :=
    ae_of_ae_map measurable_fst.aemeasurable (hP_fst.symm ▸ hPath_Q)
  -- Step 3: Verify `IsMeasurableKilledDriving W VL VR V` and `killedDrivingFiltration hX ≤ (𝓕 ·).comap Prod.fst`!
  have hWa : StronglyAdapted 𝓕 (fun s x => drvM o x.1 s) := adapted_drvM_chordalFiltration hq hv hDS hEquiv
  have hVLa : ∀ i, StronglyAdapted 𝓕 (fun s x => VLm o i s x.1) := adapted_VLm_chordalFiltration hq hv hDS hEquiv
  have hVRa : ∀ j, StronglyAdapted 𝓕 (fun s x => VRm o j s x.1) := adapted_VRm_chordalFiltration hq hv hDS hEquiv
  have hT_st : IsStoppingTime 𝓕 (fun x => (stopCap o x.1 : WithTop ℝ≥0)) := isStoppingTime_stopCap hq hv hDS hEquiv
  have hX : IsMeasurableKilledDriving W VL VR V := fun r A hA => by
    have hm1 : MeasurableSet[𝓕 r] {x : DiskPair | (r : ℝ≥0∞) < stopCap o x.1} := by
      have heq : {x : DiskPair | (r : ℝ≥0∞) < stopCap o x.1} =
          {x : DiskPair | (stopCap o x.1 : WithTop ℝ≥0) ≤ r}ᶜ := by
        ext x; simp only [mem_ofPred_eq, mem_compl_iff, not_le, WithTop.coe_le_coe, ENNReal.coe_lt_coe]
      rw [heq]; exact (hT_st r).compl
    have hm2 : Measurable[𝓕 r] (fun x : DiskPair => (drvM o x.1 r, fun i => VLm o i r x.1, fun j => VRm o j r x.1)) := by
      letI : MeasurableSpace DiskPair := 𝓕 r
      exact (hWa r).measurable.prodMk ((measurable_pi_iff.2 fun i => (hVLa i r).measurable).prodMk
        (measurable_pi_iff.2 fun j => (hVRa j r).measurable))
    exact measurable_fst (𝓕.le r _ (hm1.inter (hm2 hA)))
  have hkd_le_fst : ∀ s : ℝ≥0, killedDrivingFiltration hX s ≤ (𝓕 s).comap Prod.fst := fun s =>
    MeasurableSpace.generateFrom_le fun _ ⟨r, hrs, A, hA, hE⟩ => by
      subst hE
      have hm1 : MeasurableSet[𝓕 r] {x : DiskPair | (r : ℝ≥0∞) < stopCap o x.1} := by
        have heq : {x : DiskPair | (r : ℝ≥0∞) < stopCap o x.1} =
            {x : DiskPair | (stopCap o x.1 : WithTop ℝ≥0) ≤ r}ᶜ := by
          ext x; simp only [mem_ofPred_eq, mem_compl_iff, not_le, WithTop.coe_le_coe, ENNReal.coe_lt_coe]
        rw [heq]; exact (hT_st r).compl
      have hm2 : Measurable[𝓕 r] (fun x : DiskPair => (drvM o x.1 r, fun i => VLm o i r x.1, fun j => VRm o j r x.1)) := by
        letI : MeasurableSpace DiskPair := 𝓕 r
        exact (hWa r).measurable.prodMk ((measurable_pi_iff.2 fun i => (hVLa i r).measurable).prodMk
          (measurable_pi_iff.2 fun j => (hVRa j r).measurable))
      exact ⟨_, 𝓕.mono hrs _ (hm1.inter (hm2 hA)), rfl⟩
  -- Helper: any set `A` in `nullAugmented (killedDrivingFiltration hX) P s` is `P`-a.e. equal to `Prod.fst ⁻¹' B` for some `B ∈ 𝓕 s`!
  have hNA_fst : ∀ (s : ℝ≥0) (A : Set (DiskPair × Ω₀)),
      MeasurableSet[Ito.nullAugmented (killedDrivingFiltration hX) P s] A →
      ∃ B : Set DiskPair, MeasurableSet[𝓕 s] B ∧ A =ᵐ[P] Prod.fst ⁻¹' B := by
    intro s A hA
    obtain ⟨A₀, hA₀, hEq⟩ := Ito.exists_ae_eq_of_measurableSet_nullAugmented hA
    obtain ⟨B, hB, rfl⟩ := hkd_le_fst s A₀ hA₀
    exact ⟨B, hB, hEq⟩
  -- Step 4: Mean harmonicity & `IsZBGFFProcess` / `IsZeroBoundaryGFF` for `X_P := hP - regular hWin (o.word.mean q)`!
  have hmean_bhe : IsBoundedHarmonicExtension (o.word.heights q) o.word.marks (o.word.mean q) := by
    obtain ⟨u₀, hu₀, -⟩ := existsUnique_isBoundedHarmonicExtension_forceBoundaryData
      q o.word.ρL o.word.ρR o.word.xL o.word.xR
    exact Classical.epsilon_spec (p := IsBoundedHarmonicExtension (o.word.heights q) o.word.marks) ⟨u₀, hu₀⟩
  have hloc_mean : LocallyIntegrableOn (o.word.mean q) (points hWin) :=
    ContinuousOn.locallyIntegrableOn (fun w hw => (hmean_bhe.1 w hw).1.continuousAt.continuousWithinAt)
      QuantumZipper.isOpen_H.measurableSet
  have hharm_mean : IsHarmonicDistOn (regular hWin (o.word.mean q)) QuantumZipper.H :=
    ⟨o.word.mean q, hmean_bhe.1, fun φ _ => N25_2.regular_apply hloc_mean φ⟩
  let T₀ : DistOn upperHalfPlaneOpens := regular hWin (o.word.mean q)
  let XP : DiskPair × Ω₀ → DistOn upperHalfPlaneOpens := fun p => hP p - T₀
  have hXP_gff : IsZeroBoundaryGFF upperHalfPlaneOpens XP P := by
    have hlaw_P : P.map hP = o.word.field q := by
      rw [show hP = h' ∘ Prod.fst from rfl, ← Measure.map_map hh'_m measurable_fst, hP_fst, hQ_law]
    refine InteractingSLE.WangWu.isZeroBoundaryGFF_of_map_eq
      (N25_2.isZeroBoundaryGFF_gffLaw (zbAdmissible_of_subset_H subset_rfl) hloc_mean)
      ((N25_2.measurable_sub_fld T₀).comp hhP_m) ?_
    rw [show XP = (fun f : HField => f - T₀) ∘ hP from rfl,
      ← Measure.map_map (N25_2.measurable_sub_fld T₀) hhP_m, hlaw_P]
    rfl
  have hZBGFF_proc : ∀ u₀ : ℂ → ℝ, IsBoundedHarmonicExtension (forceBoundaryData q o.word.ρL o.word.ρR o.word.xL o.word.xR)
      (forceJumpSet o.word.xL o.word.xR) u₀ →
      IsZBGFFProcess upperHalfPlaneOpens (fun φ p => hP p φ - ∫ z, u₀ z * φ z) P := by
    intro u₀ hu₀
    obtain ⟨_, _, huniq⟩ := existsUnique_isBoundedHarmonicExtension_forceBoundaryData
      q o.word.ρL o.word.ρR o.word.xL o.word.xR
    have heq_u : ∀ z ∈ QuantumZipper.H, u₀ z = o.word.mean q z := fun z hzH =>
      (huniq u₀ hu₀ hzH).trans (huniq (o.word.mean q) hmean_bhe hzH).symm
    have hEq_proc : (fun φ p => hP p φ - ∫ z, u₀ z * φ z) = fun φ p => XP p φ := by
      funext φ p
      have hint_eq : ∫ z, u₀ z * φ z = ∫ z, o.word.mean q z * φ z := by
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        by_cases hzH : z ∈ QuantumZipper.H
        · dsimp only; rw [heq_u z hzH]
        · have hφ0 : φ z = 0 := image_eq_zero_of_notMem_tsupport fun hm => hzH (φ.tsupport_subset hm)
          simp [hφ0]
      rw [hint_eq, ← N25_2.regular_apply hloc_mean φ]; rfl
    rw [hEq_proc]
    exact hXP_gff.process
  -- Step 5: `IsForceReg W VL VR (fun _ => ⊤)` everywhere (since `drvM`, `VLm`, `VRm` are globally continuous and ordered)!
  have hForceReg_all : ∀ p : DiskPair × Ω₀, Aux79.IsForceReg W VL VR (fun _ => ⊤) p := fun p =>
    ⟨drvM_zero hz_pos p.1.1,
     ((continuous_drvM hz_pos p.1.1).comp NNReal.continuous_coe).continuousOn,
     fun i => (N6_1.isForcePath_limg (continuous_drvM hz_pos p.1.1) (o.word.xL i)).1.continuousOn,
     fun j => (InteractingSLE.MartChar.isForcePath_rightImg (continuous_drvM hz_pos p.1.1) (o.word.xR j)).1.continuousOn,
     fun s _ => ⟨fun i => by
       dsimp only [VL, VLm, W, IGBlueprint.Lib.N6_1.limg]
       have h1 : -drvM o p.1.1 s ≤ MartChar.RealFlow.rightImg (fun u => -drvM o p.1.1 u) (-o.word.xL i) s :=
         MartChar.RealFlow.le_rightImg (continuous_drvM hz_pos p.1.1).neg (-o.word.xL i) s.2
       linarith,
       fun j => MartChar.RealFlow.le_rightImg (continuous_drvM hz_pos p.1.1) (o.word.xR j) s.2⟩⟩
  -- Step 6: `IsDyadicSampled` for `hP` at dyadic times `q' = dyT n k`!
  have hDyadic : IsDyadicSampled q W (bheProc q o.word.ρL o.word.ρR W VL VR) P hX hP := by
    intro ψ n k A hA hA_sub
    let q' : ℝ≥0 := dyT n k
    obtain ⟨B, hB, hAB⟩ := hNA_fst q' A hA
    have hτ_rs := recordStop_tauCh hq hv hDS q'
    have hτ_le : ∀ᵐ x ∂Q, tauCh o q' x.1 ≤ o.time x.1 := by
      filter_upwards [hPath_Q] with x hpx
      rw [← timeM_eq hR hz hpx.2.1 hpx.1 hpx.2.2.1 hpx.2.2.2.2.1]
      exact tauCh_le_timeM o q' x.1
    have hcond := condExp_tiltedField_eq_couplingMean hq hv hDS hEquiv hτ_rs hτ_le (hQ_dir (tauCh o q') hτ_rs) ψ
    -- For `Q`-a.e. `x ∈ B`, `q' < stopCap o x.1` and `tsupport ψ ⊆ A_x = H \ fwdHull (wpath W) q'`!
    have hB_avoid : ∀ᵐ x ∂Q, x ∈ B →
        (q' : ℝ≥0∞) < stopCap o x.1 ∧
        Disjoint (tsupport (ψ : ℂ → ℝ)) (QuantumZipper.fwdHull (fun s : ℝ => drvM o x.1 s.toNNReal) q') := by
      have h1 : ∀ᵐ p ∂P, p.1 ∈ B → p ∈ avoidSet W V ψ q' := by
        filter_upwards [hAB] with p hp hB_mem
        exact hA_sub ((Iff.of_eq hp).2 hB_mem)
      let E : Set DiskPair := {x : DiskPair | ¬ (x ∈ B →
        (q' : ℝ≥0∞) < stopCap o x.1 ∧
        Disjoint (tsupport (ψ : ℂ → ℝ)) (QuantumZipper.fwdHull (fun s : ℝ => drvM o x.1 s.toNNReal) q'))}
      change Q E = 0
      have hprod : P (E ×ˢ (univ : Set Ω₀)) = 0 := by
        rw [MeasureTheory.ae_iff] at h1
        exact measure_mono_null (by
          intro a ha
          change ¬ (a.1 ∈ B → a ∈ avoidSet W V (⇑ψ) q')
          have hE := ha.1; dsimp only [E, avoidSet, V] at hE ⊢
          exact hE) h1
      rw [Measure.prod_prod, measure_univ, mul_one] at hprod
      exact hprod
    have hB_eq : ∀ᵐ x ∂Q, x ∈ B →
        condExp (𝓕 q') Q (fun y => Complex.exp (Complex.I * (h' y ψ : ℂ))) x =
        cfAt q W (bheProc q o.word.ρL o.word.ρR W VL VR) ψ 1 (fun _ => q') (x, Classical.arbitrary Ω₀) := by
      filter_upwards [hcond, hB_avoid, hPath_Q] with x hcx hav hpx hxB
      obtain ⟨hq'_lt, hdisj⟩ := hav hxB
      have hw_eq : wSafe o x.1 = x.1.W := funext fun u => by unfold wSafe; rw [if_pos ⟨⟨hpx.2.2.1, hpx.2.2.2.1⟩, hpx.2.2.2.2.1⟩]
      have htm_eq : timeM o x.1 = o.time x.1 := timeM_eq hR hz hpx.2.1 hpx.1 hpx.2.2.1 hpx.2.2.2.2.1
      have hck_eq : clockM o x.1 = openingClock o x.1 := funext fun u => by unfold clockM openingClock; simp [hw_eq]
      have hdrv_eq : drvM o x.1 = openingChordalDriver o x.1 :=
        drvM_eq_openingChordalDriver hR hz hpx.2.1 hpx.1 hpx.2.2.1 hpx.2.2.2.1 hpx.2.2.2.2.1
      have hwpath_eq : (fun s : ℝ => drvM o x.1 s.toNNReal) = openingChordalDriver o x.1 :=
        wpath_drvM_eq_openingChordalDriver hR hz hpx.2.1 hpx.1 hpx.2.2.1 hpx.2.2.2.1 hpx.2.2.2.2.1
      have hclock_tau : openingClock o x.1 (tauCh o q' x.1) = (q' : ℝ) := by
        have hw' := hpx.2.2.1.comp continuous_real_toNNReal
        have hT' := (o.time x.1).2
        have hε := openingEps_pos hz_pos
        have hεπ := openingEps_lt_pi hz_pos
        have huc : ContinuousOn (openingClock o x.1) (Icc 0 (o.time x.1 : ℝ)) := fun v hv' =>
          (hasDerivWithinAt_up hw' hε hεπ hT' hv').continuousWithinAt
        have hstop_eq : (stopCap o x.1 : ℝ) = openingClock o x.1 (o.time x.1 : ℝ) := by
          unfold stopCap; rw [hck_eq, htm_eq]; unfold openingClock
          exact Real.coe_toNNReal _ (up_nonneg hw' hε hεπ hz_pos hT')
        set uC : ℝ → ℝ := openingClock o x.1
        set TC : ℝ := (o.time x.1 : ℝ)
        set qR : ℝ := (q' : ℝ)
        have hinv := invClock_spec hT' huc up_zero (show qR ∈ Icc 0 (uC TC) from
          ⟨q'.2, hstop_eq ▸ (NNReal.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 hq'_lt)).le⟩)
        have hinv1 : invClock uC TC qR ∈ Icc 0 TC := hinv.1
        have hinv2 : uC (invClock uC TC qR) = qR := hinv.2
        have h1 : (tauCh o q' x.1 : ℝ) = invClock uC TC qR := by
          unfold tauCh; rw [hck_eq, htm_eq, Real.coe_toNNReal _ (le_max_left _ _)]
          exact (by rw [min_eq_right hinv1.2, max_eq_right hinv1.1] : max 0 (min TC (invClock uC TC qR)) = invClock uC TC qR)
        change uC (tauCh o q' x.1 : ℝ) = qR
        rw [h1, hinv2]
      have htau_le_x : tauCh o q' x.1 ≤ o.time x.1 := htm_eq ▸ tauCh_le_timeM o q' x.1
      have hA_eq_D : QuantumZipper.H ∩ o.f ⁻¹' (x.1.dom (tauCh o q' x.1)) =
          QuantumZipper.H \ QuantumZipper.fwdHull (fun s : ℝ => drvM o x.1 s.toNNReal) q' := by
        ext z; simp only [mem_inter_iff, mem_preimage, mem_diff, hwpath_eq, ← hclock_tau]
        exact ⟨fun ⟨hzH, hzd⟩ => ⟨hzH, ((opening_fwdMap_chart hR hz hpx.2.1 hpx.1 hpx.2.2.1 hpx.2.2.2.2.1 htau_le_x).1 z hzH).1 hzd⟩,
          fun ⟨hzH, hzd⟩ => ⟨hzH, ((opening_fwdMap_chart hR hz hpx.2.1 hpx.1 hpx.2.2.1 hpx.2.2.2.2.1 htau_le_x).1 z hzH).2 hzd⟩⟩
      have hts_sub : tsupport (ψ : ℂ → ℝ) ⊆ QuantumZipper.H ∩ o.f ⁻¹' (x.1.dom (tauCh o q' x.1)) := by
        rw [hA_eq_D]; exact tsupport_subset_diff_fwdHull ψ hdisj
      have hcis_eq : (fun y : DiskPair => Complex.exp (Complex.I * (h' y ψ : ℂ))) =
          fun y => cis (h' y ψ) := funext fun y => by unfold cis; congr 1; ring
      rw [hcis_eq, show Q[fun y => cis ((h' y) ψ) | 𝓕 q'] x =
          Q[fun y => cis ((tiltedField o q b C hz_pos y) ψ) | readSigma Q fun x => x.1.record o.a (tauCh o q' x.1)] x from rfl,
        hcx hts_sub]
      -- Match `charGaussian` with `cfAt`: `loewnerGreenEnergy_eq_zeroGFFTestCov` + `integral_couplingMean_bhe_eq`!
      have hcov_eq : greenCov (QuantumZipper.H ∩ o.f ⁻¹' (x.1.dom (tauCh o q' x.1))) ψ ψ =
          loewnerGreenEnergy (fun s : ℝ => drvM o x.1 s.toNNReal) q' ψ := by
        rw [hA_eq_D]
        exact (loewnerGreenEnergy_eq_zeroGFFTestCov
          (w := fun s : ℝ => drvM o x.1 (s.toNNReal : ℝ))
          ((continuous_drvM hz_pos x.1).comp (NNReal.continuous_coe.comp continuous_real_toNNReal))
          (by simp [drvM_zero hz_pos]) q'.2 ψ hdisj).symm
      have hmean_eq : ∫ z, couplingMean q (openingChordalDriver o x.1) (openingClock o x.1 (tauCh o q' x.1))
            (openingChordalHarm o q x.1 (tauCh o q' x.1)) z * ψ z =
          ∫ z, couplingMean q (fun s : ℝ => drvM o x.1 s.toNNReal) q'
            (bheProc q o.word.ρL o.word.ρR W VL VR (x, Classical.arbitrary Ω₀) q') z * ψ z := by
        rw [← hwpath_eq, hclock_tau]
        have hVL_eq : openingShiftVL o x.1 (tauCh o q' x.1) = fun i => VL i q' (x, Classical.arbitrary Ω₀) - W q' (x, Classical.arbitrary Ω₀) :=
          funext fun i => by unfold openingShiftVL; rw [← hdrv_eq, hclock_tau]; rfl
        have hVR_eq : openingShiftVR o x.1 (tauCh o q' x.1) = fun j => VR j q' (x, Classical.arbitrary Ω₀) - W q' (x, Classical.arbitrary Ω₀) :=
          funext fun j => by unfold openingShiftVR; rw [← hdrv_eq, hclock_tau]; rfl
        have hspec1 := openingChordalHarm_spec o q x.1 (tauCh o q' x.1)
        rw [hVL_eq, hVR_eq] at hspec1
        have hspec2 := InteractingSLE.LocalExt.isBoundedHarmonicExtension_bheAt q o.word.ρL o.word.ρR
          (fun i => VL i q' (x, Classical.arbitrary Ω₀) - W q' (x, Classical.arbitrary Ω₀))
          (fun j => VR j q' (x, Classical.arbitrary Ω₀) - W q' (x, Classical.arbitrary Ω₀))
        exact integral_couplingMean_bhe_eq (w := fun t : ℝ≥0 => drvM o x.1 (t : ℝ))
          ((continuous_drvM hz_pos x.1).comp (NNReal.continuous_coe.comp continuous_real_toNNReal))
          hdisj hspec1 hspec2
      unfold charGaussian cfAt
      rw [hcov_eq, hmean_eq]; congr 1; push_cast; ring
    have hcf_indep : ∀ p : DiskPair × Ω₀,
        cfAt q W (bheProc q o.word.ρL o.word.ρR W VL VR) ψ 1 (fun _ => q') p =
        cfAt q W (bheProc q o.word.ρL o.word.ρR W VL VR) ψ 1 (fun _ => q') (p.1, Classical.arbitrary Ω₀) := fun _ => rfl
    rw [setIntegral_congr_set hAB, setIntegral_congr_set hAB]
    have h1 : ∫ p in Prod.fst ⁻¹' B, Complex.exp (Complex.I * (hP p ψ : ℂ)) ∂P =
        ∫ x in B, Complex.exp (Complex.I * (h' x ψ : ℂ)) ∂Q := by
      have hm := setIntegral_map (μ := P) (s := B)
        (f := fun x : DiskPair => Complex.exp (Complex.I * (h' x ψ : ℂ)))
        (g := Prod.fst)
        (𝓕.le q' _ hB)
        (by rw [hP_fst]; exact (GFF.measurable_exp_I_mul ((measurable_distOn_apply ψ).comp hh'_m)).aestronglyMeasurable)
        measurable_fst.aemeasurable
      rw [hP_fst] at hm; exact hm.symm
    have h2 : ∫ p in Prod.fst ⁻¹' B, cfAt q W (bheProc q o.word.ρL o.word.ρR W VL VR) ψ 1 (fun _ => q') p ∂P =
        ∫ x in B, cfAt q W (bheProc q o.word.ρL o.word.ρR W VL VR) ψ 1 (fun _ => q') (x, Classical.arbitrary Ω₀) ∂Q := by
      simp_rw [hcf_indep]
      have hres_map : (P.restrict (Prod.fst ⁻¹' B)).map Prod.fst = Q.restrict B := by
        rw [← Measure.restrict_map measurable_fst (𝓕.le q' _ hB), hP_fst]
      have hcf_asm : AEStronglyMeasurable
          (fun x => cfAt q W (bheProc q o.word.ρL o.word.ρR W VL VR) ψ 1 (fun _ => q') (x, Classical.arbitrary Ω₀))
          (Q.restrict B) := by
        refine ((stronglyMeasurable_condExp (m := 𝓕 q') (μ := Q)
          (f := fun y : DiskPair => Complex.exp (Complex.I * (h' y ψ : ℂ)))).mono (𝓕.le q')).aestronglyMeasurable.restrict.congr ?_
        filter_upwards [ae_restrict_of_ae hB_eq, ae_restrict_mem (𝓕.le q' _ hB)] with x hx hxB
        exact hx hxB
      have hm := integral_map (μ := P.restrict (Prod.fst ⁻¹' B)) measurable_fst.aemeasurable
        (by rw [hres_map]; exact hcf_asm)
      rw [hres_map] at hm; exact hm.symm
    rw [h1, h2, ← setIntegral_condExp (f := fun y : DiskPair => Complex.exp (Complex.I * (h' y ψ : ℂ)))
      (𝓕.le q') (Integrable.of_bound
      (GFF.measurable_exp_I_mul ((measurable_distOn_apply ψ).comp hh'_m)).aestronglyMeasurable 1
      (ae_of_all _ fun _ => (Complex.norm_exp_I_mul_ofReal _).le)) hB]
    exact setIntegral_congr_ae (𝓕.le q' _ hB) hB_eq
  -- Step 7: `HasRatMembers P (killedDrivingFiltration hX) W V XP` from `hQ_proj` + `isProjIndepMeasure_of_projectionTest`!
  have hRatMem : HasRatMembers P (killedDrivingFiltration hX) W V XP := by
    intro r s hrs F hFH
    let sR : ℝ≥0 := (s : ℝ≥0)
    have hτ_rs := recordStop_tauCh hq hv hDS sR
    -- Measurable version of `safeEv W V F sR`: `{p | sR < stopCap o p.1.1} ∩ E_avoid` via `exists_readSigma_subset_dom` or `MeasurableSet`!
    -- Even simpler: `ballsK F ⊆ H` is compact, so `Disjoint (ballsK F) (fwdHull (wpath W p) sR)` is `𝓕 sR`-measurable up to `P`-null!
    -- Specifically, `S_0 := {x : DiskPair | (sR : ℝ≥0∞) < stopCap o x.1 ∧ ballsK F ⊆ H ∩ o.f ⁻¹' (x.1.dom (tauCh o sR x.1))}`!
    have hK_comp : IsCompact (ballsK F) := isCompact_ballsK F
    -- Use `exists_readSigma_subset_dom` on `o.f '' ballsK F ⊆ D` (compact!) to get an `𝓕 sR`-measurable `S_Q`!
    have ho := opening_full_disk o hz_pos
    have hfK_comp : IsCompact (o.f '' ballsK F) :=
      hK_comp.image_of_continuousOn (ho.1.continuousOn.mono hFH)
    have hfK_sub : o.f '' ballsK F ⊆ D := fun _ ⟨z, hz, hEq⟩ =>
      hEq ▸ (by
        have hm := BijOn.mapsTo ho.right (hFH hz); change o.f z ∈ interior D at hm
        rwa [show D = Metric.ball 0 1 from rfl, isOpen_ball.interior_eq] at hm)
    obtain ⟨E_Q, hEQ_m, hEQ_ae⟩ := exists_readSigma_subset_dom hq hv.1.1 hDS hτ_rs hfK_comp hfK_sub
    have hEQ_mQ : MeasurableSet[𝓕 sR] E_Q := by
      -- `readSigma J recd = readSigma Q recd` since `Equivalent Q J`!
      have hread_eq : readSigma J (fun x : DiskPair => x.1.record o.a (tauCh o sR x.1)) = 𝓕 sR := by
        unfold 𝓕 chordalFiltration readSigma
        congr 1; ext C; simp only [mem_setOf_eq, Known]
        exact and_congr_right fun _ => exists_congr fun D => and_congr_right fun _ =>
          ⟨fun h => hEquiv.1.ae_le h, fun h => hEquiv.2.ae_le h⟩
      rw [← hread_eq]; exact hEQ_m
    let S_Q : Set DiskPair := {x : DiskPair | (sR : ℝ≥0∞) < stopCap o x.1} ∩ E_Q
    have hSQ_m : MeasurableSet[𝓕 sR] S_Q := by
      have hm1 : MeasurableSet[𝓕 sR] {x : DiskPair | (sR : ℝ≥0∞) < stopCap o x.1} := by
        have heq : {x : DiskPair | (sR : ℝ≥0∞) < stopCap o x.1} =
            {x : DiskPair | (stopCap o x.1 : WithTop ℝ≥0) ≤ sR}ᶜ := by
          ext x; simp only [mem_ofPred_eq, mem_compl_iff, not_le, WithTop.coe_le_coe, ENNReal.coe_lt_coe]
        rw [heq]; exact (hT_st sR).compl
      exact hm1.inter hEQ_mQ
    refine ⟨Prod.fst ⁻¹' S_Q, measurable_fst (𝓕.le sR _ hSQ_m), ?_, fun D hD => ?_⟩
    · -- `Prod.fst ⁻¹' S_Q =ᵐ[P] safeEv W V F sR`!
      have hEQ_aeQ := hEquiv.1.ae_eq hEQ_ae
      have hP_ae := ae_of_ae_map measurable_fst.aemeasurable (hP_fst.symm ▸ hEQ_aeQ)
      filter_upwards [hP_ae, hPath_P] with p hpE hpx
      apply propext
      simp only [mem_preimage, S_Q, mem_inter_iff, mem_setOf_eq, safeEv, V, W]
      refine and_congr_right fun hs_lt => ?_
      rw [hpE]
      have hw_eq : wSafe o p.1.1 = p.1.1.W := funext fun u => by unfold wSafe; rw [if_pos ⟨⟨hpx.2.2.1, hpx.2.2.2.1⟩, hpx.2.2.2.2.1⟩]
      have htm_eq : timeM o p.1.1 = o.time p.1.1 := timeM_eq hR hz hpx.2.1 hpx.1 hpx.2.2.1 hpx.2.2.2.2.1
      have hck_eq : clockM o p.1.1 = openingClock o p.1.1 := funext fun u => by unfold clockM openingClock; simp [hw_eq]
      have hdrv_eq : drvM o p.1.1 = openingChordalDriver o p.1.1 :=
        drvM_eq_openingChordalDriver hR hz hpx.2.1 hpx.1 hpx.2.2.1 hpx.2.2.2.1 hpx.2.2.2.2.1
      have hwpath_eq : (fun u : ℝ => drvM o p.1.1 u.toNNReal) = openingChordalDriver o p.1.1 :=
        wpath_drvM_eq_openingChordalDriver hR hz hpx.2.1 hpx.1 hpx.2.2.1 hpx.2.2.2.1 hpx.2.2.2.2.1
      have hclock_tau : openingClock o p.1.1 (tauCh o sR p.1.1) = (sR : ℝ) := by
        have hw' := hpx.2.2.1.comp continuous_real_toNNReal
        have hT' := (o.time p.1.1).2
        have hε := openingEps_pos hz_pos
        have hεπ := openingEps_lt_pi hz_pos
        have huc : ContinuousOn (openingClock o p.1.1) (Icc 0 (o.time p.1.1 : ℝ)) := fun v hv' =>
          (hasDerivWithinAt_up hw' hε hεπ hT' hv').continuousWithinAt
        have hstop_eq : (stopCap o p.1.1 : ℝ) = openingClock o p.1.1 (o.time p.1.1 : ℝ) := by
          unfold stopCap; rw [hck_eq, htm_eq]; unfold openingClock
          exact Real.coe_toNNReal _ (up_nonneg hw' hε hεπ hz_pos hT')
        set uC : ℝ → ℝ := openingClock o p.1.1
        set TC : ℝ := (o.time p.1.1 : ℝ)
        set sRR : ℝ := (sR : ℝ)
        have hinv := invClock_spec hT' huc up_zero (show sRR ∈ Icc 0 (uC TC) from
          ⟨sR.2, hstop_eq ▸ (NNReal.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 hs_lt)).le⟩)
        have hinv1 : invClock uC TC sRR ∈ Icc 0 TC := hinv.1
        have hinv2 : uC (invClock uC TC sRR) = sRR := hinv.2
        have h1 : (tauCh o sR p.1.1 : ℝ) = invClock uC TC sRR := by
          unfold tauCh; rw [hck_eq, htm_eq, Real.coe_toNNReal _ (le_max_left _ _)]
          exact (by rw [min_eq_right hinv1.2, max_eq_right hinv1.1] : max 0 (min TC (invClock uC TC sRR)) = invClock uC TC sRR)
        change uC (tauCh o sR p.1.1 : ℝ) = sRR
        rw [h1, hinv2]
      have htau_le_x : tauCh o sR p.1.1 ≤ o.time p.1.1 := htm_eq ▸ tauCh_le_timeM o sR p.1.1
      have hfwd_eq : ∀ u : ℝ,
          chordDriver (Ap o.z.im (openingEps o) o.pivot fun s => p.1.1.W s.toNNReal)
            (WinDet.Cp o.z.im (openingEps o) o.pivot fun s => p.1.1.W s.toNNReal)
            (θp (o.a.w + o.pivot) (openingEps o) o.pivot fun s => p.1.1.W s.toNNReal) p.1.1.W
            (up o.z.im (openingEps o) o.pivot fun s => p.1.1.W s.toNNReal) (o.time p.1.1 : ℝ) u =
          drvM o p.1.1 u.toNNReal := fun u => congrFun hwpath_eq.symm u
      rw [image_subset_iff, Set.disjoint_left]
      exact ⟨fun hsub z hzK hzH => ((opening_fwdMap_chart hR hz hpx.2.1 hpx.1 hpx.2.2.1 hpx.2.2.2.2.1 htau_le_x).1 z (hFH hzK)).1
          (hsub hzK) (by
            have hck' : up o.z.im (openingEps o) o.pivot (fun s => p.1.1.W s.toNNReal) (tauCh o sR p.1.1 : ℝ) = ((s : ℝ≥0) : ℝ) := hclock_tau
            rw [hck']
            exact (funext hfwd_eq).symm ▸ hzH),
        fun hdis z hzK => ((opening_fwdMap_chart hR hz hpx.2.1 hpx.1 hpx.2.2.1 hpx.2.2.2.2.1 htau_le_x).1 z (hFH hzK)).2
          (by
            have hck' : up o.z.im (openingEps o) o.pivot (fun s => p.1.1.W s.toNNReal) (tauCh o sR p.1.1 : ℝ) = ((s : ℝ≥0) : ℝ) := hclock_tau
            rw [hck']
            exact (funext hfwd_eq).symm ▸ hdis hzK)⟩
    · -- `IsProjIndepMeasure (ballsOpen F) ((P.restrict (D ∩ Prod.fst ⁻¹' S_Q)).map XP)`!
      have hrs' : (r : ℝ≥0) < sR := NNRat.cast_lt.2 hrs
      have hDn : MeasurableSet[Ito.nullAugmented (killedDrivingFiltration hX) P sR] D :=
        InteractingSLE.Restart.DomainMarkov.usualAugmentation_le_nullAugmented (killedDrivingFiltration hX) hrs' _ hD
      obtain ⟨D_Q, hDQ_m, hDDQ⟩ := hNA_fst sR D hDn
      have hset_eq : (D ∩ Prod.fst ⁻¹' S_Q : Set (DiskPair × Ω₀)) =ᵐ[P] Prod.fst ⁻¹' (D_Q ∩ S_Q) :=
        (hDDQ.inter EventuallyEq.rfl)
      have hmap_eq : (P.restrict (D ∩ Prod.fst ⁻¹' S_Q)).map XP =
          (Q.restrict (D_Q ∩ S_Q)).map (fun x => h' x - T₀) := by
        have hres_pre : (P.restrict (Prod.fst ⁻¹' (D_Q ∩ S_Q))).map Prod.fst = Q.restrict (D_Q ∩ S_Q) := by
          ext E' hE'
          rw [Measure.map_apply measurable_fst hE', Measure.restrict_apply (measurable_fst hE'),
            Measure.restrict_apply hE', ← Set.preimage_inter, ← Measure.map_apply measurable_fst (hE'.inter (𝓕.le sR _ (hDQ_m.inter hSQ_m))),
            hP_fst]
        have hmm := Measure.map_map (μ := P.restrict (Prod.fst ⁻¹' (D_Q ∩ S_Q)))
          ((N25_2.measurable_sub_fld T₀).comp hh'_m) measurable_fst
        rw [Measure.restrict_congr_set hset_eq]
        change Measure.map (((fun T => T - T₀) ∘ h') ∘ Prod.fst) (P.restrict (Prod.fst ⁻¹' (D_Q ∩ S_Q))) = _
        rw [← hmm, hres_pre]; rfl
      rw [hmap_eq]
      have hEQ_aeQ := hEquiv.1.ae_eq hEQ_ae
      refine isProjIndepMeasure_of_projectionTest (P := Q) (G := 𝓕 sR) (h := h') (V := ballsOpen F)
        (𝓕.le sR) hh'_m hharm_mean (hQ_proj (tauCh o sR) hτ_rs)
        ((ballsU_subset_ballsK F).trans hFH) (hDQ_m.inter hSQ_m) ?_
      filter_upwards [hEQ_aeQ] with x hxE hxDS z hzV
      have hzK : z ∈ ballsK F := ballsU_subset_ballsK F hzV
      exact ⟨hFH hzK, (hxE.mp hxDS.2.2) (mem_image_of_mem o.f hzK)⟩
  -- Step 8: Galmarino exit rule `R = openingExitRule o` and announcing sequence `σ k = ruleStop (openingAnnRule o k)`!
  let R := openingExitRule o
  have hRm : Measurable R := measurable_openingExitRule o
  have hRg : StoppedExtendWF.IsHistGalmarino R := isHistGalmarino_openingExitRule o
  let σ : ℕ → DiskPair × Ω₀ → WithTop ℝ≥0 := fun k p =>
    (Aux54.ruleStop (openingAnnRule o k) W VL VR V p : WithTop ℝ≥0)
  have hσ_st : ∀ k, IsStoppingTime (drivingFiltration P hX) (σ k) := fun k =>
    Aux54.isStoppingTime_ruleStop hX (measurable_openingAnnRule o k) (isHistGalmarino_openingAnnRule o k)
      (ae_of_all _ fun p => (continuous_drvM hz_pos p.1.1 |>.comp NNReal.continuous_coe).prodMk
        ((continuous_pi fun i => (N6_1.isForcePath_limg (continuous_drvM hz_pos p.1.1) (o.word.xL i)).1).prodMk
          (continuous_pi fun j => (InteractingSLE.MartChar.isForcePath_rightImg (continuous_drvM hz_pos p.1.1) (o.word.xR j)).1))
        |>.continuousOn)
  -- Clean everywhere-monotone announcing sequence: `σ' k p := ⨆ j ∈ Finset.range (k + 1), σ j p`!
  let σ' : ℕ → DiskPair × Ω₀ → WithTop ℝ≥0 := fun k p =>
    (Finset.range (k + 1)).sup (fun j => σ j p)
  have hσ'_st : ∀ k, IsStoppingTime (drivingFiltration P hX) (σ' k) := fun k => by
    induction k with
    | zero => simpa [σ'] using hσ_st 0
    | succ k ih =>
      have heq : σ' (k + 1) = fun p => max (σ' k p) (σ (k + 1) p) := funext fun p => by
        simp only [σ', Finset.range_add_one, Finset.sup_insert, max_comm]
      rw [heq]; exact ih.max (hσ_st (k + 1))
  have hσ'_mono : ∀ p, Monotone fun k => σ' k p := fun p k₁ k₂ hk =>
    Finset.sup_mono (Finset.range_mono (Nat.add_le_add_right hk 1))
  have hRule_ae : ∀ᵐ p ∂P,
      0 < V p ∧
      V p = R (LawUnique.killedHistory W VL VR V p) ∧
      (∀ k, (σ' k p : ℝ≥0∞) < V p) ∧
      Tendsto (fun k => (σ' k p : ℝ≥0∞)) atTop (𝓝 (V p)) := by
    filter_upwards [hPath_P] with p hpx
    obtain ⟨hS_pos, hgen, hlt_R, heq_R⟩ :=
      isGeneratingTrace_openingChordalTrace hv hpx.2.1 hpx.1 hpx.2.2.1 hpx.2.2.2.1 hpx.2.2.2.2.1
    let g := openingChordalTrace o p.1.1
    let S := stopCap o p.1.1
    have hcont_st : ContinuousOn (fun t => (W t p, fun i => VL i t p, fun j => VR j t p)) {t | (t : ℝ≥0∞) < V p} :=
      ((continuous_drvM hz_pos p.1.1 |>.comp NNReal.continuous_coe).prodMk
        ((continuous_pi fun i => (N6_1.isForcePath_limg (continuous_drvM hz_pos p.1.1) (o.word.xL i)).1).prodMk
          (continuous_pi fun j => (InteractingSLE.MartChar.isForcePath_rightImg (continuous_drvM hz_pos p.1.1) (o.word.xR j)).1))).continuousOn
    have htr_hist : ∀ q' : ℕ × ℕ, (LawUnique.dyadicTime q' : ℝ≥0∞) < S →
        histTrace 0 (LawUnique.killedHistory W VL VR V p) (LawUnique.dyadicTime q') = g (LawUnique.dyadicTime q') := by
      intro q' hq'
      have h1 := histTrace_killedHistory (y := 0) hcont_st (drvM_zero hz_pos p.1.1)
        (by simpa using hgen) hq'
      simpa using h1
    have hR_eq : R (LawUnique.killedHistory W VL VR V p) = S :=
      hitRule_eq_of_hit (isClosed_le continuous_const continuous_norm) hS_pos rfl
        (hgen.2.1.mono fun s hs => ENNReal.coe_le_coe.2 hs)
        (fun s hs => not_le.2 (hlt_R s hs)) heq_R.ge htr_hist
    -- For each `k : ℕ`, let `t_k` be the first hit of `{‖z‖ ≥ r_k}` on `[0, S]`!
    have hk_hit : ∀ k : ℕ, ∃ t : ℝ≥0, 0 < t ∧ t < S ∧
        ‖g t‖ = o.R * ((k : ℝ) + 1) / ((k : ℝ) + 2) ∧
        (∀ u < t, ‖g u‖ < o.R * ((k : ℝ) + 1) / ((k : ℝ) + 2)) ∧
        σ k p = (t : WithTop ℝ≥0) := by
      intro k
      let r_k : ℝ := o.R * ((k : ℝ) + 1) / ((k : ℝ) + 2)
      have hrk_pos : 0 < r_k := by dsimp only [r_k]; positivity
      have hrk_lt : r_k < o.R := by
        dsimp only [r_k]; rw [div_lt_iff₀ (by positivity)]; nlinarith
      let Hit : Set ℝ≥0 := {u ∈ Icc 0 S | r_k ≤ ‖g u‖}
      have hg_cont_Icc : ContinuousOn g (Icc 0 S) := hgen.2.1.mono fun u hu => ENNReal.coe_le_coe.2 hu.2
      have hHit_cl : IsClosed Hit := hg_cont_Icc.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      have hHit_ne : Hit.Nonempty := ⟨S, ⟨bot_le, le_rfl⟩, hrk_lt.le.trans heq_R.ge⟩
      let t_k := sInf Hit
      have htk_mem : t_k ∈ Hit := hHit_cl.csInf_mem hHit_ne (OrderBot.bddBelow _)
      have htk_pos : 0 < t_k := by
        by_contra h0; push_neg at h0
        have h0' : t_k = 0 := le_antisymm h0 (bot_le)
        have h1 := htk_mem.2; rw [h0', show g 0 = 0 from hgen.1, norm_zero] at h1; linarith
      have htk_lt : t_k < S := by
        refine lt_of_le_of_ne htk_mem.1.2 fun hEq => ?_
        -- Since `‖g S‖ = o.R > r_k` and `g` is continuous at `S` on `[0, S]`, `‖g u‖ > r_k` for `u` slightly `< S`!
        have hev := ((hg_cont_Icc S ⟨bot_le, le_rfl⟩).norm.tendsto.eventually
          (Ioi_mem_nhds (heq_R.symm ▸ hrk_lt)))
        obtain ⟨u, huIcc, hu_lt, hu_gt⟩ : ∃ u ∈ Icc 0 S, u < S ∧ r_k < ‖g u‖ := by
          haveI : (𝓝[Iio S] S).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hS_pos⟩
          have hsub : 𝓝[Iio S] S ≤ 𝓝[Icc 0 S] S := le_inf nhdsWithin_le_nhds (le_principal_iff.2
            (mem_of_superset (Ioo_mem_nhdsLT hS_pos) fun x hx => ⟨hx.1.le, hx.2.le⟩))
          obtain ⟨u, hu1, hu2⟩ := ((Filter.eventually_of_mem self_mem_nhdsWithin fun _ hx => hx).and (hev.filter_mono hsub)).exists
          have hu0 : 0 ≤ u := bot_le
          exact ⟨u, ⟨hu0, hu1.le⟩, hu1, hu2⟩
        have hle : t_k ≤ u := csInf_le (OrderBot.bddBelow Hit) ⟨huIcc, hu_gt.le⟩
        rw [hEq] at hle; exact not_lt_of_ge hle hu_lt
      have hbefore : ∀ u < t_k, ‖g u‖ < r_k := fun u hu => by
        by_contra hge; push_neg at hge
        exact not_lt_of_ge (csInf_le (OrderBot.bddBelow Hit) ⟨⟨bot_le, hu.le.trans htk_mem.1.2⟩, hge⟩) hu
      have htk_eq_rk : ‖g t_k‖ = r_k := by
        refine le_antisymm ?_ htk_mem.2
        have hlim : Tendsto (fun u => ‖g u‖) (𝓝[<] t_k) (𝓝 ‖g t_k‖) :=
          ((hg_cont_Icc t_k htk_mem.1).norm.tendsto.mono_left (le_inf nhdsWithin_le_nhds
            (le_principal_iff.2 (mem_of_superset (Ioo_mem_nhdsLT htk_pos) fun x hx =>
              ⟨hx.1.le, hx.2.le.trans htk_mem.1.2⟩))))
        haveI : (𝓝[<] t_k).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, htk_pos⟩
        exact le_of_tendsto hlim (mem_of_superset (Ioo_mem_nhdsLT htk_pos) fun x hx => (hbefore x hx.2).le)
      -- Compute `openingAnnRule o k (killedHistory W VL VR V p) = t_k`!
      have hrule_tk : openingAnnRule o k (LawUnique.killedHistory W VL VR V p) = t_k := by
        have h0 : hitGap (histTrace 0) {z : ℂ | r_k ≤ ‖z‖} (LawUnique.killedHistory W VL VR V p) t_k = 0 :=
          hitGap_eq_zero htk_pos (ENNReal.coe_le_coe.2 htk_lt.le)
            ((hg_cont_Icc t_k htk_mem.1).mono fun u hu => ⟨bot_le, hu.le.trans htk_mem.1.2⟩)
            htk_mem.2 (fun q' hq' => htr_hist q' (hq'.trans (ENNReal.coe_lt_coe.2 htk_lt)))
        have hhs' : hitStart (histTrace 0) {z : ℂ | r_k ≤ ‖z‖} (LawUnique.killedHistory W VL VR V p) = t_k := by
          refine le_antisymm (hitStart_le (ENNReal.coe_le_coe.2 htk_lt.le) h0) (le_hitStart fun t _ ht0 => ?_)
          by_contra hlt; push_neg at hlt
          have htop : t ≠ ⊤ := ne_top_of_lt hlt
          have ht' : t.toNNReal < t_k := by rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal htop]; exact hlt
          have hpos := pos_hitGap (ψ := histTrace 0) (isClosed_le continuous_const continuous_norm)
            (hg_cont_Icc.mono fun u hu => ⟨bot_le, hu.trans ht'.le |>.trans htk_mem.1.2⟩)
            (fun u hu => not_le.2 (hbefore u (hu.trans_lt ht')))
            (fun q' hq' _ => htr_hist q' (ENNReal.coe_lt_coe.2 (hq'.trans_lt ht' |>.trans htk_lt)))
            (ENNReal.coe_toNNReal htop).ge
          exact hpos.ne' ht0
        unfold openingAnnRule hitRule
        rw [if_pos ⟨by rw [hhs']; exact ENNReal.coe_lt_top, by rw [hhs']; exact h0⟩, hhs']
      have hσk : σ k p = (t_k : WithTop ℝ≥0) := by
        dsimp only [σ, Aux54.ruleStop]
        rw [hrule_tk, min_eq_left (ENNReal.coe_le_coe.2 htk_lt.le)]
        rfl
      exact ⟨t_k, htk_pos, htk_lt, htk_eq_rk, hbefore, hσk⟩
    choose tk htk_pos htk_lt htk_norm htk_bef hσk using hk_hit
    have hσ'_eq : ∀ k, σ' k p = (tk k : WithTop ℝ≥0) := fun k => by
      have htk_mono : ∀ j ≤ k, tk j ≤ tk k := fun j hjk => by
        by_contra hgt; push_neg at hgt
        have h1 := htk_bef j (tk k) hgt
        have h2 : o.R * ((j : ℝ) + 1) / ((j : ℝ) + 2) ≤ o.R * ((k : ℝ) + 1) / ((k : ℝ) + 2) := by
          have : ((j : ℝ) + 1) / ((j : ℝ) + 2) ≤ ((k : ℝ) + 1) / ((k : ℝ) + 2) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have : (j : ℝ) ≤ k := Nat.cast_le.2 hjk; nlinarith
          have := mul_le_mul_of_nonneg_left this hR.le; simpa [mul_div_assoc] using this
        linarith [htk_norm k]
      dsimp only [σ']
      refine le_antisymm (Finset.sup_le fun j hj => ?_)
        ((hσk k).symm.le.trans (Finset.le_sup (f := fun j => σ j p) (Finset.mem_range.2 (Nat.lt_succ_self k))))
      · rw [hσk j]; exact WithTop.coe_le_coe.2 (htk_mono j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)))
    have htk_mono_all : Monotone tk := fun j k hjk => by
      have h1 := hσ'_mono p hjk; dsimp only at h1; rw [hσ'_eq j, hσ'_eq k, WithTop.coe_le_coe] at h1; exact h1
    have htk_lim : Tendsto (fun k => (tk k : ℝ≥0∞)) atTop (𝓝 (S : ℝ≥0∞)) := by
      let t_inf : ℝ≥0 := ⨆ k, tk k
      have hbdd : BddAbove (range tk) := ⟨S, by rintro _ ⟨k, rfl⟩; exact (htk_lt k).le⟩
      have hle_S : t_inf ≤ S := ciSup_le fun k => (htk_lt k).le
      have hlim_nn : Tendsto tk atTop (𝓝 t_inf) := tendsto_atTop_ciSup htk_mono_all hbdd
      have htinf_eq : t_inf = S := by
        refine le_antisymm hle_S ?_
        by_contra hlt; push_neg at hlt
        have hg_cont_Icc : ContinuousOn g (Icc 0 S) := hgen.2.1.mono fun u hu => ENNReal.coe_le_coe.2 hu.2
        have hnorm_lim : Tendsto (fun k => ‖g (tk k)‖) atTop (𝓝 ‖g t_inf‖) :=
          ((hg_cont_Icc t_inf ⟨bot_le, hle_S⟩).norm.tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim_nn
              (Eventually.of_forall fun k => ⟨bot_le, (htk_lt k).le⟩)))
        have hrk_lim : Tendsto (fun k : ℕ => o.R * ((k : ℝ) + 1) / ((k : ℝ) + 2)) atTop (𝓝 o.R) := by
          have h1 : ∀ k : ℕ, o.R * ((k : ℝ) + 1) / ((k : ℝ) + 2) = o.R * (1 - 1 / ((k : ℝ) + 2)) := fun k => by
            field_simp; ring
          simp_rw [h1]
          have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa using (tendsto_const_nhds (x := (1 : ℝ)).sub h0).const_mul o.R
        have hEq_R' : ‖g t_inf‖ = o.R := tendsto_nhds_unique hnorm_lim (hrk_lim.congr fun k => (htk_norm k).symm)
        linarith [hlt_R t_inf hlt]
      rw [← htinf_eq]
      exact ENNReal.continuous_coe.continuousAt.tendsto.comp hlim_nn
    refine ⟨ENNReal.coe_pos.2 hS_pos, hR_eq.symm, fun k => by rw [hσ'_eq k]; exact ENNReal.coe_lt_coe.2 (htk_lt k),
      htk_lim.congr fun k => by rw [hσ'_eq k]; rfl⟩
  -- Step 9: Assemble `StoppedExtend.IsStoppedHullCoupling` via `StoppedK2`!
  have hForceReg_V : ∀ p : DiskPair × Ω₀, Aux79.IsForceReg W VL VR V p := fun p =>
    ⟨(hForceReg_all p).1, (hForceReg_all p).2.1.mono fun _ _ => ENNReal.coe_lt_top,
     fun i => ((hForceReg_all p).2.2.1 i).mono fun _ _ => ENNReal.coe_lt_top,
     fun j => ((hForceReg_all p).2.2.2.1 j).mono fun _ _ => ENNReal.coe_lt_top,
     fun s _ => (hForceReg_all p).2.2.2.2 s ENNReal.coe_lt_top⟩
  have hCouplingCharFun : MartMeans.IsCouplingCharFun q o.word.ρL o.word.ρR P (drivingFiltration P hX) W VL VR V hP :=
    isCouplingCharFun_of_dyadic_reg hX hP (fun ψ => (measurable_distOn_apply ψ).comp hhP_m)
      hDyadic (ae_of_all _ hForceReg_V)
  have hSC : StoppedExtend.IsStoppedHullCoupling q o.word.xL o.word.xR o.word.ρL o.word.ρR P 𝓖 W VL VR B V hP := by
    refine ⟨hEv, ae_of_all _ fun p _ _ =>
      ((continuous_drvM hz_pos p.1.1 |>.comp NNReal.continuous_coe).prodMk
        ((continuous_pi fun i => (N6_1.isForcePath_limg (continuous_drvM hz_pos p.1.1) (o.word.xL i)).1).prodMk
          (continuous_pi fun j => (InteractingSLE.MartChar.isForcePath_rightImg (continuous_drvM hz_pos p.1.1) (o.word.xR j)).1))).continuousOn,
      hhP_m, hZBGFF_proc, hX, fun τ hτ hτV => ⟨?_, fun u hu φ => ?_⟩⟩
    · -- Locality of `fwdHull W τ` w.r.t. `hP = XP + T₀`:
      have hWa_top : AdaptedBefore (killedDrivingFiltration hX) (fun _ => ⊤) W := by
        intro s A hA
        have hW_meas : Measurable[killedDrivingFiltration hX s] (W s) := by
          let Ys := LawUnique.killedHistory W VL VR fun p => min (s : ℝ≥0∞) (V p)
          have hYs_m : Measurable[killedDrivingFiltration hX s] Ys :=
            Aux54.measurable_killedHistory_min hX s
          let evalHist : LawUnique.HistorySpace o.word.left.length o.word.right.length → ℝ := fun γ =>
            limUnder atTop fun n => (γ.2 (n, StageLaw.dIdx n γ.1.toNNReal)).1
          have hEq_Ws : W s = fun p => evalHist (Ys p) := by
            funext p
            have h1 : (Ys p).1 = min (s : ℝ≥0∞) (V p) := rfl
            have h2 : (Ys p).1.toNNReal = min s (stopCap o p.1.1) := by
              rw [h1, show V p = (stopCap o p.1.1 : ℝ≥0∞) from rfl, ← ENNReal.coe_min, ENNReal.toNNReal_coe]
            have hfrz : W s p = W (min s (stopCap o p.1.1)) p := by
              rcases le_total s (stopCap o p.1.1) with hle | hle
              · rw [min_eq_left hle]
              · rw [min_eq_right hle]; exact drvM_frozen hz_pos p.1.1 (NNReal.coe_le_coe.2 hle)
            rw [hfrz]
            dsimp only [evalHist]; rw [h2]
            rcases eq_or_lt_of_le (bot_le : 0 ≤ min s (stopCap o p.1.1)) with h0 | hpos
            · rw [← h0]; change drvM o p.1.1 (0 : ℝ) = _
              rw [drvM_zero hz_pos]
              have he0 : (fun n => ((Ys p).2 (n, StageLaw.dIdx n 0)).1) = fun _ => 0 := funext fun n => by
                have hlt : ¬ (LawUnique.dyadicTime (n, StageLaw.dIdx n 0) : ℝ≥0∞) < min (s : ℝ≥0∞) (V p) := by
                  rw [show min (s : ℝ≥0∞) (V p) = ((min s (stopCap o p.1.1) : ℝ≥0) : ℝ≥0∞) by simp [V, ENNReal.coe_min], ← h0]
                  exact ENNReal.not_lt_zero
                dsimp only [Ys, LawUnique.killedHistory]
                rw [if_neg hlt]
                rfl
              change 0 = limUnder atTop fun n => ((Ys p).2 (n, StageLaw.dIdx n 0)).1
              rw [he0, tendsto_const_nhds.limUnder_eq]
            · have hlim_W : Tendsto (fun n => ((Ys p).2 (n, StageLaw.dIdx n (min s (stopCap o p.1.1)))).1)
                  atTop (𝓝 (W (min s (stopCap o p.1.1)) p)) := by
                have hcW : Continuous (fun t : ℝ≥0 => W t p) := (continuous_drvM hz_pos p.1.1).comp NNReal.continuous_coe
                refine ((hcW.tendsto _).comp ((StageLaw.tendsto_dB hpos).mono_right nhdsWithin_le_nhds)).congr fun n => ?_
                have hdt_eq : LawUnique.dyadicTime (n, StageLaw.dIdx n (min s (stopCap o p.1.1))) =
                    StageLaw.dB n (min s (stopCap o p.1.1)) := rfl
                have hlt : (LawUnique.dyadicTime (n, StageLaw.dIdx n (min s (stopCap o p.1.1))) : ℝ≥0∞) < min (s : ℝ≥0∞) (V p) := by
                  rw [show min (s : ℝ≥0∞) (V p) = ((min s (stopCap o p.1.1) : ℝ≥0) : ℝ≥0∞) by simp [V, ENNReal.coe_min], hdt_eq]
                  exact ENNReal.coe_lt_coe.2 (StageLaw.dB_lt hpos n)
                dsimp only [Ys, LawUnique.killedHistory, Function.comp_def]
                rw [if_pos hlt, hdt_eq]
              rw [hlim_W.limUnder_eq]
          rw [hEq_Ws]
          have hm_eval : Measurable evalHist := by
            refine (StronglyMeasurable.limUnder fun n => Measurable.stronglyMeasurable ?_).measurable
            have hG : Measurable fun q : ((ℕ × ℕ → LawUnique.DrivingValue o.word.left.length o.word.right.length) × ℕ) => (q.1 (n, q.2)).1 :=
              measurable_from_prod_countable_left fun k => measurable_fst.comp (measurable_pi_apply (n, k))
            exact hG.comp (measurable_snd.prodMk ((StageLaw.measurable_dIdx n).comp
              (ENNReal.measurable_toNNReal.comp measurable_fst)))
          exact hm_eval.comp hYs_m
        have heq_s : {p : DiskPair × Ω₀ | (s : ℝ≥0∞) < ⊤ ∧ W s p ∈ A} = (W s) ⁻¹' A := by
          ext p; simp [ENNReal.coe_lt_top]
        rw [heq_s]; exact hW_meas hA
      have hloc_XP := isLocalSet_hull_le_stop hX hXP_gff hRatMem
        (ae_of_all _ fun p => ⟨(hForceReg_all p).2.1.mono fun _ _ => ENNReal.coe_lt_top, drvM_zero hz_pos p.1.1⟩)
        (hRule_ae.mono fun _ h => h.1) hWa_top
        (ae_of_all _ fun p => ⟨(hForceReg_all p).2.1, drvM_zero hz_pos p.1.1⟩)
        hσ'_st hσ'_mono (hRule_ae.mono fun _ h => h.2.2.1) (hRule_ae.mono fun _ h => h.2.2.2) hτ hτV
      have hloc_hP := Coupling.IsLocalSet.add_dist hloc_XP (show IsHarmonicDistOn T₀ QuantumZipper.H from hharm_mean)
      have he : (fun p => XP p + T₀) = hP := funext fun p => sub_add_cancel _ _
      rwa [he] at hloc_hP
    · -- Conditional-law clause at `τ ≤ V`:
      exact condExp_cexp_eq_of_le_stop hX (fun ψ => (measurable_distOn_apply ψ).comp hhP_m)
        hCouplingCharFun (ae_of_all _ hForceReg_all) hσ'_st hσ'_mono
        (hRule_ae.mono fun _ h => h.2.2.1) (hRule_ae.mono fun _ h => h.2.2.2) hτ hτV u hu φ
  -- Step 10: Extend `hSC` to a FULL `IsOptionalHullCoupling` via `Aux54.stoppedHullExtendRStatement hq`!
  have hRegStop : Aux54.IsRegularStop o.word.ρL o.word.ρR P W VL VR V :=
    Aux54.isRegularStop_of_frozen hSC (ae_of_all _ fun p T' hT' t ht => by
      have hT'_eq : T' = stopCap o p.1.1 := ENNReal.coe_injective hT'
      rw [hT'_eq] at ht ⊢
      exact drvM_frozen hz_pos p.1.1 (NNReal.coe_le_coe.2 ht))
  obtain ⟨Cext, mCext, Kext, hKext, 𝓕', W', VL', VR', B', ζ', hC', hAgree⟩ :=
    Aux54.stoppedHullExtendRStatement hq o.word.xL o.word.xR o.word.ρL o.word.ρR hord
      R hRm hRg P 𝓖 W VL VR B V hP hSC (hRule_ae.mono fun _ h => h.2.1) hRegStop
  letI : MeasurableSpace Cext := mCext
  haveI : IsMarkovKernel Kext := hKext
  let E : Measure ((DiskPair × Ω₀) × Cext) := P ⊗ₘ Kext
  have hE_fst : E.map Prod.fst = P := Measure.fst_compProd P Kext
  -- Step 11: Build the completed coupling `(X', h')` on `E` (as in `N2_3Couple.exists_isCoupledLaw`)
  -- and apply `N2_3.isCoupledLaw_unique` to identify `E.map (X', h') = coupled q o.word`!
  have hE_ev := hC'.1
  let D' : (DiskPair × Ω₀) × Cext → Drive := StageLaw.driveOf o.word W' VL' VR' ζ'
  have hD'_m : Measurable D' := StageLaw.measurable_driveOf hE_ev.2.1 hE_ev.2.2.1 hE_ev.2.2.2.1
  obtain ⟨hEv', hfrz'⟩ := StageLaw.evolves_driveOf hq hE_ev
  have hgood' : ∀ᵐ p ∂E, StageLaw.Good q o.word (fun t => B' t p) (ζ' p) (fun t => W' t p)
      (fun i t => VL' i t p) (fun j t => VR' j t p) := by
    filter_upwards [hE_ev.2.2.2.2, InteractingSLE.IsIntegratedSLEEvolution.ae_tendsto_threshold hE_ev hq]
      with p hp hl
    exact StageLaw.mkDrive_good hp fun x hx hT => by
      obtain ⟨a, b', c, hh, -⟩ := hl x hx hT
      exact ⟨a, b', c, hh⟩
  let X' : (DiskPair × Ω₀) × Cext → Stage := fun p => { toDrive := D' p, η := StageLaw.ctrace (D' p) }
  have hη'_m : Measurable fun p => (X' p).η :=
    N2_3.measurable_ctrace_comp (measurable_pi_iff.2 fun t => (N2_3.measurable_drive_W_at t).comp hD'_m)
      (N2_3.measurable_drive_life.comp hD'_m)
  have hX'_m : Measurable X' := by
    refine StageLaw.measurable_of_comap ?_
    simp only [Function.comp_def]
    refine hD'_m.prodMk (hη'_m.prodMk ?_)
    convert measurable_const (a := true) using 1
    funext p
    exact decide_eq_true (StageLaw.continuous_creg _)
  have hE'' : IsIntegratedSLEEvolution q o.word.xL o.word.xR o.word.ρL o.word.ρR E (InteractingSLE.usualAugmentation 𝓕' E)
      (fun t p => (X' p).W t) (fun i t p => (X' p).toDrive.left o.word i t)
      (fun j t p => (X' p).toDrive.right o.word j t) B' (fun p => (X' p).life) := hEv'.2
  have hX'' := N2_3.isMeasurableKilledDriving_of (w := o.word) hD'_m
  have hC'' : IsOptionalHullCoupling q o.word.xL o.word.xR o.word.ρL o.word.ρR E (InteractingSLE.usualAugmentation 𝓕' E)
      (fun t p => (X' p).W t) (fun i t p => (X' p).toDrive.left o.word i t)
      (fun j t p => (X' p).toDrive.right o.word j t) B' (fun p => (X' p).life) (fun p => h' p.1.1) := by
    refine N2_3.isOptionalHullCoupling_congr hC' hE'' hX'' ?_
    filter_upwards [hgood'] with p hp
    exact ⟨rfl, fun t ht => hp.2.2 t ht⟩
  have hgen' : ∀ᵐ p ∂E, (X' p).generated := by
    have h13 := InteractingSLE.IsIntegratedSLEEvolution.ae_exists_isGeneratingTrace
      (hE := hE'') hq hord
    filter_upwards [h13, hfrz', hE''.2.2.2.2] with p h1 h2 h3
    obtain ⟨-, η₀, hη, hinf⟩ := h1
    exact StageLaw.generated_ctrace hη h2.1 h3.1 hinf
  have hCompleted : CompletedCoupling q o.word E X' (fun p => h' p.1.1) :=
    ⟨hX'_m, ⟨InteractingSLE.usualAugmentation 𝓕' E, B', inferInstance, hC'', hgen'.mono fun _ h => h.1⟩,
      by filter_upwards [hfrz', hgen'] with p h1 h2; exact ⟨h1, h2⟩⟩
  have hE_coupled : E.map (fun p => (X' p, h' p.1.1)) = coupled q o.word := by
    have hLaw1 : IsCoupledLaw q o.word (E.map (fun p => (X' p, h' p.1.1))) :=
      ⟨⟨(DiskPair × Ω₀) × Cext, inferInstance, E⟩, X', fun p => h' p.1.1, hCompleted,
        (hX'_m.prodMk (hh'_m.comp (measurable_fst.comp measurable_fst))).aemeasurable, rfl⟩
    exact N2_3.isCoupledLaw_unique hq hord hLaw1 (N4_1.coupled_spec hq hord)
  -- Step 12: Show `E`-a.e. `(X' p).path.through (outerCircle o.R) = o.cut p.1.1.1`!
  have hE_path : ∀ᵐ p ∂E,
      p.1.1.1.life = ⊤ ∧ p.1.1.1.valid ∧ Continuous p.1.1.1.W ∧ (∀ i, Continuous (p.1.1.1.V i)) ∧
      p.1.1.1.W 0 = o.a.w := by
    have h1 := ae_of_ae_map measurable_fst.aemeasurable (hE_fst.symm ▸ hPath_P)
    exact h1.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  have hE_cut_eq : ∀ᵐ p ∂E, (X' p).path.through (outerCircle o.R) = o.cut p.1.1.1 := by
    filter_upwards [hgood', hAgree, hE_path, hgen', hfrz'] with p hgp hag hpx hgen_a hfrz_a
    let a := X' p
    obtain ⟨hS_pos, hgen_tr, hlt_R, heq_R⟩ :=
      isGeneratingTrace_openingChordalTrace hv hpx.2.1 hpx.1 hpx.2.2.1 hpx.2.2.2.1 hpx.2.2.2.2
    let S := stopCap o p.1.1.1
    have hlife_eq : a.life = ζ' p := rfl
    have hS_le_life : (S : ℝ≥0∞) ≤ a.life := hlife_eq ▸ hag.1
    have hW_lt : ∀ t : ℝ≥0, t < S → a.W t = drvM o p.1.1.1 t := fun t ht => by
      have ht_life : (t : ℝ≥0∞) < ζ' p := (ENNReal.coe_lt_coe.2 ht).trans_le hag.1
      exact ((hgp.2.2 t ht_life).1).trans (hag.2 t (ENNReal.coe_le_coe.2 ht.le) ht_life).1
    have hη_eq : ∀ t ≤ S, a.η t = openingChordalTrace o p.1.1.1 t := by
      have hη_lt : ∀ t < S, a.η t = openingChordalTrace o p.1.1.1 t := fun t ht => by
        have ht_life : (t : ℝ≥0∞) < a.life := (ENNReal.coe_lt_coe.2 ht).trans_le hS_le_life
        have h1 := InteractingSLE.LP.traceAt_eq_of_isGeneratingTrace hgen_a.1
          hfrz_a.1.continuousOn (by rw [hW_lt 0 hS_pos]; exact drvM_zero hz_pos p.1.1.1) ht_life
        have h2 := InteractingSLE.LP.traceAt_eq_of_isGeneratingTrace hgen_tr
          ((continuous_drvM hz_pos p.1.1.1).comp NNReal.continuous_coe).continuousOn
          (drvM_zero hz_pos p.1.1.1) (ENNReal.coe_lt_coe.2 ht)
        have h3 : InteractingSLE.LP.traceAt t a.W = InteractingSLE.LP.traceAt t (fun u => drvM o p.1.1.1 u) :=
          InteractingSLE.LP.traceAt_congr fun r hr => hW_lt r (hr.trans_lt ht)
        rw [← h1, h3, h2]
      intro t ht
      rcases ht.eq_or_lt with rfl | hlt
      · have hcont_a : Continuous a.η := StageLaw.continuous_creg _
        haveI : (𝓝[{x : ℝ≥0 | x < S}] S).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hS_pos⟩
        have hcont_g : ContinuousWithinAt (openingChordalTrace o p.1.1.1) (Iio S) S :=
          (hgen_tr.2.1 S (show (S : ℝ≥0∞) ≤ (stopCap o p.1.1.1 : ℝ≥0∞) from le_rfl)).mono fun u hu => ENNReal.coe_le_coe.2 hu.le
        exact tendsto_nhds_unique ((hcont_a.tendsto S).mono_left nhdsWithin_le_nhds)
          (hcont_g.tendsto.congr' (Eventually.mono self_mem_nhdsWithin fun u hu => (hη_lt u hu).symm))
      · exact hη_lt t hlt
    have hthr : a.path.through (outerCircle o.R) = a.segment S := by
      refine through_eq_segment_local (PathMeasurable.good_of_generated hgen_a) ?_ ?_
      · intro hmem
        obtain ⟨z, hzB, hEq⟩ := hmem
        rw [hη_eq S le_rfl] at hEq
        have := OnePoint.coe_injective hEq; rw [this, mem_ball_zero_iff, heq_R] at hzB; exact lt_irrefl _ hzB
      · intro r hr hmem; rw [hη_eq r hr.le] at hmem
        exact hmem ⟨openingChordalTrace o p.1.1.1 r, mem_ball_zero_iff.2 (hlt_R r hr), rfl⟩
    rw [hthr]
    have hwc : Continuous (fun s : ℝ => p.1.1.1.W s.toNNReal) := hpx.2.2.1.comp continuous_real_toNNReal
    have hT_nn := (o.time p.1.1.1).2
    have hε := openingEps_pos hz_pos
    have hεπ := openingEps_lt_pi hz_pos
    have hw_eq : wSafe o p.1.1.1 = p.1.1.1.W := funext fun u => by unfold wSafe; rw [if_pos ⟨⟨hpx.2.2.1, hpx.2.2.2.1⟩, hpx.2.2.2.2⟩]
    have htm_eq : timeM o p.1.1.1 = o.time p.1.1.1 := timeM_eq hR hz hpx.2.1 hpx.1 hpx.2.2.1 hpx.2.2.2.2
    have hck_eq : clockM o p.1.1.1 = openingClock o p.1.1.1 := funext fun u => by unfold clockM openingClock; simp [hw_eq]
    have hstop_eq : (S : ℝ) = openingClock o p.1.1.1 (o.time p.1.1.1 : ℝ) := by
      unfold S stopCap; rw [hck_eq, htm_eq]; unfold openingClock
      exact Real.coe_toNNReal _ (up_nonneg hwc hε hεπ hz_pos hT_nn)
    have huc : ContinuousOn (openingClock o p.1.1.1) (Icc 0 (o.time p.1.1.1 : ℝ)) := fun v hv' =>
      (hasDerivWithinAt_up hwc hε hεπ hT_nn hv').continuousWithinAt
    have hum : StrictMonoOn (openingClock o p.1.1.1) (Icc 0 (o.time p.1.1.1 : ℝ)) :=
      (up_strictMonoOn (A0 := o.z.im) (y0 := o.pivot) hwc hε hεπ hz_pos).mono Icc_subset_Ici_self
    let s_clk : ℝ≥0 → ℝ≥0 := fun t => (openingClock o p.1.1.1 t).toNNReal
    let τ_u : unitInterval → ℝ≥0 := fun u => o.time p.1.1.1 * (u : ℝ).toNNReal
    have hτ_le : ∀ u : unitInterval, τ_u u ≤ o.time p.1.1.1 := fun u =>
      mul_le_of_le_one_right (bot_le) (Real.toNNReal_le_iff_le_coe.2 (by simpa using u.2.2))
    have hclk_coe : ∀ t : ℝ≥0, ((openingClock o p.1.1.1 (t : ℝ)).toNNReal : ℝ) = openingClock o p.1.1.1 (t : ℝ) :=
      fun t => Real.coe_toNNReal _ (up_nonneg hwc hε hεπ hz_pos t.2)
    let ψ_rep : unitInterval → unitInterval := fun u =>
      ⟨(s_clk (τ_u u) : ℝ) / (S : ℝ), div_nonneg (s_clk _).2 S.2,
        (div_le_one (NNReal.coe_pos.2 hS_pos)).2 (by
          dsimp only [s_clk]; rw [hclk_coe (τ_u u), hstop_eq]
          exact hum.monotoneOn ⟨(τ_u u).2, NNReal.coe_le_coe.2 (hτ_le u)⟩ (right_mem_Icc.2 hT_nn) (NNReal.coe_le_coe.2 (hτ_le u)))⟩
    have hψ_cont : Continuous ψ_rep := Continuous.subtype_mk
      ((NNReal.continuous_coe.comp (continuous_real_toNNReal.comp (huc.comp_continuous
        (NNReal.continuous_coe.comp (continuous_const.mul (continuous_real_toNNReal.comp continuous_subtype_val)))
        fun u => ⟨(τ_u u).2, NNReal.coe_le_coe.2 (hτ_le u)⟩))).div_const _) _
    have hψ_mono : Monotone ψ_rep := fun u v huv =>
      div_le_div_of_nonneg_right (by
        dsimp only [s_clk]; rw [hclk_coe (τ_u u), hclk_coe (τ_u v)]
        exact hum.monotoneOn ⟨(τ_u u).2, NNReal.coe_le_coe.2 (hτ_le u)⟩
          ⟨(τ_u v).2, NNReal.coe_le_coe.2 (hτ_le v)⟩
          (NNReal.coe_le_coe.2 (mul_le_mul_of_nonneg_left (Real.toNNReal_mono huv) (bot_le)))) S.2
    have hψ0 : ψ_rep 0 = 0 := Subtype.ext (by
      show ((openingClock o p.1.1.1 (↑(o.time p.1.1.1 * (0 : ℝ).toNNReal))).toNNReal : ℝ) / (S : ℝ) = 0
      simp [openingClock, up_zero])
    have hψ1 : ψ_rep 1 = 1 := Subtype.ext (by
      change ((openingClock o p.1.1.1 (↑(o.time p.1.1.1 * (1 : ℝ).toNNReal))).toNNReal : ℝ) / (S : ℝ) = 1
      simp only [Real.toNNReal_one, mul_one]; rw [hclk_coe (o.time p.1.1.1), hstop_eq]
      exact div_self (hstop_eq ▸ (NNReal.coe_pos.2 hS_pos).ne'))
    have hseg_raw : a.segment S = Curve.ofRaw (segRawLocal a (StageLaw.continuous_creg _) S) :=
      N1_2.ofFun_eq_ofRaw fun _ => rfl
    let q_cut : RawCurve := ⟨fun u => pt (a.η ((S : ℝ) * (ψ_rep u : ℝ)).toNNReal),
      (segRawLocal a (StageLaw.continuous_creg _) S).continuous.comp hψ_cont⟩
    have hcut_eq : o.cut p.1.1.1 = Curve.ofRaw q_cut := by
      unfold Opening.cut
      refine N1_2.ofFun_eq_ofRaw fun u => ?_
      change pt (a.η ((S : ℝ) * (ψ_rep u : ℝ)).toNNReal) = pt (o.inv (p.1.1.1.tip ((o.time p.1.1.1 : ℝ) * u).toNNReal))
      have harg : ((S : ℝ) * (ψ_rep u : ℝ)).toNNReal = s_clk (τ_u u) := by
        change ((S : ℝ) * ((s_clk (τ_u u) : ℝ) / (S : ℝ))).toNNReal = _
        rw [mul_div_cancel₀ _ (NNReal.coe_pos.2 hS_pos).ne', Real.toNNReal_coe]
      have hle_S : s_clk (τ_u u) ≤ S := by
        rw [← NNReal.coe_le_coe]; dsimp only [s_clk]; rw [hclk_coe (τ_u u), hstop_eq]
        exact hum.monotoneOn ⟨(τ_u u).2, NNReal.coe_le_coe.2 (hτ_le u)⟩ (right_mem_Icc.2 hT_nn) (NNReal.coe_le_coe.2 (hτ_le u))
      rw [harg, hη_eq _ hle_S]
      unfold openingChordalTrace
      have htau_sclk : tauCh o (s_clk (τ_u u)) p.1.1.1 = τ_u u := by
        set uC : ℝ → ℝ := openingClock o p.1.1.1
        set TC : ℝ := (o.time p.1.1.1 : ℝ)
        have h1 : invClock uC TC (uC (τ_u u : ℝ)) = (τ_u u : ℝ) :=
          invClock_clock hT_nn huc hum up_zero ⟨(τ_u u).2, NNReal.coe_le_coe.2 (hτ_le u)⟩
        unfold tauCh s_clk
        rw [hck_eq, htm_eq, hclk_coe (τ_u u)]
        change (max 0 (min TC (invClock uC TC (uC (τ_u u : ℝ))))).toNNReal = τ_u u
        rw [h1, min_eq_right (NNReal.coe_le_coe.2 (hτ_le u)), max_eq_right (NNReal.coe_nonneg (τ_u u)), Real.toNNReal_coe]
      rw [htau_sclk]; congr 3; apply NNReal.coe_injective
      simp [τ_u, Real.coe_toNNReal _ u.2.1]; exact mul_nonneg hT_nn u.2.1
    rw [hseg_raw, hcut_eq]
    exact (N6_3.ofRaw_comp_mono hψ_cont hψ_mono hψ0 hψ1 fun _ => rfl).symm
  -- Step 13: Conclude `Q.map (o.cut, o.localField q b C) = o.reference q`!
  have hsub_h : hCap (2 * o.R) ≤ hWin := fun z hz' => (mem_of_points_hCap hz').1
  have hm_local : Measurable (o.localField q b C) := by
    have heq : o.localField q b C = fun k => restrictField (hCap (2 * o.R)) (tiltedField o q b C hz_pos (default, k)) :=
      funext fun k => (restrictField_tiltedField_eq_localField hq hv (default, k)).symm
    rw [heq]
    exact (N25_2.measurable_restrictField hsub_h).comp (hh'_m.comp (measurable_const.prodMk measurable_id))
  have hm_pairM : Measurable fun x : DiskPair => (cutM o x.1, o.localField q b C x.2) :=
    ((measurable_cutM o).comp measurable_fst).prodMk (hm_local.comp measurable_snd)
  have hcut_ae_J : ∀ᵐ x ∂J, o.cut x.1 = cutM o x.1 := by
    filter_upwards [hPath_J] with x hpx
    exact cutM_eq hR hz hpx.2.1 hpx.1 hpx.2.2.1 hpx.2.2.2.2.1
  have hcut_ae_Q : ∀ᵐ x ∂Q, o.cut x.1 = cutM o x.1 := hEquiv.1.ae_le hcut_ae_J
  have hQ_eq_ref : Q.map (fun x : DiskPair => (o.cut x.1, o.localField q b C x.2)) = o.reference q := by
    have hready : o.word.ready := N5_2.ready_of_legal hleg
    let N_nest : Nest := openingDiskNest o.R (3 * o.R / 2) (7 * o.R / 4)
    have hN : N_nest.valid := openingDiskNest_valid hR (by linarith) (by linarith)
    let A_lch : Launch := N4_6.idLaunch o.word
    have hA : A_lch.valid N_nest := N4_6.idLaunch_valid hN hready
    have hFmeas : AEMeasurable (fun x : Curve × HField =>
        (x.1.through (outerCircle o.R), restrictField (hCap (2 * o.R)) x.2)) (paired q o.word) := by
      have h1 : AEMeasurable (fun x : Curve × HField => x.1.through (outerCircle o.R)) (paired q o.word) := by
        have hseg := (N4_1.aemeasurable_segment_curve hq hN hA).comp_measurable measurable_fst
        refine hseg.congr ?_
        filter_upwards [N4_1.ae_paired_geom hq hord] with x hg
        change A_lch.segment N_nest x.1 = x.1.through (outerCircle o.R)
        rw [N4_6.segment_id hN hready hg.1 hg.2]
        unfold Curve.through; rw [firstTime_outerCircle_eq_arc hR hg.1 hg.2]; rfl
      exact h1.prodMk ((N25_2.measurable_restrictField hsub_h).comp measurable_snd).aemeasurable
    have hPath_aem : AEMeasurable (fun a : Stage × HField => (a.1.path, a.2)) (coupled q o.word) := by
      have hgood_c : ∀ᵐ a ∂coupled q o.word, a.1 ∈ PathMeasurable.good := by
        rw [← hE_coupled]
        exact (ae_map_iff (hX'_m.prodMk (hh'_m.comp (measurable_fst.comp measurable_fst))).aemeasurable
          (PathMeasurable.measurableSet_good.preimage measurable_fst)).2
          (hgen'.mono fun p hp => PathMeasurable.good_of_generated hp)
      have h1 : AEMeasurable (fun a : Stage × HField => a.1.path) (coupled q o.word) :=
        ⟨fun a => Curve.ofRaw (PathMeasurable.raw a.1), PathMeasurable.measurable_path'.comp measurable_fst,
          hgood_c.mono fun a ha => PathMeasurable.path_eq_raw ha⟩
      exact h1.prodMk measurable_snd.aemeasurable
    have hE_proj : E.map (fun p => p.1.1) = Q := by
      rw [show (fun p : (DiskPair × Ω₀) × Cext => p.1.1) = Prod.fst ∘ Prod.fst from rfl,
        ← Measure.map_map measurable_fst measurable_fst, hE_fst, hP_fst]
    calc Q.map (fun x : DiskPair => (o.cut x.1, o.localField q b C x.2))
        = Q.map (fun x : DiskPair => (cutM o x.1, o.localField q b C x.2)) :=
          Measure.map_congr (hcut_ae_Q.mono fun x hx => Prod.ext hx rfl)
      _ = (E.map (fun p => p.1.1)).map (fun x => (cutM o x.1, o.localField q b C x.2)) := by rw [hE_proj]
      _ = E.map (fun p => (cutM o p.1.1.1, o.localField q b C p.1.1.2)) :=
          Measure.map_map hm_pairM (measurable_fst.comp measurable_fst)
      _ = E.map (fun p => ((X' p).path.through (outerCircle o.R), restrictField (hCap (2 * o.R)) (h' p.1.1))) :=
          Measure.map_congr (by
            filter_upwards [hE_cut_eq, ae_of_ae_map (measurable_fst.comp measurable_fst).aemeasurable (hE_proj.symm ▸ hcut_ae_Q)]
              with p hp hcm
            exact Prod.ext (hcm.symm.trans hp.symm) (restrictField_tiltedField_eq_localField hq hv p.1.1).symm)
      _ = (E.map (fun p => ((X' p).path, h' p.1.1))).map
            (fun y : Curve × HField => (y.1.through (outerCircle o.R), restrictField (hCap (2 * o.R)) y.2)) := by
          have hpair_aem_E : AEMeasurable (fun p => ((X' p).path, h' p.1.1)) E := by
            refine ⟨fun p => (Curve.ofRaw (PathMeasurable.raw (X' p)), h' p.1.1),
              (PathMeasurable.measurable_path'.comp hX'_m).prodMk (hh'_m.comp (measurable_fst.comp measurable_fst)), ?_⟩
            filter_upwards [hgen'] with p hgp
            exact Prod.ext (PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hgp)) rfl
          have hpair_eq : E.map (fun p => ((X' p).path, h' p.1.1)) = paired q o.word := by
            rw [paired, ← hE_coupled]
            exact (AEMeasurable.map_map_of_aemeasurable (hE_coupled.symm ▸ hPath_aem)
              (hX'_m.prodMk (hh'_m.comp (measurable_fst.comp measurable_fst))).aemeasurable).symm
          rw [AEMeasurable.map_map_of_aemeasurable (hpair_eq.symm ▸ hFmeas) hpair_aem_E]; rfl
      _ = o.reference q := by
          unfold Opening.reference
          congr 1
          rw [paired, ← hE_coupled]
          exact (AEMeasurable.map_map_of_aemeasurable (hE_coupled.symm ▸ hPath_aem)
            (hX'_m.prodMk (hh'_m.comp (measurable_fst.comp measurable_fst))).aemeasurable).symm
  -- Step 14: `Equivalent Q J` implies `Equivalent (J.map (o.cut, localField)) (o.reference q)`, hence `o.Law q`!
  have hEq_map : Equivalent (J.map fun x => (o.cut x.1, o.localField q b C x.2)) (o.reference q) := by
    have hcongr_J : (fun x : DiskPair => (o.cut x.1, o.localField q b C x.2)) =ᵐ[J]
        fun x => (cutM o x.1, o.localField q b C x.2) := hcut_ae_J.mono fun x hx => Prod.ext hx rfl
    have hcongr_Q : (fun x : DiskPair => (o.cut x.1, o.localField q b C x.2)) =ᵐ[Q]
        fun x => (cutM o x.1, o.localField q b C x.2) := hcut_ae_Q.mono fun x hx => Prod.ext hx rfl
    rw [Measure.map_congr hcongr_J, ← hQ_eq_ref, Measure.map_congr hcongr_Q]
    exact ⟨hEquiv.2.map hm_pairM, hEquiv.1.map hm_pairM⟩
  exact law_of_equivalent hq hv hEq_map

end IGBlueprint.Lib.N24_1
