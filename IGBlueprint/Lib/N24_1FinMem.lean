import IGBlueprint.Lib.N24_1FinDir
import IGBlueprint.Lib.N4_1Proj
import IGBlueprint.Lib.N42_1FinRead
import InteractingSLE.Spec.Sec5.CfResumeMemberLaw

/-!
# Node 24.1: the locality members of the centred chart field

`members_F0`: the projection tests of the disk pair at the record stops give the rational-time
locality members of the centred chart field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology Metric InteractingSLE
open scoped NNReal ENNReal Classical RealInnerProductSpace

namespace IGBlueprint.Lib.N24_1Fin

open IGBlueprint IGBlueprint.Lib
open QuantumZipper (H dirichletEnergyOn zeroSpace fwdHull)
open QuantumZipper.K3 (gradFeat isDNSpace_zeroSpace)
open QuantumZipper.Thm11Asm (covVec)
open LQGMetric.MarkovZB (zsSub)
open InteractingSLE.LocalSets (lapTest covVec_lapTest zeroGFFTestCov_eq_inner_covVec)
open InteractingSLE.Coupling
open InteractingSLE.Restart.DomainMarkov

theorem measurable_expI {Ω : Type*} {m : MeasurableSpace Ω} {f : Ω → ℝ} (hf : Measurable[m] f) :
    Measurable[m] fun ω => Complex.exp (Complex.I * (f ω : ℂ)) :=
  (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).measurable.comp hf

theorem norm_expI (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- **A conditionally Gaussian coordinate is integrated out.** -/
theorem proj_int {Ω : Type*} {G' : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hG' : G' ≤ mΩ) {E : Set Ω} (hE : MeasurableSet[G'] E) {Y R : Ω → ℝ}
    (hY : Measurable Y) (hR : Measurable[G'] R)
    (hc : ∀ u : ℝ, ∀ᵐ ω ∂P, ω ∈ E → P[fun ω => cis (u * Y ω) | G'] ω = charGaussian 0 (u ^ 2))
    (u : ℝ) :
    ∫ ω in E, Complex.exp (Complex.I * ((u * Y ω + R ω : ℝ) : ℂ)) ∂P =
      charGaussian 0 (u ^ 2) * ∫ ω in E, Complex.exp (Complex.I * (R ω : ℂ)) ∂P := by
  have hEm : MeasurableSet E := hG' _ hE
  set K : Ω → ℂ := E.indicator fun ω => Complex.exp (Complex.I * (R ω : ℂ)) with hK
  have hKm : Measurable[G'] K := (measurable_expI hR).indicator hE
  have hKb : ∀ ω, ‖K ω‖ ≤ 1 := fun ω => by
    rw [hK]
    refine (norm_indicator_le_norm_self _ _).trans (norm_expI _).le
  have hcm : Measurable fun ω => cis (u * Y ω) := by
    unfold cis
    exact Complex.continuous_exp.measurable.comp
      ((Complex.measurable_ofReal.comp (hY.const_mul u)).mul_const _)
  have hci : Integrable (fun ω => cis (u * Y ω)) P :=
    Integrable.of_bound hcm.aestronglyMeasurable 1 (ae_of_all _ fun y => by
      unfold cis; rw [Complex.norm_exp_ofReal_mul_I])
  have hKc : Integrable (fun ω => K ω * cis (u * Y ω)) P :=
    Integrable.of_bound ((hKm.mono hG' le_rfl).mul hcm).aestronglyMeasurable 1 (ae_of_all _ fun y => by
      rw [norm_mul]
      have : ‖cis (u * Y y)‖ = 1 := by unfold cis; rw [Complex.norm_exp_ofReal_mul_I]
      rw [this, mul_one]; exact hKb y)
  have hpull := condExp_bilin_of_aestronglyMeasurable_left (m := G') (μ := P) (.mul ℝ ℂ)
    hKm.stronglyMeasurable.aestronglyMeasurable hKc hci
  have h1 : ∫ ω, K ω * cis (u * Y ω) ∂P = ∫ ω, K ω * charGaussian 0 (u ^ 2) ∂P := by
    rw [← integral_condExp hG']
    refine integral_congr_ae ?_
    filter_upwards [hpull, hc u] with ω h2 h3
    have h2' : P[fun ω => K ω * cis (u * Y ω) | G'] ω = K ω * P[fun ω => cis (u * Y ω) | G'] ω := h2
    rw [h2']
    by_cases hω : ω ∈ E
    · rw [h3 hω]
    · rw [hK, indicator_of_notMem hω, zero_mul, zero_mul]
  rw [← integral_indicator hEm, ← integral_indicator hEm]
  have e1 : E.indicator (fun ω => Complex.exp (Complex.I * ((u * Y ω + R ω : ℝ) : ℂ))) =
      fun ω => K ω * cis (u * Y ω) := by
    funext ω
    by_cases hω : ω ∈ E
    · rw [hK, indicator_of_mem hω, indicator_of_mem hω, cis_shift, mul_comm]
    · rw [hK, indicator_of_notMem hω, indicator_of_notMem hω, zero_mul]
  rw [e1, h1, integral_mul_const, mul_comm]

variable {o : Opening}

theorem inner_grad_cov {V : Window} (hV : (V : Set ℂ) ⊆ H) (f : zsSub (V : Set ℂ)) (Ξ : HTest) :
    ⟪gradFeat (V : Set ℂ) f.1, covVec (V : Set ℂ) Ξ⟫ = ∫ w, f.1 w * Ξ w := by
  have hVo : V ≤ upperHalfPlaneOpens := hV
  have h1 := LocalExt.zeroGFFTestCov_lapTest_eq V.isOpen hV f Ξ
  rw [zeroGFFTestCov_eq_inner_covVec V.isOpen hV] at h1
  have h2 : covVec (V : Set ℂ) (lapTest ⟨(V : Set ℂ), V.isOpen⟩ f) = gradFeat (V : Set ℂ) f.1 :=
    covVec_lapTest hVo V.isOpen hV subset_rfl f
  rw [h2] at h1
  rw [h1]
  exact integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)

theorem norm_grad {V : Window} (hV : (V : Set ℂ) ⊆ H) (f : zsSub (V : Set ℂ)) :
    ‖gradFeat (V : Set ℂ) f.1‖ ^ 2 = dirichletEnergyOn H f.1 := by
  have hD := isDNSpace_zeroSpace (V : Set ℂ)
  rw [QuantumZipper.K3.norm_gradFeat_sq (hD.smooth f.1 f.2) (hD.energy f.1 f.2),
    N2_2Integrand.energy_eq f.2.2.2 hV]

/-- **The projection identity for the centred chart field over a known event on which the support
of the direction survives.** -/
theorem projIndep_F0 {J : Measure DiskPair} [IsProbabilityMeasure J] {q C : ℝ}
    (g : Geo o) (τ : Radial → ℝ≥0) {S : DiskPair → Set ℂ} (hPT : ProjectionTest J (readSigma J fun x : DiskPair => x.1.record o.a (τ x.1)) Prod.snd (o.a.harmonic q C) S)
    {V : Window} (hV : (V : Set ℂ) ⊆ H) {E : Set DiskPair} (hE : MeasurableSet[readSigma J fun x : DiskPair => x.1.record o.a (τ x.1)] E)
    (hES : ∀ᵐ x ∂J, x ∈ E → o.f '' (V : Set ℂ) ⊆ S x) :
    IsProjIndepMeasure V ((J.restrict E).map fun x => F0 g q C x.2) := by
  intro f Ξ
  have hz := g.z_pos
  have hf : f.1 ∈ zeroSpace H := ⟨f.2.1, f.2.2.1, f.2.2.2.trans hV⟩
  set m := o.a.harmonic q C with hm
  have hFm : Measurable fun x : DiskPair => F0 g q C x.2 :=
    ((SupercriticalConformalCovariance.ZBConformal.measurable_distPullback (fbij hz)).comp
      (N25_2.measurable_sub_fld _)).comp measurable_snd
  have hev : ∀ φ : HTest, Measurable fun T : HField => Complex.exp (Complex.I * (T φ : ℂ)) :=
    fun φ => measurable_expI (N25_2.measurable_eval φ)
  rw [integral_map hFm.aemeasurable (hev _).aestronglyMeasurable,
    integral_map hFm.aemeasurable (hev _).aestronglyMeasurable]
  unfold projFactor
  rw [norm_grad hV f, inner_grad_cov hV f Ξ]
  have hX : ∀ (h : DiskField) (ψ : HTest), F0 g q C h ψ = (h - regular dWin m) (pushD hz ψ) :=
    fun _ _ => rfl
  have he0 : 0 ≤ dirichletEnergyOn H f.1 := by rw [← norm_grad hV f]; positivity
  rcases eq_or_lt_of_le he0 with h0 | hpos
  · have hf0' := QuantumZipper.K3.zeroSpace_eq_zero_of_energy_zero QuantumZipper.isOpen_H hf.1 hf.2.1
      hf.2.2 h0.symm
    have hf0 : f.1 = fun _ => 0 := by
      funext z
      by_cases hzH : z ∈ H
      · exact hf0' z hzH
      · exact image_eq_zero_of_notMem_tsupport fun h => hzH (hf.2.2 h)
    have hL : lapTest V f = 0 := by
      ext z
      rw [negLap_of_mem hV f z, hf0]
      simp [negLap, d2]
    have hI : ∫ w, f.1 w * Ξ w = 0 := by rw [hf0]; simp
    rw [← h0, hL, hI, zero_add]
    simp
  · set c := Real.sqrt (dirichletEnergyOn H f.1) with hc
    have hc0 : 0 < c := Real.sqrt_pos.2 hpos
    have hc2 : c ^ 2 = dirichletEnergyOn H f.1 := Real.sq_sqrt he0
    set v : DiskTest := c⁻¹ • upD hz hf with hv
    set vv : Fin 1 → DiskTest := fun _ => v with hvv
    have hon : OrthonormalTests vv := fun i j => by
      rw [if_pos (Subsingleton.elim i j)]
      show dirPair (points dWin) v v = 1
      rw [hv, dirPair_smul_upD, ← hc2]
      field_simp
    set Y : DiskPair → ℝ := fun x => coefficients vv m x.2 0 with hY
    set β := c⁻¹ * ∫ w, f.1 w * Ξ w with hβ
    set R : DiskPair → ℝ := fun x => (remainder vv m x.2 - regular dWin m) (pushD hz Ξ) with hR
    have hG' : readSigma J (fun x : DiskPair => x.1.record o.a (τ x.1)) ⊔ observed (remainder vv m ∘ Prod.snd) ≤ (inferInstance : MeasurableSpace DiskPair) :=
      sup_le (N42_1Fin.readSigma_le _) ((N4_1.measurable_remainder vv m).comp measurable_snd).comap_le
    have hYm : Measurable Y :=
      (measurable_pi_apply 0).comp ((N4_1.measurable_coefficients vv m).comp measurable_snd)
    have hRm : Measurable[readSigma J (fun x : DiskPair => x.1.record o.a (τ x.1)) ⊔ observed (remainder vv m ∘ Prod.snd)] R := by
      have h1 : Measurable[observed (remainder vv m ∘ Prod.snd)] (remainder vv m ∘ (Prod.snd : DiskPair → DiskField)) :=
        comap_measurable _
      have h2 : Measurable fun T : DiskField => (T - regular dWin m) (pushD hz Ξ) :=
        (N25_2.measurable_eval _).comp (N25_2.measurable_sub_fld _)
      exact (h2.comp h1).mono le_sup_right le_rfl
    have hYf : ∀ x : DiskPair, F0 g q C x.2 (lapTest V f) = c * Y x := fun x => by
      rw [hX, ← dirTest_upD hz hV f hf, hY]
      show _ = c * (x.2 - regular dWin m) (dirTest v)
      rw [hv, ← N21_1Sealed.dirCLM_apply, ← N21_1Sealed.dirCLM_apply, map_smul, map_smul, smul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ hc0.ne', one_mul]
    have hrv : regular dWin v (pushD hz Ξ) = β := by
      rw [N25_2.regular_apply (v.continuous.continuousOn.locallyIntegrableOn dWin.isOpen.measurableSet),
        hβ, ← integral_upD hz hf Ξ, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      show c⁻¹ * upD hz hf z * _ = _
      ring
    have hΞ : ∀ x : DiskPair, F0 g q C x.2 Ξ = β * Y x + R x := fun x => by
      have h1 : remainder vv m x.2 = x.2 - Y x • regular dWin v := by
        unfold remainder
        rw [Fin.sum_univ_one]
      rw [hX, hR]
      show _ = β * Y x + (remainder vv m x.2 - regular dWin m) (pushD hz Ξ)
      rw [h1]
      show x.2 (pushD hz Ξ) - regular dWin m (pushD hz Ξ) =
        β * Y x + (x.2 (pushD hz Ξ) - Y x * regular dWin v (pushD hz Ξ) - regular dWin m (pushD hz Ξ))
      rw [hrv]; ring
    have hcond : ∀ u : ℝ, ∀ᵐ x ∂J, x ∈ E →
        J[fun x => cis (u * Y x) | readSigma J (fun x : DiskPair => x.1.record o.a (τ x.1)) ⊔ observed (remainder vv m ∘ Prod.snd)] x =
          charGaussian 0 (u ^ 2) := fun u => by
      have h1 := hPT 1 vv hon fun _ => u
      filter_upwards [h1, hES] with x h2 h3 hx
      have h4 := h2 fun _ => by
        refine Subset.trans ?_ (h3 hx)
        have h5 : tsupport (v : ℂ → ℝ) ⊆ tsupport (upD hz hf : ℂ → ℝ) :=
          tsupport_smul_subset_right (fun _ => c⁻¹) (upD hz hf : ℂ → ℝ)
        exact h5.trans ((tsupport_upD hz hf).trans (image_mono f.2.2.2))
      simpa only [Fin.sum_univ_one] using h4
    have key := proj_int hG' ((le_sup_left : readSigma J (fun x : DiskPair => x.1.record o.a (τ x.1)) ≤ _) _ hE) hYm hRm hcond
    have e1 : ∀ x : DiskPair, F0 g q C x.2 (lapTest V f + Ξ) = (c + β) * Y x + R x := fun x => by
      rw [map_add, hYf, hΞ]; ring
    simp only [e1, hΞ]
    rw [key, key, ← mul_assoc]
    congr 1
    unfold charGaussian
    rw [← Complex.exp_add]
    congr 1
    have hcβ : c * β = ∫ w, f.1 w * Ξ w := by
      rw [hβ, ← mul_assoc, mul_inv_cancel₀ hc0.ne', one_mul]
    rw [← hcβ, ← hc2]
    push_cast; ring

/-- Every surviving disk pair has the data used by the converse. -/
theorem surv_of_diskSurvival {q b C : ℝ} {J : Measure DiskPair} (g : Geo o)
    (hS : DiskSurvival q b C o.a J) : Surv g q b C J where
  prob := hS.1
  fst := hS.2.1.1
  snd := hS.2.1.2
  life := hS.2.2.1
  proj := fun τ hτ _V hV _E hE hES => by
    letI := hS.1
    exact projIndep_F0 g τ (hS.2.2.2 τ hτ).1 hV hE hES
  ker := fun τ hτ φ => (hS.2.2.2 τ hτ).2 φ

/-- **The locality members of the chart field.** -/
theorem members_F0 {q b C μ : ℝ} {J : Measure DiskPair} (A : GSet q μ o J) (g : Geo o)
    (hS : Surv g q b C J) :
    HasRatMembers J (killedDrivingFiltration (killed_Wd A g)) (Wd A) (ed A)
      (fun x => F0 g q C x.2) := by
  letI := hS.prob
  intro r s hrs F hF
  have hrs' : (r : ℝ≥0) < (s : ℝ≥0) := by exact_mod_cast hrs
  have hSm : MeasurableSet[GG A g s] (safeEv (Wd A) (ed A) F (s : ℝ≥0)) :=
    Sec5.CfResume.measurableSet_safeEv_of_adaptedBefore (before_Wd A g)
      (fun x => (Wd_cont A g x).continuousOn) (Wd_zero A g) (s : ℝ≥0) hF
  refine ⟨_, (GG A g).le _ _ hSm, ae_eq_refl _, fun D₀ hD₀ => ?_⟩
  have hD' : MeasurableSet[MM A g s] D₀ := aug_le A g hrs' _ hD₀
  have hE : MeasurableSet[MM A g s] (D₀ ∩ safeEv (Wd A) (ed A) F (s : ℝ≥0)) :=
    hD'.inter (GG_le A g s _ hSm)
  refine hS.proj (tt A s) (recordStop_tt A g s) _ ((ballsU_subset_ballsK F).trans hF) _ hE ?_
  filter_upwards [A.ae] with x hx hxE
  obtain ⟨hlt, hd⟩ := hxE.2
  have h := (A.good _ hx).reg
  have hve : ((s : ℝ≥0) : ℝ) < eo o x.1 := (lt_ec' A _ hx).1 hlt
  have htt : tt A s x.1 = τo o x.1 s := if_pos hx
  have ht : tt A s x.1 ≤ o.time x.1 := by rw [htt]; exact h.τo_le g _
  have hu : Uo o x.1.W (tt A s x.1) = (s : ℝ≥0) := by rw [htt, h.u_τo g, min_eq_left hve.le]
  have hrp : (fun v : ℝ => Wd A v.toNNReal x) = Do o x.1 := by
    funext v
    rw [Wd_of A x hx, h.Do_toNNReal g]
  rw [hrp] at hd
  show o.f '' _ ⊆ x.1.dom (tt A s x.1)
  rw [dom_eq h g ht, hu]
  exact image_mono fun z hz => ⟨hF (ballsU_subset_ballsK F hz),
    disjoint_left.1 hd (ballsU_subset_ballsK F hz)⟩

end IGBlueprint.Lib.N24_1Fin
