import IGBlueprint.Lib.N26_1FinField
import IGBlueprint.Lib.N22_1FinMeas
import IGBlueprint.Lib.N42_1FinRead
import IGBlueprint.Lib.N1_1Cond
import IGBlueprint.Lib.N2_3Restrict
import IGBlueprint.Lib.N2_3Patch

/-!
# Node 27.1: the field law in a fibre of the exit law

`cond_law`: if the conditional law of a field given a record is Gaussian with the Green covariance of
an open set `A` and mean `M`, then in almost every fibre the field restricted to `A` has the frozen
law with any density of `M` on `A`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace

namespace IGBlueprint.Lib.N27_1Fin

open IGBlueprint IGBlueprint.Lib.N26_1Fin IGBlueprint.Lib.N30_2AmbientCov LQGMetric

/-- Every test is a limit of generating tests. -/
theorem exists_seq_test {U : Window} (φ : Test U) :
    ∃ j : ℕ → ℕ × ℕ, Tendsto (fun i => distGen U (j i)) atTop (𝓝 φ) := by
  obtain ⟨n, hn⟩ := exists_exhaustK_superset U φ.hasCompactSupport.isCompact φ.tsupport_subset
  obtain ⟨ψ, rfl⟩ : ∃ ψ, iotaK U n ψ = φ := ⟨mkT U φ hn, by ext; rfl⟩
  obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.1 (denseRange_denseSeqK U n ψ)
  choose j hj using hs
  refine ⟨fun i => (n, j i), ?_⟩
  have h1 := ((iotaK U n).continuous.tendsto ψ).comp hlim
  refine h1.congr fun i => ?_
  rw [Function.comp_apply, ← hj i]
  rfl

theorem cis_cont : Continuous cis := by unfold cis; fun_prop

theorem norm_cis_one (x : ℝ) : ‖cis x‖ = 1 := by unfold cis; exact Complex.norm_exp_ofReal_mul_I x

theorem charGaussian_zero (v : ℝ) : charGaussian 0 v = ((Real.exp (-v / 2) : ℝ) : ℂ) := by
  rw [charGaussian, Complex.ofReal_exp]; congr 1; push_cast; ring

theorem tendsto_cov_top {U : Window} (hU : ZBAdmissible U) {ψ : ℕ → Test U}
    (hψ : Tendsto ψ atTop (𝓝 0)) :
    Tendsto (fun k => greenCov (points U) (ψ k) (ψ k)) atTop (𝓝 0) := by
  have h0 : LocallyIntegrableOn (fun _ : ℂ => (0 : ℝ)) (points U) := (locallyIntegrable_const (0 : ℝ)).locallyIntegrableOn _
  have hG := N25_2.gff_gffLaw hU h0
  have : IsProbabilityMeasure (gffLaw U fun _ => 0) := hG.1
  have hc : ∀ φ : Test U, ∫ T : Fld U, cis (T φ) ∂gffLaw U (fun _ => 0) =
      ((Real.exp (-greenCov (points U) φ φ / 2) : ℝ) : ℂ) := fun φ => by
    have := gff_char hU hG φ
    simp only [zero_mul, integral_zero, id] at this
    rw [this, charGaussian_zero]
  have hlim : Tendsto (fun k => ∫ T : Fld U, cis (T (ψ k)) ∂gffLaw U (fun _ => 0)) atTop
      (𝓝 (∫ T : Fld U, cis (T 0) ∂gffLaw U (fun _ => 0))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun k => ?_)
      (integrable_const _) (fun k => ae_of_all _ fun h => (norm_cis_one _).le) (ae_of_all _ fun h => ?_)
    · exact (cis_cont.measurable.comp (measurable_distOn_apply (ψ k))).aestronglyMeasurable
    · exact (cis_cont.tendsto _).comp ((h.continuous.tendsto 0).comp hψ)
  simp only [hc, map_zero] at hlim
  have h1 : (∫ T : Fld U, cis (0 : ℝ) ∂gffLaw U (fun _ => 0)) = 1 := by simp [cis]
  rw [h1] at hlim
  have hre := (Complex.continuous_re.tendsto _).comp hlim
  simp only [Function.comp_def, Complex.ofReal_re, Complex.one_re] at hre
  have ht := ((Real.continuousAt_log one_ne_zero).tendsto).comp hre
  simp only [Function.comp_def, Real.log_exp, Real.log_one] at ht
  convert ht.const_mul (-2) using 1
  · funext k; ring
  · simp

theorem tendsto_cov {U A : Window} (hU : ZBAdmissible U) (hAU : A ≤ U) {ψ : ℕ → Test U} {φ : Test U}
    (hψ : Tendsto ψ atTop (𝓝 φ)) :
    Tendsto (fun k => greenCov (points A) (ψ k) (ψ k)) atTop (𝓝 (greenCov (points A) φ φ)) := by
  have h0 : Tendsto (fun k => ψ k - φ) atTop (𝓝 0) := by simpa using hψ.sub (tendsto_const_nhds (x := φ))
  have h1 := tendsto_cov_top hU h0
  have h2 : Tendsto (fun k => ambientRiesz A (ψ k)) atTop (𝓝 (ambientRiesz A φ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h3 : ∀ k, ‖ambientRiesz A (ψ k) - ambientRiesz A φ‖ ^ 2 ≤
        greenCov (points U) (ψ k - φ : Test U) (ψ k - φ : Test U) := fun k => by
      have e : ambientRiesz A (ψ k) - ambientRiesz A φ = ambientRiesz A (ψ k - φ) := by
        have := ambientRiesz_add hU hAU (ψ k - φ) φ
        rw [sub_add_cancel] at this
        rw [this, add_sub_cancel_right]
      rw [e, ← real_inner_self_eq_norm_sq, ← greenCov_eq hU hAU]
      exact greenCov_le hU hAU _
    have h4 : Tendsto (fun k => ‖ambientRiesz A (ψ k) - ambientRiesz A φ‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ => sq_nonneg _) h3 h1
    have h5 := (Real.continuous_sqrt.tendsto _).comp h4
    rw [Real.sqrt_zero] at h5
    exact h5.congr fun k => Real.sqrt_sq (norm_nonneg _)
  simp only [greenCov_eq hU hAU]
  exact h2.inner h2

section Fibre

variable {Ω X : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Ω → X} {K : X → Measure Ω}

/-- A sure property is sure in almost every fibre. -/
theorem fibre_ae (hK : Given P F id K) {q : Ω → Prop} (hq : ∀ᵐ x ∂P, q x) :
    ∀ᵐ x ∂P, ∀ᵐ x' ∂K (F x), q x' := by
  set N := toMeasurable P {x | ¬ q x}
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have h0 : P N = 0 := by rw [measure_toMeasurable]; exact ae_iff.1 hq
  have h1 := hK.2.2.2.2 univ N MeasurableSet.univ hN
  have h2 : {ω | F ω ∈ univ ∧ id ω ∈ N} = N := by ext; simp
  rw [h2, h0, preimage_univ, Measure.restrict_univ] at h1
  have h3 : AEMeasurable (fun ω => K (F ω) N) P :=
    ((Measure.measurable_coe hN).comp_aemeasurable hK.2.2.1).comp_aemeasurable hK.1
  filter_upwards [(lintegral_eq_zero_iff' h3).1 h1.symm] with x hx
  exact measure_mono_null (subset_toMeasurable _ _) hx

/-- **Conditional expectations are integrals in the fibres.** -/
theorem condExp_fibre [Nonempty Ω] (hK : Given P F id K) {f : Ω → ℂ} (hf : Measurable f)
    (hb : ∀ x, ‖f x‖ ≤ 1) :
    P[f | readSigma P F] =ᵐ[P] fun x => ∫ x', f x' ∂K (F x) := by
  obtain ⟨κ, hκ, hκK, hj⟩ := N1_1.map_pair_eq_compProd hK
  have hF := hK.1
  have : IsProbabilityMeasure (P.map F) := (Measure.isProbabilityMeasure_map_iff hF).2 inferInstance
  have hfi : Integrable f P := Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ hb)
  have hfs : Measurable fun z : X × Ω => f z.2 := hf.comp measurable_snd
  let c : X → ℂ := fun y => ∫ x', f x' ∂κ y
  have hcm : StronglyMeasurable c := (hf.comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right' (κ := κ)
  have hcb : ∀ y, ‖c y‖ ≤ 1 := fun y => by
    refine (norm_integral_le_of_norm_le_const (ae_of_all _ hb)).trans ?_
    simp
  have hle := N42_1Fin.readSigma_le (P := P) F
  have hcF : AEStronglyMeasurable (fun x => c (F x)) P := hcm.aestronglyMeasurable.comp_aemeasurable hF
  have hcFi : Integrable (fun x => c (F x)) P := Integrable.of_bound hcF 1 (ae_of_all _ fun x => hcb _)
  have h1 : (fun x => c (F x)) =ᵐ[P] P[f | readSigma P F] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hle hfi (fun s _ _ => hcFi.integrableOn) ?_ ?_
    · intro s hs _
      obtain ⟨h2, C, hC, h3⟩ := N22_1Fin.mem_readSigma.1 hs
      have h4 : s =ᵐ[P] F ⁻¹' C := h3.mono fun x hx => propext hx
      rw [setIntegral_congr_set h4, setIntegral_congr_set h4]
      have h5 : ∫ x in F ⁻¹' C, c (F x) ∂P = ∫ y in C, c y ∂P.map F := by
        rw [setIntegral_map hC hcm.aestronglyMeasurable hF]
      have h6 : ∫ x in F ⁻¹' C, f x ∂P = ∫ z in C ×ˢ univ, f z.2 ∂(P.map F) ⊗ₘ κ := by
        rw [← hj, setIntegral_map (hC.prod MeasurableSet.univ) hfs.aestronglyMeasurable
          (hF.prodMk hK.2.1)]
        refine setIntegral_congr_set (Eventually.of_forall fun x => ?_)
        apply propext
        show F x ∈ C ↔ (F x, id x) ∈ C ×ˢ univ
        simp
      rw [h5, h6, Measure.setIntegral_compProd hC MeasurableSet.univ
        (Integrable.of_bound hfs.aestronglyMeasurable 1 (ae_of_all _ fun z => hb _)).integrableOn]
      simp only [Measure.restrict_univ]
      rfl
    · refine ⟨fun x => c (hF.mk F x), ?_, hF.ae_eq_mk.mono fun x hx => by show c _ = c _; rw [hx]⟩
      have h7 : readSigma P F = readSigma P (hF.mk F) := N22_1Fin.readSigma_congr hF.ae_eq_mk
      rw [h7]
      exact hcm.comp_measurable (N42_1Fin.measurable_readSigma_of (G := hF.mk F) measurable_id hF.measurable_mk
        (Eventually.of_forall fun _ => rfl))
  refine h1.symm.trans ?_
  filter_upwards [ae_of_ae_map hF hκK] with x hx
  show ∫ x', f x' ∂κ (F x) = _
  rw [hx]

/-- **Gaussian characters in almost every fibre, for all tests at once.** -/
theorem fibre_char [Nonempty Ω] {U : Window} (hU : ZBAdmissible U) (hK : Given P F id K) {h M : Ω → Fld U}
    (hh : Measurable h) {A : Ω → Set ℂ} (hA : ∀ᵐ x ∂P, IsOpen (A x) ∧ A x ⊆ points U)
    (hG : GreenGiven P (readSigma P F) h M A) :
    ∀ᵐ x ∂P, ∀ φ : Test U, ∫ x', cis (h x' φ) ∂K (F x) = charGaussian (M x φ) (greenCov (A x) φ φ) := by
  have hm : ∀ φ : Test U, Measurable fun x => cis (h x φ) := fun φ =>
    cis_cont.measurable.comp ((measurable_distOn_apply φ).comp hh)
  have h1 : ∀ᵐ x ∂P, ∀ j : ℕ × ℕ, ∫ x', cis (h x' (distGen U j)) ∂K (F x) =
      charGaussian (M x (distGen U j)) (greenCov (A x) (distGen U j) (distGen U j)) := by
    rw [ae_all_iff]; intro j
    filter_upwards [condExp_fibre hK (hm (distGen U j)) fun x => (norm_cis_one _).le, hG.2.2 (distGen U j)]
      with x h2 h3
    rw [← h2, h3]
  have hp : ∀ᵐ x ∂P, IsProbabilityMeasure (K (F x)) := ae_of_ae_map hK.1 hK.2.2.2.1
  filter_upwards [h1, hA, hp] with x h2 h3 h4 φ
  obtain ⟨j, hj⟩ := exists_seq_test φ
  let W : Window := ⟨A x, h3.1⟩
  have hW : W ≤ U := h3.2
  have h5 := tendsto_cov (A := W) hU hW hj
  have h6 : Tendsto (fun i => M x (distGen U (j i))) atTop (𝓝 (M x φ)) := ((M x).continuous.tendsto φ).comp hj
  have hcc : Continuous fun q : ℝ × ℝ => charGaussian q.1 q.2 := by unfold charGaussian; fun_prop
  have h7 := (hcc.tendsto _).comp (h6.prodMk_nhds h5)
  have h8 : Tendsto (fun i => ∫ x', cis (h x' (distGen U (j i))) ∂K (F x)) atTop
      (𝓝 (∫ x', cis (h x' φ) ∂K (F x))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun k => ?_)
      (integrable_const _) (fun k => ae_of_all _ fun h => (norm_cis_one _).le) (ae_of_all _ fun x' => ?_)
    · exact (hm _).aestronglyMeasurable
    · exact (cis_cont.tendsto _).comp (((h x').continuous.tendsto φ).comp hj)
  refine tendsto_nhds_unique h8 (h7.congr fun i => ?_)
  exact (h2 (j i)).symm

/-- A Gaussian field has the frozen law. -/
theorem map_eq_gff {U : Window} (hU : ZBAdmissible U) {Ω' : Type} [MeasurableSpace Ω'] {Q : Measure Ω'}
    {h : Ω' → Fld U} {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points U)) (hG : GFF Q h m) :
    Q.map h = gffLaw U m := by
  obtain ⟨-, hh, hZ⟩ := (N25_2.gff_iff hm).1 hG
  obtain ⟨-, -, hZ'⟩ := (N25_2.gff_iff hm).1 (N25_2.gff_gffLaw hU hm)
  have e1 := N25_2.map_eq_gffLaw_zero hU hZ
  have e2 := N25_2.map_eq_gffLaw_zero hU hZ'
  have hs := N25_2.measurable_sub_fld (W := U) (regular U m)
  have ha := N25_2.measurable_add_fld (W := U) (regular U m)
  have e3 : Q.map (fun ω => h ω - regular U m) =
      (gffLaw U m).map (fun T => T - regular U m) := by
    rw [e1, ← e2]
    rfl
  calc Q.map h = (Q.map (fun ω => h ω - regular U m)).map (fun T => T + regular U m) := by
        rw [Measure.map_map (f := fun ω => h ω - regular U m) ha (hs.comp hh)]
        congr 1
        funext ω
        simp
    _ = ((gffLaw U m).map (fun T => T - regular U m)).map
          (fun T => T + regular U m) := by rw [e3]
    _ = gffLaw U m := by
        rw [Measure.map_map ha hs]
        conv_rhs => rw [← Measure.map_id (μ := gffLaw U m)]
        congr 1
        funext T
        simp

/-- **The field law in a fibre.** -/
theorem cond_law [Nonempty Ω] {U : Window} (hU : ZBAdmissible U) (hK : Given P F id K) {h M : Ω → Fld U}
    (hh : Measurable h) {A : Ω → Set ℂ} (hA : ∀ᵐ x ∂P, IsOpen (A x) ∧ A x ⊆ points U)
    (hG : GreenGiven P (readSigma P F) h M A) :
    ∀ᵐ x ∂P, ∀ (W : Window) (m : ℂ → ℝ), points W = A x → LocallyIntegrableOn m (points W) →
      (∀ φ : Test U, tsupport φ ⊆ points W → M x φ = ∫ z, m z * φ z) →
      (K (F x)).map (fun x' => restrictField W (h x')) = gffLaw W m := by
  have hp : ∀ᵐ x ∂P, IsProbabilityMeasure (K (F x)) := ae_of_ae_map hK.1 hK.2.2.2.1
  filter_upwards [fibre_char hU hK hh hA hG, hA, hp] with x h1 h2 h3 W m hW hm hM
  have hWU : W ≤ U := by
    show points W ⊆ points U
    rw [hW]; exact h2.2
  refine map_eq_gff (InteractingSLE.GFF.zbAdmissible_mono hWU hU) hm
    (gff_of_char (InteractingSLE.GFF.zbAdmissible_mono hWU hU) hm ((N2_3R.measurable_restrictField hWU).comp hh) fun φ => ?_)
  have e : (asTest U φ : ℂ → ℝ) = φ := N2_3.coe_asTest φ (φ.tsupport_subset.trans hWU)
  have h4 := h1 (asTest U φ)
  rw [hM _ (by rw [e]; exact φ.tsupport_subset), e, ← hW] at h4
  rw [← h4]
  refine integral_congr_ae (ae_of_all _ fun x' => ?_)
  show cis (restrictField W (h x') φ) = _
  rw [N2_3R.restrictField_apply hWU]

end Fibre

end IGBlueprint.Lib.N27_1Fin
