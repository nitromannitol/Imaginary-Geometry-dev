import IGBlueprint.Lib.N33_2_MeanReader
import LQGMetric.Field.MarkovAsmA
import LQGMetric.Field.HarmLocA

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Laplacian
open scoped NNReal ENNReal Real Classical InnerProductSpace RealInnerProductSpace

/-! Node 33.2, task 16: the conditional mean is harmonic in the recorded window. -/

namespace IGBlueprint.Lib.N33_2

open LQGMetric QuantumZipper QuantumZipper.K3

variable {U : Window}

theorem dirTest_eq_lap (v : Test U) (z : ℂ) : dirTest v z = -(2 * π)⁻¹ * Δ (v : ℂ → ℝ) z := by
  rw [N24_1.dirTest_apply, N2_2Integrand.negLap_eq (v.contDiff.of_le (WithTop.coe_le_coe.2 le_top))]

theorem dirTest_smul (c : ℝ) (v : Test U) : dirTest (c • v) = c • dirTest v := by
  refine TestFunction.ext fun z => ?_
  change dirTest (c • v) z = c * dirTest v z
  have hv : ContDiffAt ℝ 2 (v : ℂ → ℝ) z := (v.contDiff.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
  have e : ((c • v : Test U) : ℂ → ℝ) = c • (v : ℂ → ℝ) := rfl
  rw [dirTest_eq_lap, dirTest_eq_lap, e, InnerProductSpace.laplacian_smul c hv]
  simp only [smul_eq_mul]
  ring

/-- The Green variance of the Dirichlet direction of `v` on any subwindow containing its support
is the Dirichlet energy of `v`. -/
theorem greenCov_dirTest (hu : Greenian U) (A : Window) (hAU : (A : Set ℂ) ⊆ U) (v : Test U)
    (hv : tsupport (v : ℂ → ℝ) ⊆ points A) :
    greenCov (points A) (dirTest v) (dirTest v) = dirPair (points U) v v := by
  rcases (points A).eq_empty_or_nonempty with hAe | hAne
  · have h0 : v = 0 := by
      refine TestFunction.ext fun z => ?_
      exact image_eq_zero_of_notMem_tsupport fun hz => by
        have := hv hz
        rw [hAe] at this
        exact this
    have h1 : dirTest v = 0 := by
      have := dirTest_smul (0 : ℝ) v
      rwa [zero_smul, ← h0, zero_smul] at this
    have h2 : dirPair (points U) v v = 0 := by
      rw [dirPair_eq_inner v v (points U) v.tsupport_subset v.tsupport_subset]
      have : (v : ℂ → ℝ) = 0 := by rw [h0]; rfl
      rw [this, gradFeat_zero (isDNSpace_zeroSpace _), inner_zero_left]
    have h3 := N30_2AmbientCov.ambient_cov_smul_self hu.2 hAU (0 : ℝ) (dirTest v)
    rw [zero_pow two_ne_zero, zero_mul, zero_smul] at h3
    rw [h2, h1]
    exact h3
  have hV := isDNSpace_zeroSpace (points A)
  have hpos : ∃ g ∈ zeroSpace (points A), 0 < dirichletEnergyOn (points A) g :=
    exists_pos_energy_zeroSpace_m7d A.isOpen hAne
  set a : GradSpace (points A) := N30_2AmbientCov.ambientRiesz A (dirTest v) with ha
  set b := gradFeat (points A) v with hb
  have hvm : (v : ℂ → ℝ) ∈ zeroSpace (points A) := test_mem_zeroSpace v hv
  have horth : ∀ f ∈ zeroSpace (points A), ⟪a - b, gradFeat (points A) f⟫ = 0 := by
    intro f hf
    let F : Test U := ⟨f, hf.1, hf.2.1, hf.2.2.trans hAU⟩
    have h1 : ⟪a, gradFeat (points A) f⟫ = ∫ z, f z * dirTest v z :=
      N30_2AmbientCov.inner_ambientRiesz_gradFeat hu.2 hAU hpos (dirTest v) hf
    have h2 : ∫ z, f z * dirTest v z = dirPair (points U) F v := dirPair_eq_integral_dirTest F v
    have h3 : dirPair (points U) F v = ⟪gradFeat (points A) f, b⟫ :=
      dirPair_eq_inner F v (points A) hf.2.2 hv
    rw [inner_sub_left, h1, h2, h3, real_inner_comm, sub_self]
  have hmem : a - b ∈ closure (Submodule.span ℝ (gradFeat (points A) '' zeroSpace (points A)) :
      Set (GradSpace (points A))) := by
    have h1 : a ∈ gradClosure (points A) (zeroSpace (points A)) :=
      N30_2AmbientCov.ambientRiesz_mem A (dirTest v)
    have h2 : b ∈ gradClosure (points A) (zeroSpace (points A)) := gradFeat_mem_gradClosure hvm
    exact sub_mem h1 h2
  have hspan : ∀ y ∈ Submodule.span ℝ (gradFeat (points A) '' zeroSpace (points A)),
      ⟪a - b, y⟫ = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨f, hf, rfl⟩ := hy
      exact horth f hf
    | zero => exact inner_zero_right _
    | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_right, hx, mul_zero]
  have hzero : ⟪a - b, a - b⟫ = 0 := by
    have hcl : IsClosed {y : GradSpace (points A) | ⟪a - b, y⟫ = 0} :=
      isClosed_eq (continuous_const.inner continuous_id) continuous_const
    exact closure_minimal (fun y hy => hspan y hy) hcl hmem
  have hab : a = b := sub_eq_zero.1 (inner_self_eq_zero.1 hzero)
  change zeroGFFTestCov (points A) (dirTest v) (dirTest v) = _
  have h1 : zeroGFFTestCov (points A) (dirTest v) (dirTest v) = ⟪a, a⟫ :=
    N30_2AmbientCov.ambient_cov_eq_inner hu.2 hAU (dirTest v) (dirTest v)
  rw [h1, hab, hb, ← dirPair_eq_inner v v (points A) hv hv]

theorem integral_harmonic_dirTest {m : ℂ → ℝ} (hm : Harmonic (points U) m) (v : Test U) :
    regular U m (dirTest v) = 0 := by
  have hc : ContinuousOn m (points U) := fun z hz => (hm z hz).1.continuousAt.continuousWithinAt
  rw [N25_2.regular_apply (hc.locallyIntegrableOn U.isOpen.measurableSet)]
  have e : (fun z => m z * dirTest v z) =
      fun z => -(2 * π)⁻¹ * (m z * Δ (v : ℂ → ℝ) z) := by
    funext z
    rw [dirTest_eq_lap]
    ring
  rw [e, integral_const_mul, HarmLoc.integral_mul_laplacian_of_harmonic U.isOpen hm
    (v.contDiff.of_le (WithTop.coe_le_coe.2 le_top)) v.hasCompactSupport v.tsupport_subset, mul_zero]

/-- The inclusion of a test on a subwindow. -/
def incTest (V U : Window) (h : V ≤ U) : Test V →L[ℝ] Test U := TestFunction.monoCLM ℝ

theorem coe_incTest {V : Window} (h : V ≤ U) (ψ : Test V) : (incTest V U h ψ : ℂ → ℝ) = ψ := by
  unfold incTest
  rw [TestFunction.monoCLM_apply, if_pos ⟨le_rfl, h⟩]

theorem incTest_lapV {V : Window} (h : V ≤ U) (ψ : Test V) :
    incTest V U h (MarkovAsm.lapV V ψ) = dirTest (incTest V U h ψ) := by
  refine TestFunction.ext fun z => ?_
  rw [dirTest_eq_lap, coe_incTest h ψ]
  rw [congrFun (coe_incTest h (MarkovAsm.lapV V ψ)) z, MarkovAsm.lapV_apply]

theorem WeakHarmonic {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (U : Window) (m : ℂ → ℝ) (h : Ω → Fld U) (G : MeasurableSpace Ω) (W : Ω → Window)
    (hG : G ≤ mΩ) (hw : ∀ᵐ x ∂P, W x ≤ U) (hr : letI := mΩ; Recorded P G W)
    (hu : Greenian U) (hm : Harmonic (points U) m) (hh : letI := mΩ; GFF P h m)
    (ht : letI := mΩ; ProjectionTest P G h m (points ∘ W))
    (B : MeasurableSpace Ω) (hg : G ≤ B) (hb : B ≤ mΩ) (hc : ∀ φ : Test U, condExp B P (fun x => cis (h x φ)) =ᵐ[P] fun x =>
      charGaussian (condExp B P (fun y => h y φ) x) (greenCov (points (W x)) φ φ))
    (M : Ω → Fld U) (hM : Measurable[B] M)
    (hmn : ∀ φ : Test U, (fun x => M x φ) =ᵐ[P] condExp B P (fun x => h x φ)) :
    ∀ᵐ x ∂P, HarmonicDist (M x) (points (W x)) := by
  letI : MeasurableSpace Ω := mΩ
  have hhm : Measurable h := hh.2.1
  have hMm : Measurable M := hM.mono hb le_rfl
  have hcisi : ∀ f : Ω → ℝ, Measurable f → Integrable (fun x => cis (f x)) P := fun f hf =>
    Integrable.of_bound (continuous_cis.measurable.comp hf).aestronglyMeasurable 1
      (.of_forall fun x => (norm_cis _).le)
  -- the mean of one Dirichlet direction vanishes modulo `2π`
  have hcos : ∀ v : Test U, ∀ᵐ x ∂P, tsupport (v : ℂ → ℝ) ⊆ points (W x) →
      Real.cos (M x (dirTest v)) = 1 := by
    intro v
    set φ := dirTest v with hφ
    set e := dirPair (points U) v v with he
    obtain ⟨E, hEG, hEae⟩ := hr.2 {V : Window | tsupport (v : ℂ → ℝ) ⊆ points V}
      (CompactWindow _ v.hasCompactSupport.isCompact)
    have hEm : MeasurableSet E := hG _ hEG
    have hmean : ∫ z, m z * φ z = 0 := by
      have h0 := integral_harmonic_dirTest hm v
      have hc' : ContinuousOn m (points U) := fun z hz => (hm z hz).1.continuousAt.continuousWithinAt
      rwa [N25_2.regular_apply (hc'.locallyIntegrableOn U.isOpen.measurableSet)] at h0
    have he0 : 0 ≤ e := by
      rw [he, dirPair_eq_inner v v (points U) v.tsupport_subset v.tsupport_subset]
      exact real_inner_self_nonneg
    have hφm : Measurable fun x => h x φ := (N25_2.measurable_eval φ).comp hhm
    have hG' : ∀ F : Set Ω, MeasurableSet[G] F → F ⊆ E →
        ∫ x in F, cis (h x φ) ∂P = ∫ x in F, charGaussian 0 e ∂P := by
      intro F hF hFE
      rcases he0.lt_or_eq with hpos | hzero
      · set t := Real.sqrt e with ht'
        have ht0 : t ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
        have htt : t ^ 2 = e := Real.sq_sqrt he0
        set v1 : Test U := t⁻¹ • v with hv1
        have hv1s : tsupport (v1 : ℂ → ℝ) ⊆ tsupport (v : ℂ → ℝ) :=
          tsupport_smul_subset_right (fun _ => t⁻¹) (v : ℂ → ℝ)
        have hon : OrthonormalTests (fun _ : Fin 1 => v1) := by
          intro i j
          rw [if_pos (Subsingleton.elim i j)]
          have hg1 : gradFeat (points U) v1 = t⁻¹ • gradFeat (points U) v :=
            gradFeat_smul (isDNSpace_zeroSpace _) _ (test_mem_zeroSpace v v.tsupport_subset)
          rw [dirPair_eq_inner v1 v1 (points U) v1.tsupport_subset v1.tsupport_subset, hg1,
            real_inner_smul_left, real_inner_smul_right,
            ← dirPair_eq_inner v v (points U) v.tsupport_subset v.tsupport_subset, ← he, ← htt]
          field_simp
        have hco : ∀ x, coefficients (fun _ : Fin 1 => v1) m (h x) 0 = t⁻¹ * h x φ := by
          intro x
          simp only [coefficients]
          rw [sub_apply, integral_harmonic_dirTest hm v1, sub_zero, hv1, dirTest_smul,
            map_smul, smul_eq_mul]
        have hpt := ht 1 (fun _ => v1) hon (fun _ => t)
        have hY : (fun x => cis (∑ i : Fin 1, t * coefficients (fun _ : Fin 1 => v1) m (h x) i)) =
            fun x => cis (h x φ) := by
          funext x
          rw [Fin.sum_univ_one, hco, mul_inv_cancel_left₀ ht0]
        have hvar : ∑ _i : Fin 1, t ^ 2 = e := by rw [Fin.sum_univ_one, htt]
        simp only at hpt
        rw [hY, hvar] at hpt
        set J := G ⊔ observed (remainder (fun _ : Fin 1 => v1) m ∘ h) with hJ
        have hJle : J ≤ mΩ :=
          sup_le hG ((N4_1.measurable_remainder _ m).comp hhm).comap_le
        letI : MeasurableSpace Ω := mΩ
        have hFJ : MeasurableSet[J] F := (le_sup_left : G ≤ J) _ hF
        rw [← setIntegral_condExp hJle (hcisi _ hφm) hFJ]
        refine setIntegral_congr_ae (hJle _ hFJ) ?_
        filter_upwards [hpt, hEae] with x h1 h2 hxF
        exact h1 fun _ => hv1s.trans (h2.2 (hFE hxF))
      · have hz : (fun x => h x φ) =ᵐ[P] 0 := by
          have hX := hh.2.2
          have hL := (hX.gaussian.hasGaussianLaw_eval φ).memLp_two
          have hcov := hX.covariance_eq φ φ
          have hvar : variance (fun x => h x φ - ∫ z, m z * φ z) P = 0 := by
            rw [← covariance_self (hX.measurable φ).aemeasurable, hcov, hφ]
            have := greenCov_dirTest hu U subset_rfl v v.tsupport_subset
            rw [← he, ← hzero] at this
            exact this
          have hc0 := hX.centered φ
          rw [variance_eq_integral (hX.measurable φ).aemeasurable, hc0] at hvar
          simp only [sub_zero] at hvar
          have := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hL.integrable_sq).1 hvar
          filter_upwards [this] with x hx
          have h1 := pow_eq_zero_iff two_ne_zero |>.1 hx
          rw [hmean, sub_zero] at h1
          exact h1
        refine setIntegral_congr_ae (hG _ hF) ?_
        filter_upwards [hz] with x hx _
        rw [show h x φ = 0 from hx, ← hzero]
        simp [cis, charGaussian]
    have hMφ : Measurable fun x => M x φ := (N25_2.measurable_eval φ).comp hMm
    have hB' : ∫ x in E, cis (h x φ) ∂P = ∫ x in E, cis (M x φ) * charGaussian 0 e ∂P := by
      have hEB : MeasurableSet[B] E := hg _ hEG
      rw [← setIntegral_condExp hb (hcisi _ hφm) hEB]
      refine setIntegral_congr_ae hEm ?_
      filter_upwards [hc φ, hmn φ, hEae, hw] with x h1 h2 h3 h4 hxE
      have hs : tsupport (v : ℂ → ℝ) ⊆ points (W x) := h3.2 hxE
      rw [h1, ← h2, hφ, greenCov_dirTest hu (W x) h4 v hs, ← he]
      exact charGaussian_eq_cis_mul _ _
    have hdamp : charGaussian 0 e ≠ 0 := Complex.exp_ne_zero _
    have hone : ∫ x in E, cis (M x φ) ∂P = ∫ x in E, (1 : ℂ) ∂P := by
      have h1 := (hG' E hEG subset_rfl).symm.trans hB'
      rw [integral_mul_const] at h1
      have h2 : ∫ x in E, charGaussian 0 e ∂P = (∫ x in E, (1 : ℂ) ∂P) * charGaussian 0 e := by
        rw [← integral_mul_const]
        simp
      rw [h2] at h1
      exact (mul_right_cancel₀ hdamp h1).symm
    have hcosi : Integrable (fun x => Real.cos (M x φ)) P :=
      Integrable.of_bound (Real.continuous_cos.measurable.comp hMφ).aestronglyMeasurable 1
        (.of_forall fun x => by simpa using Real.abs_cos_le_one _)
    have hre : ∫ x in E, Real.cos (M x φ) ∂P = ∫ x in E, (1 : ℝ) ∂P := by
      have h1 := congrArg Complex.re hone
      have h2 : (∫ x in E, cis (M x φ) ∂P).re = ∫ x in E, (cis (M x φ)).re ∂P :=
        (integral_re (hcisi _ hMφ).integrableOn).symm
      have h3 : (fun x => (cis (M x φ)).re) = fun x => Real.cos (M x φ) := by
        funext x
        exact Complex.exp_ofReal_mul_I_re _
      rw [h2, h3] at h1
      rw [h1]
      simp [measureReal_def]
    have hdef : (fun x => 1 - Real.cos (M x φ)) =ᵐ[P.restrict E] 0 := by
      refine (integral_eq_zero_iff_of_nonneg (fun x => sub_nonneg.2 (Real.cos_le_one _))
        ((integrable_const 1).sub hcosi).integrableOn).1 ?_
      rw [integral_sub (integrable_const 1).integrableOn hcosi.integrableOn, hre, sub_self]
    have := (ae_restrict_iff' hEm).1 hdef
    filter_upwards [this, hEae] with x h1 h2 hs
    exact (sub_eq_zero.1 (h1 (h2.1 hs))).symm
  have hzero : ∀ v : Test U, ∀ᵐ x ∂P, tsupport (v : ℂ → ℝ) ⊆ points (W x) →
      M x (dirTest v) = 0 := by
    intro v
    have h1 := ae_all_iff.2 fun n : ℕ => hcos (((n : ℝ) + 1)⁻¹ • v)
    filter_upwards [h1] with x hx hs
    set a := M x (dirTest v) with ha
    obtain ⟨n, hn⟩ := exists_nat_gt |a|
    have hn1 : (0:ℝ) < (n : ℝ) + 1 := by positivity
    have h2 := hx n ((tsupport_smul_subset_right (fun _ => ((n : ℝ) + 1)⁻¹) (v : ℂ → ℝ)).trans hs)
    rw [dirTest_smul, map_smul, smul_eq_mul, ← ha] at h2
    have h3 : |((n : ℝ) + 1)⁻¹ * a| < 2 * π := by
      rw [abs_mul, abs_of_pos (inv_pos.2 hn1), inv_mul_lt_iff₀ hn1]
      have := Real.two_le_pi
      nlinarith [abs_nonneg a]
    have h4 := (Real.cos_eq_one_iff_of_lt_of_lt (abs_lt.1 h3).1 (abs_lt.1 h3).2).1 h2
    exact (mul_eq_zero.1 h4).resolve_left (inv_ne_zero hn1.ne')
  -- countably many directions on rational finite unions of balls
  set V : Finset (ℚ × ℚ × ℚ) → Window := fun s => ⟨ratBall s, isOpen_ratBall s⟩ with hV
  have hall : ∀ᵐ x ∂P, ∀ (s : Finset (ℚ × ℚ × ℚ)) (hs : V s ≤ U) (j : ℕ × ℕ),
      ratBall s ⊆ points (W x) → M x (dirTest (incTest (V s) U hs (distGen (V s) j))) = 0 := by
    refine ae_all_iff.2 fun s => ?_
    by_cases hs : V s ≤ U
    · have h1 := ae_all_iff.2 fun j : ℕ × ℕ => hzero (incTest (V s) U hs (distGen (V s) j))
      filter_upwards [h1] with x hx _ j hsub
      refine hx j ?_
      rw [coe_incTest]
      exact (distGen (V s) j).tsupport_subset.trans hsub
    · exact .of_forall fun x h => absurd h hs
  filter_upwards [hall, hw] with x hx hWU
  set T : Fld (W x) := (M x).comp (incTest (W x) U hWU) with hT
  have hweak : ∀ f : MarkovZB.zsSub (points (W x)), T (MarkovHarm.cmTestOn f) = 0 := by
    intro f
    have hf : (f.1 : ℂ → ℝ) ∈ zeroSpace (points (W x)) := f.2
    obtain ⟨s, hs1, hs2⟩ := exists_ratBall hf.2.1.isCompact (W x).isOpen hf.2.2
    have hsU : V s ≤ U := fun z hz => hWU (hs2 hz)
    set H : Fld (V s) := (M x).comp (incTest (V s) U hsU) with hH
    have hH0 : H.comp (MarkovAsm.lapV (V s)) = 0 := by
      apply injective_distOn_pairings (V s)
      funext j
      change M x (incTest (V s) U hsU (MarkovAsm.lapV (V s) (distGen (V s) j))) = 0
      rw [incTest_lapV]
      exact hx s hsU j hs2
    let ψ : Test (V s) := ⟨f.1, hf.1, hf.2.1, hs1⟩
    have e1 : MarkovHarm.cmTestOn f = MarkovAsm.lapV (W x) (MarkovAsm.ofZs f) := by
      exact MarkovAsm.cmTestOn_toZs (V := W x) (MarkovAsm.ofZs f)
    have e2 : incTest (W x) U hWU (MarkovAsm.lapV (W x) (MarkovAsm.ofZs f)) =
        incTest (V s) U hsU (MarkovAsm.lapV (V s) ψ) := by
      refine TestFunction.ext fun z => ?_
      rw [congrFun (coe_incTest hWU _) z, congrFun (coe_incTest hsU _) z,
        MarkovAsm.lapV_apply, MarkovAsm.lapV_apply]
      rfl
    change M x (incTest (W x) U hWU (MarkovHarm.cmTestOn f)) = 0
    rw [e1, e2]
    exact congrArg (fun L : Fld (V s) => L ψ) hH0
  obtain ⟨g, hgh, hrep⟩ := MarkovWeyl3.exists_harmonic_of_laplacian_eq_zero T hweak
  refine ⟨g, hgh, fun φ hφ => ?_⟩
  let ψ : Test (W x) := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩
  have e : incTest (W x) U hWU ψ = φ := TestFunction.ext fun z => congrFun (coe_incTest hWU ψ) z
  have := hrep ψ
  change M x (incTest (W x) U hWU ψ) = _ at this
  rwa [e] at this

end IGBlueprint.Lib.N33_2
