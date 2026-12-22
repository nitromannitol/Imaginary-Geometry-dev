import IGBlueprint.Lib.N25_3Forward
import IGBlueprint.Lib.N2_3Restrict
import IGBlueprint.Lib.N30_2GermPrescribed
import LQGMetric.Field.MarkovHarm

/-! 25.3, proper case: the Gaussian split and the transfer of containment
from a representing experiment to the original one. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open LQGMetric QuantumZipper
open scoped NNReal ENNReal Real Classical RealInnerProductSpace

namespace IGBlueprint.Lib.N25_3
open QuantumZipper.K3 LQGMetric.MarkovZB LQGMetric.MarkovHarm
open N30_2CompletedMultiplier N30_2LocalEnergySpace N30_2PlanarSquare N30_2SmoothTruncation
open N30_2MultiplierRiesz

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {U : Window} {h0 : Ω → Fld U}

abbrev ESp (U : Window) := gradClosure U (zeroSpace U)

/-- The projection onto the energy vectors of the window `V` inside `U`. -/
def prj (U V : Window) : ESp U →L[ℝ] ESp U :=
  haveI : CompleteSpace (supportedEnergy U (points V)) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  (supportedEnergy U (points V)).starProjection

theorem norm_prj_le (V : Window) (x : ESp U) : ‖prj U V x‖ ≤ ‖x‖ := by
  haveI : CompleteSpace (supportedEnergy U (points V)) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  exact (supportedEnergy U (points V)).norm_starProjection_apply_le x

theorem prj_of_mem (V : Window) {x : ESp U} (hx : x ∈ supportedEnergy U (points V)) :
    prj U V x = x := by
  haveI : CompleteSpace (supportedEnergy U (points V)) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  exact Submodule.starProjection_eq_self_iff.2 hx

theorem inner_prj (V : Window) (x y : ESp U) : ⟪prj U V x, y⟫ = ⟪x, prj U V y⟫ := by
  haveI : CompleteSpace (supportedEnergy U (points V)) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  exact Submodule.inner_starProjection_left_eq_right _ x y

theorem zb_test (hh : IsZeroBoundaryGFF U h0 P) (hU : ZBAdmissible U) (φ : TestOn U) :
    (fun ω => N30_2ZeroBoundaryIso.zbIso hh hU (testVector φ) ω) =ᵐ[P] fun ω => h0 ω φ := by
  have e : N30_2ZeroBoundaryIso.zbIso hh hU (testVector φ) =
      (N30_2ZeroBoundaryIso.memLp_eval hh φ).toLp _ := N30_2ZeroBoundaryIso.zbIso_riesz hh hU φ
  rw [e]
  exact (N30_2ZeroBoundaryIso.memLp_eval hh φ).coeFn_toLp

theorem denseRange_testVector (hU : ZBAdmissible U) :
    DenseRange (fun φ : TestOn U => testVector φ) := by
  obtain ⟨Ω₀, _, P₀, h₀, hP₀, hh₀⟩ := GFFExist.exists_wholePlaneGFF
  refine Dense.mono ?_ (denseRange_gradLin U)
  rintro _ ⟨f, rfl⟩
  refine ⟨cmTestOn f, Subtype.ext ?_⟩
  change zbRiesz U (cmTestOn f) = _
  rw [zbRiesz_cmTestOn hh₀ hU]
  rfl

def tvL (hh : IsZeroBoundaryGFF U h0 P) (hU : ZBAdmissible U) : TestOn U →ₗ[ℝ] ESp U where
  toFun φ := testVector φ
  map_add' φ ψ := by
    refine (N30_2ZeroBoundaryIso.zbIso hh hU).injective (Lp.ext ?_)
    rw [map_add]
    filter_upwards [zb_test hh hU (φ + ψ), zb_test hh hU φ, zb_test hh hU ψ,
      Lp.coeFn_add (N30_2ZeroBoundaryIso.zbIso hh hU (testVector φ))
        (N30_2ZeroBoundaryIso.zbIso hh hU (testVector ψ))] with ω a b c d
    rw [a, d, Pi.add_apply, b, c, map_add]
  map_smul' t φ := by
    rw [RingHom.id_apply]
    refine (N30_2ZeroBoundaryIso.zbIso hh hU).injective (Lp.ext ?_)
    rw [map_smul]
    filter_upwards [zb_test hh hU (t • φ), zb_test hh hU φ,
      Lp.coeFn_smul t (N30_2ZeroBoundaryIso.zbIso hh hU (testVector φ))] with ω a b d
    rw [a, d, Pi.smul_apply, b, map_smul]

theorem zb_char_test (hh : IsZeroBoundaryGFF U h0 P) (hU : ZBAdmissible U) (φ : TestOn U) :
    ∫ ω, IGBlueprint.cis (h0 ω φ) ∂P = (Real.exp (-‖testVector φ‖ ^ 2 / 2) : ℂ) := by
  have hXm : AEMeasurable (fun ω => h0 ω φ) P := (hh.process.measurable φ).aemeasurable
  have hg : IsGaussian (P.map fun ω => h0 ω φ) :=
    (hh.process.gaussian.hasGaussianLaw_eval φ).isGaussian_map
  have e := IsGaussian.eq_gaussianReal (P.map fun ω => h0 ω φ) hg
  simp only [id_eq] at e
  have hmean : ∫ x, x ∂(P.map fun ω => h0 ω φ) = 0 := by
    rw [integral_map (f := fun x : ℝ => x) hXm aestronglyMeasurable_id]
    exact hh.process.centered φ
  have hvar : Var[id; P.map fun ω => h0 ω φ] = ‖testVector φ‖ ^ 2 := by
    rw [variance_id_map hXm, ← covariance_self hXm, hh.process.covariance_eq,
      zeroGFFTestCov_eq_inner hU, real_inner_self_eq_norm_sq]
    rfl
  rw [hmean, hvar] at e
  have h1 : charFun (P.map fun ω => h0 ω φ) 1 = ∫ ω, IGBlueprint.cis (h0 ω φ) ∂P := by
    rw [charFun_apply_real, integral_map hXm (by fun_prop)]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    unfold IGBlueprint.cis; push_cast; ring_nf
  rw [← h1, e, charFun_gaussianReal, Real.coe_toNNReal _ (sq_nonneg _), Complex.ofReal_exp]
  congr 1; push_cast; ring

theorem zb_char (hh : IsZeroBoundaryGFF U h0 P) (hU : ZBAdmissible U) (x : ESp U) :
    ∫ ω, IGBlueprint.cis (N30_2ZeroBoundaryIso.zbIso hh hU x ω) ∂P =
      (Real.exp (-‖x‖ ^ 2 / 2) : ℂ) := by
  refine (denseRange_testVector hU).induction_on x (isClosed_eq ?_ (by fun_prop)) fun φ => ?_
  · have h := (lipschitz_cis_int (P := P) (g := fun _ => (1 : ℂ)) aestronglyMeasurable_const
      (Eventually.of_forall fun _ => by simp)).continuous.comp
      (N30_2ZeroBoundaryIso.zbIso hh hU).continuous
    simpa only [Function.comp_def, one_mul] using h
  · rw [← zb_char_test hh hU φ]
    exact integral_congr_ae ((zb_test hh hU φ).mono fun ω hω => congrArg IGBlueprint.cis hω)

/-- The containment event has the same conditional probability given the
whole field and given its restriction to the observation window. -/
theorem split_containment {O : Window} (hUne : (U : Set ℂ).Nonempty) (hU : ZBAdmissible U)
    (hOU : O ≤ U) (hh : IsZeroBoundaryGFF U h0 P) {G : MeasurableSpace Ω} (hG : G ≤ mΩ)
    {A : Ω → Window} {M0 : Ω → Fld U}
    (hM0 : ∀ φ : TestOn U, ∃ g : Ω → ℝ, Measurable[G] g ∧ (fun ω => M0 ω φ) =ᵐ[P] g)
    (hchar : ∀ φ : TestOn U,
      condExp G P (fun ω => IGBlueprint.cis (h0 ω φ - M0 ω φ)) =ᵐ[P]
        fun ω => charGaussian 0 (greenCov (points (A ω)) φ φ))
    (hAU : ∀ᵐ ω ∂P, A ω ≤ U)
    {E : Set Ω} (hE : MeasurableSet[G] E)
    (hcover : ∀ᵐ ω ∂P, ω ∈ E → (U : Set ℂ) ⊆ (A ω : Set ℂ) ∪ O) :
    ∃ q : Fld O → ℝ, Measurable q ∧
      Integrable (fun ω => q (restrictField O (h0 ω))) P ∧
      ∀ B : Set (Fld U), MeasurableSet B →
        ∫ ω in h0 ⁻¹' B, q (restrictField O (h0 ω)) ∂P =
          ∫ ω in h0 ⁻¹' B, E.indicator (fun _ => (1 : ℝ)) ω ∂P := by
  letI : MeasurableSpace Ω := mΩ
  set W := N30_2ZeroBoundaryIso.zbIso hh hU with hW
  set tv := tvL hh hU with htv
  have htvd : DenseRange tv := denseRange_testVector hU
  have hWt : ∀ φ : TestOn U, (fun ω => W (tv φ) ω) =ᵐ[P] fun ω => h0 ω φ :=
    fun φ => zb_test hh hU φ
  have hEm : MeasurableSet E := hG _ hE
  let R : TestOn U → Ω → ℝ := fun φ ω => h0 ω φ - M0 ω φ
  have hRm : ∀ φ, AEMeasurable (R φ) P := by
    intro φ
    obtain ⟨g, hg, he⟩ := hM0 φ
    exact (hh.process.measurable φ).aemeasurable.sub
      ((hg.mono hG le_rfl).aemeasurable.congr he.symm)
  let F : ESp U → Ω → ℝ := fun x ω => Real.exp (-‖prj U (A ω) x‖ ^ 2 / 2)
  have hF1 : ∀ x ω, ‖(F x ω : ℂ)‖ ≤ 1 := by
    intro x ω
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ‖prj U (A ω) x‖])
  have hFc : ∀ ω, Continuous fun x => F x ω := fun ω =>
    Real.continuous_exp.comp ((((prj U (A ω)).continuous.norm.pow 2).neg).div_const 2)
  have hT : ∀ φ : TestOn U, condExp G P (fun ω => IGBlueprint.cis (R φ ω)) =ᵐ[P]
      fun ω => (F (tv φ) ω : ℂ) := by
    intro φ
    filter_upwards [hchar φ, hAU] with ω hω hle
    rw [hω]
    have hcov : ‖prj U (A ω) (tv φ)‖ ^ 2 = greenCov (points (A ω)) φ φ :=
      N25_1.norm_sq_proj_supportedEnergy hU hle φ
    unfold charGaussian
    simp only [F, hcov, Complex.ofReal_exp]
    congr 1; push_cast; ring
  have hFm : ∀ x, AEStronglyMeasurable (fun ω => (F x ω : ℂ)) P := by
    intro x
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 (htvd x)
    choose φ hφ using hu
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n ω => (F (tv (φ n)) ω : ℂ)) (fun n => ?_) (Eventually.of_forall fun ω => ?_)
    · exact (stronglyMeasurable_condExp.mono hG).aestronglyMeasurable.congr (hT (φ n))
    · have h1 : Tendsto (fun n => tv (φ n)) atTop (𝓝 x) := by simpa only [hφ] using hlim
      exact (Complex.continuous_ofReal.tendsto _).comp (((hFc ω).tendsto x).comp h1)
  have hRint : ∀ φ, Integrable (fun ω => IGBlueprint.cis (R φ ω)) P := fun φ =>
    (integrable_const (1 : ℝ)).mono'
      (continuous_cis'.comp_aestronglyMeasurable (hRm φ).aestronglyMeasurable)
      (Eventually.of_forall fun ω => (norm_cis _).le)
  have hsq : ∀ φ, ∫⁻ ω, ENNReal.ofReal (R φ ω ^ 2) ∂P ≤ ENNReal.ofReal (‖tv φ‖ ^ 2) := by
    intro φ
    refine lintegral_sq_le_of_cos (hRm φ) (sq_nonneg _) fun t => ?_
    have hRs : ∀ ω, R (t • φ) ω = t * R φ ω := fun ω => by
      simp only [R, map_smul, smul_eq_mul]; ring
    have h1 : ∫ ω, IGBlueprint.cis (t * R φ ω) ∂P = ∫ ω, (F (t • tv φ) ω : ℂ) ∂P := by
      simp_rw [← hRs, ← map_smul tv]
      rw [← integral_condExp hG]
      exact integral_congr_ae (hT (t • φ))
    have hci : Integrable (fun ω => IGBlueprint.cis (t * R φ ω)) P :=
      (hRint (t • φ)).congr (Eventually.of_forall fun ω => by simp only [hRs])
    have hFi : Integrable (fun ω => F (t • tv φ) ω) P := by
      refine (integrable_const (1 : ℝ)).mono' ?_ (Eventually.of_forall fun ω => ?_)
      · exact (Complex.continuous_re.comp_aestronglyMeasurable (hFm (t • tv φ))).congr
          (Eventually.of_forall fun ω => Complex.ofReal_re _)
      · have h := hF1 (t • tv φ) ω
        rwa [Complex.norm_real] at h
    have h2 : ∫ ω, Real.cos (t * R φ ω) ∂P = ∫ ω, F (t • tv φ) ω ∂P := by
      have h3 := congrArg Complex.re h1
      rw [integral_complex_ofReal, Complex.ofReal_re] at h3
      rw [← h3]
      refine Eq.trans (integral_congr_ae (Eventually.of_forall fun ω => ?_)) (integral_re hci)
      change Real.cos _ = (IGBlueprint.cis (t * R φ ω)).re
      unfold IGBlueprint.cis
      rw [Complex.exp_ofReal_mul_I_re]
    rw [h2]
    have h4 : ∀ ω, 1 - t ^ 2 * ‖tv φ‖ ^ 2 / 2 ≤ F (t • tv φ) ω := by
      intro ω
      have hn : ‖prj U (A ω) (t • tv φ)‖ ^ 2 ≤ t ^ 2 * ‖tv φ‖ ^ 2 := by
        refine (pow_le_pow_left₀ (norm_nonneg _) (norm_prj_le _ _) 2).trans_eq ?_
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      have h5 := Real.add_one_le_exp (-‖prj U (A ω) (t • tv φ)‖ ^ 2 / 2)
      simp only [F]
      linarith
    have h6 := integral_mono (integrable_const _) hFi h4
    rwa [integral_const, probReal_univ, one_smul] at h6
  have hR2 : ∀ φ, MemLp (R φ) 2 P := by
    intro φ
    refine (memLp_two_iff_integrable_sq (hRm φ).aestronglyMeasurable).2
      ⟨(hRm φ).aestronglyMeasurable.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω => sq_nonneg _)]
    exact (hsq φ).trans_lt ENNReal.ofReal_lt_top
  let Rlin : TestOn U →ₗ[ℝ] Lp ℝ 2 P :=
    { toFun := fun φ => (hR2 φ).toLp _
      map_add' := fun φ ψ => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ (Eventually.of_forall fun ω => ?_)
        simp only [R, map_add, Pi.add_apply]; ring
      map_smul' := fun t φ => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ (Eventually.of_forall fun ω => ?_)
        simp only [R, map_smul, Pi.smul_apply, smul_eq_mul]; ring }
  have hRn : ∀ φ, ‖Rlin φ‖ ≤ 1 * ‖tv φ‖ := by
    intro φ
    rw [one_mul]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have e : ∫ ω, ⟪Rlin φ ω, Rlin φ ω⟫ ∂P = ∫ ω, R φ ω ^ 2 ∂P := by
      refine integral_congr_ae ((hR2 φ).coeFn_toLp.mono fun ω hω => ?_)
      change ⟪((hR2 φ).toLp _) ω, ((hR2 φ).toLp _) ω⟫ = _
      rw [hω]
      exact (real_inner_self_eq_norm_sq _).trans (by rw [Real.norm_eq_abs, sq_abs])
    rw [e, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => sq_nonneg _)
      ((hRm φ).aestronglyMeasurable.pow 2)]
    exact ENNReal.toReal_le_of_le_ofReal (sq_nonneg _) (hsq φ)
  let Rop : ESp U →L[ℝ] Lp ℝ 2 P := Rlin.extendOfNorm tv
  have hRop : ∀ φ, Rop (tv φ) = Rlin φ := fun φ => LinearMap.extendOfNorm_eq htvd ⟨1, hRn⟩ φ
  have hRopae : ∀ φ, (fun ω => Rop (tv φ) ω) =ᵐ[P] R φ := fun φ => by
    rw [hRop]; exact (hR2 φ).coeFn_toLp
  have hid : ∀ (x : ESp U) (f : Ω → ℂ), StronglyMeasurable[G] f → (∀ ω, ‖f ω‖ ≤ 1) →
      ∫ ω, f ω * IGBlueprint.cis (Rop x ω) ∂P = ∫ ω, f ω * (F x ω : ℂ) ∂P := by
    intro x f hf hfb
    have hfm : AEStronglyMeasurable f P := (hf.mono hG).aestronglyMeasurable
    refine htvd.induction_on x (isClosed_eq ?_ ?_) fun φ => ?_
    · exact (lipschitz_cis_int (P := P) hfm (Eventually.of_forall hfb)).continuous.comp
        Rop.continuous
    · refine continuous_of_dominated (bound := fun _ => (1 : ℝ))
        (fun y => hfm.mul (hFm y)) (fun y => Eventually.of_forall fun ω => ?_)
        (integrable_const _) (Eventually.of_forall fun ω => ?_)
      · rw [norm_mul]
        exact mul_le_one₀ (hfb ω) (norm_nonneg _) (hF1 y ω)
      · exact continuous_const.mul (Complex.continuous_ofReal.comp (hFc ω))
    · have h1 : ∫ ω, f ω * IGBlueprint.cis (Rop (tv φ) ω) ∂P =
          ∫ ω, f ω * IGBlueprint.cis (R φ ω) ∂P :=
        integral_congr_ae ((hRopae φ).mono fun ω hω => by simp only [hω])
      have hfi : Integrable (fun ω => f ω * IGBlueprint.cis (R φ ω)) P :=
        (hRint φ).bdd_mul (c := 1) hfm (Eventually.of_forall hfb)
      have h2 := condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ)
        (μ := P) (m := G) hf hfi (hRint φ)
      rw [h1, ← integral_condExp hG]
      refine integral_congr_ae ?_
      filter_upwards [h2, hT φ] with ω a b
      simp only [ContinuousLinearMap.mul_apply'] at a
      rw [a, b]
  let M0op : ESp U →L[ℝ] Lp ℝ 2 P := W.toContinuousLinearMap - Rop
  have hM0ae : ∀ φ, (fun ω => M0op (tv φ) ω) =ᵐ[P] fun ω => M0 ω φ := by
    intro φ
    change (fun ω => (W (tv φ) - Rop (tv φ) : Lp ℝ 2 P) ω) =ᵐ[P] _
    filter_upwards [Lp.coeFn_sub (W (tv φ)) (Rop (tv φ)), hWt φ, hRopae φ] with ω a b c
    rw [a, Pi.sub_apply, b, c]; simp only [R]; ring
  have hM0G : ∀ x, AEStronglyMeasurable[G] (fun ω => M0op x ω) P := by
    intro x
    refine htvd.induction_on x ?_ fun φ => ?_
    · exact (isClosed_aestronglyMeasurable (F := ℝ) (p := 2) (μ := P) hG).preimage M0op.continuous
    · obtain ⟨g, hg, he⟩ := hM0 φ
      exact ⟨g, hg.stronglyMeasurable, (hM0ae φ).trans he⟩
  have hsum : ∀ x, ∀ᵐ ω ∂P, W x ω = M0op x ω + Rop x ω := by
    intro x
    filter_upwards [Lp.coeFn_sub (W x) (Rop x)] with ω a
    change W x ω = (W x - Rop x : Lp ℝ 2 P) ω + Rop x ω
    rw [a, Pi.sub_apply]; ring
  let σ : MeasurableSpace Ω := MeasurableSpace.comap (fun ω => restrictField O (h0 ω)) inferInstance
  letI : MeasurableSpace Ω := mΩ
  have hrm : Measurable fun ω => restrictField O (h0 ω) :=
    (N25_2.measurable_restrictField hOU).comp hh.measurable
  have hσ : σ ≤ mΩ := hrm.comap_le
  let Zr : Ω → ℝ := condExp σ P (E.indicator fun _ => (1 : ℝ))
  have hZrσ : StronglyMeasurable[σ] Zr := stronglyMeasurable_condExp
  have hZrm : Measurable Zr := (hZrσ.mono hσ).measurable
  have hIi : Integrable (E.indicator fun _ => (1 : ℝ)) P := (integrable_const 1).indicator hEm
  have hZr1 : ∀ᵐ ω ∂P, ‖Zr ω‖ ≤ 1 := by
    have h := ae_bdd_condExp_of_ae_bdd (m := σ) (μ := P) (R := 1)
      (f := E.indicator fun _ => (1 : ℝ)) (Eventually.of_forall fun ω => by
        by_cases hω : ω ∈ E <;> simp [hω])
    exact h.mono fun ω hω => by simpa [Real.norm_eq_abs] using hω
  have hchars : ∀ ψ : TestOn U, ∫ ω, ((E.indicator (fun _ => (1 : ℝ)) ω - Zr ω : ℝ) : ℂ) *
      IGBlueprint.cis (h0 ω ψ) ∂P = 0 := by
    intro ψ
    let S : Set (TestOn U) := {φ | tsupport (φ : ℂ → ℝ) ⊆ (O : Set ℂ)}
    let H : Submodule ℝ (ESp U) := (Submodule.span ℝ (tv '' S)).topologicalClosure
    haveI : CompleteSpace H := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    set u : ESp U := H.starProjection (tv ψ) with hu
    set v : ESp U := tv ψ - u with hv
    have huH : u ∈ H := H.starProjection_apply_mem _
    have hvH : v ∈ Hᗮ := H.sub_starProjection_mem_orthogonal _
    have huv : ⟪u, v⟫ = 0 := (Submodule.mem_orthogonal _ _).1 hvH u huH
    have htvH : ∀ φ ∈ S, tv φ ∈ H := fun φ hφ =>
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨φ, hφ, rfl⟩)
    have hvanish : ∀ φ : TestOn U, tsupport (φ : ℂ → ℝ) ⊆ (O : Set ℂ) →
        ⟪testVector φ, v⟫ = 0 := fun φ hφ =>
      (Submodule.mem_orthogonal _ _).1 hvH (tv φ) (htvH φ hφ)
    have hsplitE : ∀ᵐ ω ∂P, ω ∈ E →
        prj U (A ω) v = v ∧ ‖prj U (A ω) (u + v)‖ ^ 2 = ‖prj U (A ω) u‖ ^ 2 + ‖v‖ ^ 2 := by
      filter_upwards [hcover] with ω hc hω
      have h1 : prj U (A ω) v = v :=
        prj_of_mem _ (mem_supported_of_vanish hUne hU (hc hω) v hvanish)
      refine ⟨h1, ?_⟩
      rw [map_add, h1, norm_add_sq_real, inner_prj, h1, huv]; ring
    set c : ℝ := Real.exp (-‖v‖ ^ 2 / 2) with hc
    have hFt : ∀ t : ℝ, ∀ᵐ ω ∂P, ω ∈ E → F (t • v) ω = Real.exp (-(t ^ 2 * ‖v‖ ^ 2) / 2) := by
      intro t
      filter_upwards [hsplitE] with ω h hω
      simp only [F, map_smul, (h hω).1, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    obtain ⟨mv, hmv, hmve⟩ := hM0G v
    obtain ⟨mu, hmu, hmue⟩ := hM0G u
    have hmv0 : ∀ᵐ ω ∂P, ω ∈ E → mv ω = 0 := by
      have hXm : Measurable fun ω => W v ω := (Lp.stronglyMeasurable (W v)).measurable
      have hrm' : Measurable fun ω => Rop v ω := (Lp.stronglyMeasurable (Rop v)).measurable
      refine known_part_zero (X := fun ω => W v ω) (r := fun ω => Rop v ω) (σ := (‖v‖ ^ 2).toNNReal)
        hXm hrm' ?_ hG hE hmv.measurable ?_ ?_
      · haveI : IsProbabilityMeasure (P.map fun ω => W v ω) :=
          (Measure.isProbabilityMeasure_map_iff hXm.aemeasurable).2 inferInstance
        refine Measure.ext_of_charFun (funext fun t => ?_)
        rw [charFun_gaussianReal, charFun_apply_real, integral_map hXm.aemeasurable (by fun_prop)]
        have h1 : ∫ ω, Complex.exp ((t : ℂ) * (W v ω : ℂ) * Complex.I) ∂P =
            ∫ ω, IGBlueprint.cis (W (t • v) ω) ∂P := by
          refine integral_congr_ae ?_
          rw [map_smul]
          filter_upwards [Lp.coeFn_smul t (W v)] with ω a
          unfold IGBlueprint.cis; rw [a, Pi.smul_apply, smul_eq_mul]; push_cast; ring_nf
        rw [h1, zb_char hh hU, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
          Real.coe_toNNReal _ (sq_nonneg _), Complex.ofReal_exp]
        congr 1; push_cast; ring
      · filter_upwards [hsum v, hmve] with ω a b
        rw [a, b]
      · intro S' hS' t
        rw [Real.coe_toNNReal _ (sq_nonneg _)]
        have hSE : MeasurableSet[G] (S' ∩ E) := hS'.inter hE
        have hSEm : MeasurableSet (S' ∩ E) := hG _ hSE
        have h1 := hid (t • v) ((S' ∩ E).indicator fun _ => (1 : ℂ))
          (stronglyMeasurable_const.indicator hSE) (fun ω => by
            by_cases hω : ω ∈ S' ∩ E <;> simp [hω])
        have h2 : ∫ ω, (S' ∩ E).indicator (fun _ => (1 : ℂ)) ω *
              IGBlueprint.cis (Rop (t • v) ω) ∂P =
            ∫ ω in S' ∩ E, IGBlueprint.cis (t * Rop v ω) ∂P := by
          rw [← integral_indicator hSEm]
          refine integral_congr_ae ?_
          rw [map_smul]
          filter_upwards [Lp.coeFn_smul t (Rop v)] with ω a
          by_cases hω : ω ∈ S' ∩ E
          · rw [indicator_of_mem hω, indicator_of_mem hω, one_mul, a, Pi.smul_apply, smul_eq_mul]
          · rw [indicator_of_notMem hω, indicator_of_notMem hω, zero_mul]
        have h3 : ∫ ω, (S' ∩ E).indicator (fun _ => (1 : ℂ)) ω * (F (t • v) ω : ℂ) ∂P =
            ∫ _ω in S' ∩ E, (Real.exp (-(t ^ 2 * ‖v‖ ^ 2) / 2) : ℂ) ∂P := by
          rw [← integral_indicator hSEm]
          refine integral_congr_ae ?_
          filter_upwards [hFt t] with ω a
          by_cases hω : ω ∈ S' ∩ E
          · rw [indicator_of_mem hω, indicator_of_mem hω, one_mul, a hω.2]
          · rw [indicator_of_notMem hω, indicator_of_notMem hω, zero_mul]
        rw [h2, h3, setIntegral_const, Complex.real_smul] at h1
        exact h1
    -- the known coordinate is measurable for the restricted field
    have huσ : AEStronglyMeasurable[σ] (fun ω => W u ω) P := by
      let T : Submodule ℝ (ESp U) := (lpMeas ℝ ℝ σ 2 P).comap W.toLinearMap
      have hTc : IsClosed (T : Set (ESp U)) :=
        (isClosed_aestronglyMeasurable (F := ℝ) (p := 2) (μ := P) hσ).preimage W.continuous
      have hHT : H ≤ T := by
        refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) hTc
        rintro _ ⟨φ, hφ, rfl⟩
        change W _ ∈ lpMeas ℝ ℝ σ 2 P
        refine (mem_lpMeas_iff_aestronglyMeasurable (𝕜 := ℝ)).2 ?_
        let χ : Test O := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩
        have he : ∀ ω, restrictField O (h0 ω) χ = h0 ω φ := by
          intro ω
          rw [N2_3R.restrictField_apply hOU]
          congr 1
          have hs := Classical.epsilon_spec (p := fun ψ' : Test U => ∀ z, ψ' z = χ z)
            ⟨φ, fun z => rfl⟩
          exact DFunLike.ext _ _ hs
        have hm : Measurable[σ] fun ω => h0 ω φ := by
          have h1 : Measurable[σ] fun ω => restrictField O (h0 ω) χ :=
            (measurable_distOn_apply χ).comp (comap_measurable _)
          simpa only [he] using h1
        exact hm.stronglyMeasurable.aestronglyMeasurable.congr (hWt φ).symm
      exact (mem_lpMeas_iff_aestronglyMeasurable (𝕜 := ℝ)).1 (hHT huH)
    obtain ⟨wu, hwu, hwue⟩ := huσ
    -- the invisible coordinate is independent of the restricted field
    have hXv : Measurable fun ω => W v ω := (Lp.stronglyMeasurable (W v)).measurable
    have hind : condExp σ P (fun ω => IGBlueprint.cis (W v ω)) =ᵐ[P] fun _ => (c : ℂ) := by
      have hci : Integrable (fun ω => IGBlueprint.cis (W v ω)) P :=
        (integrable_const (1 : ℝ)).mono' (aesm_cis (W v))
          (Eventually.of_forall fun ω => (norm_cis _).le)
      refine (ae_eq_condExp_of_forall_setIntegral_eq hσ hci
        (fun _ _ _ => integrableOn_const (measure_ne_top _ _)) (fun s hs _ => ?_)
        stronglyMeasurable_const.aestronglyMeasurable).symm
      obtain ⟨B, hB, rfl⟩ := hs
      have hg : ∫ ω in (fun ω => restrictField O (h0 ω)) ⁻¹' B,
          (IGBlueprint.cis (W v ω) - (c : ℂ)) ∂P = 0 := by
        refine setIntegral_zero_of_characters (V := O) hrm
          ((continuous_cis'.measurable.comp hXv).sub_const _) (hci.sub (integrable_const _))
          (fun χ => ?_) hB
        let φ : TestOn U := asTest U χ
        have hs := Classical.epsilon_spec (p := fun ψ' : Test U => ∀ z, ψ' z = χ z)
          ⟨⟨χ, χ.contDiff, χ.hasCompactSupport, χ.tsupport_subset.trans hOU⟩, fun z => rfl⟩
        have hφS : φ ∈ S := by
          have e : (φ : ℂ → ℝ) = (χ : ℂ → ℝ) := funext hs
          change tsupport (φ : ℂ → ℝ) ⊆ (O : Set ℂ)
          rw [e]; exact χ.tsupport_subset
        have he : ∀ ω, restrictField O (h0 ω) χ = h0 ω φ := fun ω => by
          rw [N2_3R.restrictField_apply hOU]
        have horth : ⟪v, tv φ⟫ = 0 := by
          rw [real_inner_comm]; exact hvanish φ hφS
        have h1 : ∫ ω, IGBlueprint.cis (W v ω) * IGBlueprint.cis (h0 ω φ) ∂P =
            (Real.exp (-‖v + tv φ‖ ^ 2 / 2) : ℂ) := by
          rw [← zb_char hh hU (v + tv φ), map_add]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_add (W v) (W (tv φ)), hWt φ] with ω a b
          rw [a, Pi.add_apply, b, cis_add']
        have h2 : ∫ ω, IGBlueprint.cis (h0 ω φ) ∂P = (Real.exp (-‖tv φ‖ ^ 2 / 2) : ℂ) :=
          zb_char_test hh hU φ
        have hi0 : Integrable (fun ω => IGBlueprint.cis (h0 ω φ)) P :=
          (integrable_const (1 : ℝ)).mono' (continuous_cis'.comp_aestronglyMeasurable
            (hh.process.measurable φ).aestronglyMeasurable)
            (Eventually.of_forall fun ω => (norm_cis _).le)
        have hi1 : Integrable (fun ω => IGBlueprint.cis (W v ω) * IGBlueprint.cis (h0 ω φ)) P :=
          hi0.bdd_mul (c := 1) (aesm_cis (W v))
            (Eventually.of_forall fun ω => (norm_cis _).le)
        simp only [he, sub_mul, Function.comp_apply]
        rw [integral_sub hi1 (hi0.const_mul _), integral_const_mul, h1, h2, hc,
          ← Complex.ofReal_mul, ← Real.exp_add, norm_add_sq_real, horth, sub_eq_zero]
        congr 2; ring
      rw [integral_sub hci.integrableOn (integrableOn_const (measure_ne_top _ _)), sub_eq_zero]
        at hg
      exact hg.symm
    have hfree : ∀ f : Ω → ℂ, AEStronglyMeasurable[σ] f P → (∀ᵐ ω ∂P, ‖f ω‖ ≤ 1) →
        ∫ ω, f ω * IGBlueprint.cis (W v ω) ∂P = (c : ℂ) * ∫ ω, f ω ∂P := by
      intro f hf hfb
      have hci : Integrable (fun ω => IGBlueprint.cis (W v ω)) P :=
        (integrable_const (1 : ℝ)).mono' (aesm_cis (W v))
          (Eventually.of_forall fun ω => (norm_cis _).le)
      have hfi := integrable_mul_cis (hf.mono hσ) hfb (W v)
      have h2 := condExp_bilin_of_aestronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ)
        (μ := P) (m := σ) hf hfi hci
      rw [← integral_condExp hσ, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [h2, hind] with ω a b
      simp only [ContinuousLinearMap.mul_apply'] at a
      rw [a, b, mul_comm]
    have hWψ : ∀ᵐ ω ∂P, IGBlueprint.cis (h0 ω ψ) =
        IGBlueprint.cis (wu ω) * IGBlueprint.cis (W v ω) := by
      have e : tv ψ = u + v := by rw [hv]; abel
      filter_upwards [hWt ψ, Lp.coeFn_add (W u) (W v), hwue] with ω a b d
      rw [← a, e, map_add, b, Pi.add_apply, cis_add', d]
    have hwum : AEStronglyMeasurable[σ] (fun ω => IGBlueprint.cis (wu ω)) P :=
      (continuous_cis'.comp_stronglyMeasurable hwu).aestronglyMeasurable
    have hZc : AEStronglyMeasurable[σ] (fun ω => (Zr ω : ℂ)) P :=
      (Complex.continuous_ofReal.comp_stronglyMeasurable hZrσ).aestronglyMeasurable
    -- the side of the conditional probability
    have hZside : ∫ ω, (Zr ω : ℂ) * IGBlueprint.cis (h0 ω ψ) ∂P =
        (c : ℂ) * ∫ ω in E, IGBlueprint.cis (wu ω) ∂P := by
      have h1 : ∫ ω, (Zr ω : ℂ) * IGBlueprint.cis (h0 ω ψ) ∂P =
          ∫ ω, ((Zr ω : ℂ) * IGBlueprint.cis (wu ω)) * IGBlueprint.cis (W v ω) ∂P :=
        integral_congr_ae (hWψ.mono fun ω hω => by simp only [hω, mul_assoc])
      rw [h1, hfree (fun ω => (Zr ω : ℂ) * IGBlueprint.cis (wu ω)) (hZc.mul hwum)
        (hZr1.mono fun ω hω => by rw [norm_mul, norm_cis, mul_one, Complex.norm_real]; exact hω)]
      congr 1
      have hgi : Integrable ((E.indicator fun _ => (1 : ℝ)) • fun ω => IGBlueprint.cis (wu ω)) P := by
        refine (integrable_const (1 : ℝ)).mono'
          (hIi.aestronglyMeasurable.smul (hwum.mono hσ)) (Eventually.of_forall fun ω => ?_)
        rw [Pi.smul_apply', norm_smul, norm_cis, mul_one]
        by_cases hω : ω ∈ E <;> simp [hω]
      have h2 := condExp_smul_of_aestronglyMeasurable_right (μ := P) (m := σ) hIi hgi hwum
      have h3 : ∫ ω, (Zr ω : ℂ) * IGBlueprint.cis (wu ω) ∂P =
          ∫ ω, (E.indicator (fun _ => (1 : ℝ)) ω) • IGBlueprint.cis (wu ω) ∂P := by
        refine Eq.trans ?_ (integral_condExp (μ := P) (m := σ) hσ)
        refine integral_congr_ae (h2.mono fun ω hω => ?_)
        rw [show (fun ω => (E.indicator (fun _ => (1 : ℝ)) ω) • IGBlueprint.cis (wu ω)) =
          (E.indicator fun _ => (1 : ℝ)) • fun ω => IGBlueprint.cis (wu ω) from rfl, hω,
          Pi.smul_apply', Complex.real_smul]
      rw [h3, ← integral_indicator hEm]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      by_cases hω : ω ∈ E <;> simp [hω]
    -- the side of the event
    have hEside : ∫ ω in E, IGBlueprint.cis (h0 ω ψ) ∂P =
        (c : ℂ) * ∫ ω in E, IGBlueprint.cis (wu ω) ∂P := by
      set f : Ω → ℂ := E.indicator (fun ω => IGBlueprint.cis (mu ω)) with hf
      have hfm : StronglyMeasurable[G] f :=
        (continuous_cis'.comp_stronglyMeasurable hmu).indicator hE
      have hfb : ∀ ω, ‖f ω‖ ≤ 1 := fun ω => by
        by_cases hω : ω ∈ E <;> simp [hf, hω, norm_cis]
      have h1 : ∫ ω in E, IGBlueprint.cis (h0 ω ψ) ∂P =
          ∫ ω, f ω * IGBlueprint.cis (Rop (tv ψ) ω) ∂P := by
        rw [← integral_indicator hEm]
        refine integral_congr_ae ?_
        have e : tv ψ = u + v := by rw [hv]; abel
        have hM : ∀ᵐ ω ∂P, M0op (tv ψ) ω = M0op u ω + M0op v ω := by
          rw [e, map_add]
          exact (Lp.coeFn_add (M0op u) (M0op v)).mono fun ω hω => hω
        filter_upwards [hWt ψ, hsum (tv ψ), hM, hmue, hmve, hmv0] with ω a b d e1 e2 e3
        by_cases hω : ω ∈ E
        · rw [indicator_of_mem hω, hf, indicator_of_mem hω, ← cis_add', ← a, b, d, e2, e3 hω,
            add_zero, e1]
        · rw [indicator_of_notMem hω, hf, indicator_of_notMem hω, zero_mul]
      have h2 : ∫ ω, f ω * (F (tv ψ) ω : ℂ) ∂P = (c : ℂ) * ∫ ω, f ω * (F u ω : ℂ) ∂P := by
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [hsplitE] with ω h
        by_cases hω : ω ∈ E
        · have e : tv ψ = u + v := by rw [hv]; abel
          have hFF : F (tv ψ) ω = c * F u ω := by
            simp only [F, hc]
            rw [e, (h hω).2, ← Real.exp_add]; ring_nf
          rw [hFF]; push_cast; ring
        · simp [hf, hω]
      have h3 : ∫ ω, f ω * IGBlueprint.cis (Rop u ω) ∂P = ∫ ω in E, IGBlueprint.cis (wu ω) ∂P := by
        rw [← integral_indicator hEm]
        refine integral_congr_ae ?_
        filter_upwards [hsum u, hmue, hwue] with ω b e1 d
        by_cases hω : ω ∈ E
        · rw [indicator_of_mem hω, hf, indicator_of_mem hω, ← cis_add', ← d, b, e1]
        · rw [indicator_of_notMem hω, hf, indicator_of_notMem hω, zero_mul]
      rw [h1, hid (tv ψ) f hfm hfb, h2, ← hid u f hfm hfb, h3]
    have hhm : AEStronglyMeasurable (fun ω => IGBlueprint.cis (h0 ω ψ)) P :=
      continuous_cis'.comp_aestronglyMeasurable (hh.process.measurable ψ).aestronglyMeasurable
    have hi0 : Integrable (fun ω => IGBlueprint.cis (h0 ω ψ)) P :=
      (integrable_const (1 : ℝ)).mono' hhm (Eventually.of_forall fun ω => (norm_cis _).le)
    have hZi : Integrable (fun ω => (Zr ω : ℂ) * IGBlueprint.cis (h0 ω ψ)) P :=
      hi0.bdd_mul (c := 1) (hZc.mono hσ) (hZr1.mono fun ω hω => by rwa [Complex.norm_real])
    have e : ∀ ω, ((E.indicator (fun _ => (1 : ℝ)) ω - Zr ω : ℝ) : ℂ) *
        IGBlueprint.cis (h0 ω ψ) =
        E.indicator (fun ω => IGBlueprint.cis (h0 ω ψ)) ω -
          (Zr ω : ℂ) * IGBlueprint.cis (h0 ω ψ) := fun ω => by
      by_cases hω : ω ∈ E <;> simp [hω, sub_mul]
    simp_rw [e]
    rw [integral_sub (hi0.indicator hEm) hZi, integral_indicator hEm, hEside, hZside, sub_self]
  obtain ⟨q, hq, hqe⟩ := hZrσ.measurable.exists_eq_measurable_comp
  have hqZ : ∀ ω, q (restrictField O (h0 ω)) = Zr ω := fun ω => (congrFun hqe ω).symm
  refine ⟨q, hq, ?_, fun B hB => ?_⟩
  · simp_rw [hqZ]; exact integrable_condExp
  have hzero : ∫ ω in h0 ⁻¹' B, (E.indicator (fun _ => (1 : ℝ)) ω - Zr ω) ∂P = 0 := by
    have hgm : Measurable fun ω => E.indicator (fun _ => (1 : ℝ)) ω - Zr ω :=
      (measurable_const.indicator hEm).sub hZrm
    have h1 := setIntegral_zero_of_characters (P := P) (V := U) hh.measurable
      (g := fun ω => ((E.indicator (fun _ => (1 : ℝ)) ω - Zr ω : ℝ) : ℂ))
      (Complex.measurable_ofReal.comp hgm) (hIi.sub integrable_condExp).ofReal hchars hB
    rw [integral_complex_ofReal] at h1
    exact_mod_cast h1
  rw [integral_sub hIi.integrableOn integrable_condExp.integrableOn, sub_eq_zero] at hzero
  simp_rw [hqZ]
  exact hzero.symm

/-! ### Transfer to the original experiment -/

/-- A conditional probability given a completed observation can be checked on
the events of the observation itself. -/
theorem condExp_readSigma_of_comap {H : Type} [MeasurableSpace H] {F : Ω → H} (hF : Measurable F)
    {Y k : Ω → ℝ} (hY : Integrable Y P) (hk : Integrable k P)
    (hkm : Measurable[MeasurableSpace.comap F inferInstance] k)
    (h : ∀ S : Set H, MeasurableSet S → ∫ ω in F ⁻¹' S, k ω ∂P = ∫ ω in F ⁻¹' S, Y ω ∂P) :
    condExp (readSigma P F) P Y =ᵐ[P] k := by
  have hle : readSigma P F ≤ mΩ := MeasurableSpace.generateFrom_le fun _ h => h.1
  have hco : MeasurableSpace.comap F inferInstance ≤ readSigma P F := by
    rintro s ⟨S, hS, rfl⟩
    exact MeasurableSpace.measurableSet_generateFrom
      ⟨hF hS, F ⁻¹' S, ⟨S, hS, rfl⟩, Eventually.of_forall fun _ => Iff.rfl⟩
  have hknown : ∀ s, MeasurableSet[readSigma P F] s →
      ∃ t, MeasurableSet[MeasurableSpace.comap F inferInstance] t ∧ s =ᵐ[P] t := by
    intro s hs
    obtain ⟨t, ht, hst⟩ := N30_2ReadIndependence.known_of_readSigma (P := P) F hs
    exact ⟨t, ht, hst.mono fun ω hω => propext hω⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq hle hY (fun _ _ _ => hk.integrableOn)
    (fun s hs _ => ?_) (hkm.mono hco le_rfl).stronglyMeasurable.aestronglyMeasurable).symm
  obtain ⟨t, ⟨S, hS, rfl⟩, hst⟩ := hknown s hs
  rw [setIntegral_congr_set hst, setIntegral_congr_set hst]
  exact h S hS

theorem measurableSet_window_le (U : Window) : MeasurableSet {V : Window | V ≤ U} := by
  have e : {V : Window | V ≤ U} = ⋂ B ∈ countableBasis ℂ,
      {V : Window | B ⊆ points V → B ⊆ points U} := by
    ext V
    simp only [mem_setOf_eq, mem_iInter]
    constructor
    · intro h B _ hB
      exact hB.trans h
    · intro h z hz
      obtain ⟨B, hB, hzB, hBV⟩ := (isBasis_countableBasis ℂ).exists_subset_of_mem_open
        (show z ∈ points V from hz) V.isOpen
      exact h B hB hBV hzB
  rw [e]
  refine MeasurableSet.biInter (countable_countableBasis ℂ) fun B hB => ?_
  by_cases hBU : B ⊆ points U
  · simp only [hBU, implies_true, setOf_true, MeasurableSet.univ]
  · have : {V : Window | B ⊆ points V → B ⊆ points U} = {V : Window | B ⊆ points V}ᶜ := by
      ext V; simp [hBU]
    rw [this]
    exact (N2_3.measurableSet_window_sub (isOpen_of_mem_countableBasis hB)).compl

theorem zeroBoundary_of_law {Q : Measure Ω} [IsProbabilityMeasure Q] {X : Ω → Fld U}
    (hX : Measurable X) {ν : Measure (Fld U)} (hν : Q.map X = ν) {c : Fld U}
    (hg : IsZeroBoundaryGFF U (fun T => T - c) ν) :
    IsZeroBoundaryGFF U (fun ω => X ω - c) Q := by
  subst hν
  have hm : ∀ φ : TestOn U, Measurable fun T : Fld U => (T - c) φ := fun φ =>
    hg.process.measurable φ
  refine ⟨(N25_2.measurable_sub_fld c).comp hX, ⟨fun φ => (hm φ).comp hX, ⟨fun I => ?_⟩,
    fun φ => ?_, fun φ ψ => ?_⟩⟩
  · have hI : Measurable fun T : Fld U => I.restrict fun φ => (T - c) φ :=
      measurable_pi_iff.2 fun φ => hm φ.1
    have h := (hg.process.gaussian.hasGaussianLaw I).isGaussian_map
    rw [Measure.map_map hI hX] at h
    exact ⟨(hI.comp hX).aemeasurable, h⟩
  · have h := hg.process.centered φ
    rw [integral_map hX.aemeasurable (hm φ).aestronglyMeasurable] at h
    exact h
  · rw [← hg.process.covariance_eq φ ψ]
    exact (covariance_map_fun (hm φ).aestronglyMeasurable (hm ψ).aestronglyMeasurable
      hX.aemeasurable).symm

/-- Proper case of 25.3, forward direction. -/
theorem containment_of_localExperiment_proper {Ω : Type} [mΩ : MeasurableSpace Ω]
    (b : Background) (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Fld b.U)
    (hG : Greenian b.U) (htop : b.U ≠ ⊤) (hm : Harmonic (points b.U) b.m)
    (hgauge : b.gauge = .absolute) (hh : HasLawOn P h b.law) (A : Ω → Window)
    (hA : AEMeasurable A P) (hal : ∀ᵐ x ∂P, b.allowed (A x))
    (hL : LocalExperiment b P h A) : Containment b P h A := by
  intro O hOU B hB
  obtain ⟨e, h', M, A', hlaw, hrecA, hMm, hrecM, _, hGreen⟩ := hL
  set Q := e.law with hQ
  have hml : LocallyIntegrableOn b.m (points b.U) :=
    hm.continuousOn.locallyIntegrableOn b.U.isOpen.measurableSet
  have hpair : AEMeasurable (fun x => (h x, A x)) P := hh.1.prodMk hA
  have hpair' : AEMeasurable (fun x => (h' x, A' x)) Q := hlaw.1
  haveI : IsProbabilityMeasure Q := by
    refine ⟨?_⟩
    have h1 : Q.map (fun x => (h' x, A' x)) univ = P.map (fun x => (h x, A x)) univ := by
      rw [hlaw.2]
    rwa [Measure.map_apply_of_aemeasurable hpair' MeasurableSet.univ,
      Measure.map_apply_of_aemeasurable hpair MeasurableSet.univ, preimage_univ, preimage_univ,
      measure_univ (μ := P)] at h1
  have hh'a : AEMeasurable h' Q := hpair'.fst
  have hA'a : AEMeasurable A' Q := hpair'.snd
  set ht := hh'a.mk h' with hht
  set hs := hh.1.mk h with hhs
  have htm : Measurable ht := hh'a.measurable_mk
  have hsm : Measurable hs := hh.1.measurable_mk
  have hte : h' =ᵐ[Q] ht := hh'a.ae_eq_mk
  have hse : h =ᵐ[P] hs := hh.1.ae_eq_mk
  have hjoint : ∀ (S : Set (Fld b.U)) (T : Set Window), MeasurableSet S → MeasurableSet T →
      Q (ht ⁻¹' S ∩ A' ⁻¹' T) = P (hs ⁻¹' S ∩ A ⁻¹' T) := by
    intro S T hS hT
    have h1 : Q.map (fun x => (h' x, A' x)) (S ×ˢ T) = P.map (fun x => (h x, A x)) (S ×ˢ T) := by
      rw [hlaw.2]
    rw [Measure.map_apply_of_aemeasurable hpair' (hS.prod hT),
      Measure.map_apply_of_aemeasurable hpair (hS.prod hT)] at h1
    refine (measure_congr ?_).trans (h1.trans (measure_congr ?_))
    · filter_upwards [hte] with x hx
      exact propext (by
        change ht x ∈ S ∧ A' x ∈ T ↔ h' x ∈ S ∧ A' x ∈ T
        rw [hx])
    · filter_upwards [hse] with x hx
      exact propext (by
        change h x ∈ S ∧ A x ∈ T ↔ hs x ∈ S ∧ A x ∈ T
        rw [hx])
  have hlawh : Q.map ht = P.map hs := by
    refine Measure.ext fun S hS => ?_
    rw [Measure.map_apply htm hS, Measure.map_apply hsm hS]
    simpa using hjoint S univ hS MeasurableSet.univ
  have hlawg : Q.map ht = gffLaw b.U b.m := by
    rw [hlawh, ← Measure.map_congr hse, hh.2]
    exact if_neg htop
  set c : Fld b.U := regular b.U b.m with hc
  have hzb : IsZeroBoundaryGFF b.U (fun x => ht x - c) Q := by
    refine zeroBoundary_of_law htm hlawg ?_
    exact ((N25_2.gff_iff hml).1 (N25_2.gff_gffLaw hG.2 hml)).2.2
  set 𝔊 := readSigma Q (fun x => (A' x, b.gauge.pin (M x))) with h𝔊
  letI : MeasurableSpace e.space := e.sigma
  have h𝔊le : 𝔊 ≤ e.sigma := MeasurableSpace.generateFrom_le fun _ h => h.1
  have hM0 : ∀ φ : TestOn b.U, ∃ g : e.space → ℝ, Measurable[𝔊] g ∧
      (fun x => (M x - c) φ) =ᵐ[Q] g := by
    intro φ
    have hcut : ∀ q : ℚ, Known Q 𝔊 {x | M x φ < (q : ℝ)} := fun q => by
      have h1 := hrecM.2 {T : Fld b.U | T φ < (q : ℝ)}
        (measurableSet_lt (measurable_distOn_apply φ) measurable_const)
      have e : (b.gauge.pin ∘ M) ⁻¹' {T : Fld b.U | T φ < (q : ℝ)} = {x | M x φ < (q : ℝ)} := by
        ext x
        simp only [mem_preimage, Function.comp_apply, hgauge, Gauge.pin, mem_setOf_eq, id_eq]
      rwa [e] at h1
    obtain ⟨g, hg, hge⟩ := N30_2KnownMean.exists_measurable_of_known_cuts hcut
    exact ⟨fun x => g x - c φ, hg.sub_const _, hge.mono fun x hx => by
      have hx' : M x φ = g x := hx
      change M x φ - c φ = g x - c φ
      rw [hx']⟩
  have hchar : ∀ φ : TestOn b.U,
      condExp 𝔊 Q (fun x => IGBlueprint.cis ((ht x - c) φ - (M x - c) φ)) =ᵐ[Q]
        fun x => charGaussian 0 (greenCov (points (A' x)) φ φ) := by
    intro φ
    refine (condExp_congr_ae (hte.mono fun x hx => ?_)).trans (hGreen.2.2 φ)
    change IGBlueprint.cis ((ht x φ - c φ) - (M x φ - c φ)) = IGBlueprint.cis (h' x φ - M x φ)
    rw [hx]; congr 1; ring
  have hAU : ∀ᵐ x ∂Q, A' x ≤ b.U := by
    have h1 : ∀ᵐ V ∂(P.map A), V ≤ b.U :=
      (ae_map_iff hA (measurableSet_window_le b.U)).2 (hal.mono fun x hx => hx.1)
    have h2 : Q.map A' = P.map A := by
      refine Measure.ext fun T hT => ?_
      rw [Measure.map_apply_of_aemeasurable hA'a hT, Measure.map_apply_of_aemeasurable hA hT]
      simpa using hjoint univ T MeasurableSet.univ hT
    rw [← h2] at h1
    exact ae_of_ae_map hA'a h1
  set 𝔈 : Set Window := {V | b.wall V ⊆ points O ∧ V ∈ B} with h𝔈
  have h𝔈m : MeasurableSet 𝔈 :=
    (N30_2ContainmentEvent.measurableSet_wall_subset_open b.U O.isOpen).inter hB
  obtain ⟨E, hE, hEe⟩ := hrecA.2 𝔈 h𝔈m
  have hcover : ∀ᵐ x ∂Q, x ∈ E → (b.U : Set ℂ) ⊆ (A' x : Set ℂ) ∪ O := by
    filter_upwards [hEe] with x hx hxE z hz
    by_cases hzA : z ∈ (A' x : Set ℂ)
    · exact Or.inl hzA
    · exact Or.inr ((hx.2 hxE).1 ⟨hz, hzA⟩)
  obtain ⟨q, hq, hqi, hqB⟩ := split_containment (P := Q) (A := A') (M0 := fun x => M x - c)
    hG.1 hG.2 hOU hzb h𝔊le hM0 hchar hAU hE hcover
  set rc : Fld O := restrictField O c with hrc
  let q' : Fld O → ℝ := fun T => q (T - rc)
  have hq' : Measurable q' := hq.comp (N25_2.measurable_sub_fld rc)
  have hres : ∀ T : Fld b.U, restrictField O (T - c) = restrictField O T - rc := by
    intro T
    have h1 := N30_2GermPrescribed.restrict_center hOU T c
    rw [hrc, h1]; abel
  have hrm : Measurable (restrictField O : Fld b.U → Fld O) := N25_2.measurable_restrictField hOU
  set k : e.space → ℝ := fun x => q' (restrictField O (ht x)) with hk
  have hke : ∀ x, q (restrictField O (ht x - c)) = q' (restrictField O (ht x)) := fun x => by
    rw [hres]
  have hqS : ∀ S : Set (Fld b.U), MeasurableSet S →
      ∫ T in S, q' (restrictField O T) ∂(P.map hs) = (P (hs ⁻¹' S ∩ A ⁻¹' 𝔈)).toReal := by
    intro S hS
    have h1 := hqB ((fun T => T + c) ⁻¹' S)
      ((show Measurable fun T : Fld b.U => T + c from N25_2.measurable_add_fld c) hS)
    have e1 : (fun x => ht x - c) ⁻¹' ((fun T => T + c) ⁻¹' S) = ht ⁻¹' S := by
      ext x; simp
    rw [e1] at h1
    simp_rw [hke] at h1
    rw [← hlawh, setIntegral_map hS (show AEStronglyMeasurable (fun T => q' (restrictField O T))
        (Q.map ht) from (hq'.comp hrm).aestronglyMeasurable) htm.aemeasurable, h1,
      setIntegral_indicator (h𝔊le _ hE), setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
      ← hjoint S 𝔈 hS h𝔈m]
    congr 1
    refine measure_congr (hEe.mono fun x hx => propext ?_)
    change x ∈ ht ⁻¹' S ∧ x ∈ E ↔ x ∈ ht ⁻¹' S ∧ x ∈ A' ⁻¹' 𝔈
    rw [hx]
  set EP : Set Ω := {x | b.wall (A x) ⊆ points O ∧ A x ∈ B} with hEP
  have hEPm : NullMeasurableSet EP P := hA.nullMeasurableSet_preimage h𝔈m
  have hYi : Integrable (EP.indicator fun _ => (1 : ℝ)) P := (integrable_const 1).indicator₀ hEPm
  have hki : Integrable (fun x => q' (restrictField O (hs x))) P := by
    have h1 : Integrable (fun T => q' (restrictField O T)) (Q.map ht) := by
      refine (integrable_map_measure (hq'.comp hrm).aestronglyMeasurable htm.aemeasurable).2 ?_
      exact hqi.congr (Eventually.of_forall hke)
    rw [hlawh] at h1
    exact (integrable_map_measure (hq'.comp hrm).aestronglyMeasurable hsm.aemeasurable).1 h1
  have hmain : ∀ S : Set (Fld b.U), MeasurableSet S →
      ∫ x in hs ⁻¹' S, q' (restrictField O (hs x)) ∂P =
        ∫ x in hs ⁻¹' S, EP.indicator (fun _ => (1 : ℝ)) x ∂P := by
    intro S hS
    rw [← setIntegral_map hS (show AEStronglyMeasurable (fun T => q' (restrictField O T))
        (P.map hs) from (hq'.comp hrm).aestronglyMeasurable) hsm.aemeasurable, hqS S hS,
      integral_indicator₀ (hEPm.mono_ac Measure.absolutelyContinuous_restrict),
      setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
      Measure.restrict_apply₀ (hEPm.mono_ac Measure.absolutelyContinuous_restrict)]
    rw [Set.inter_comm]
    rfl
  have h1 : condExp (readSigma P h) P (EP.indicator fun _ => (1 : ℝ)) =ᵐ[P]
      fun x => q' (restrictField O (hs x)) := by
    rw [N21_1Pair.disk_readSigma_congr hse]
    refine condExp_readSigma_of_comap hsm hYi hki ?_ hmain
    exact (hq'.comp hrm).comp (comap_measurable hs)
  have h2 : condExp (readSigma P (b.gauge.localize O ∘ h)) P (EP.indicator fun _ => (1 : ℝ)) =ᵐ[P]
      fun x => q' (restrictField O (hs x)) := by
    have hloc : b.gauge.localize O ∘ h = fun x => restrictField O (h x) := by
      funext x
      simp only [Function.comp_apply, Gauge.localize, hgauge, Gauge.pin]
    have hce : (fun x => restrictField O (h x)) =ᵐ[P] fun x => restrictField O (hs x) :=
      hse.mono fun x hx => by simp only [hx]
    rw [hloc, N21_1Pair.disk_readSigma_congr hce]
    refine condExp_readSigma_of_comap (hrm.comp hsm) hYi hki ?_ fun S hS => ?_
    · exact hq'.comp (comap_measurable _)
    · exact hmain _ (hrm hS)
  exact h1.trans h2.symm

end IGBlueprint.Lib.N25_3
