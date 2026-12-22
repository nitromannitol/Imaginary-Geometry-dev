import IGBlueprint.S27OrderData
import IGBlueprint.S05
import IGBlueprint.S25FieldsData
import IGBlueprint.S25Bank
import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.Lib.N26_2Hvalue
import IGBlueprint.Lib.N21_1PairRecordCode
import IGBlueprint.Lib.N27_4RefPair
import IGBlueprint.Lib.N27_4RationalCorridors
import IGBlueprint.Lib.N27_4SingleFiber
import IGBlueprint.Lib.N27_4TwoSlitMarkov
import IGBlueprint.Lib.N27_4TwoSlitFiber
import IGBlueprint.Lib.N27_4TwoSlitConstruct
import IGBlueprint.Lib.N27_4PosCutActual
import IGBlueprint.Lib.N27_4TwoSlitCutActive
import IGBlueprint.Lib.N27_4WindowChartMeas
import IGBlueprint.Lib.N27_4BankFallback
import InteractingSLE.Spec.Restart.ChartGauss
import IGBlueprint.Lib.N4_7
import IGBlueprint.Lib.N27_4SingleSlitSplit

/-!
# Node 27.4, part 24: the conditional field law on a window, and active separation of the pair

* `exists_ratBalls_covering_compact`: a compact subset of an open set `U ⊆ H` is covered by finitely
  many rational balls inside `U`.
* `disintegrate_localMean_gffLaw`: for a `LocalMean (Background.proper hWin m) P id A M` on `HField`,
  almost every conditional law of the field given `(A, M)`, restricted to the window, is the free
  field with mean `hvalue M`. The characteristic functions are identified first on countably many
  tests, then on every test of the window by a finite cover of its support.
* `exists_pos_prob_refPair_activeCapSep`: on `P_ref = (refWordL k d).field k` some deterministic pair
  of positive rational capacity times satisfies `ActiveCapSep` with positive probability.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

/-! ### Covering compact subsets of open `U ⊆ H` by finite unions of `RatBall`s -/

/-- Open set associated to a finite collection of `RatBall`s. -/
def ratBallsOpen (B : Finset RatBall) : Set ℂ :=
  ⋃ b ∈ B, b.set

theorem isOpen_ratBallsOpen (B : Finset RatBall) : IsOpen (ratBallsOpen B) :=
  isOpen_biUnion fun _ _ => Metric.isOpen_ball

def ratBallsWindow (B : Finset RatBall) : Window :=
  ⟨ratBallsOpen B, isOpen_ratBallsOpen B⟩

theorem exists_ratBall_subset {U : Set ℂ} (hUo : IsOpen U) {z : ℂ} (hz : z ∈ U) :
    ∃ b : RatBall, z ∈ b.set ∧ b.set ⊆ U := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hUo z hz
  obtain ⟨qx, hx1, hx2⟩ := exists_rat_btwn (show z.re - δ / 8 < z.re + δ / 8 by linarith)
  obtain ⟨qy, hy1, hy2⟩ := exists_rat_btwn (show z.im - δ / 8 < z.im + δ / 8 by linarith)
  obtain ⟨qr, hr1, hr2⟩ := exists_rat_btwn (show δ / 4 < δ / 2 by linarith)
  have hdist : dist z (RatBall.center ⟨qx, qy, qr⟩) < (qr : ℝ) := by
    have hre : |(z - RatBall.center ⟨qx, qy, qr⟩).re| < δ / 8 := by
      change |z.re - (qx : ℝ)| < δ / 8
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    have him : |(z - RatBall.center ⟨qx, qy, qr⟩).im| < δ / 8 := by
      change |z.im - (qy : ℝ)| < δ / 8
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    rw [dist_eq_norm]
    linarith [Complex.norm_le_abs_re_add_abs_im (z - RatBall.center ⟨qx, qy, qr⟩)]
  refine ⟨⟨qx, qy, qr⟩, Metric.mem_ball.2 hdist, fun w hw => hball ?_⟩
  have hw' : dist w (RatBall.center ⟨qx, qy, qr⟩) < (qr : ℝ) := hw
  rw [Metric.mem_ball]
  linarith [dist_triangle_right w z (RatBall.center ⟨qx, qy, qr⟩)]

theorem exists_ratBalls_covering_compact {U : Set ℂ} (hUo : IsOpen U) (hUH : U ⊆ H)
    {K : Set ℂ} (hKc : IsCompact K) (hKU : K ⊆ U) :
    ∃ B : Finset RatBall, (∀ b ∈ B, b.set ⊆ U ∧ b.set ⊆ H) ∧ K ⊆ ratBallsOpen B := by
  choose b hb_mem hb_sub using fun z : K => exists_ratBall_subset hUo (hKU z.2)
  obtain ⟨S, hS⟩ := hKc.elim_finite_subcover (fun z : K => (b z).set)
    (fun _ => Metric.isOpen_ball) fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, hb_mem ⟨z, hz⟩⟩
  refine ⟨S.image b, fun b' hb' => ?_, fun z hz => ?_⟩
  · obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hb'
    exact ⟨hb_sub z, (hb_sub z).trans hUH⟩
  · obtain ⟨w, hwS, hzw⟩ := mem_iUnion₂.1 (hS hz)
    exact mem_biUnion (Finset.mem_image_of_mem b hwS) hzw

/-! ### Windows are read by countably many rational balls -/

/-- The rational balls that are not contained in the window. -/
def windowCode (V : Window) (b : RatBall) : Prop := (b.set \ points V).Nonempty

theorem measurable_windowCode : Measurable windowCode :=
  measurable_pi_iff.2 fun b => measurableSet_setOfPred.1
    (MeasurableSpace.measurableSet_generateFrom ⟨b.set, Metric.isOpen_ball, rfl⟩)

theorem windowCode_injective : Function.Injective windowCode := by
  have key : ∀ V W : Window, windowCode V = windowCode W → points V ⊆ points W := by
    intro V W h z hz
    obtain ⟨b, hzb, hb⟩ := exists_ratBall_subset V.isOpen hz
    have hV : ¬ windowCode V b := by
      rintro ⟨w, hw, hwV⟩
      exact hwV (hb hw)
    rw [h] at hV
    by_contra hzW
    exact hV ⟨z, hzb, hzW⟩
  intro V W h
  exact TopologicalSpace.Opens.ext (Subset.antisymm (key V W h) (key W V h.symm))

/-- `AeFactor.ae_map_of_ae` for a target that has a measurable injection into a standard space. -/
theorem ae_map_of_ae_of_injective {Ω C Y : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace C] [MeasurableSpace Y] [StandardBorelSpace Y] {P : Measure Ω}
    [IsFiniteMeasure P] {pr : Ω → C} (hpr : Measurable pr) {c : C → Y} (hc : Measurable c)
    (hinj : Function.Injective c) {p : C → Prop} (h : ∀ᵐ ω ∂P, p (pr ω)) :
    ∀ᵐ x ∂P.map pr, p x := by
  have h1 : ∀ᵐ y ∂P.map (c ∘ pr), ∃ x, c x = y ∧ p x :=
    AeFactor.ae_map_of_ae (hc.comp hpr) (h.mono fun ω hω => ⟨pr ω, rfl, hω⟩)
  rw [← Measure.map_map hc hpr] at h1
  filter_upwards [ae_of_ae_map hc.aemeasurable h1] with x hx
  obtain ⟨x', hx', hp⟩ := hx
  rw [← hinj hx']
  exact hp

/-! ### Characters of the free field -/

theorem cis_mul_charGaussian (m v : ℝ) : cis m * charGaussian 0 v = charGaussian m v := by
  unfold cis charGaussian
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem norm_charGaussian_le {v : ℝ} (hv : 0 ≤ v) : ‖charGaussian 0 v‖ ≤ 1 := by
  have h : (Complex.I * ((0 : ℝ) : ℂ) - (v : ℂ) / 2).re = -(v / 2) := by simp
  unfold charGaussian
  rw [Complex.norm_exp, h]
  exact Real.exp_le_one_iff.2 (by linarith)

theorem restrictField_apply_of_coe {U V : Window} (hVU : V ≤ U) (g : Fld U) (φ : Test V)
    (ψ : Test U) (h : ∀ z, ψ z = φ z) : restrictField V g φ = g ψ := by
  rw [N4_7.restrictField_apply hVU]
  exact congrArg g (DFunLike.ext _ _ fun z => (N4_7.asTest_apply hVU φ z).trans (h z).symm)

/-- The law of one evaluation of a zero-boundary field. -/
theorem map_eval_gaussian {Ω : Type} [MeasurableSpace Ω] {U : Window} {g : Ω → Fld U} {P : Measure Ω}
    (h : LQGMetric.IsZeroBoundaryGFF U g P) (φ : Test U) :
    P.map (fun ω => g ω φ) = gaussianReal 0 (greenCov (points U) φ φ).toNNReal := by
  have hG := h.process.gaussian.hasGaussianLaw_eval φ
  have hvar : Var[fun ω => g ω φ; P] = greenCov (points U) φ φ := by
    rw [← covariance_self hG.aemeasurable]
    exact h.process.covariance_eq φ φ
  have hmap := hG.map_eq_gaussianReal
  change P.map (fun ω => g ω φ) = _ at hmap
  rw [show ∫ ω, g ω φ ∂P = 0 from h.process.centered φ, hvar] at hmap
  exact hmap

theorem integral_cis_gffLaw {U : Window} (hU : LQGMetric.ZBAdmissible U) {m : ℂ → ℝ}
    (hm : LocallyIntegrableOn m (points U)) (φ : Test U) :
    ∫ g, cis (g φ) ∂gffLaw U m = charGaussian (∫ z, m z * φ z) (greenCov (points U) φ φ) := by
  haveI : IsProbabilityMeasure (gffLaw U m) := N25_2.isProbabilityMeasure_gffLaw hU hm
  have hX : Measurable fun g : Fld U => (g - regular U m) φ :=
    (LQGMetric.measurable_distOn_apply φ).comp (N25_2.measurable_sub_fld (regular U m))
  have hlaw : (gffLaw U m).map (fun g : Fld U => (g - regular U m) φ) =
      gaussianReal 0 (greenCov (points U) φ φ).toNNReal :=
    map_eval_gaussian (N25_2.isZeroBoundaryGFF_gffLaw hU hm) φ
  have hcf : charFun ((gffLaw U m).map fun g : Fld U => (g - regular U m) φ) 1 =
      charGaussian 0 (greenCov (points U) φ φ) := by
    rw [hlaw, charFun_gaussianReal,
      Real.coe_toNNReal (greenCov (points U) φ φ) (LQGMetric.zeroGFFTestCov_self_nonneg hU φ)]
    unfold charGaussian
    congr 1
    push_cast
    ring
  have himg : charFun ((gffLaw U m).map fun g : Fld U => (g - regular U m) φ) 1 =
      ∫ g, cis ((g - regular U m) φ) ∂gffLaw U m := by
    rw [charFun_apply_real]
    refine (integral_map hX.aemeasurable (by fun_prop : Continuous fun x : ℝ =>
      Complex.exp (((1 : ℝ) : ℂ) * (x : ℂ) * Complex.I)).aestronglyMeasurable).trans ?_
    refine integral_congr_ae (ae_of_all _ fun g => ?_)
    change Complex.exp (((1 : ℝ) : ℂ) * (((g - regular U m) φ : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((((g - regular U m) φ : ℝ) : ℂ) * Complex.I)
    rw [Complex.ofReal_one, one_mul]
  have hmul : ∀ g : Fld U, cis (g φ) = cis (∫ z, m z * φ z) * cis ((g - regular U m) φ) := by
    intro g
    have h : (g - regular U m) φ = g φ - ∫ z, m z * φ z := by
      change g φ - regular U m φ = _
      rw [N25_2.regular_apply hm φ]
    rw [h]
    unfold cis
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [integral_congr_ae (ae_of_all _ hmul), integral_const_mul, ← himg, hcf,
    cis_mul_charGaussian]

/-! ### The conditional law of the field on a fiber of `LocalMean` -/

/-- One test: the conditional character of the field given the window and the mean. -/
theorem ae_condDistrib_character {m : ℂ → ℝ} {P : Measure HField} [IsProbabilityMeasure P]
    {A : HField → Window} {M : HField → HField} (hA_m : Measurable A) (hM_m : Measurable M)
    (hA_sub : ∀ h, points (A h) ⊆ H) (hLM : LocalMean (Background.proper hWin m) P id A M)
    (φ : HTest) :
    ∀ᵐ h ∂P, ∫ g, cis (g φ) ∂condDistrib id (fun h => (A h, M h)) P (A h, M h) =
      charGaussian (M h φ) (greenCov (points (A h)) φ φ) := by
  let F : HField → Window × HField := fun h => (A h, M h)
  have hFm : Measurable F := hA_m.prodMk hM_m
  have hobs : observed F ≤ readSigma P F := fun E hE =>
    MeasurableSpace.measurableSet_generateFrom
      ⟨hFm.comap_le E hE, E, hE, ae_of_all _ fun _ => Iff.rfl⟩
  have hcis : Continuous cis := by unfold cis; fun_prop
  have hφ : Measurable fun h : HField => h φ := LQGMetric.measurable_distOn_apply φ
  have hMφ : Measurable[observed F] fun h => M h φ :=
    Measurable.comp (g := fun x : Window × HField => x.2 φ) (f := F) (hφ.comp measurable_snd)
      (comap_measurable F)
  have hcov : Measurable[observed F] fun h => greenCov (points (A h)) φ φ := by
    have h1 : Measurable[observed F] fun h => greenCov (IGBlueprint.H ∩ points (A h)) φ φ :=
      Measurable.comp (g := fun x : Window × HField => greenCov (IGBlueprint.H ∩ points x.1) φ φ)
        (f := F) ((measurable_greenCov_inter_H φ).comp measurable_fst) (comap_measurable F)
    have h2 : (fun h => greenCov (points (A h)) φ φ) =
        fun h => greenCov (IGBlueprint.H ∩ points (A h)) φ φ := by
      funext h
      rw [inter_eq_right.2 (hA_sub h)]
    rw [h2]
    exact h1
  have hchar : Continuous fun v : ℝ => charGaussian 0 v := by unfold charGaussian; fun_prop
  have hchar_sm : StronglyMeasurable[observed F]
      fun h => charGaussian 0 (greenCov (points (A h)) φ φ) :=
    (hchar.measurable.comp hcov).stronglyMeasurable
  have hchar_int : Integrable (fun h => charGaussian 0 (greenCov (points (A h)) φ φ)) P :=
    (integrable_const (1 : ℝ)).mono' (hchar_sm.mono hFm.comap_le).aestronglyMeasurable
      (ae_of_all _ fun h => norm_charGaussian_le (by
        rw [N2_2Integrand.greenCov_eq_inner (show IsOpen (points (A h)) from (A h).isOpen) (hA_sub h) φ φ]
        exact real_inner_self_nonneg))
  have hsub_m : Measurable fun h : HField => cis ((h - M h) φ) :=
    hcis.measurable.comp (hφ.sub (hφ.comp hM_m))
  have hsub_int : Integrable (fun h : HField => cis ((h - M h) φ)) P :=
    (integrable_const (1 : ℝ)).mono' hsub_m.aestronglyMeasurable
      (ae_of_all _ fun _ => (norm_cis _).le)
  have hf_int : Integrable (fun h : HField => cis (h φ)) P :=
    (integrable_const (1 : ℝ)).mono' (hcis.measurable.comp hφ).aestronglyMeasurable
      (ae_of_all _ fun _ => (norm_cis _).le)
  have hprod : ∀ h : HField, cis (h φ) = cis (M h φ) * cis ((h - M h) φ) := by
    intro h
    change cis (h φ) = cis (M h φ) * cis (h φ - M h φ)
    unfold cis
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hprod_int : Integrable (fun h : HField => cis (M h φ) * cis ((h - M h) φ)) P :=
    hf_int.congr (ae_of_all _ hprod)
  -- The character of the centered field, first given the read, then given the pair itself.
  have hread : condExp (readSigma P F) P (fun h => cis ((h - M h) φ)) =ᵐ[P]
      fun h => charGaussian 0 (greenCov (points (A h)) φ φ) := hLM.2.2.2.2.2.2 φ
  have hpair : condExp (observed F) P (fun h => cis ((h - M h) φ)) =ᵐ[P]
      fun h => charGaussian 0 (greenCov (points (A h)) φ φ) := by
    have h1 := (condExp_condExp_of_le (μ := P) (f := fun h : HField => cis ((h - M h) φ)) hobs
      (N21_3.readSigma_le P F)).symm.trans (condExp_congr_ae (m := observed F) hread)
    rwa [condExp_of_stronglyMeasurable (show observed F ≤ _ from hFm.comap_le) hchar_sm hchar_int] at h1
  have hpull : condExp (observed F) P (fun h => cis (M h φ) * cis ((h - M h) φ)) =ᵐ[P]
      fun h => cis (M h φ) * condExp (observed F) P (fun h => cis ((h - M h) φ)) h :=
    condExp_bilin_of_aestronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) (m := observed F)
      (μ := P) (hcis.measurable.comp hMφ).stronglyMeasurable.aestronglyMeasurable hprod_int hsub_int
  have hK : condExp (observed F) P (fun h : HField => cis (h φ)) =ᵐ[P]
      fun h => ∫ g, cis (g φ) ∂condDistrib id F P (F h) :=
    condExp_ae_eq_integral_condDistrib hFm measurable_id.aemeasurable
      (hcis.measurable.comp hφ).stronglyMeasurable hf_int
  have hK' := (condExp_congr_ae (m := observed F) (ae_of_all P fun h => (hprod h).symm)).trans hK
  filter_upwards [hK', hpull, hpair] with h h1 h2 h3
  exact h1.symm.trans (h2.trans ((congrArg (fun x : ℂ => cis (M h φ) * x) h3).trans
    (cis_mul_charGaussian _ _)))

/-- For `P.map (A, M)`-almost every `(U₀, M₀)`, the conditional law of the field, restricted to
`U₀`, is the free field on `U₀` with mean `hvalue M₀`. -/
theorem disintegrate_localMean_gffLaw {m : ℂ → ℝ} {P : Measure HField} [IsProbabilityMeasure P]
    {A : HField → Window} {M : HField → HField}
    (hA_m : Measurable A) (hM_m : Measurable M)
    (hA_sub : ∀ h, points (A h) ⊆ H)
    (hLM : LocalMean (Background.proper hWin m) P id A M) :
    let F : HField → Window × HField := fun h => (A h, M h)
    ∀ᵐ z ∂P.map F,
      Harmonic (points z.1) (hvalue z.2) ∧
      (condDistrib id F P z).map (restrictField z.1) = gffLaw z.1 (hvalue z.2) := by
  intro F
  have hFm : Measurable F := hA_m.prodMk hM_m
  -- Countably many tests: rational combinations of tests on finite unions of rational balls.
  let liftTest (B : Finset RatBall) (hB : ratBallsOpen B ⊆ H) (k : Restart.RatComb) : HTest :=
    let ψ := Restart.ratComb (ratBallsWindow B) k
    ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, ψ.tsupport_subset.trans hB⟩
  have hB_count : Countable {B : Finset RatBall // ratBallsOpen B ⊆ H} := Subtype.countable
  have hall : ∀ᵐ h ∂P, ∀ (B : {B : Finset RatBall // ratBallsOpen B ⊆ H}) (k : Restart.RatComb),
      ∫ g, cis (g (liftTest B.1 B.2 k)) ∂condDistrib id F P (F h) =
        charGaussian (M h (liftTest B.1 B.2 k))
          (greenCov (points (A h)) (liftTest B.1 B.2 k) (liftTest B.1 B.2 k)) :=
    ae_all_iff.2 fun B => ae_all_iff.2 fun k =>
      ae_condDistrib_character hA_m hM_m hA_sub hLM (liftTest B.1 B.2 k)
  have hHarm : ∀ᵐ h ∂P, HarmonicDist (M h) (points (A h)) := hLM.2.2.2.1
  have hgood : ∀ᵐ h ∂P, Harmonic (points (F h).1) (hvalue (F h).2) ∧
      (condDistrib id F P (F h)).map (restrictField (F h).1) =
        gffLaw (F h).1 (hvalue (F h).2) := by
    filter_upwards [hHarm, hall] with h hHh hrat
    change Harmonic (points (A h)) (hvalue (M h)) ∧
      (condDistrib id F P (F h)).map (restrictField (A h)) = gffLaw (A h) (hvalue (M h))
    have hsub : points (A h) ⊆ H := hA_sub h
    have hAH : A h ≤ hWin := hsub
    have hAdm : LQGMetric.ZBAdmissible (A h) := LQGMetric.zbAdmissible_of_subset_H hsub
    obtain ⟨u, hu_harm, hu_rep⟩ := hHh
    have hval : EqOn (hvalue (M h)) u (points (A h)) := fun z hz =>
      N26_2.hvalue_eq (U := hWin) (A h).isOpen hsub hu_harm hu_rep hz
    have hHv : Harmonic (points (A h)) (hvalue (M h)) := fun z hz =>
      (InnerProductSpace.harmonicAt_congr_nhds
        (Filter.eventuallyEq_of_mem ((A h).isOpen.mem_nhds hz) hval)).2 (hu_harm z hz)
    have hml : LocallyIntegrableOn (hvalue (M h)) (points (A h)) :=
      hHv.continuousOn.locallyIntegrableOn (A h).isOpen.measurableSet
    haveI : IsProbabilityMeasure (gffLaw (A h) (hvalue (M h))) :=
      N25_2.isProbabilityMeasure_gffLaw hAdm hml
    refine ⟨hHv, map_restrictField_eq_gffLaw hsub hAdm hHv fun φ => ?_⟩
    -- A finite union `V` of rational balls inside the window covers the support of `φ`.
    obtain ⟨B, hB_sub, hB_cov⟩ := exists_ratBalls_covering_compact (A h).isOpen hsub
      φ.hasCompactSupport φ.tsupport_subset
    have hBA : ratBallsOpen B ⊆ points (A h) := iUnion₂_subset fun b hb => (hB_sub b hb).1
    have hBH : ratBallsOpen B ⊆ H := hBA.trans hsub
    let V : Window := ratBallsWindow B
    have hVA : V ≤ A h := hBA
    have hVH : V ≤ hWin := hBH
    have hm₁ := N25_2.measurable_restrictField hVH
    have hm₂ := N25_2.measurable_restrictField hVA
    let μ₁ : Measure (Fld V) := (condDistrib id F P (F h)).map (restrictField V)
    let μ₂ : Measure (Fld V) := (gffLaw (A h) (hvalue (M h))).map (restrictField V)
    haveI : IsProbabilityMeasure μ₁ :=
      (Measure.isProbabilityMeasure_map_iff hm₁.aemeasurable).2 inferInstance
    haveI : IsProbabilityMeasure μ₂ :=
      (Measure.isProbabilityMeasure_map_iff hm₂.aemeasurable).2 inferInstance
    have hcis_m (χ : Test V) : Measurable fun g : Fld V => cis (g χ) :=
      (by unfold cis; fun_prop : Continuous cis).measurable.comp
        (LQGMetric.measurable_distOn_apply χ)
    -- The integrals of characters over the two restricted laws.
    have hint₁ (χ : Test V) (ψ : HTest) (hψ : ∀ z, ψ z = χ z) :
        ∫ g, cis (g χ) ∂μ₁ = ∫ g, cis (g ψ) ∂condDistrib id F P (F h) :=
      (integral_map hm₁.aemeasurable (hcis_m χ).aestronglyMeasurable).trans
        (integral_congr_ae (ae_of_all _ fun g =>
          congrArg cis (restrictField_apply_of_coe hVH g χ ψ hψ)))
    have hint₂ (χ : Test V) (ψ : Test (A h)) (hψ : ∀ z, ψ z = χ z) :
        ∫ g, cis (g χ) ∂μ₂ =
          charGaussian (∫ z, hvalue (M h) z * ψ z) (greenCov (points (A h)) ψ ψ) :=
      ((integral_map hm₂.aemeasurable (hcis_m χ).aestronglyMeasurable).trans
        (integral_congr_ae (ae_of_all _ fun g =>
          congrArg cis (restrictField_apply_of_coe hVA g χ ψ hψ)))).trans
        (integral_cis_gffLaw hAdm hml ψ)
    have hμ : μ₁ = μ₂ := by
      refine Restart.ext_of_integral_cexp_ratComb fun k => ?_
      let ψ := Restart.ratComb V k
      let ψH : HTest := liftTest B hBH k
      let ψA : Test (A h) := ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, ψ.tsupport_subset.trans hVA⟩
      have hmean : M h ψH = ∫ z, hvalue (M h) z * ψA z := by
        refine (hu_rep ψH (ψ.tsupport_subset.trans hVA)).trans
          (integral_congr_ae (ae_of_all _ fun z => ?_))
        change u z * ψ z = hvalue (M h) z * ψ z
        by_cases hz : z ∈ tsupport (ψ : ℂ → ℝ)
        · rw [hval (hVA (ψ.tsupport_subset hz))]
        · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero]
      have h1 := (hint₁ ψ ψH fun _ => rfl).trans (hrat ⟨B, hBH⟩ k)
      have h2 : ∫ g, cis (g ψ) ∂μ₁ = ∫ g, cis (g ψ) ∂μ₂ := by
        refine h1.trans (Eq.trans ?_ (hint₂ ψ ψA fun _ => rfl).symm)
        exact congrArg (fun r : ℝ => charGaussian r (greenCov (points (A h)) ψH ψH)) hmean
      have hcomm : ∀ g : Fld V, Complex.exp (Complex.I * ((g ψ : ℝ) : ℂ)) = cis (g ψ) := fun g => by
        unfold cis
        rw [mul_comm]
      exact (integral_congr_ae (ae_of_all _ hcomm)).trans
        (h2.trans (integral_congr_ae (ae_of_all _ fun g => (hcomm g).symm)))
    -- Read the equality of the two laws at `φ`.
    let φV : Test V := ⟨φ, φ.contDiff, φ.hasCompactSupport, hB_cov⟩
    let φH : HTest := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hAH⟩
    have h1 : ∫ g, cis (restrictField (A h) g φ) ∂condDistrib id F P (F h) =
        ∫ g, cis (g φV) ∂μ₁ :=
      (integral_congr_ae (ae_of_all _ fun g =>
        congrArg cis (restrictField_apply_of_coe hAH g φ φH fun _ => rfl))).trans
        (hint₁ φV φH fun _ => rfl).symm
    refine h1.trans ?_
    rw [hμ]
    exact hint₂ φV φ fun _ => rfl
  exact ae_map_of_ae_of_injective hFm (c := fun z : Window × HField => (windowCode z.1, z.2))
    ((measurable_windowCode.comp measurable_fst).prodMk measurable_snd)
    (fun x y hxy => by
      have h := Prod.mk.inj (show (windowCode x.1, x.2) = (windowCode y.1, y.2) from hxy)
      exact Prod.ext (windowCode_injective h.1) h.2) hgood

/-! ### Positive-probability `ActiveCapSep` on `P_ref` -/

/-- On `P_ref = (refWordL k d).field k`, for any `flowing k`, `0 < d`, and `e : Side`, there is a
deterministic pair `(t₁, t₂) : ℚ × ℚ` of positive rational capacity times such that
`ActiveCapSep (S₁ g) (S₂ g) t₁ t₂` has positive probability, with the second tip off the first path. -/
theorem exists_pos_prob_refPair_activeCapSep {k d : ℝ} (hk : flowing k) (hd : 0 < d) (e : Side) :
    let P_ref := (refWordL k d).field k
    let S_L : HField → Stage := fun g => N62_4.uniformStageGraph ((k, refWordL k d), g)
    let S_R : HField → Stage := fun g => N62_4.uniformStageGraph ((k, refWordR k d), shift g (-d))
    let S₁ := e.select S_L S_R
    let S₂ := e.select S_R S_L
    ∃ t : ℚ × ℚ, 0 < P_ref {g | ActiveCapSep (S₁ g) (S₂ g) t.1 t.2 ∧
      pt ((S₂ g).η (t.2 : ℝ).toNNReal) ∉ (S₁ g).path.trace} := by
  intro P_ref S_L S_R S₁ S₂
  haveI : IsProbabilityMeasure P_ref := (refPair_couplings hk hd).1
  obtain ⟨hpL, hpR, hgL, hgR, hcL, hcR⟩ := refPair_ae_facts hk hd
  -- Two stages with the listed properties, an excursion and ordered contacts.
  have key : ∀ (a b : Stage),
      (a.generated ∧ Continuous a.W ∧ a.W 0 = 0 ∧ a.life = ⊤) →
      (b.generated ∧ Continuous b.W ∧ b.W 0 = 0 ∧ b.life = ⊤) →
      (a.path.Simple ∧ halfChord a.path ∧ MapsTo a.path.run (Ioo 0 1) half) →
      (b.path.Simple ∧ halfChord b.path ∧ MapsTo b.path.run (Ioo 0 1) half) →
      ((∃ q : ℚ, (q : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ b.path.run q ∉ a.path.trace) ∧
        ¬ OrderBreak a.path b.path) →
      ∃ t : ℚ × ℚ, ActiveCapSep a b t.1 t.2 ∧ pt (b.η (t.2 : ℝ).toNNReal) ∉ a.path.trace := by
    rintro a b ⟨ha, haW, ha0, hal⟩ ⟨hb, hbW, hb0, hbl⟩ ⟨has, hac, hai⟩ ⟨hbs, hbc, hbi⟩
      ⟨⟨q, hq, hoff⟩, hord⟩
    exact exists_activeCapSep_of_excursion ha haW ha0 hal hb hbW hb0 hbl has hac hai hbs hbc hbi
      (order_of_not_orderBreak has hbs hord) hq hoff
  have hae : ∀ᵐ g ∂P_ref, ∃ t : ℚ × ℚ, ActiveCapSep (S₁ g) (S₂ g) t.1 t.2 ∧
      pt ((S₂ g).η (t.2 : ℝ).toNNReal) ∉ (S₁ g).path.trace := by
    have hex := refPair_ae_excursion hk hd e
    cases e with
    | left =>
      filter_upwards [hpL, hpR, hgL, hgR, hcL, hcR, hex] with g h1 h2 h3 h4 h5 h6 h7
      rw [← h1] at h5
      rw [← h2] at h6
      refine key (S_L g) (S_R g) h3 h4 h5 h6 ?_
      rw [h1, h2]
      exact h7
    | right =>
      filter_upwards [hpL, hpR, hgL, hgR, hcL, hcR, hex] with g h1 h2 h3 h4 h5 h6 h7
      rw [← h1] at h5
      rw [← h2] at h6
      refine key (S_R g) (S_L g) h4 h3 h6 h5 ?_
      rw [h1, h2]
      exact h7
  exact exists_pos_prob_rat_pair (Q := fun t : ℚ × ℚ => {g | ActiveCapSep (S₁ g) (S₂ g) t.1 t.2 ∧
    pt ((S₂ g).η (t.2 : ℝ).toNNReal) ∉ (S₁ g).path.trace}) hae

end IGBlueprint.Lib.N27_4
