import IGBlueprint.Lib.N30_2PlateProjection
import IGBlueprint.CompactExits

/-!
# Node 26.1: plates, their Green forms and the capacity

For a Greenian window `U`, a closed set `K` and a plateau `g` equal to one near `K`:

* `greenCov_lap`: on every open `A ≤ U` and for `θ ∈ C_c^∞(A)`, `Cov_A(-Δθ/2π, φ) = ∫ θ φ`;
* `ambientRiesz_add`, `ambientRiesz_smul`: the Green form of `A` is bilinear on tests of `U`;
* `plateU_apply`, `plateU_plate`: the increment `u` and its pairing with `-Δg/2π`;
* `capacity_eq`: `capacity U K = plateQ U K g`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm

namespace IGBlueprint.Lib.N26_1Fin

open IGBlueprint N30_2AmbientCov N30_2PlateProjection

variable {U A : Window} {K : Set ℂ} {g : ℂ → ℝ}

/-- the surviving open set -/
def sv (U : Window) (K : Set ℂ) (hK : IsClosed K) : Window := ⟨(U : Set ℂ) \ K, U.isOpen.sdiff hK⟩

theorem sv_le (hK : IsClosed K) : sv U K hK ≤ U := sdiff_subset

theorem zs_plateau {c : ℝ} (hg : plateau K U g c) : g ∈ zeroSpace (U : Set ℂ) :=
  ⟨hg.1, hg.2.1, hg.2.2.1⟩

theorem zs_mono (hAU : A ≤ U) {f : ℂ → ℝ} (hf : f ∈ zeroSpace (A : Set ℂ)) :
    f ∈ zeroSpace (U : Set ℂ) := ⟨hf.1, hf.2.1, hf.2.2.trans hAU⟩

theorem coe_cmTestOn (f : zsSub (U : Set ℂ)) : ⇑(cmTestOn f) = negLap f.1 :=
  funext (cmTestOn_eq_negLap f)

theorem test_ext {φ ψ : Test U} (h : ∀ z, φ z = ψ z) : φ = ψ := DFunLike.ext _ _ h

theorem asTest_eq {f : ℂ → ℝ} (φ : Test U) (h : ∀ z, φ z = f z) : asTest U f = φ := by
  have h1 := Classical.epsilon_spec (p := fun φ : Test U => ∀ z, φ z = f z) ⟨φ, h⟩
  exact test_ext fun z => (h1 z).trans (h z).symm

theorem asTest_negLap (f : zsSub (U : Set ℂ)) : asTest U (negLap f.1) = cmTestOn f :=
  asTest_eq _ (cmTestOn_eq_negLap f)

theorem hasPos (hU : (A : Set ℂ).Nonempty) :
    ∃ g ∈ zeroSpace (A : Set ℂ), 0 < dirichletEnergyOn A g :=
  exists_pos_energy_zeroSpace_m7d A.isOpen hU

theorem adm_mono (hU : ZBAdmissible U) (hAU : A ≤ U) : ZBAdmissible A := fun φ => by
  let φ' : Test U := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hAU⟩
  have h := hU φ'
  have hr : ∀ μ : Measure ℂ, μ (tsupport (φ : ℂ → ℝ))ᶜ = 0 → μ.restrict A = μ := fun μ hμ =>
    Measure.restrict_eq_self_of_ae_mem (measure_mono_null (fun z hz hz' => hz
      (φ.tsupport_subset hz')) hμ)
  have h1 := admissible_restrict (A := A) hAU h.1
  have h2 := admissible_restrict (A := A) hAU h.2
  change IsAdmissibleDual A (zeroSpace A) ((testMeasPos φ).restrict A) at h1
  change IsAdmissibleDual A (zeroSpace A) ((testMeasNeg φ).restrict A) at h2
  rw [hr _ (testMeasPos_compl_tsupport _)] at h1
  rw [hr _ (testMeasNeg_compl_tsupport _)] at h2
  exact ⟨h1, h2⟩

/-- Two tests of `U` with the same pairings on `A` have the same vector. -/
theorem ambientRiesz_eq (hU : ZBAdmissible U) (hAU : A ≤ U) {φ : Test U}
    {v : GradSpace A} (hv : v ∈ gradClosure (A : Set ℂ) (zeroSpace A))
    (h : ∀ f ∈ zeroSpace (A : Set ℂ), ⟪v, gradFeat A f⟫ = ∫ z, f z * φ z) :
    ambientRiesz A φ = v := by
  by_cases hp : ∃ g ∈ zeroSpace (A : Set ℂ), 0 < dirichletEnergyOn A g
  · refine LQGMetric.eq_of_mem_gradClosure (ambientRiesz_mem A _) hv fun f hf => ?_
    rw [inner_ambientRiesz_gradFeat hU hAU hp _ hf, h f hf]
  · rw [eq_zero_of_mem_gradClosure_of_nopos (isDNSpace_zeroSpace (A : Set ℂ)) hp
      (ambientRiesz_mem A φ), eq_zero_of_mem_gradClosure_of_nopos
      (isDNSpace_zeroSpace (A : Set ℂ)) hp hv]

theorem integrable_mul (φ : Test U) {f : ℂ → ℝ} (hf : Continuous f) :
    Integrable fun z => f z * φ z :=
  (hf.mul φ.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left

theorem inner_aR (hU : ZBAdmissible U) (hAU : A ≤ U) (φ : Test U) {f : ℂ → ℝ}
    (hf : f ∈ zeroSpace (A : Set ℂ)) : ⟪ambientRiesz A φ, gradFeat A f⟫ = ∫ z, f z * φ z := by
  by_cases hne : (A : Set ℂ).Nonempty
  · exact inner_ambientRiesz_gradFeat hU hAU (hasPos hne) φ hf
  · have h0 : f = 0 := by
      funext z
      exact image_eq_zero_of_notMem_tsupport fun hz => hne ⟨z, hf.2.2 hz⟩
    have : gradFeat (A : Set ℂ) f = 0 := by
      have := (gradLin A).map_zero
      rw [h0]
      exact congrArg Subtype.val this
    rw [this, inner_zero_right, h0]
    simp

theorem ambientRiesz_add (hU : ZBAdmissible U) (hAU : A ≤ U) (φ ψ : Test U) :
    ambientRiesz A (φ + ψ) = ambientRiesz A φ + ambientRiesz A ψ := by
  refine ambientRiesz_eq hU hAU (add_mem (ambientRiesz_mem A _) (ambientRiesz_mem A _))
    fun f hf => ?_
  rw [inner_add_left, inner_aR hU hAU _ hf, inner_aR hU hAU _ hf,
    ← integral_add (integrable_mul φ hf.1.continuous) (integrable_mul ψ hf.1.continuous)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  show _ = f z * (φ z + ψ z)
  ring

theorem ambientRiesz_smul (hU : ZBAdmissible U) (hAU : A ≤ U) (a : ℝ) (φ : Test U) :
    ambientRiesz A (a • φ) = a • ambientRiesz A φ := by
  refine ambientRiesz_eq hU hAU (Submodule.smul_mem _ _ (ambientRiesz_mem A _)) fun f hf => ?_
  rw [real_inner_smul_left, inner_aR hU hAU _ hf, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  show _ = f z * (a * φ z)
  ring

theorem ambientRiesz_lap (hU : ZBAdmissible U) (hAU : A ≤ U) (θ : zsSub (A : Set ℂ)) :
    ambientRiesz A (cmTestOn (⟨θ.1, zs_mono hAU θ.2⟩ : zsSub (U : Set ℂ))) = gradFeat A θ.1 := by
  obtain ⟨Ω, _, P, h₀, hP, hh⟩ := GFFExist.exists_wholePlaneGFF
  refine ambientRiesz_eq hU hAU (gradFeat_mem_gradClosure θ.2) fun f hf => ?_
  have h := inner_gradLin hh θ ⟨f, hf⟩
  rw [Submodule.coe_inner] at h
  refine Eq.trans (show _ = ⟪((gradLin A θ : gradClosure (A : Set ℂ) _) :
      GradSpace (A : Set ℂ)), (gradLin A ⟨f, hf⟩ : gradClosure (A : Set ℂ) _)⟫ from rfl) ?_
  rw [h]
  exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)

/-- **Green's identity on a subdomain.** -/
theorem greenCov_lap (hU : ZBAdmissible U) (hAU : A ≤ U) {θ : ℂ → ℝ}
    (hθ : θ ∈ zeroSpace (A : Set ℂ)) (φ : Test U) :
    greenCov (points A) (negLap θ) φ = ∫ z, θ z * φ z := by
  have h := ambient_cov_eq_inner hU hAU (cmTestOn (⟨θ, zs_mono hAU hθ⟩ : zsSub (U : Set ℂ))) φ
  rw [ambientRiesz_lap hU hAU ⟨θ, hθ⟩, real_inner_comm, inner_aR hU hAU φ hθ] at h
  rw [← h, coe_cmTestOn]
  rfl

/-- `Cov_A` of two tests of `U`, as a Gram form -/
theorem greenCov_eq (hU : ZBAdmissible U) (hAU : A ≤ U) (φ ψ : Test U) :
    greenCov (points A) φ ψ = ⟪ambientRiesz A φ, ambientRiesz A ψ⟫ :=
  ambient_cov_eq_inner hU hAU φ ψ

theorem greenCov_nonneg (hU : ZBAdmissible U) (hAU : A ≤ U) (φ : Test U) :
    0 ≤ greenCov (points A) φ φ := (ambient_cov_bounds hU hAU φ).1

theorem greenCov_le (hU : ZBAdmissible U) (hAU : A ≤ U) (φ : Test U) :
    greenCov (points A) φ φ ≤ greenCov (points U) φ φ := (ambient_cov_bounds hU hAU φ).2

theorem greenCov_comm (hU : ZBAdmissible U) (hAU : A ≤ U) (φ ψ : Test U) :
    greenCov (points A) φ ψ = greenCov (points A) ψ φ := by
  rw [greenCov_eq hU hAU, greenCov_eq hU hAU, real_inner_comm]

theorem greenCov_add_left (hU : ZBAdmissible U) (hAU : A ≤ U) (φ ψ χ : Test U) :
    greenCov (points A) (φ + ψ : Test U) χ = greenCov (points A) φ χ + greenCov (points A) ψ χ := by
  rw [greenCov_eq hU hAU, greenCov_eq hU hAU, greenCov_eq hU hAU, ambientRiesz_add hU hAU,
    inner_add_left]

theorem greenCov_smul_left (hU : ZBAdmissible U) (hAU : A ≤ U) (a : ℝ) (φ χ : Test U) :
    greenCov (points A) (a • φ : Test U) χ = a * greenCov (points A) φ χ := by
  rw [greenCov_eq hU hAU, greenCov_eq hU hAU, ambientRiesz_smul hU hAU, real_inner_smul_left]

/-- the quadratic form of `a φ + ψ` -/
theorem greenCov_quad (hU : ZBAdmissible U) (hAU : A ≤ U) (a : ℝ) (φ ψ : Test U) :
    greenCov (points A) (a • φ + ψ : Test U) (a • φ + ψ : Test U) =
      a ^ 2 * greenCov (points A) φ φ + 2 * a * greenCov (points A) φ ψ +
        greenCov (points A) ψ ψ := by
  rw [greenCov_eq hU hAU, greenCov_eq hU hAU, greenCov_eq hU hAU, greenCov_eq hU hAU,
    ambientRiesz_add hU hAU, ambientRiesz_smul hU hAU, inner_add_left, inner_add_right,
    inner_add_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_right, real_inner_comm (ambientRiesz A φ) (ambientRiesz A ψ)]
  ring

/-! ## The energy of a plateau -/

theorem energy_eq_norm {f : ℂ → ℝ} (hf : f ∈ zeroSpace (U : Set ℂ)) :
    energy (points U) f = ‖gradFeat (U : Set ℂ) f‖ ^ 2 :=
  (norm_gradFeat_sq ((isDNSpace_zeroSpace (U : Set ℂ)).smooth _ hf)
    ((isDNSpace_zeroSpace (U : Set ℂ)).energy _ hf)).symm

theorem energy_eq_cov (hU : ZBAdmissible U) (f : zsSub (U : Set ℂ)) :
    greenCov (points U) (cmTestOn f) (cmTestOn f) = energy (points U) f.1 := by
  rw [greenCov_eq hU le_rfl, ambientRiesz_lap hU le_rfl f, energy_eq_norm f.2,
    real_inner_self_eq_norm_sq]

theorem energy_eq_int (hU : ZBAdmissible U) (f : zsSub (U : Set ℂ)) :
    energy (points U) f.1 = ∫ z, f.1 z * cmTestOn f z := by
  rw [← energy_eq_cov hU, ← greenCov_lap hU le_rfl f.2, coe_cmTestOn]

/-! ## The increment `u` -/

theorem regular_zs {f : ℂ → ℝ} (hf : Continuous f) (φ : Test U) :
    regular U f φ = ∫ z, f z * φ z :=
  N25_2.regular_apply (hf.continuousOn.locallyIntegrableOn U.isOpen.measurableSet) φ

theorem plateU_apply (hUne : (U : Set ℂ).Nonempty) (hU : ZBAdmissible U) (hK : IsClosed K)
    (f : zsSub (U : Set ℂ)) (φ : Test U) :
    plateU U K f.1 φ = (∫ z, f.1 z * φ z) - greenCov (points U \ K) (cmTestOn f) φ := by
  change regular U f.1 φ - plateProj U K f.1 φ = _
  rw [regular_zs f.2.1.continuous, plateProj_apply hUne hU hK, coe_cmTestOn]

theorem plateU_plate (hUne : (U : Set ℂ).Nonempty) (hU : ZBAdmissible U) (hK : IsClosed K)
    (f : zsSub (U : Set ℂ)) : plateU U K f.1 (cmTestOn f) = plateQ U K f.1 := by
  rw [plateU_apply hUne hU hK, ← energy_eq_int hU, plateQ, plateVar, coe_cmTestOn]

theorem cmTestOn_sub (f ψ : zsSub (U : Set ℂ)) :
    cmTestOn (f - ψ) = cmTestOn f + (-1 : ℝ) • cmTestOn ψ := by
  have e : f - ψ = f + (-1 : ℝ) • ψ :=
    Subtype.ext (funext fun z => show f.1 z - ψ.1 z = f.1 z + (-1 : ℝ) * ψ.1 z by ring)
  rw [e]
  refine test_ext fun z => ?_
  have e1 := DFunLike.congr_fun (cmTest_add f.2 ((-1 : ℝ) • ψ).2 (f + (-1 : ℝ) • ψ).2) z
  have e2 := DFunLike.congr_fun (cmTest_smul (-1 : ℝ) ψ.2 ((-1 : ℝ) • ψ).2) z
  refine e1.trans ?_
  change cmTest (zsTest f.2) z + cmTest (zsTest ((-1 : ℝ) • ψ).2) z =
    cmTest (zsTest f.2) z + (-1 : ℝ) * cmTest (zsTest ψ.2) z
  exact congrArg _ e2

theorem sub_mem_sv (hK : IsClosed K) {f ψ : ℂ → ℝ} (hf : plateau K U f 1)
    (hψ : plateau K U ψ 1) : f - ψ ∈ zeroSpace (sv U K hK : Set ℂ) := by
  have h := (isDNSpace_zeroSpace (U : Set ℂ)).add_mem _ (zs_plateau hf) _
    ((isDNSpace_zeroSpace (U : Set ℂ)).smul_mem (-1) _ (zs_plateau hψ))
  have e : f + (-1 : ℝ) • ψ = f - ψ := by rw [neg_one_smul, sub_eq_add_neg]
  rw [e] at h
  refine ⟨h.1, h.2.1, fun z hz => ⟨h.2.2 hz, fun hzK => ?_⟩⟩
  obtain ⟨V, hV, hKV, hfV⟩ := hf.2.2.2
  obtain ⟨V', hV', hKV', hψV⟩ := hψ.2.2.2
  refine (notMem_tsupport_iff_eventuallyEq.2 ?_) hz
  filter_upwards [(hV.inter hV').mem_nhds ⟨hKV hzK, hKV' hzK⟩] with w hw
  show f w - ψ w = 0
  rw [hfV hw.1, hψV hw.2, sub_self]

/-- `u` does not depend on the plateau. -/
theorem plateU_off (hU : ZBAdmissible U) (hUne : (U : Set ℂ).Nonempty) (hK : IsClosed K)
    {f ψ : ℂ → ℝ} (hf : plateau K U f 1) (hψ : plateau K U ψ 1) (φ : Test U) :
    plateU U K f φ = (∫ z, ψ z * φ z) - greenCov (points U \ K) (negLap ψ) φ := by
  have h1 := greenCov_lap hU (sv_le hK) (sub_mem_sv hK hf hψ) φ
  have h3 := cmTestOn_sub (U := U) ⟨f, zs_plateau hf⟩ ⟨ψ, zs_plateau hψ⟩
  have h4 : negLap (f - ψ) = cmTestOn (⟨f, zs_plateau hf⟩ - ⟨ψ, zs_plateau hψ⟩ : zsSub (U : Set ℂ)) :=
    (coe_cmTestOn (⟨f, zs_plateau hf⟩ - ⟨ψ, zs_plateau hψ⟩ : zsSub (U : Set ℂ))).symm
  rw [h4, h3, greenCov_add_left hU (sv_le hK), greenCov_smul_left hU (sv_le hK)] at h1
  have h5 : ∫ z, (f - ψ) z * φ z = (∫ z, f z * φ z) - ∫ z, ψ z * φ z := by
    rw [← integral_sub (integrable_mul φ hf.1.continuous) (integrable_mul φ hψ.1.continuous)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show (f z - ψ z) * φ z = _
    ring
  rw [h5] at h1
  have h6 := plateU_apply hUne hU hK ⟨f, zs_plateau hf⟩ φ
  rw [h6, ← coe_cmTestOn (⟨ψ, zs_plateau hψ⟩ : zsSub (U : Set ℂ))]
  change _ = _ - greenCov (points (sv U K hK)) _ _
  change _ - greenCov (points (sv U K hK)) _ _ = _
  linarith

/-! ## Capacity -/

theorem plateau_sub (hK : IsClosed K) {f θ : ℂ → ℝ} (hf : plateau K U f 1)
    (hθ : θ ∈ zeroSpace (sv U K hK : Set ℂ)) : plateau K U (f - θ) 1 := by
  have h := (isDNSpace_zeroSpace (U : Set ℂ)).add_mem _ (zs_plateau hf) _
    ((isDNSpace_zeroSpace (U : Set ℂ)).smul_mem (-1) _ (zs_mono (sv_le hK) hθ))
  have e : f + (-1 : ℝ) • θ = f - θ := by rw [neg_one_smul, sub_eq_add_neg]
  rw [e] at h
  obtain ⟨V, hV, hKV, hfV⟩ := hf.2.2.2
  refine ⟨h.1, h.2.1, h.2.2, V \ tsupport θ, hV.sdiff (isClosed_tsupport _),
    fun z hz => ⟨hKV hz, fun h' => (hθ.2.2 h').2 hz⟩, fun z hz => ?_⟩
  show f z - θ z = 1
  rw [hfV hz.1, image_eq_zero_of_notMem_tsupport hz.2, sub_zero]

theorem energy_sub (hU : ZBAdmissible U) (hK : IsClosed K) (f : zsSub (U : Set ℂ)) {θ : ℂ → ℝ}
    (hθ : θ ∈ zeroSpace (sv U K hK : Set ℂ)) :
    energy (points U) (f.1 - θ) = plateQ U K f.1 +
      ‖ambientRiesz (sv U K hK) (cmTestOn f) - gradFeat (sv U K hK : Set ℂ) θ‖ ^ 2 := by
  set θ' : zsSub (U : Set ℂ) := ⟨θ, zs_mono (sv_le hK) hθ⟩
  have h1 : energy (points U) (f.1 - θ) = greenCov (points U) (cmTestOn (f - θ'))
      (cmTestOn (f - θ')) := (energy_eq_cov hU (f - θ')).symm
  have e : (cmTestOn f + (-1 : ℝ) • cmTestOn θ' : Test U) =
      (-1 : ℝ) • cmTestOn θ' + cmTestOn f := add_comm _ _
  rw [h1, cmTestOn_sub, e, greenCov_quad hU le_rfl]
  have h2 : greenCov (points U) (cmTestOn θ') (cmTestOn f) = ∫ z, θ z * cmTestOn f z := by
    rw [coe_cmTestOn θ']
    exact greenCov_lap hU le_rfl θ'.2 _
  have h3 : energy (points U) θ = ‖gradFeat (sv U K hK : Set ℂ) θ‖ ^ 2 := by
    rw [← energy_eq_norm hθ]
    exact (energy_eq_of_tsupport_subset θ'.2.2.2).trans (energy_eq_of_tsupport_subset hθ.2.2).symm
  have h4 := inner_aR hU (sv_le hK) (cmTestOn f) hθ
  have h5 : plateVar U K f.1 = ‖ambientRiesz (sv U K hK) (cmTestOn f)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← greenCov_eq hU (sv_le hK), coe_cmTestOn]
    rfl
  rw [h2, energy_eq_cov hU θ', energy_eq_cov hU f, norm_sub_sq_real, h4, plateQ, h5]
  change _ * energy (points U) θ + _ + _ = _
  rw [h3]
  ring

/-- **The energy of a plateau minus the surviving variance is the capacity.** -/
theorem capacity_eq (hU : ZBAdmissible U) (hK : IsClosed K) {f : ℂ → ℝ} (hf : plateau K U f 1) :
    capacity U K = plateQ U K f := by
  set F : zsSub (U : Set ℂ) := ⟨f, zs_plateau hf⟩
  unfold capacity
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨_, f, hf, rfl⟩ ?_ fun w hw => ?_
  · rintro c ⟨g', hg', rfl⟩
    have hθ := sub_mem_sv hK hf hg'
    have h := energy_sub hU hK F hθ
    have e : F.1 - (f - g') = g' := by simp [F]
    rw [e] at h
    rw [h]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · set v := ambientRiesz (sv U K hK) (cmTestOn F)
    have hv : v ∈ closure (Submodule.span ℝ
        (gradFeat (sv U K hK : Set ℂ) '' zeroSpace (sv U K hK : Set ℂ)) : Set (GradSpace _)) := by
      rw [← Submodule.topologicalClosure_coe]
      exact ambientRiesz_mem _ _
    set ε := Real.sqrt (w - plateQ U K f) with hε
    have hε0 : 0 < ε := Real.sqrt_pos.2 (sub_pos.2 hw)
    obtain ⟨x, hx, hxd⟩ := Metric.mem_closure_iff.1 hv ε hε0
    obtain ⟨θ, hθ, rfl⟩ := mem_image_of_mem_span (isDNSpace_zeroSpace _) hx
    refine ⟨_, ⟨f - θ, plateau_sub hK hf hθ, rfl⟩, ?_⟩
    have h := energy_sub hU hK F hθ
    rw [show f - θ = F.1 - θ from rfl, h]
    rw [dist_eq_norm] at hxd
    have h2 := pow_lt_pow_left₀ hxd (norm_nonneg _) two_ne_zero
    rw [hε, Real.sq_sqrt (sub_pos.2 hw).le] at h2
    have : plateQ U K F.1 = plateQ U K f := rfl
    linarith

theorem capacity_nonneg : 0 ≤ capacity U K := by
  refine Real.sInf_nonneg ?_
  rintro c ⟨g', hg', rfl⟩
  rw [energy_eq_norm (zs_plateau hg')]
  exact sq_nonneg _

end IGBlueprint.Lib.N26_1Fin
