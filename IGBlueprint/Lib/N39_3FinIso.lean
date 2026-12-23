import IGBlueprint.Lib.N39_3FinTrc
import InteractingSLE.Spec.Sobolev.GFFRegularity

/-!
# Node 39.3: the Gaussian space of the field

`Iso D` is the isometry of the energy space into the square integrable functions of the field which sends `rz φ` to `h ↦ h φ`.
`iso_char`: `Iso D v` is a centered Gaussian variable of variance `‖v‖²`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped ENNReal Real RealInnerProductSpace

namespace IGBlueprint.Lib.N39_3Fin

open IGBlueprint IGBlueprint.Lib LQGMetric LQGMetric.MarkovHarm LQGMetric.MarkovZB LQGMetric.MarkovExt QuantumZipper QuantumZipper.K3

variable {D : Window}

theorem rz_ext (hD : ZBAdmissible D) (hne : (points D).Nonempty) {φ : Test D} {v : EH D}
    (h : ∀ f : zsSub (D : Set ℂ), ⟪v, gradLin D f⟫ = ∫ x, f.1 x * φ x) : rz φ = v :=
  Subtype.ext (eq_of_mem_gradClosure (rz φ).2 v.2 fun f hf => (rz_inner hD hne φ ⟨f, hf⟩).trans (h ⟨f, hf⟩).symm)

theorem int_test (f : zsSub (D : Set ℂ)) (φ : Test D) : Integrable fun x => f.1 x * φ x :=
  (f.2.1.continuous.mul φ.continuous).integrable_of_hasCompactSupport f.2.2.1.mul_right

/-- The pairing vectors, as a linear map. -/
def rzL (hD : ZBAdmissible D) (hne : (points D).Nonempty) : Test D →ₗ[ℝ] EH D where
  toFun := rz
  map_add' φ ψ := rz_ext hD hne fun f => by
    refine (inner_add_left (rz φ) (rz ψ) _).trans ?_
    rw [rz_inner hD hne, rz_inner hD hne, ← integral_add (int_test f φ) (int_test f ψ)]
    exact integral_congr_ae (.of_forall fun x => (mul_add _ _ _).symm)
  map_smul' c φ := rz_ext hD hne fun f => by
    refine (real_inner_smul_left (rz φ) _ c).trans ?_
    rw [rz_inner hD hne, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x => mul_left_comm c (f.1 x) (φ x))

theorem rz_cm (hD : ZBAdmissible D) (f : zsSub (D : Set ℂ)) : rz (cmTestOn f) = gradLin D f :=
  Subtype.ext (DFGPS.zbRiesz_cmTestOn' hD f)

theorem dense_rz (hD : ZBAdmissible D) (hne : (points D).Nonempty) : DenseRange (rzL hD hne) :=
  (denseRange_gradLin D).mono (by rintro _ ⟨f, rfl⟩; exact ⟨cmTestOn f, rz_cm hD f⟩)

theorem memLp_ev (hD : ZBAdmissible D) (φ : Test D) : MemLp (fun h : Fld D => h φ) 2 (gffLaw D 0) := by
  have hZ := N25_2.isZeroBoundaryGFF_gffLaw_zero hD
  have := prob_zero hD
  have := (hZ.process.gaussian.hasGaussianLaw_eval φ).memLp_two
  exact this

/-- The pairings, as a linear map into the square integrable functions. -/
def evL (hD : ZBAdmissible D) : Test D →ₗ[ℝ] Lp ℝ 2 (gffLaw D 0) where
  toFun φ := (memLp_ev hD φ).toLp _
  map_add' φ ψ := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (.of_forall fun h => map_add h φ ψ)
  map_smul' c φ := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (.of_forall fun h => map_smul h c φ)

theorem evL_norm (hD : ZBAdmissible D) (hne : (points D).Nonempty) (φ : Test D) : ‖evL hD φ‖ = ‖rzL hD hne φ‖ := by
  have h1 : ‖evL hD φ‖ ^ 2 = ‖rzL hD hne φ‖ ^ 2 := by
    have := prob_zero hD
    have h2 : ‖rzL hD hne φ‖ ^ 2 = greenCov (points D) φ φ := by
      rw [cov_eq hD, real_inner_self_eq_norm_sq]; rfl
    rw [h2, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine Eq.trans ?_ (InteractingSLE.Sobolev.integral_sq_eq_zeroGFFTestCov (N25_2.isZeroBoundaryGFF_gffLaw_zero hD) φ)
    refine integral_congr_ae ?_
    filter_upwards [(memLp_ev hD φ).coeFn_toLp] with h hh
    change ⟪(memLp_ev hD φ).toLp _ h, (memLp_ev hD φ).toLp _ h⟫ = _
    rw [hh, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    rfl
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1

/-- **The isometry.** -/
def Iso (hD : ZBAdmissible D) (hne : (points D).Nonempty) : EH D →ₗᵢ[ℝ] Lp ℝ 2 (gffLaw D 0) :=
  (evL hD).extendOfIsometry (dense_rz hD hne) (evL_norm hD hne)

theorem iso_rz (hD : ZBAdmissible D) (hne : (points D).Nonempty) (φ : Test D) :
    Iso hD hne (rz φ) =ᵐ[gffLaw D 0] fun h => h φ := by
  have h1 : Iso hD hne (rzL hD hne φ) = evL hD φ := LinearMap.extendOfIsometry_eq _ _ _ φ
  have h2 : Iso hD hne (rz φ) = (memLp_ev hD φ).toLp _ := h1
  rw [h2]
  exact (memLp_ev hD φ).coeFn_toLp

theorem cis_sub_le (a b : ℝ) : ‖cis a - cis b‖ ≤ |a - b| := by
  have h1 : cis a - cis b = cis b * (cis (a - b) - 1) := by
    unfold cis
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2; push_cast; ring
  have h2 : ‖cis b‖ = 1 := Complex.norm_exp_ofReal_mul_I b
  rw [h1, norm_mul, h2, one_mul]
  have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := a - b)
  rwa [mul_comm Complex.I, Real.norm_eq_abs] at this

theorem cont_cis : Continuous cis := by unfold cis; fun_prop

/-- The characteristic function is continuous for the square mean. -/
theorem char_cont {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] :
    Continuous fun f : Lp ℝ 2 P => ∫ x, cis (f x) ∂P := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun f g => ?_)
  have i1 : ∀ f : Lp ℝ 2 P, Integrable (fun x => cis (f x)) P := fun f =>
    Integrable.of_bound (cont_cis.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f)) 1
      (.of_forall fun x => (Complex.norm_exp_ofReal_mul_I _).le)
  have h0 : MemLp (fun x => f x - g x) 2 P := (Lp.memLp f).sub (Lp.memLp g)
  rw [dist_eq_norm, NNReal.coe_one, one_mul, dist_eq_norm, ← integral_sub (i1 f) (i1 g)]
  have h1 : ‖∫ x, (cis (f x) - cis (g x)) ∂P‖ ≤ ∫ x, |f x - g x| ∂P :=
    (norm_integral_le_integral_norm _).trans
      (integral_mono ((i1 f).sub (i1 g)).norm (h0.integrable one_le_two).abs fun x => cis_sub_le _ _)
  refine h1.trans ((N25_2.integral_abs_le_sqrt h0).trans ?_)
  refine Real.sqrt_le_iff.2 ⟨norm_nonneg _, le_of_eq ?_⟩
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub f g] with x hx
  rw [hx, Pi.sub_apply, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- **The variables are Gaussian.** -/
theorem iso_char (hD : ZBAdmissible D) (hne : (points D).Nonempty) (v : EH D) :
    ∫ h, cis (Iso hD hne v h) ∂gffLaw D 0 = charGaussian 0 (‖v‖ ^ 2) := by
  have := prob_zero hD
  refine (dense_rz hD hne).induction_on (p := fun v => ∫ h, cis (Iso hD hne v h) ∂gffLaw D 0 = charGaussian 0 (‖v‖ ^ 2)) v ?_ fun φ => ?_
  · refine isClosed_eq (char_cont.comp (Iso hD hne).continuous) ?_
    unfold charGaussian
    fun_prop
  · have h1 := N26_1Fin.gff_char hD (N25_2.gff_gffLaw hD (m := 0) locallyIntegrableOn_zero) φ
    have h2 : ∫ h, cis (Iso hD hne (rz φ) h) ∂gffLaw D 0 = ∫ h : Fld D, cis (h φ) ∂gffLaw D 0 :=
      integral_congr_ae ((iso_rz hD hne φ).mono fun h hh => congrArg cis hh)
    refine (h2.trans h1).trans ?_
    rw [cov_eq hD, real_inner_self_eq_norm_sq]
    simp only [Pi.zero_apply, zero_mul, integral_zero]
    rfl

end IGBlueprint.Lib.N39_3Fin
