import IGBlueprint.Lib.N30_4FinRingAbs
import IGBlueprint.Lib.N22_1FinGreenB
import IGBlueprint.Lib.N30_2MultiplierRiesz

/-!
# Node 30.4, `RingAc`: the isometry of a Green field

`mu_iso`: a field on `U` with the characters of a Green field of a nonempty window `W ≤ U` with an anchor gives an isometry from the energy space of `W`
into the centred Gaussians, which sends the Riesz vector `rz W φ` of a test `φ` of `U` to `h φ - M φ`. The support of `φ` need not
lie in `W`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped ENNReal RealInnerProductSpace

namespace IGBlueprint.Lib.N30_4FinRing
open IGBlueprint LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss LQGMetric.MarkovHarm LQGMetric.MarkovGerm InteractingSLE.GFF
  N22_1Fin QuantumZipper

variable {U W : Window} {M : Fld U} {μ : Measure (Fld U)}

/-- The centred pairing. -/
def Zp (M : Fld U) (φ : Test U) (h : Fld U) : ℝ := h φ - M φ

theorem measurable_Zp (M : Fld U) (φ : Test U) : Measurable (Zp M φ) :=
  (measurable_distOn_apply φ).sub_const _

theorem Zp_add (φ ψ : Test U) (h : Fld U) : Zp M (φ + ψ) h = Zp M φ h + Zp M ψ h := by
  simp only [Zp, map_add]; ring

theorem Zp_smul (t : ℝ) (φ : Test U) (h : Fld U) : Zp M (t • φ) h = t * Zp M φ h := by
  simp only [Zp, map_smul, smul_eq_mul]; ring

theorem Zp_sum {ι : Type} (s : Finset ι) (c : ι → ℝ) (φ : ι → Test U) (h : Fld U) :
    Zp M (∑ i ∈ s, c i • φ i) h = ∑ i ∈ s, c i * Zp M (φ i) h := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Zp]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Zp_add, Zp_smul, ih]

/-- The characters of a Green field of `W`. -/
def GreenLaw (W : Window) (M : Fld U) (μ : Measure (Fld U)) : Prop :=
  ∀ φ : Test U, ∫ h, cis (h φ) ∂μ = charGaussian (M φ) (greenCov (points W) φ φ)

/-- The Riesz vector of a test of `U`. -/
def vec (W : Window) : Test U → HE W := fun φ => rz W (extC U φ)

theorem gc_vec (hA : Anch W) (φ : Test U) : greenCov (points W) φ φ = ‖vec W φ‖ ^ 2 := by
  rw [vec, ← gc_self hA, coe_extC]; rfl

theorem inner_vec (hA : Anch W) (hne : (points W).Nonempty) (φ : Test U) (f : zsSub (W : Set ℂ)) :
    ⟪vec W φ, gradLin W f⟫ = ∫ z, f.1 z * φ z := by
  rw [vec, inner_rz hA hne, coe_extC]

/-- `vec` as a linear map. -/
def vecL (hA : Anch W) (hne : (points W).Nonempty) : Test U →ₗ[ℝ] HE W where
  toFun := vec W
  map_add' φ ψ := by rw [vec, map_add, rz_add hA hne]; rfl
  map_smul' t φ := by rw [vec, map_smul, rz_smul hA hne]; rfl

theorem dense_vec (hWU : W ≤ U) (hA : Anch W) (hne : (points W).Nonempty) :
    DenseRange (vecL (U := U) hA hne) := by
  refine (denseRange_gradLin W).mono ?_
  rintro _ ⟨f, rfl⟩
  refine ⟨testIncl W U (cmTestOn f), ?_⟩
  show rz W (extC U (testIncl W U (cmTestOn f))) = _
  rw [← rz_lap hA hne f]
  congr 1
  ext z
  rw [coe_extC, coe_testIncl hWU]
  rfl

variable [IsProbabilityMeasure μ]

/-- The law of a centred pairing, from its characters. -/
theorem map_Zp_of (hμ : GreenLaw W M μ) (φ : Test U) {v : ℝ} (hv0 : 0 ≤ v)
    (hv : ∀ t : ℝ, greenCov (points W) (t • φ : Test U) (t • φ : Test U) = t ^ 2 * v) :
    μ.map (Zp M φ) = gaussianReal 0 v.toNNReal := by
  have : IsProbabilityMeasure (μ.map (Zp M φ)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_Zp M φ).aemeasurable).2 inferInstance
  refine Measure.ext_of_charFun ?_
  funext t
  rw [charFun_apply_real, integral_map (measurable_Zp M φ).aemeasurable (by fun_prop), charFun_gaussianReal]
  have h1 : ∀ h : Fld U, Complex.exp (t * (Zp M φ h : ℂ) * Complex.I) =
      Complex.exp (-(Complex.I * (M (t • φ) : ℝ))) * cis (h (t • φ)) := fun h => by
    rw [cis, ← Complex.exp_add]
    congr 1
    simp only [Zp, map_smul, smul_eq_mul]
    push_cast; ring
  simp only [h1]
  rw [integral_const_mul, hμ (t • φ), charGaussian, ← Complex.exp_add, hv, Real.coe_toNNReal _ hv0]
  congr 1
  push_cast; ring

omit [IsProbabilityMeasure μ] in
/-- A field all of whose centred pairings are Gaussian is a Gaussian process. -/
theorem gp_of (hv : ∀ φ : Test U, ∃ v, μ.map (Zp M φ) = gaussianReal 0 v) : IsGaussianProcess (Zp M) μ := by
  classical
  refine ⟨fun I => ?_⟩
  have hm : Measurable fun h : Fld U => I.restrict fun φ => Zp M φ h :=
    measurable_pi_iff.2 fun φ => measurable_Zp M φ
  refine ⟨hm.aemeasurable, isGaussian_of_map_eq_gaussianReal fun L => ?_⟩
  obtain ⟨v, hv⟩ := hv (∑ i : I, L (Pi.single i 1) • (i : Test U))
  refine ⟨0, v, ?_⟩
  rw [← hv, Measure.map_map L.continuous.measurable hm]
  congr 1
  funext h
  rw [Zp_sum]
  have h1 := LinearMap.pi_apply_eq_sum_univ L.toLinearMap (I.restrict fun φ => Zp M φ h)
  simp only [ContinuousLinearMap.coe_coe] at h1
  rw [Function.comp_apply, h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul, mul_comm]
  congr 2
  funext j
  simp [Pi.single_apply, eq_comm]

theorem map_Zp (hA : Anch W) (hne : (points W).Nonempty) (hμ : GreenLaw W M μ) (φ : Test U) :
    μ.map (Zp M φ) = gaussianReal 0 (‖vec W φ‖ ^ 2).toNNReal :=
  map_Zp_of hμ φ (sq_nonneg _) fun t => by
    have h2 : vec W (t • φ) = t • vec W φ := (vecL hA hne).map_smul t φ
    rw [gc_vec hA, h2, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

theorem gp_Zp (hA : Anch W) (hne : (points W).Nonempty) (hμ : GreenLaw W M μ) : IsGaussianProcess (Zp M) μ :=
  gp_of fun φ => ⟨_, map_Zp hA hne hμ φ⟩

theorem int_Zp (hA : Anch W) (hne : (points W).Nonempty) (hμ : GreenLaw W M μ) (φ : Test U) : μ[Zp M φ] = 0 := by
  have h1 := integral_map (μ := μ) (f := fun x : ℝ => x) (measurable_Zp M φ).aemeasurable aestronglyMeasurable_id
  rw [map_Zp hA hne hμ, integral_id_gaussianReal] at h1
  exact h1.symm

theorem memLp_Zp (hA : Anch W) (hne : (points W).Nonempty) (hμ : GreenLaw W M μ) (φ : Test U) : MemLp (Zp M φ) 2 μ :=
  ((gp_Zp hA hne hμ).hasGaussianLaw_eval φ).memLp_two

theorem norm_Zp (hA : Anch W) (hne : (points W).Nonempty) (hμ : GreenLaw W M μ) (φ : Test U) :
    ‖(memLp_Zp hA hne hμ φ).toLp _‖ = ‖vec W φ‖ := by
  have hm := memLp_Zp hA hne hμ φ
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  have h1 : Var[Zp M φ; μ] = ‖vec W φ‖ ^ 2 := by
    have h2 := variance_map (X := (id : ℝ → ℝ)) (μ := μ) aemeasurable_id (measurable_Zp M φ).aemeasurable
    rw [map_Zp hA hne hμ, variance_id_gaussianReal, Real.coe_toNNReal _ (sq_nonneg _)] at h2
    exact h2.symm
  rw [← h1, variance_eq_sub hm, int_Zp hA hne hμ, ← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [Pi.pow_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
  refine integral_congr_ae (hm.coeFn_toLp.mono fun x hx => ?_)
  show ⟪_, _⟫ = _
  rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- **An empty window**: the field is its mean. -/
theorem Zp_empty (hW : ¬(points W).Nonempty) (hμ : GreenLaw W M μ) (φ : Test U) : Zp M φ =ᵐ[μ] 0 := by
  have hz : ∀ f ∈ zeroSpace (W : Set ℂ), f = 0 := fun f hf => by
    funext z
    exact image_eq_zero_of_notMem_tsupport fun h => hW ⟨z, hf.2.2 h⟩
  have hA : Anch W := by
    obtain ⟨ζ, -, -, h1, -⟩ := anch_of_adm (A := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩)
      (zbAdmissible_of_isBounded Metric.isBounded_ball) ⟨0, Metric.mem_ball_self one_pos⟩
    refine ⟨ζ, 0, le_rfl, h1, fun f hf => ?_⟩
    rw [hz f hf]; simp
  have hp : ¬∃ g ∈ zeroSpace (W : Set ℂ), 0 < dirichletEnergyOn (W : Set ℂ) g := by
    rintro ⟨g, hg, h1⟩
    rw [hz g hg] at h1
    simp [dirichletEnergyOn] at h1
  have h0 : ∀ ψ : Test U, greenCov (points W) ψ ψ = 0 := fun ψ => by
    have h1 : vec W ψ = 0 := Subtype.ext
      (K3.eq_zero_of_mem_gradClosure_of_nopos (K3.isDNSpace_zeroSpace (W : Set ℂ)) hp (vec W ψ).2)
    rw [gc_vec hA, h1, norm_zero, zero_pow two_ne_zero]
  have h2 := map_Zp_of hμ φ le_rfl fun t => by rw [h0, mul_zero]
  rw [Real.toNNReal_zero, gaussianReal_zero_var] at h2
  have h3 : ∀ᵐ x ∂μ.map (Zp M φ), x = 0 := by
    rw [h2, ae_dirac_eq]; rfl
  exact ae_of_ae_map (measurable_Zp M φ).aemeasurable h3

/-- **The isometry of a Green field.** -/
theorem mu_iso (hWU : W ≤ U) (hA : Anch W) (hne : (points W).Nonempty) (hμ : GreenLaw W M μ) :
    ∃ X : HE W →ₗᵢ[ℝ] Lp ℝ 2 μ, IsGaussianProcess (fun v => (X v : Fld U → ℝ)) μ ∧ (∀ v, μ[(X v : Fld U → ℝ)] = 0) ∧
      ∀ φ : Test U, Zp M φ =ᵐ[μ] X (vec W φ) := by
  let L : Test U →ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun := fun φ => (memLp_Zp hA hne hμ φ).toLp _
      map_add' := fun φ ψ => by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (Eventually.of_forall fun h => Zp_add φ ψ h)
      map_smul' := fun t φ => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (Eventually.of_forall fun h => Zp_smul t φ h) }
  have hd := dense_vec hWU hA hne
  let X := L.extendOfIsometry hd (norm_Zp hA hne hμ)
  have hX : ∀ φ, X (vec W φ) = L φ := fun φ => LinearMap.extendOfIsometry_eq L hd (norm_Zp hA hne hμ) φ
  have hmem : ∀ v, X v ∈ gaussSpace (Zp M) (memLp_Zp hA hne hμ) := fun v => by
    refine hd.induction_on v ?_ fun φ => ?_
    · exact (Submodule.isClosed_topologicalClosure _).preimage X.continuous
    · rw [show X (vecL hA hne φ) = L φ from hX φ]
      exact toLp_mem_gaussSpace _ φ
  refine ⟨X, isGaussianProcess_of_mem_gaussSpace (gp_Zp hA hne hμ) (int_Zp hA hne hμ) _ X hmem,
    fun v => (isCGauss_of_mem_gaussSpace (gp_Zp hA hne hμ) (int_Zp hA hne hμ) _ (hmem v)).2, fun φ => ?_⟩
  rw [hX]
  exact (memLp_Zp hA hne hμ φ).coeFn_toLp.symm

end IGBlueprint.Lib.N30_4FinRing
