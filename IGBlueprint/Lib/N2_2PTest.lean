import IGBlueprint.Lib.N2_2Hull

/-!
# Node 2.2, item 7 (analytic part): Dirichlet tests and their Green forms

For a test `v` on `ℍ` supported in an open `V ⊆ ℍ`:

* `dirTest v = −Δv/2π` is Leo's Laplacian test `lapTest V v` (`dirTest_eq_lapTest`);
* `regular` is the distribution of a continuous function (`regular_eq`, `regular_test`);
* `covVec V` is linear on tests (`covL`), so `G_V(φ, ψ) = ⟪covL φ, covL ψ⟫`;
* `⟪covVec_V(−Δv/2π), covVec_V(−Δv'/2π)⟫ = (v, v')_∇` (`inner_covVec_dirTest`) and
  `⟪covVec_V(−Δv/2π), covVec_V φ⟫ = ∫ φ v` (`inner_covVec_dirTest_left`);
* the Gram computation `‖Σ (uᵢ − βᵢ) gᵢ + y‖² = Σ uᵢ² + ‖y − Σ βᵢ gᵢ‖²` for an orthonormal family `g` and
  `βᵢ = ⟪gᵢ, y⟫` (`norm_sq_shift`).
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology MeasureTheory Function ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
open Laplacian

namespace IGBlueprint.Lib.N2_2Integrand

open IGBlueprint QuantumZipper InteractingSLE InteractingSLE.Coupling LQGMetric LQGMetric.MarkovZB
  LQGMetric.MarkovHarm InteractingSLE.LocalSets QuantumZipper.K3 QuantumZipper.Thm11Asm

theorem d2_eq {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (v z : ℂ) :
    d2 f v z = iteratedFDeriv ℝ 2 f z ![v, v] := by
  rw [iteratedFDeriv_two_apply]
  unfold d2
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z
  rw [fderiv_clm_apply hd (differentiableAt_const v)]
  simp

theorem negLap_eq {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (z : ℂ) :
    negLap f z = -(2 * Real.pi)⁻¹ * Δ f z := by
  rw [negLap, InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane, d2_eq hf, d2_eq hf]
  ring

theorem dirTest_eq_lapTest (v : HTest) {V : TopologicalSpace.Opens ℂ} (hVH : V ≤ upperHalfPlaneOpens)
    (hv : tsupport (v : ℂ → ℝ) ⊆ V) :
    dirTest v = lapTest V ⟨v, v.contDiff, v.hasCompactSupport, hv⟩ := by
  have hval : ∀ z, lapTest V ⟨v, v.contDiff, v.hasCompactSupport, hv⟩ z = negLap v z := fun z => by
    rw [coe_lapTest hVH, negLap_eq (v.contDiff.of_le (by norm_cast))]
    rfl
  have hspec : ∀ z, dirTest v z = negLap v z :=
    Classical.epsilon_spec (p := fun φ : Test hWin => ∀ z, φ z = negLap v z) ⟨_, hval⟩
  ext z
  rw [hspec, hval]

theorem regular_eq {g : ℂ → ℝ} {T : HField} (hT : ∀ φ : HTest, T φ = ∫ z, g z * φ z) :
    regular hWin g = T := by
  have hs : ∀ φ : HTest, regular hWin g φ = ∫ z, g z * φ z :=
    Classical.epsilon_spec (p := fun k : HField => ∀ φ : Test hWin, k φ = ∫ z, g z * φ z) ⟨T, hT⟩
  ext φ
  rw [hs, hT]

theorem regular_test (v φ : HTest) : regular hWin v φ = ∫ z, v z * φ z := by
  rw [regular_eq (T := SupercriticalConformalCovariance.GM24.smoothDist hWin v)
    (fun φ => smoothDist_apply_eq v.continuous.continuousOn φ)]
  exact smoothDist_apply_eq v.continuous.continuousOn φ

/-! ### Linearity of `covVec` on tests -/

theorem covVec_smul_add {V : Set ℂ} (hV : IsOpen V) (hVH : V ⊆ H) (a : ℝ) (φ ψ : HTest) :
    covVec V ⇑(a • φ + ψ) = a • covVec V φ + covVec V ψ :=
  covVec_lin hV hVH (toTestFunH φ) (toTestFunH ψ) (toTestFunH (a • φ + ψ)) a (fun z => by
    simp [toTestFunH])

/-- `covVec V` as a linear map on tests. -/
def covL {V : Set ℂ} (hV : IsOpen V) (hVH : V ⊆ H) : HTest →ₗ[ℝ] GradSpace V where
  toFun φ := covVec V φ
  map_add' φ ψ := by
    have := covVec_smul_add hV hVH 1 φ ψ
    rwa [one_smul, one_smul] at this
  map_smul' a φ := by
    have := covVec_smul_add hV hVH a φ 0
    rw [add_zero] at this
    rw [this, RingHom.id_apply]
    have h0 : covVec V ⇑(0 : HTest) = 0 := covVec_zero V hV hVH
    rw [h0, add_zero]

theorem covL_apply {V : Set ℂ} (hV : IsOpen V) (hVH : V ⊆ H) (φ : HTest) : covL hV hVH φ = covVec V φ := rfl

theorem greenCov_eq_inner {V : Set ℂ} (hV : IsOpen V) (hVH : V ⊆ H) (φ ψ : HTest) :
    greenCov V φ ψ = ⟪covL hV hVH φ, covL hV hVH ψ⟫ :=
  zeroGFFTestCov_eq_inner_covVec hV hVH φ ψ

/-! ### The Dirichlet directions -/

theorem covVec_dirTest {V : Set ℂ} (hV : IsOpen V) (hVH : V ⊆ H) (v : HTest)
    (hv : tsupport (v : ℂ → ℝ) ⊆ V) : covVec V (dirTest v) = gradFeat V v := by
  have hVo : (⟨V, hV⟩ : TopologicalSpace.Opens ℂ) ≤ upperHalfPlaneOpens := hVH
  rw [dirTest_eq_lapTest v hVo hv]
  exact covVec_lapTest hVo hV hVH subset_rfl _

theorem energy_eq {V : Set ℂ} {f : ℂ → ℝ} (hf : tsupport f ⊆ V) (hVH : V ⊆ H) :
    dirichletEnergyOn V f = dirichletEnergyOn H f := by
  rw [energy_eq_of_tsupport_subset hf, energy_eq_of_tsupport_subset (hf.trans hVH)]

theorem inner_covVec_dirTest {V : Set ℂ} (hV : IsOpen V) (hVH : V ⊆ H) {v v' : HTest}
    (hv : tsupport (v : ℂ → ℝ) ⊆ V) (hv' : tsupport (v' : ℂ → ℝ) ⊆ V) :
    ⟪covVec V (dirTest v), covVec V (dirTest v')⟫ = dirPair (points hWin) v v' := by
  rw [covVec_dirTest hV hVH v hv, covVec_dirTest hV hVH v' hv']
  have hD := isDNSpace_zeroSpace V
  have hfv : (v : ℂ → ℝ) ∈ zeroSpace V := ⟨v.contDiff, v.hasCompactSupport, hv⟩
  have hfv' : (v' : ℂ → ℝ) ∈ zeroSpace V := ⟨v'.contDiff, v'.hasCompactSupport, hv'⟩
  have hs : (v : ℂ → ℝ) + v' ∈ zeroSpace V := hD.add_mem _ hfv _ hfv'
  have hn : ∀ f ∈ zeroSpace V, ‖gradFeat V f‖ ^ 2 = dirichletEnergyOn H f := fun f hf => by
    rw [norm_gradFeat_sq (hD.smooth f hf) (hD.energy f hf), energy_eq hf.2.2 hVH]
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    ← gradFeat_add hD hfv hfv', ← sq, ← sq, ← sq, hn _ hs, hn _ hfv, hn _ hfv']
  rfl

theorem inner_covVec_dirTest_left {V : Set ℂ} (hV : IsOpen V) (hVH : V ⊆ H) {v : HTest}
    (hv : tsupport (v : ℂ → ℝ) ⊆ V) (φ : HTest) :
    ⟪covVec V (dirTest v), covVec V φ⟫ = ∫ z, v z * φ z := by
  have hVo : (⟨V, hV⟩ : TopologicalSpace.Opens ℂ) ≤ upperHalfPlaneOpens := hVH
  rw [← zeroGFFTestCov_eq_inner_covVec hV hVH, dirTest_eq_lapTest v hVo hv,
    LocalExt.zeroGFFTestCov_lapTest_eq hV hVH]
  exact integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)

/-- A harmonic distribution on an open `V` kills the Dirichlet directions of tests supported in `V`. -/
theorem dirTest_eq_zero_of_harmonic {T : HField} {V : Set ℂ} (hV : IsOpen V) (hVH : V ⊆ H)
    (hT : IsHarmonicDistOn T V) {v : HTest} (hv : tsupport (v : ℂ → ℝ) ⊆ V) : T (dirTest v) = 0 := by
  have hVo : (⟨V, hV⟩ : TopologicalSpace.Opens ℂ) ≤ upperHalfPlaneOpens := hVH
  rw [dirTest_eq_lapTest v hVo hv]
  exact IsHarmonicDistOn.apply_lapTest_eq_zero hV hT hVo subset_rfl _

/-! ### The Gram computation -/

theorem norm_sq_shift {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} {g : Fin n → E}
    (hg : ∀ i j, ⟪g i, g j⟫ = if i = j then 1 else 0) (y : E) (u : Fin n → ℝ) :
    ‖∑ i, (u i - ⟪g i, y⟫) • g i + y‖ ^ 2 =
      ∑ i, u i ^ 2 + ‖∑ i, (0 - ⟪g i, y⟫) • g i + y‖ ^ 2 := by
  set z : E := ∑ i, (0 - ⟪g i, y⟫) • g i + y with hz
  have hgz : ∀ k, ⟪g k, z⟫ = 0 := fun k => by
    rw [hz, inner_add_right, inner_sum]
    simp only [inner_smul_right, hg, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
    ring
  have e : ∑ i, (u i - ⟪g i, y⟫) • g i + y = ∑ i, u i • g i + z := by
    rw [hz, ← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_smul]
    ring_nf
  have hsq : ‖∑ i, u i • g i‖ ^ 2 = ∑ i, u i ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_left, inner_sum]
    simp only [inner_smul_right, hg, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, conj_trivial]
    ring
  have hcross : ⟪∑ i, u i • g i, z⟫ = 0 := by
    rw [sum_inner]
    exact Finset.sum_eq_zero fun i _ => by rw [inner_smul_left, hgz, mul_zero]
  rw [e, norm_add_sq_real, hcross, hsq]
  ring

end IGBlueprint.Lib.N2_2Integrand
