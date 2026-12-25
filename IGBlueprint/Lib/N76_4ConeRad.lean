import IGBlueprint.Lib.N9_5FinSob

/-!
The radial average of a test function: a continuous linear map on test functions, which keeps the
integral and does not increase any Sobolev norm of nonnegative order.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real ContDiff Distributions BoundedContinuousFunction FourierTransform

namespace IGBlueprint.Lib.N76_4Cone

open IGBlueprint LQGMetric

/-! ### Averaging a parameter over `[-π, π]` -/

/-- The integral over the parameter. -/
def avg {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (G : ℝ × ℂ → V) (z : ℂ) : V :=
  ∫ θ in Icc (-π) π, G (θ, z)

/-- The derivative in the second variable. -/
def dz {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (G : ℝ × ℂ → V) (p : ℝ × ℂ) :
    ℂ →L[ℝ] V :=
  (fderiv ℝ G p).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)

section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {G : ℝ × ℂ → V}

lemma hasFDerivAt_slice (hG : ContDiff ℝ ∞ G) (θ : ℝ) (z : ℂ) :
    HasFDerivAt (fun w => G (θ, w)) (dz G (θ, z)) z :=
  (hG.differentiable (by simp) (θ, z)).hasFDerivAt.comp z (hasFDerivAt_prodMk_right θ z)

lemma fderiv_slice (hG : ContDiff ℝ ∞ G) (θ : ℝ) :
    fderiv ℝ (fun w => G (θ, w)) = fun w => dz G (θ, w) :=
  funext fun z => (hasFDerivAt_slice hG θ z).fderiv

lemma contDiff_dz (hG : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (dz G) :=
  (hG.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const

omit [NormedSpace ℝ V] in
lemma cont_slice (hG : Continuous G) (z : ℂ) : Continuous fun θ => G (θ, z) :=
  hG.comp (continuous_id.prodMk continuous_const)

lemma hasFDerivAt_avg (hG : ContDiff ℝ ∞ G) (z : ℂ) :
    HasFDerivAt (avg G) (avg (dz G) z) z := by
  have hd := contDiff_dz hG
  have hc : IsCompact (Icc (-π) π ×ˢ Metric.closedBall z 1) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hd.continuous.continuousOn
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume.restrict (Icc (-π) π))
    (F := fun w θ => G (θ, w)) (F' := fun w θ => dz G (θ, w)) (bound := fun _ => C)
    (s := Metric.ball z 1) (x₀ := z) (Metric.ball_mem_nhds _ one_pos)
    (Eventually.of_forall fun w => (cont_slice hG.continuous w).aestronglyMeasurable)
    ((cont_slice hG.continuous z).continuousOn.integrableOn_compact isCompact_Icc)
    (cont_slice hd.continuous z).aestronglyMeasurable ?_
    (integrableOn_const isCompact_Icc.measure_lt_top.ne) ?_
  · refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun θ hθ w hw => ?_)
    exact hC (θ, w) ⟨hθ, Metric.ball_subset_closedBall hw⟩
  · exact Eventually.of_forall fun θ w _ => hasFDerivAt_slice hG θ w

end

lemma contDiff_avg_nat : ∀ (n : ℕ) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (G : ℝ × ℂ → V), ContDiff ℝ ∞ G → ContDiff ℝ n (avg G)
  | 0, _, _, _, _, G, hG => by
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun z =>
      (hasFDerivAt_avg hG z).continuousAt)
  | n+1, V, _, _, _, G, hG => by
    rw [Nat.cast_add_one, contDiff_succ_iff_fderiv]
    refine ⟨fun z => (hasFDerivAt_avg hG z).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ (avg G) = avg (dz G) from funext fun z => (hasFDerivAt_avg hG z).fderiv]
    exact contDiff_avg_nat n (dz G) (contDiff_dz hG)

lemma cont_iter : ∀ (n : ℕ) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (G : ℝ × ℂ → V), ContDiff ℝ ∞ G → ∀ z,
    Continuous fun θ => iteratedFDeriv ℝ n (fun w => G (θ, w)) z
  | 0, V, _, _, G, hG, z => by
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ ℂ V).symm.continuous.comp (cont_slice hG.continuous z)
  | n+1, V, _, _, G, hG, z => by
    simp only [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, fderiv_slice hG]
    exact (continuousMultilinearCurryRightEquiv' ℝ n ℂ V).symm.continuous.comp
      (cont_iter n (dz G) (contDiff_dz hG) z)

lemma iter_avg : ∀ (n : ℕ) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (G : ℝ × ℂ → V), ContDiff ℝ ∞ G → ∀ z,
    iteratedFDeriv ℝ n (avg G) z
      = ∫ θ in Icc (-π) π, iteratedFDeriv ℝ n (fun w => G (θ, w)) z
  | 0, V, _, _, _, G, _, z => by
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact ((continuousMultilinearCurryFin0 ℝ ℂ V).symm.toContinuousLinearEquiv.integral_comp_comm
      (μ := volume.restrict (Icc (-π) π)) (fun θ => G (θ, z))).symm
  | n+1, V, _, _, _, G, hG, z => by
    have h : fderiv ℝ (avg G) = avg (dz G) := funext fun z => (hasFDerivAt_avg hG z).fderiv
    simp only [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, fderiv_slice hG]
    rw [h, iter_avg n (dz G) (contDiff_dz hG) z]
    exact ((continuousMultilinearCurryRightEquiv' ℝ n ℂ V).symm.toContinuousLinearEquiv.integral_comp_comm
      (μ := volume.restrict (Icc (-π) π))
      (fun θ => iteratedFDeriv ℝ n (fun w => dz G (θ, w)) z)).symm

/-! ### Rotations -/

/-- Multiplication by `e^{iθ}`. -/
def rot (θ : ℝ) (z : ℂ) : ℂ := Complex.exp (θ * Complex.I) * z

lemma cont_rot : Continuous fun p : ℝ × ℂ => rot p.1 p.2 := by unfold rot; fun_prop

lemma norm_rot (θ : ℝ) (z : ℂ) : ‖rot θ z‖ = ‖z‖ := by
  rw [rot, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

lemma rot_neg_rot (θ : ℝ) (z : ℂ) : rot (-θ) (rot θ z) = z := by
  unfold rot
  rw [← mul_assoc, ← Complex.exp_add]
  simp

lemma integral_rot {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (θ : ℝ) (g : ℂ → E) :
    ∫ z, g (rot θ z) = ∫ z, g z := by
  have h : (fun z => rot θ z) = (rotation (Circle.exp θ) : ℂ → ℂ) := by
    funext z; simp [rot, rotation_apply, Circle.coe_exp]
  have hm := (rotation (Circle.exp θ)).measurePreserving
  have := hm.integral_comp (rotation (Circle.exp θ)).toHomeomorph.measurableEmbedding g
  rw [← this]
  exact integral_congr_ae (Eventually.of_forall fun z => congrArg g (congrFun h z))

/-- Integrability after a rotation. -/
lemma integrable_rot {g : ℂ → ℝ} (hg : Integrable g) (θ : ℝ) : Integrable fun z => g (rot θ z) := by
  have h : (fun z => g (rot θ z)) = g ∘ (rotation (Circle.exp θ)) := by
    funext z; simp [rot, rotation_apply, Circle.coe_exp]
  rw [h]
  exact ((rotation (Circle.exp θ)).measurePreserving.integrable_comp_emb
    (rotation (Circle.exp θ)).toHomeomorph.measurableEmbedding).2 hg

/-- The union of the rotations of `K`. -/
def sat (K : Set ℂ) : Set ℂ := (fun p : ℝ × ℂ => rot p.1 p.2) '' (Icc (-π) π ×ˢ K)

lemma isCompact_sat {K : Set ℂ} (hK : IsCompact K) : IsCompact (sat K) :=
  (isCompact_Icc.prod hK).image cont_rot

lemma mem_sat_of {K : Set ℂ} {θ : ℝ} (hθ : θ ∈ Icc (-π) π) {z : ℂ} (h : rot θ z ∈ K) :
    z ∈ sat K :=
  ⟨(-θ, rot θ z), ⟨⟨neg_le_neg hθ.2, by simpa using neg_le_neg hθ.1⟩, h⟩, rot_neg_rot θ z⟩

/-! ### The radial average -/

/-- `φ` turned by the parameter. -/
def turned (φ : ℂ → ℝ) (p : ℝ × ℂ) : ℝ := φ (rot p.1 p.2)

/-- The average of `φ` over the rotations. -/
def rad (φ : ℂ → ℝ) (z : ℂ) : ℝ := (2 * π)⁻¹ * avg (turned φ) z

lemma contDiff_turned {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (turned φ) := by
  refine hφ.comp ?_
  unfold rot
  exact (Complex.contDiff_exp.comp
    ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const)).mul contDiff_snd

lemma contDiff_rad {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (rad φ) :=
  contDiff_const.mul (contDiff_infty.2 fun n => contDiff_avg_nat n _ (contDiff_turned hφ))

lemma int_turned {φ : ℂ → ℝ} (hφ : Continuous φ) (z : ℂ) :
    IntegrableOn (fun θ => turned φ (θ, z)) (Icc (-π) π) :=
  (hφ.comp (cont_rot.comp (continuous_id.prodMk continuous_const))).continuousOn.integrableOn_compact
    isCompact_Icc

lemma rad_add {φ ψ : ℂ → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ) (z : ℂ) :
    rad (fun x => φ x + ψ x) z = rad φ z + rad ψ z := by
  unfold rad avg
  rw [← mul_add, ← integral_add (int_turned hφ z) (int_turned hψ z)]
  rfl

lemma rad_smul (c : ℝ) (φ : ℂ → ℝ) (z : ℂ) : rad (fun x => c * φ x) z = c * rad φ z := by
  unfold rad avg turned
  rw [integral_const_mul]; ring

lemma rad_eq_zero {φ : ℂ → ℝ} {K : Set ℂ} (hφ : ∀ x, x ∉ K → φ x = 0) {z : ℂ} (hz : z ∉ sat K) :
    rad φ z = 0 := by
  have : avg (turned φ) z = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun θ hθ => hφ _ fun h => hz (mem_sat_of hθ h)
  rw [rad, this, mul_zero]

/-! ### Continuity on test functions -/

lemma norm_mulLeft_le (θ : ℝ) :
    ‖ContinuousLinearMap.mul ℝ ℂ (Complex.exp (θ * Complex.I))‖ ≤ 1 :=
  (ContinuousLinearMap.opNorm_mul_apply_le _ _ _).trans_eq (Complex.norm_exp_ofReal_mul_I θ)

/-- Precomposition with the rotation, on `i`-linear maps. -/
def compL (i : ℕ) (θ : ℝ) :
    (ContinuousMultilinearMap ℝ (fun _ : Fin i => ℂ) ℝ) →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin i => ℂ) ℝ :=
  ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
    (fun _ : Fin i => ℂ) (fun _ : Fin i => ℂ) ℝ
    (fun _ => ContinuousLinearMap.mul ℝ ℂ (Complex.exp (θ * Complex.I)))

lemma continuous_compL (i : ℕ) : Continuous (compL i) :=
  (ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
    (fun _ : Fin i => ℂ) (fun _ : Fin i => ℂ) ℝ).cont.comp <|
    continuous_pi fun _ => (ContinuousLinearMap.mul ℝ ℂ).continuous.comp
      (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))

lemma norm_compL_le (i : ℕ) (θ : ℝ) (f : ContinuousMultilinearMap ℝ (fun _ : Fin i => ℂ) ℝ) :
    ‖compL i θ f‖ ≤ ‖f‖ := by
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le f _).trans ?_
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  rw [Finset.prod_const]
  exact pow_le_one₀ (norm_nonneg _) (norm_mulLeft_le θ)

lemma iter_turned {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (i : ℕ) (θ : ℝ) (z : ℂ) :
    iteratedFDeriv ℝ i (fun w => turned φ (θ, w)) z = compL i θ (iteratedFDeriv ℝ i φ (rot θ z)) :=
  (ContinuousLinearMap.mul ℝ ℂ (Complex.exp (θ * Complex.I))).iteratedFDeriv_comp_right
    hφ z (i := i) (mod_cast le_top)

lemma iter_rad {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (i : ℕ) (z : ℂ) :
    iteratedFDeriv ℝ i (rad φ) z
      = (2 * π)⁻¹ • ∫ θ in Icc (-π) π, compL i θ (iteratedFDeriv ℝ i φ (rot θ z)) := by
  have h1 : rad φ = (2 * π)⁻¹ • avg (turned φ) := rfl
  have h2 : ContDiff ℝ i (avg (turned φ)) := contDiff_avg_nat i _ (contDiff_turned hφ)
  rw [h1, iteratedFDeriv_const_smul_apply h2.contDiffAt, iter_avg i _ (contDiff_turned hφ) z]
  simp only [iter_turned hφ]

/-- The average on bounded continuous fields of `i`-linear maps. -/
def lamF (i : ℕ) (f : ℂ →ᵇ ContinuousMultilinearMap ℝ (fun _ : Fin i => ℂ) ℝ) (z : ℂ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin i => ℂ) ℝ :=
  (2 * π)⁻¹ • ∫ θ in Icc (-π) π, compL i θ (f (rot θ z))

lemma cont_lam (i : ℕ) (f : ℂ →ᵇ ContinuousMultilinearMap ℝ (fun _ : Fin i => ℂ) ℝ) :
    Continuous fun p : ℂ × ℝ => compL i p.2 (f (rot p.2 p.1)) :=
  ((continuous_compL i).comp continuous_snd).clm_apply
    (f.continuous.comp (cont_rot.comp (continuous_snd.prodMk continuous_fst)))

lemma int_lam (i : ℕ) (f : ℂ →ᵇ ContinuousMultilinearMap ℝ (fun _ : Fin i => ℂ) ℝ) (z : ℂ) :
    IntegrableOn (fun θ => compL i θ (f (rot θ z))) (Icc (-π) π) :=
  ((cont_lam i f).comp (continuous_const.prodMk continuous_id :
    Continuous fun θ : ℝ => (z, θ))).continuousOn.integrableOn_compact isCompact_Icc

lemma vol_Icc : volume.real (Icc (-π) π) = 2 * π := by
  rw [Real.volume_real_Icc_of_le (by linarith [Real.pi_pos])]; ring

lemma norm_lamF_le (i : ℕ) (f : ℂ →ᵇ ContinuousMultilinearMap ℝ (fun _ : Fin i => ℂ) ℝ) (z : ℂ) :
    ‖lamF i f z‖ ≤ ‖f‖ := by
  have hp := Real.pi_pos
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc (-π) π) (C := ‖f‖)
    (f := fun θ => compL i θ (f (rot θ z))) isCompact_Icc.measure_lt_top
    (fun θ _ => (norm_compL_le i θ _).trans (f.norm_coe_le_norm _))
  rw [vol_Icc] at h
  rw [lamF, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc _ ≤ (2 * π)⁻¹ * (‖f‖ * (2 * π)) := by gcongr
    _ = ‖f‖ := by field_simp

/-- `lamF` as a bounded operator. -/
def lam (i : ℕ) : (ℂ →ᵇ ContinuousMultilinearMap ℝ (fun _ : Fin i => ℂ) ℝ) →L[ℝ]
    (ℂ →ᵇ ContinuousMultilinearMap ℝ (fun _ : Fin i => ℂ) ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f => BoundedContinuousFunction.ofNormedAddCommGroup (lamF i f)
        (by
          unfold lamF
          exact (continuous_parametric_integral_of_continuous (μ := volume)
            (f := fun z θ => compL i θ (f (rot θ z))) (cont_lam i f) isCompact_Icc).const_smul ((2 * π)⁻¹ : ℝ))
        ‖f‖ (norm_lamF_le i f)
      map_add' := fun f g => by
        ext1 z
        show lamF i (f + g) z = lamF i f z + lamF i g z
        unfold lamF
        rw [← smul_add, ← integral_add (int_lam i f z) (int_lam i g z)]
        simp only [BoundedContinuousFunction.coe_add, Pi.add_apply, map_add]
      map_smul' := fun c f => by
        ext1 z
        show lamF i (c • f) z = c • lamF i f z
        unfold lamF
        simp only [BoundedContinuousFunction.coe_smul, map_smul]
        rw [integral_smul, smul_comm] }
    1 (fun f => by
      rw [one_mul]
      exact (BoundedContinuousFunction.norm_le (norm_nonneg f)).2 fun z => norm_lamF_le i f z)

/-- `sat K` as a compact set. -/
def satK (K : Compacts ℂ) : Compacts ℂ := ⟨sat K, isCompact_sat K.isCompact⟩

/-- The radial average from `𝓓_K` to `𝓓_{sat K}`. -/
def radK (K : Compacts ℂ) : 𝓓^{⊤}_{K}(ℂ, ℝ) →ₗ[ℝ] 𝓓^{⊤}_{satK K}(ℂ, ℝ) where
  toFun φ :=
    { toFun := rad φ
      contDiff' := contDiff_rad φ.contDiff
      zero_on_compl' := fun _ hx => rad_eq_zero (fun _ hy => φ.zero_on_compl hy) hx }
  map_add' φ ψ := by
    ext x; exact rad_add φ.continuous ψ.continuous x
  map_smul' c φ := by
    ext x; exact rad_smul c φ x

lemma continuous_radK (K : Compacts ℂ) : Continuous (radK K) := by
  rw [ContDiffMapSupportedIn.continuous_iff_comp]
  intro i
  have key : (ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ i ∘ radK K) =
      lam i ∘ ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ i := by
    funext φ
    ext1 x
    simp only [Function.comp_apply, ContDiffMapSupportedIn.structureMapCLM_top_apply]
    refine (iter_rad φ.contDiff i x).trans ?_
    show _ = lamF i (ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ i φ) x
    unfold lamF
    simp only [ContDiffMapSupportedIn.structureMapCLM_top_apply]
  rw [key]
  exact (lam i).continuous.comp (ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ i).continuous

lemma compact_rad {φ : ℂ → ℝ} (hφ : HasCompactSupport φ) : HasCompactSupport (rad φ) :=
  HasCompactSupport.intro (isCompact_sat hφ.isCompact) fun _ hx =>
    rad_eq_zero (fun _ hy => image_eq_zero_of_notMem_tsupport hy) hx

lemma tsupport_rad {φ : ℂ → ℝ} {K : Set ℂ} (hK : IsCompact K) (h : tsupport φ ⊆ K) :
    tsupport (rad φ) ⊆ sat K := by
  refine closure_minimal (fun x hx => ?_) (isCompact_sat hK).isClosed
  by_contra hn
  exact hx (rad_eq_zero (fun y hy => image_eq_zero_of_notMem_tsupport fun hc => hy (h hc)) hn)

/-- The radial average as an operator on test functions. -/
def testRad : TestC →L[ℝ] TestC :=
  TestFunction.mkCLM ℝ
    (fun φ => ⟨rad φ, contDiff_rad φ.contDiff, compact_rad φ.hasCompactSupport, subset_univ _⟩)
    (fun φ ψ => by ext x; exact rad_add φ.continuous ψ.continuous x)
    (fun c φ => by ext x; exact rad_smul c φ x)
    (fun K _ => by
      have : (fun φ : TestC => (⟨rad φ, contDiff_rad φ.contDiff,
            compact_rad φ.hasCompactSupport, subset_univ _⟩ : TestC)) ∘
          TestFunction.ofSupportedIn (subset_univ (K : Set ℂ)) =
          TestFunction.ofSupportedInCLM ℝ (subset_univ (satK K : Set ℂ)) ∘ radK K := by
        funext φ; ext x; rfl
      rw [this]
      exact (TestFunction.ofSupportedInCLM ℝ _).continuous.comp (continuous_radK K))

lemma testRad_apply (φ : TestC) (x : ℂ) : testRad φ x = rad φ x := rfl

lemma coe_testRad (φ : TestC) : (⇑(testRad φ) : ℂ → ℝ) = rad φ := rfl

/-! ### Integrals against the radial average -/

lemma integral_rad_mul {φ : ℂ → ℝ} (hφ : Continuous φ) (hs : HasCompactSupport φ) {g : ℂ → ℂ}
    (hg : Continuous g) :
    ∫ z, (rad φ z : ℂ) * g z
      = ((2 * π)⁻¹ : ℝ) * ∫ θ in Icc (-π) π, ∫ w, (φ w : ℂ) * g (rot (-θ) w) := by
  have h1 : ∀ z, (rad φ z : ℂ) * g z
      = ((2 * π)⁻¹ : ℝ) * ∫ θ in Icc (-π) π, (φ (rot θ z) : ℂ) * g z := by
    intro z
    rw [integral_mul_const, integral_complex_ofReal]
    simp only [rad, avg, turned, Complex.ofReal_mul, mul_assoc]
  simp_rw [h1]
  rw [integral_const_mul]
  congr 1
  have hc : Continuous fun p : ℂ × ℝ => (φ (rot p.2 p.1) : ℂ) * g p.1 :=
    (Complex.continuous_ofReal.comp (hφ.comp
      (cont_rot.comp (continuous_snd.prodMk continuous_fst)))).mul (hg.comp continuous_fst)
  have hi : Integrable (fun p : ℂ × ℝ => (φ (rot p.2 p.1) : ℂ) * g p.1)
      (volume.prod (volume.restrict (Icc (-π) π))) := by
    have h2 : IntegrableOn (fun p : ℂ × ℝ => (φ (rot p.2 p.1) : ℂ) * g p.1)
        (univ ×ˢ Icc (-π) π) (volume.prod volume) := by
      refine (hc.continuousOn.integrableOn_compact
        ((isCompact_sat hs.isCompact).prod
          (isCompact_Icc (a := -π) (b := π)))).of_forall_sdiff_eq_zero
        (MeasurableSet.univ.prod measurableSet_Icc) fun p hp => ?_
      have hn : p.1 ∉ sat (tsupport φ) := fun h => hp.2 ⟨h, hp.1.2⟩
      have : φ (rot p.2 p.1) = 0 :=
        image_eq_zero_of_notMem_tsupport fun h => hn (mem_sat_of hp.1.2 h)
      simp [this]
    rwa [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at h2
  rw [integral_integral_swap (f := fun z θ => (φ (rot θ z) : ℂ) * g z) hi]
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  show ∫ z, (φ (rot θ z) : ℂ) * g z = ∫ w, (φ w : ℂ) * g (rot (-θ) w)
  rw [← integral_rot θ (fun w => (φ w : ℂ) * g (rot (-θ) w))]
  simp only [rot_neg_rot]

lemma integral_rad {φ : ℂ → ℝ} (hφ : Continuous φ) (hs : HasCompactSupport φ) :
    ∫ z, rad φ z = ∫ z, φ z := by
  have h := integral_rad_mul hφ hs (g := fun _ => 1) continuous_const
  simp only [mul_one] at h
  rw [integral_complex_ofReal, integral_complex_ofReal, setIntegral_const, vol_Icc,
    Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_inj] at h
  rw [h]
  have := Real.pi_pos
  field_simp

/-! ### The Sobolev norm does not increase -/

/-- The Fourier transform in the normalisation of `sobolevSq`. -/
def ft (φ : ℂ → ℝ) (ξ : ℂ) : ℂ :=
  ∫ z : ℂ, (φ z : ℂ) * cis (-(ξ.re * z.re + ξ.im * z.im))

lemma dot_rot (θ : ℝ) (ξ w : ℂ) :
    ξ.re * (rot (-θ) w).re + ξ.im * (rot (-θ) w).im
      = (rot θ ξ).re * w.re + (rot θ ξ).im * w.im := by
  unfold rot
  simp only [Complex.mul_re, Complex.mul_im, Complex.exp_re, Complex.exp_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_self, add_zero,
    Real.exp_zero, one_mul, Complex.neg_re, Complex.neg_im, neg_zero, Real.cos_neg, Real.sin_neg,
    Complex.ofReal_neg]
  ring

lemma ft_rad {φ : ℂ → ℝ} (hφ : Continuous φ) (hs : HasCompactSupport φ) (ξ : ℂ) :
    ft (rad φ) ξ = ((2 * π)⁻¹ : ℝ) * ∫ θ in Icc (-π) π, ft φ (rot θ ξ) := by
  have hg : Continuous fun z : ℂ => cis (-(ξ.re * z.re + ξ.im * z.im)) := by
    unfold cis; fun_prop
  unfold ft
  rw [integral_rad_mul hφ hs hg]
  simp only [dot_rot]

lemma ft_eq (φ : ℂ → ℝ) (ξ : ℂ) : ft φ ξ = 𝓕 (InteractingSLE.Sobolev.cplx φ) ((2 * π)⁻¹ • ξ) :=
  N4_7.inner_eq_fourier φ ξ

lemma cont_ft {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) : Continuous (ft φ) := by
  have : ft φ = fun ξ => 𝓕 (InteractingSLE.Sobolev.cplx φ) ((2 * π)⁻¹ • ξ) := funext (ft_eq φ)
  rw [this]
  exact (InteractingSLE.Sobolev.continuous_fourier_cplx hφ hs).comp (continuous_const_smul _)

lemma int_sob {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) {s : ℝ} (hs0 : 0 ≤ s) :
    Integrable fun ξ : ℂ => (1 + ‖ξ‖ ^ 2) ^ s * ‖ft φ ξ‖ ^ 2 := by
  have hπ : (0 : ℝ) < 2 * π := by positivity
  have h := ((N4_7Reg.integrable_weight hφ hs hs0).comp_smul (inv_ne_zero hπ.ne')).const_mul
    ((4 * π ^ 2) ^ s)
  refine h.mono' (((continuous_const.add (continuous_norm.pow 2)).rpow_const
    fun _ => Or.inr hs0).mul ((cont_ft hφ hs).norm.pow 2)).aestronglyMeasurable
    (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_of_nonneg (by positivity), ft_eq]
  rw [← mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
  gcongr
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hπ.le), mul_pow]
  have h1 : (4 * π ^ 2) * ((2 * π)⁻¹ ^ 2 * ‖ξ‖ ^ 2) = ‖ξ‖ ^ 2 := by
    field_simp; ring
  have h2 : 1 ≤ 4 * π ^ 2 := by nlinarith [Real.pi_gt_three]
  rw [mul_add, h1, mul_one]
  linarith

lemma sq_avg_le {h : ℝ → ℂ} (hh : Continuous h) :
    ‖((2 * π)⁻¹ : ℝ) * ∫ θ in Icc (-π) π, h θ‖ ^ 2
      ≤ (2 * π)⁻¹ * ∫ θ in Icc (-π) π, ‖h θ‖ ^ 2 := by
  have hp : (0 : ℝ) < 2 * π := by positivity
  set a := ∫ θ in Icc (-π) π, ‖h θ‖ with ha
  set b := ∫ θ in Icc (-π) π, ‖h θ‖ ^ 2 with hb
  have i1 : IntegrableOn (fun θ => ‖h θ‖) (Icc (-π) π) :=
    hh.norm.continuousOn.integrableOn_compact isCompact_Icc
  have i2 : IntegrableOn (fun θ => ‖h θ‖ ^ 2) (Icc (-π) π) :=
    (hh.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  set m := a / (2 * π) with hm
  have key : 0 ≤ b - 2 * m * a + m ^ 2 * (2 * π) := by
    have h0 : 0 ≤ ∫ θ in Icc (-π) π, (‖h θ‖ - m) ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have e : ∫ θ in Icc (-π) π, (‖h θ‖ - m) ^ 2
        = ∫ θ in Icc (-π) π, (‖h θ‖ ^ 2 - 2 * m * ‖h θ‖ + m ^ 2) :=
      integral_congr_ae (Eventually.of_forall fun θ => by
        show (‖h θ‖ - m) ^ 2 = ‖h θ‖ ^ 2 - 2 * m * ‖h θ‖ + m ^ 2
        ring)
    have i3 : IntegrableOn (fun _ : ℝ => m ^ 2) (Icc (-π) π) :=
      integrableOn_const isCompact_Icc.measure_lt_top.ne
    have e2 : ∫ θ in Icc (-π) π, (‖h θ‖ ^ 2 - 2 * m * ‖h θ‖ + m ^ 2)
        = (∫ θ in Icc (-π) π, (‖h θ‖ ^ 2 - 2 * m * ‖h θ‖)) + ∫ _ in Icc (-π) π, m ^ 2 :=
      integral_add (i2.sub (i1.const_mul _)) i3
    rw [e, e2, integral_sub i2 (i1.const_mul _), integral_const_mul, setIntegral_const, vol_Icc,
      smul_eq_mul, ← ha, ← hb] at h0
    linarith
  have e : b - 2 * m * a + m ^ 2 * (2 * π) = b - a ^ 2 / (2 * π) := by
    rw [hm]; field_simp; ring
  rw [e, sub_nonneg] at key
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hp.le), mul_pow]
  have h1 : ‖∫ θ in Icc (-π) π, h θ‖ ^ 2 ≤ a ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2
  calc (2 * π)⁻¹ ^ 2 * ‖∫ θ in Icc (-π) π, h θ‖ ^ 2
      ≤ (2 * π)⁻¹ ^ 2 * a ^ 2 := by gcongr
    _ = (2 * π)⁻¹ * ((2 * π)⁻¹ * a ^ 2) := by ring
    _ ≤ (2 * π)⁻¹ * b := by
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hp.le)
      rw [inv_mul_eq_div]
      rw [div_le_iff₀ hp] at key ⊢
      linarith

/-- **The radial average does not increase a Sobolev norm.** -/
theorem sob_rad_le {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) {s : ℝ}
    (hs0 : 0 ≤ s) : IGBlueprint.sobolevSq s (rad φ) ≤ IGBlueprint.sobolevSq s φ := by
  have hp : (0 : ℝ) < 2 * π := by positivity
  set w : ℂ → ℝ := fun ξ => (1 + ‖ξ‖ ^ 2) ^ s with hw
  set F : ℂ → ℝ := fun ξ => w ξ * ‖ft φ ξ‖ ^ 2 with hF
  have hFi : Integrable F := int_sob hφ hs hs0
  have hFc : Continuous F :=
    ((continuous_const.add (continuous_norm.pow 2)).rpow_const fun _ => Or.inr hs0).mul
      ((cont_ft hφ hs).norm.pow 2)
  have hF0 : ∀ ξ, 0 ≤ F ξ := fun ξ => by simp only [hF, hw]; positivity
  have hFr : ∀ θ ξ, w ξ * ‖ft φ (rot θ ξ)‖ ^ 2 = F (rot θ ξ) := fun θ ξ => by
    simp only [hF, hw, norm_rot]
  have hc : Continuous fun p : ℂ × ℝ => F (rot p.2 p.1) :=
    hFc.comp (cont_rot.comp (continuous_snd.prodMk continuous_fst))
  have hprod : Integrable (fun p : ℂ × ℝ => F (rot p.2 p.1))
      (volume.prod (volume.restrict (Icc (-π) π))) := by
    refine (integrable_prod_iff' hc.aestronglyMeasurable).2
      ⟨Eventually.of_forall fun θ => integrable_rot hFi θ, ?_⟩
    have e : (fun θ => ∫ ξ, ‖F (rot θ ξ)‖) = fun _ => ∫ ξ, F ξ := by
      funext θ
      rw [integral_rot θ (fun ξ => ‖F ξ‖)]
      simp only [Real.norm_of_nonneg (hF0 _)]
    rw [e]
    exact integrableOn_const isCompact_Icc.measure_lt_top.ne
  have hR : Integrable fun ξ => (2 * π)⁻¹ * ∫ θ in Icc (-π) π, F (rot θ ξ) :=
    hprod.integral_prod_left.const_mul _
  have hle : ∀ ξ, w ξ * ‖ft (rad φ) ξ‖ ^ 2 ≤ (2 * π)⁻¹ * ∫ θ in Icc (-π) π, F (rot θ ξ) := by
    intro ξ
    have hcθ : Continuous fun θ => ft φ (rot θ ξ) :=
      (cont_ft hφ hs).comp (cont_rot.comp (continuous_id.prodMk continuous_const))
    rw [ft_rad hφ.continuous hs ξ]
    refine (mul_le_mul_of_nonneg_left (sq_avg_le hcθ)
      (show 0 ≤ w ξ by simp only [hw]; positivity)).trans_eq ?_
    rw [mul_left_comm, ← integral_const_mul]
    simp only [hFr]
  show ∫ ξ, w ξ * ‖ft (rad φ) ξ‖ ^ 2 ≤ ∫ ξ, F ξ
  refine (integral_mono (int_sob (contDiff_rad hφ) (compact_rad hs) hs0) hR hle).trans_eq ?_
  rw [integral_const_mul,
    integral_integral_swap (f := fun ξ θ => F (rot θ ξ)) hprod]
  have e : (fun θ => ∫ ξ, F (rot θ ξ)) = fun _ => ∫ ξ, F ξ := funext fun θ => integral_rot θ F
  rw [e, setIntegral_const, vol_Icc, smul_eq_mul]
  field_simp

end IGBlueprint.Lib.N76_4Cone
