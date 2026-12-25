import IGBlueprint.Lib.PrintedP1TailTrunc

/-!
# Members of the zero boundary space as limits of test functions, and cut-offs

A continuous function `v` with `dirichletMember B v` is the limit, tested against every test function,
of test functions whose gradients converge. With a Poincaré inequality on a ball it follows that
`χ v` belongs to the zero boundary space of a smaller window `A` which contains the support of `χ`
inside `B`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric QuantumZipper QuantumZipper.K3 LQGMetric
open scoped Real ContDiff ENNReal RealInnerProductSpace

namespace IGBlueprint.PrintedIV.Tail

/-- A continuous function on a window times a test function of the window is integrable. -/
lemma integrable_mul_test {B : Window} {v : ℂ → ℝ} (hv : ContinuousOn v (points B)) (φ : Test B) :
    Integrable fun z => v z * φ z := by
  have hc : Continuous fun z => v z * φ z :=
    (hv.mul φ.contDiff.continuous.continuousOn).continuous_of_tsupport_subset B.isOpen
      ((tsupport_mul_subset_right (f := v) (g := fun z => φ z)).trans φ.tsupport_subset)
  exact hc.integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left

/-- **A member of the zero boundary space is the limit of test functions.** -/
theorem exists_approx_of_member {B : Window} (hB : ZBAdmissible B)
    (hpos : ∃ f ∈ zeroSpace (points B), 0 < dirichletEnergyOn (points B) f)
    {v : ℂ → ℝ} (hvc : ContinuousOn v (points B)) (hv : dirichletMember B v) :
    ∃ (f : ℕ → ℂ → ℝ) (F : GradSpace (points B)), (∀ n, f n ∈ zeroSpace (points B)) ∧
      Tendsto (fun n => gradFeat (points B) (f n)) atTop (𝓝 F) ∧
      (∀ φ : Test B, ⟪zbRiesz B φ, F⟫ = ∫ z, v z * φ z) ∧
      ∀ φ : Test B, Tendsto (fun n => ∫ z, f n z * φ z) atTop (𝓝 (∫ z, v z * φ z)) := by
  obtain ⟨C, hC0, hC⟩ := hv
  have hV := isDNSpace_zeroSpace (points B)
  have hpair : ∀ (φ : Test B) (g : ℂ → ℝ), g ∈ zeroSpace (points B) →
      ⟪zbRiesz B φ, gradFeat (B : Set ℂ) g⟫ = ∫ z, g z * φ z := fun φ g hg =>
    inner_zbRiesz_gradFeat hB hpos φ hg
  have hint : ∀ (φ : Test B) (g : ℂ → ℝ), g ∈ zeroSpace (points B) →
      Integrable fun z => g z * φ z := fun φ g hg =>
    integrable_mul_test hg.1.continuous.continuousOn φ
  -- the representative of a test function depends linearly on it
  have hadd : ∀ φ ψ : Test B, zbRiesz B (φ + ψ) = zbRiesz B φ + zbRiesz B ψ := by
    intro φ ψ
    refine eq_of_mem_gradClosure (zbRiesz_mem _) (add_mem (zbRiesz_mem _) (zbRiesz_mem _))
      fun g hg => ?_
    rw [inner_add_left, hpair _ g hg, hpair _ g hg, hpair _ g hg,
      ← integral_add (hint φ g hg) (hint ψ g hg)]
    exact integral_congr_ae (Eventually.of_forall fun z => by
      show g z * (φ z + ψ z) = g z * φ z + g z * ψ z
      ring)
  have hsmul : ∀ (a : ℝ) (φ : Test B), zbRiesz B (a • φ) = a • zbRiesz B φ := by
    intro a φ
    refine eq_of_mem_gradClosure (zbRiesz_mem _) (Submodule.smul_mem _ _ (zbRiesz_mem _))
      fun g hg => ?_
    rw [real_inner_smul_left, hpair _ g hg, hpair _ g hg, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun z => by
      show g z * (a * φ z) = a * (g z * φ z)
      ring)
  obtain ⟨Z, hZ⟩ : ∃ Z : Test B →ₗ[ℝ] gradClosure (points B) (zeroSpace (points B)),
      ∀ φ, (Z φ : GradSpace (points B)) = zbRiesz B φ :=
    ⟨{ toFun := fun φ => ⟨zbRiesz B φ, zbRiesz_mem φ⟩
       map_add' := fun φ ψ => Subtype.ext (hadd φ ψ)
       map_smul' := fun a φ => Subtype.ext (hsmul a φ) }, fun _ => rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Test B →ₗ[ℝ] ℝ, ∀ φ, P φ = ∫ z, v z * φ z :=
    ⟨{ toFun := fun φ => ∫ z, v z * φ z
       map_add' := fun φ ψ => by
         rw [← integral_add (integrable_mul_test hvc φ) (integrable_mul_test hvc ψ)]
         exact integral_congr_ae (Eventually.of_forall fun z => by
           show v z * (φ z + ψ z) = v z * φ z + v z * ψ z
           ring)
       map_smul' := fun a φ => by
         rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
         exact integral_congr_ae (Eventually.of_forall fun z => by
           show v z * (a * φ z) = a * (v z * φ z)
           ring) }, fun _ => rfl⟩
  have hPZ : ∀ φ, |P φ| ≤ Real.sqrt C * ‖Z φ‖ := by
    intro φ
    have h := hC φ
    have e : greenCov (points B) φ φ = ‖zbRiesz B φ‖ ^ 2 := by
      show zeroGFFTestCov (B : Set ℂ) φ φ = _
      rw [zeroGFFTestCov_eq_inner hB, real_inner_self_eq_norm_sq]
    rw [e] at h
    have e2 : ‖Z φ‖ = ‖zbRiesz B φ‖ := by rw [← hZ]; rfl
    rw [hP, e2]
    refine abs_le_of_sq_le_sq (h.trans_eq ?_) (by positivity)
    rw [mul_pow, Real.sq_sqrt hC0]
  have hker : LinearMap.ker Z ≤ LinearMap.ker P := fun φ hφ => by
    rw [LinearMap.mem_ker] at hφ ⊢
    have := hPZ φ
    rw [hφ, norm_zero, mul_zero] at this
    exact abs_nonpos_iff.1 this
  obtain ⟨g, hg⟩ : ∃ g : LinearMap.range Z →ₗ[ℝ] ℝ, ∀ φ, g ⟨Z φ, φ, rfl⟩ = P φ := by
    refine ⟨((LinearMap.ker Z).liftQ P hker).comp Z.quotKerEquivRange.symm.toLinearMap, fun φ => ?_⟩
    have : Z.quotKerEquivRange.symm ⟨Z φ, φ, rfl⟩ = Submodule.Quotient.mk φ := by
      rw [LinearEquiv.symm_apply_eq]
      rfl
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, this]
    rfl
  have hgb : ∀ w : LinearMap.range Z, ‖g w‖ ≤ Real.sqrt C * ‖w‖ := by
    rintro ⟨w, φ, rfl⟩
    rw [hg, Real.norm_eq_abs]
    exact hPZ φ
  obtain ⟨G, hG, -⟩ := exists_extension_norm_eq (LinearMap.range Z)
    (g.mkContinuous (Real.sqrt C) hgb)
  set F := (InnerProductSpace.toDual ℝ (gradClosure (points B) (zeroSpace (points B)))).symm G
    with hF
  have hFP : ∀ φ : Test B, ⟪zbRiesz B φ, (F : GradSpace (points B))⟫ = ∫ z, v z * φ z := by
    intro φ
    have h1 : ⟪F, Z φ⟫ = G (Z φ) := by rw [hF, InnerProductSpace.toDual_symm_apply]
    have h2 : G (Z φ) = g ⟨Z φ, φ, rfl⟩ := hG ⟨Z φ, φ, rfl⟩
    rw [← hZ, ← hP, ← hg, ← h2, ← h1]
    exact real_inner_comm F.1 (Z φ).1
  have hFc : (F : GradSpace (points B)) ∈ closure (gradFeat (points B) '' zeroSpace (points B)) := by
    have hle : Submodule.span ℝ (gradFeat (points B) '' zeroSpace (points B)) ≤ featSub hV :=
      Submodule.span_le.2 Subset.rfl
    exact closure_mono (show (Submodule.span ℝ (gradFeat (points B) '' zeroSpace (points B)) :
      Set (GradSpace (points B))) ⊆ gradFeat (points B) '' zeroSpace (points B) from hle) F.2
  obtain ⟨w, hw, hwt⟩ := mem_closure_iff_seq_limit.1 hFc
  choose f hf hfw using hw
  have hft : Tendsto (fun n => gradFeat (points B) (f n)) atTop (𝓝 (F : GradSpace (points B))) :=
    hwt.congr fun n => (hfw n).symm
  refine ⟨f, F, hf, hft, hFP, fun φ => ?_⟩
  rw [← hFP φ]
  exact (tendsto_const_nhds.inner hft).congr fun n => hpair φ (f n) (hf n)

/-- The pairing of a test function with a function of the zero boundary space. -/
lemma sq_pairing_le {A : Window} (hA : ZBAdmissible A)
    (hpos : ∃ f ∈ zeroSpace (points A), 0 < dirichletEnergyOn (points A) f)
    {g : ℂ → ℝ} (hg : g ∈ zeroSpace (points A)) (φ : Test A) :
    (∫ z, g z * φ z) ^ 2 ≤ dirichletEnergyOn (points A) g * greenCov (points A) φ φ := by
  have hV := isDNSpace_zeroSpace (points A)
  have e1 : ∫ z, g z * φ z = ⟪zbRiesz A φ, gradFeat (points A) g⟫ :=
    (inner_zbRiesz_gradFeat hA hpos φ hg).symm
  have e2 : ‖gradFeat (points A) g‖ ^ 2 = dirichletEnergyOn (points A) g :=
    norm_gradFeat_sq (hV.smooth _ hg) (hV.energy _ hg)
  have e4 : greenCov (points A) φ φ = ‖zbRiesz A φ‖ ^ 2 := by
    show zeroGFFTestCov (A : Set ℂ) φ φ = _
    rw [zeroGFFTestCov_eq_inner hA, real_inner_self_eq_norm_sq]
  rw [e1, e4, ← e2, ← mul_pow, mul_comm, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2

/-- **A cut-off of a member of the zero boundary space of a larger window.** -/
theorem dirichletMember_mul {A B : Window} (hA : ZBAdmissible A) (hB : ZBAdmissible B) (hAB : A ≤ B)
    {v χ : ℂ → ℝ} (hvc : ContinuousOn v (points B)) (hv : dirichletMember B v)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hs : tsupport χ ∩ points B ⊆ points A)
    {c : ℂ} {R Cp : ℝ} (hball : tsupport χ ⊆ ball c R)
    (hCp : ∀ f ∈ zeroSpace (points B),
      ∫ x in ball c R, f x ^ 2 ≤ Cp * ∫ x, ‖fderiv ℝ f x‖ ^ 2) :
    dirichletMember A (fun z => χ z * v z) := by
  rcases (points A).eq_empty_or_nonempty with he | hne
  · refine ⟨0, le_rfl, fun φ => ?_⟩
    have : ∀ z, φ z = 0 := fun z => image_eq_zero_of_notMem_tsupport fun h => by
      have := φ.tsupport_subset h
      rw [show ((A : Set ℂ)) = ∅ from he] at this
      exact this
    simp [this]
  have hposA : ∃ f ∈ zeroSpace (points A), 0 < dirichletEnergyOn (points A) f :=
    exists_pos_energy_zeroSpace_m7d A.isOpen hne
  have hposB : ∃ f ∈ zeroSpace (points B), 0 < dirichletEnergyOn (points B) f :=
    exists_pos_energy_zeroSpace_m7d B.isOpen (hne.mono hAB)
  obtain ⟨f, F, hf, hft, -, hfv⟩ := exists_approx_of_member hB hposB hvc hv
  have hV := isDNSpace_zeroSpace (points B)
  obtain ⟨E, hE⟩ : ∃ E : ℝ, ∀ n, ∫ x, ‖fderiv ℝ (f n) x‖ ^ 2 ≤ E := by
    obtain ⟨E, hE⟩ := (hft.norm.pow 2).bddAbove_range
    refine ⟨2 * π * E, fun n => ?_⟩
    have h1 : ‖gradFeat (points B) (f n)‖ ^ 2 ≤ E := hE ⟨n, rfl⟩
    rw [norm_gradFeat_sq (hV.smooth _ (hf n)) (hV.energy _ (hf n)),
      Holes.dirichletEnergyOn_eq (hf n).2.2] at h1
    rwa [inv_mul_le_iff₀ (by positivity)] at h1
  obtain ⟨Z, hZ⟩ := hχc.exists_bound_of_continuous hχ.continuous
  obtain ⟨Z1, hZ1⟩ := (hχ.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hχc.fderiv (𝕜 := ℝ))
  have hmem : ∀ n, (fun z => χ z * f n z) ∈ zeroSpace (points A) := fun n => by
    refine ⟨hχ.mul (hf n).1, hχc.mul_right, fun z hz => hs ⟨?_, (hf n).2.2 ?_⟩⟩
    · exact tsupport_mul_subset_left (f := χ) (g := f n) hz
    · exact tsupport_mul_subset_right (f := χ) (g := f n) hz
  have hen : ∀ n, ∫ z, ‖fderiv ℝ (fun w => χ w * f n w) z‖ ^ 2
      ≤ 2 * Z ^ 2 * E + 2 * Z1 ^ 2 * (Cp * E) ∨ Cp < 0 := by
    intro n
    by_cases hCp0 : Cp < 0
    · exact Or.inr hCp0
    refine Or.inl ?_
    have hi := Holes.int_sq_fderiv (hf n).1 (hf n).2.1
    have hi2 : Integrable ((ball c R).indicator fun z => f n z ^ 2) :=
      (((hf n).1.continuous.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.intro (hf n).2.1.isCompact fun z hz => by
          simp [image_eq_zero_of_notMem_tsupport hz])).indicator measurableSet_ball
    have hb : ∀ z, ‖fderiv ℝ (fun w => χ w * f n w) z‖ ^ 2 ≤ 2 * Z ^ 2 * ‖fderiv ℝ (f n) z‖ ^ 2
        + 2 * Z1 ^ 2 * (ball c R).indicator (fun z => f n z ^ 2) z := by
      intro z
      have hd : fderiv ℝ (fun w => χ w * f n w) z
          = χ z • fderiv ℝ (f n) z + f n z • fderiv ℝ χ z :=
        fderiv_fun_mul (hχ.differentiable (by simp) z) ((hf n).1.differentiable (by simp) z)
      have h1 : ‖fderiv ℝ (fun w => χ w * f n w) z‖
          ≤ Z * ‖fderiv ℝ (f n) z‖ + ‖f n z • fderiv ℝ χ z‖ := by
        rw [hd]
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hZ z) (norm_nonneg _)
      have h2 : ‖f n z • fderiv ℝ χ z‖ ^ 2 ≤ Z1 ^ 2 * (ball c R).indicator (fun z => f n z ^ 2) z := by
        by_cases hz : z ∈ ball c R
        · rw [indicator_of_mem hz, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hZ1 z) 2) (sq_nonneg _)
        · have : fderiv ℝ χ z = 0 := fderiv_of_notMem_tsupport ℝ fun h => hz (hball h)
          rw [this, smul_zero, norm_zero, indicator_of_notMem hz]; simp
      refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
      nlinarith [sq_nonneg (Z * ‖fderiv ℝ (f n) z‖ - ‖f n z • fderiv ℝ χ z‖)]
    refine (integral_mono (Holes.int_sq_fderiv (hmem n).1 (hmem n).2.1)
      ((hi.const_mul _).add (hi2.const_mul _)) hb).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add (hi.const_mul _) (hi2.const_mul _), integral_const_mul, integral_const_mul,
      integral_indicator measurableSet_ball]
    refine add_le_add (mul_le_mul_of_nonneg_left (hE n) (by positivity))
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact (hCp _ (hf n)).trans (mul_le_mul_of_nonneg_left (hE n) (not_lt.1 hCp0))
  -- a constant in the Poincaré inequality may be taken nonnegative
  have hCp0 : ¬ Cp < 0 := by
    intro hneg
    obtain ⟨g, hg, hgpos⟩ := hposB
    have h1 := hCp g hg
    have h2 : 0 < ∫ x, ‖fderiv ℝ g x‖ ^ 2 := by
      rw [Holes.dirichletEnergyOn_eq hg.2.2] at hgpos
      exact pos_of_mul_pos_right hgpos (by positivity)
    exact absurd ((setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _).trans h1)
      (not_le.2 (mul_neg_of_neg_of_pos hneg h2))
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (2 * π)⁻¹ * (2 * Z ^ 2 * E + 2 * Z1 ^ 2 * (Cp * E)) := ⟨_, rfl⟩
  have hK' : ∀ n, dirichletEnergyOn (points A) (fun w => χ w * f n w) ≤ K := fun n => by
    rw [Holes.dirichletEnergyOn_eq (hmem n).2.2, hK]
    exact mul_le_mul_of_nonneg_left ((hen n).resolve_right hCp0) (by positivity)
  have hK0 : 0 ≤ K := by
    refine le_trans ?_ (hK' 0)
    rw [Holes.dirichletEnergyOn_eq (hmem 0).2.2]
    exact mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
  refine dirichletMember_of_tendsto (f := fun n z => χ z * f n z) hK0 (fun n φ => ?_) fun φ => ?_
  · refine (sq_pairing_le hA hposA (hmem n) φ).trans (mul_le_mul_of_nonneg_right (hK' n) ?_)
    show 0 ≤ zeroGFFTestCov (A : Set ℂ) φ φ
    rw [zeroGFFTestCov_eq_inner hA]; exact real_inner_self_nonneg
  · let ψ : Test B := ⟨fun z => χ z * φ z, hχ.mul φ.contDiff, φ.hasCompactSupport.mul_left,
      (tsupport_mul_subset_right (f := χ) (g := fun z => φ z)).trans (φ.tsupport_subset.trans hAB)⟩
    have e : ∀ g : ℂ → ℝ, (∫ z, χ z * g z * φ z) = ∫ z, g z * ψ z := fun g =>
      integral_congr_ae (Eventually.of_forall fun z => by
        show χ z * g z * φ z = g z * (χ z * φ z)
        ring)
    rw [e v]
    exact (hfv ψ).congr fun n => (e (f n)).symm

end IGBlueprint.PrintedIV.Tail
