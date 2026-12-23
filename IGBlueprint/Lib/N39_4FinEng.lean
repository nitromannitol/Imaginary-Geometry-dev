import IGBlueprint.Lib.N39_4FinHar
import IGBlueprint.Lib.N39_4FinDev
import IGBlueprint.Lib.N39_3FinCms
import IGBlueprint.Lib.N26_1FinRecover

/-!
# Node 39.4: a bounded harmonic function times a plateau

`harm_energy`: for `m` harmonic with `|m| ≤ C` on `U` and `g` smooth with compact support in `U` the energy of `m g` is at most `C²`
times the energy of `g`. `cm_two`: the chance of an event for the mean `w` in terms of the chances for the means `0` and `2 w`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal Real RealInnerProductSpace

namespace IGBlueprint.Lib.N39_4Fin

open IGBlueprint IGBlueprint.Lib LQGMetric LQGMetric.MarkovZB QuantumZipper QuantumZipper.K3 InnerProductSpace
open IGBlueprint.Lib.N39_3Fin

variable {U : Window}

theorem harm_energy {m : ℂ → ℝ} (hm : Harmonic (points U) m) {g : ℂ → ℝ} (hg : g ∈ zeroSpace (U : Set ℂ)) {C : ℝ}
    (hC : ∀ z ∈ points U, |m z| ≤ C) :
    (fun z => m z * g z) ∈ zeroSpace (U : Set ℂ) ∧ ∫ z, ‖fderiv ℝ (fun z => m z * g z) z‖ ^ 2 ≤ C ^ 2 * ∫ z, ‖fderiv ℝ g z‖ ^ 2 := by
  obtain ⟨gs, gc, gU⟩ := hg
  obtain ⟨χ, χs, χc, χU, V, hVo, hV, hVχ⟩ := N26_1Fin.exists_plateau (U := U) gc gU
  have χ1 : ∀ x ∈ tsupport g, ∀ᶠ y in 𝓝 x, χ y = 1 := fun x hx =>
    Filter.eventually_of_mem (hVo.mem_nhds (hV hx)) fun y hy => hVχ hy
  set M : ℂ → ℝ := fun z => χ z * m z with hM
  have hMs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) M := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x ∈ points U
    · exact χs.contDiffAt.mul (HarmonicAt.analyticAt (hm x hx)).contDiffAt
    · have h0 : M =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp fun h => hx (χU h)] with y hy
        simp [hM, hy]
      exact contDiffAt_const.congr_of_eventuallyEq h0
  have hMm : ∀ x ∈ tsupport g, M =ᶠ[𝓝 x] m := fun x hx => by
    filter_upwards [χ1 x hx] with y hy
    simp [hM, hy]
  have e0 : (fun z => m z * g z) = fun z => M z * g z := by
    funext z
    by_cases hz : z ∈ tsupport g
    · rw [(hMm z hz).self_of_nhds]
    · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero]
  rw [e0]
  have hMd := hMs.differentiable (by simp)
  have hgd := gs.differentiable (by simp)
  have hcM := hMs.continuous
  have hcg := gs.continuous
  have dM : Continuous (fderiv ℝ M) := hMs.continuous_fderiv (by simp)
  have dg : Continuous (fderiv ℝ g) := gs.continuous_fderiv (by simp)
  refine ⟨⟨hMs.mul gs, gc.mul_left, (closure_mono (Function.support_mul_subset_right _ _)).trans gU⟩, ?_⟩
  set f : ℂ → ℝ := fun z => M z * (g z * g z) with hf
  have hfs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f := hMs.mul (gs.mul gs)
  have hf2 : ContDiff ℝ 2 f := contDiff_infty.1 hfs 2
  have hfc : HasCompactSupport f := (gc.mul_left (f := g)).mul_left
  have hft : tsupport f ⊆ tsupport g := closure_mono fun z hz h => hz (by simp [hf, h])
  have h1 : ∫ z, gradInner M f z = 0 := by
    rw [integral_gradInner_eq_neg_integral_mul_laplacian (hMs.of_le (by simp)) hf2 hfc, neg_eq_zero]
    refine HarmLoc.integral_mul_laplacian_of_harmonic (U := {x | HarmonicAt M x}) (isOpen_setOfPred_harmonicAt M) (fun x hx => hx)
      hf2 hfc fun x hx => ?_
    exact (harmonicAt_congr_nhds (hMm x (hft hx))).2 (hm x (gU (hft hx)))
  have e1 : ∀ z, fderiv ℝ f z = M z • (g z • fderiv ℝ g z + g z • fderiv ℝ g z) + (g z * g z) • fderiv ℝ M z := fun z =>
    ((hMd z).hasFDerivAt.mul ((hgd z).hasFDerivAt.mul (hgd z).hasFDerivAt)).fderiv
  have e2 : ∀ z, fderiv ℝ (fun z => M z * g z) z = M z • fderiv ℝ g z + g z • fderiv ℝ M z := fun z =>
    ((hMd z).hasFDerivAt.mul (hgd z).hasFDerivAt).fderiv
  have e3 : ∀ z, ‖fderiv ℝ (fun z => M z * g z) z‖ ^ 2 = gradInner M f z + M z ^ 2 * ‖fderiv ℝ g z‖ ^ 2 := fun z => by
    rw [norm_fderiv_sq_eq_gradInner, norm_fderiv_sq_eq_gradInner]
    simp only [gradInner, e1, e2, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring
  have df : Continuous (fderiv ℝ f) := hfs.continuous_fderiv (by simp)
  have i1 : Integrable (gradInner M f) := by
    have h2 : Continuous (gradInner M f) := by unfold gradInner; fun_prop
    refine h2.integrable_of_hasCompactSupport (hfc.fderiv (𝕜 := ℝ) |>.mono fun z hz h => hz ?_)
    simp [gradInner, h]
  have i2 : Integrable fun z => ‖fderiv ℝ g z‖ ^ 2 := N25_2.integrable_norm_fderiv_sq (gs.of_le (by simp)) gc
  have i3 : Integrable fun z => M z ^ 2 * ‖fderiv ℝ g z‖ ^ 2 := by
    refine (show Continuous _ by fun_prop).integrable_of_hasCompactSupport (gc.fderiv (𝕜 := ℝ) |>.mono fun z hz h => hz ?_)
    simp [h]
  simp only [e3]
  rw [integral_add i1 i3, h1, zero_add, ← integral_const_mul]
  refine integral_mono i3 (i2.const_mul _) fun z => ?_
  by_cases hz : z ∈ tsupport g
  · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [(hMm z hz).self_of_nhds, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC z (gU hz)) 2
  · have : fderiv ℝ g z = 0 := by
      have h2 : g =ᶠ[𝓝 z] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp hz
      rw [h2.fderiv_eq]; simp
    simp [this]

/-- A smooth function of bounded energy is a dual vector. -/
theorem dual_zs (hD : Bornology.IsBounded (points U)) (hne : (points U).Nonempty) {f : ℂ → ℝ} (hf : f ∈ zeroSpace (U : Set ℂ)) {L : ℝ}
    (hL : (2 * π)⁻¹ * ∫ z, ‖fderiv ℝ f z‖ ^ 2 ≤ L ^ 2) : Dual U f L := by
  have hA := adm_bdd hD
  refine ⟨hf.1.continuous.locallyIntegrable.locallyIntegrableOn _, fun φ => ?_⟩
  rw [cov_eq hA, real_inner_self_eq_norm_sq, ← rz_inner hA hne φ ⟨_, hf⟩, ← sq_abs]
  have h1 := abs_real_inner_le_norm (rz φ) (gradLin U ⟨f, hf⟩)
  have h2 := lin_norm (D := U) ⟨f, hf⟩
  calc _ ≤ (‖rz φ‖ * ‖gradLin U ⟨f, hf⟩‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = ‖gradLin U ⟨f, hf⟩‖ ^ 2 * ‖rz φ‖ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (h2.trans_le hL) (sq_nonneg _)

/-- **Cameron and Martin between three means.** -/
theorem cm_two (hD : Bornology.IsBounded (points U)) (hne : (points U).Nonempty) {f : ℂ → ℝ} {L : ℝ} (hf : Dual U f L)
    {S : Set (Fld U)} (hS : MeasurableSet S) :
    gffLaw U f S ^ 2 ≤ ENNReal.ofReal (Real.exp (L ^ 2)) * gffLaw U 0 S * gffLaw U (fun z => 2 * f z) S := by
  have hA := adm_bdd hD
  have hl := hf.1
  have hl2 : LocallyIntegrableOn (fun z => 2 * f z) (points U) := hl.smul (2 : ℝ)
  have hln : LocallyIntegrableOn (-f) (points U) := hl.neg
  have ha : ∀ w : ℂ → ℝ, Measurable fun T : Fld U => T + regular U w := fun w => N25_2.measurable_add_fld _
  set B : Set (Fld U) := (fun T => T + regular U f) ⁻¹' S with hB
  have hBm : MeasurableSet B := ha f hS
  have hadd : ∀ w v : ℂ → ℝ, LocallyIntegrableOn w (points U) → LocallyIntegrableOn v (points U) →
      ∀ T : Fld U, T + regular U w + regular U v = T + regular U (fun z => w z + v z) := fun w v hw hv T => by
    refine N25_2.fld_ext fun φ => ?_
    change T φ + regular U w φ + regular U v φ = T φ + regular U _ φ
    rw [N25_2.regular_apply hw, N25_2.regular_apply hv, N25_2.regular_apply (show LocallyIntegrableOn (fun z => w z + v z) (points U) from hw.add hv),
      add_assoc]
    congr 1
    rw [← integral_add]
    · exact integral_congr_ae (.of_forall fun z => by ring)
    · exact (φ.integrable_smul hw).congr (.of_forall fun z => mul_comm _ _)
    · exact (φ.integrable_smul hv).congr (.of_forall fun z => mul_comm _ _)
  have h1 := (cmStep U hD hne f L hf).2 B B hBm hBm subset_rfl
  have e1 : gffLaw U 0 B = gffLaw U f S := by rw [← law_shift hA hl, Measure.map_apply (ha f) hS]
  have e2 : gffLaw U f B = gffLaw U (fun z => 2 * f z) S := by
    rw [← law_shift hA hl, ← law_shift hA hl2, Measure.map_apply (ha f) hBm, Measure.map_apply (ha _) hS]
    congr 1
    ext T
    show T + regular U f + regular U f ∈ S ↔ T + _ ∈ S
    rw [hadd f f hl hl]
    simp only [two_mul]
  have e3 : gffLaw U (-f) B = gffLaw U 0 S := by
    rw [← law_shift hA hln, Measure.map_apply (ha _) hBm]
    congr 1
    ext T
    show T + regular U (-f) + regular U f ∈ S ↔ T ∈ S
    rw [hadd _ f hln hl]
    simp only [Pi.neg_apply, neg_add_cancel]
    rw [show regular U (fun _ => (0 : ℝ)) = 0 from N25_2.regular_zero U, add_zero]
  rw [e1, e2, e3, mul_right_comm] at h1
  exact h1

end IGBlueprint.Lib.N39_4Fin
