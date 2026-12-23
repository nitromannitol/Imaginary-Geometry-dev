import IGBlueprint.Lib.N39_4FinAff
import IGBlueprint.Lib.N39_4FinRay

/-!
# Node 39.4: dual bounds, laws and capacities in another scale

`dual_aff`: a dual bound does not change. `law_aff`: the law of the pulled field for a mean which is only locally integrable.
`cap_aff`: the capacity of the image is not smaller.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal Real Classical

namespace IGBlueprint.Lib.N39_4Fin

open IGBlueprint IGBlueprint.Lib SupercriticalConformalCovariance
open IGBlueprint.Lib.N39_3Fin (Dual adm_bdd law_shift)

variable {U W : Window} {x : ℂ} {r : ℝ} {f : ℂ → ℝ} {L : ℝ}

theorem aff_conf (hr : 0 < r) : IsConformalBijection (aff x r) (zoom x r W : Set ℂ) (W : Set ℂ) :=
  ⟨aff_diff _, aff_maps, aff_inj hr _, fun v hv => ⟨(v - x) / r, mem_zoom.2 (by rw [aff_inv hr]; exact hv), aff_inv hr v⟩⟩

theorem pw_meas (hr : 0 < r) (c : ℝ) : Measurable (pw W x r c) := N9_5Fin.meas_pull (aff_conf hr) continuousOn_const

theorem int_aff (hr : 0 < r) (hf : LocallyIntegrableOn f (points W)) : LocallyIntegrableOn (fun w => f (aff x r w)) (points (zoom x r W)) := by
  have hr0 : r ≠ 0 := hr.ne'
  refine (locallyIntegrableOn_iff (zoom x r W).isOpen.isLocallyClosed).2 fun K hK hKc => ?_
  have hc : Continuous (aff x r) := by unfold aff; fun_prop
  have h1 : IsCompact (aff x r '' K) := hKc.image hc
  have h2 : IntegrableOn f (aff x r '' K) := (locallyIntegrableOn_iff W.isOpen.isLocallyClosed).1 hf _ (by
    rintro _ ⟨w, hw, rfl⟩; exact mem_zoom.1 (hK hw)) h1
  rw [← integrable_indicator_iff h1.measurableSet] at h2
  have h3 := (h2.comp_add_right x).comp_smul hr0
  rw [← integrable_indicator_iff hKc.measurableSet]
  refine h3.congr (.of_forall fun w => ?_)
  have e : r • w + x = aff x r w := by unfold aff; rw [Complex.real_smul]
  show (aff x r '' K).indicator f (r • w + x) = K.indicator (fun w => f (aff x r w)) w
  rw [e]
  by_cases hw : w ∈ K
  · rw [indicator_of_mem hw, indicator_of_mem (mem_image_of_mem _ hw)]
  · rw [indicator_of_notMem hw, indicator_of_notMem fun h' : aff x r w ∈ aff x r '' K => by
      obtain ⟨v, hv, h⟩ := h'
      exact hw (aff_inj hr univ trivial trivial h ▸ hv)]

/-- **Dual bounds.** -/
theorem dual_aff (hr : 0 < r) (hf : Dual W f L) : Dual (zoom x r W) (fun w => f (aff x r w)) L := by
  refine ⟨int_aff hr hf.1, fun φ => ?_⟩
  have h1 := hf.2 (confPushTest (aff_conf hr) φ)
  rw [ZBConformal.integral_mul_confPushTest] at h1
  exact h1.trans (le_of_eq (congrArg _ (ZBConformal.zeroGFFTestCov_conformal (aff_conf hr) φ φ)))

/-- **The law for a rough mean.** -/
theorem law_aff (hb : Bornology.IsBounded (points W)) (hr : 0 < r) (hf : LocallyIntegrableOn f (points W)) :
    (gffLaw W f).map (pw W x r 0) = gffLaw (zoom x r W) fun w => f (aff x r w) := by
  have hA := adm_bdd hb
  have hB := adm_bdd (zoom_bdd (x := x) hb hr)
  have h1 := int_aff (x := x) hr hf
  have hm := pw_meas (x := x) (W := W) hr 0
  rw [← law_shift hA hf, ← law_shift hB h1, show gffLaw (zoom x r W) 0 = _ from (pull_gff (x := x) hb hr 0).2.symm,
    Measure.map_map hm (N25_2.measurable_add_fld _), Measure.map_map (N25_2.measurable_add_fld _) hm]
  congr 1
  funext T
  refine N25_2.fld_ext fun φ => ?_
  show pw W x r 0 (T + regular W f) φ = pw W x r 0 T φ + regular (zoom x r W) (fun w => f (aff x r w)) φ
  unfold pw
  rw [N9_5Fin.pull_eq (aff_conf hr) continuousOn_const, N9_5Fin.pull_eq (aff_conf hr) continuousOn_const, N25_2.regular_apply h1]
  change T _ + regular W f _ + _ = _
  rw [N25_2.regular_apply hf, ZBConformal.integral_mul_confPushTest]
  ring

theorem energy_aff (hr : 0 < r) {g : ℂ → ℝ} (hg : smooth g) : ∫ w, ‖fderiv ℝ (fun w => g (aff x r w)) w‖ ^ 2 = ∫ w, ‖fderiv ℝ g w‖ ^ 2 := by
  have e : ∀ w, ‖fderiv ℝ (fun w => g (aff x r w)) w‖ ^ 2 = r ^ 2 * ‖fderiv ℝ g (r • w + x)‖ ^ 2 := fun w => by
    have h1 : (fun w => g (aff x r w)) = g ∘ fun w => r • w + x := by
      funext w; show g (aff x r w) = g (r • w + x); unfold aff; rw [Complex.real_smul]
    have h2 : HasFDerivAt (fun w : ℂ => r • w + x) (r • ContinuousLinearMap.id ℝ ℂ) w := ((hasFDerivAt_id w).const_smul r).add_const x
    have h3 : fderiv ℝ (g ∘ fun w => r • w + x) w = r • fderiv ℝ g (r • w + x) := by
      rw [((hg.differentiable (by simp) _).hasFDerivAt.comp w h2).fderiv]
      ext v; simp
    rw [h1, h3, norm_smul, mul_pow, Real.norm_of_nonneg hr.le]
  simp only [e]
  rw [integral_const_mul, Measure.integral_comp_smul volume (fun v => ‖fderiv ℝ g (v + x)‖ ^ 2) r,
    integral_add_right_eq_self (fun v => ‖fderiv ℝ g v‖ ^ 2) x]
  have : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  rw [this, smul_eq_mul, abs_of_nonneg (by positivity), ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- **Capacities.** -/
theorem cap_aff (hr : 0 < r) {K : Set ℂ} (hK : IsCompact K) (hKW : K ⊆ points W) :
    capacity (zoom x r W) {w | aff x r w ∈ K} ≤ capacity W K := by
  obtain ⟨g₀, hg₀⟩ := N26_1Fin.exists_plateau hK hKW
  have hc : Continuous (aff x r) := by unfold aff; fun_prop
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  refine csInf_le_csInf ⟨0, ?_⟩ ⟨_, g₀, hg₀, rfl⟩ ?_
  · rintro c ⟨g, -, rfl⟩
    exact Lib.N39_1.energy_nonneg _ _
  · rintro c ⟨g, ⟨h1, h2, h3, V, h4, h5, h6⟩, rfl⟩
    have ht : tsupport (fun w => g (aff x r w)) ⊆ aff x r ⁻¹' tsupport g := closure_minimal (fun w hw => subset_tsupport g hw)
      ((isClosed_tsupport g).preimage hc)
    have hsub : tsupport (fun w => g (aff x r w)) ⊆ points (zoom x r W) := fun w hw => mem_zoom.2 (h3 (ht hw))
    have hcp : HasCompactSupport fun w => g (aff x r w) := by
      have h7 : IsCompact ((fun v => (v - x) / r) '' tsupport g) := h2.isCompact.image (by fun_prop)
      refine h7.of_isClosed_subset (isClosed_tsupport _) fun w hw => ⟨_, ht hw, ?_⟩
      unfold aff; field_simp; ring
    have hs : smooth fun w => g (aff x r w) := h1.comp (by unfold aff; fun_prop)
    refine ⟨_, ⟨hs, hcp, hsub, aff x r ⁻¹' V, h4.preimage hc, fun w hw => h5 hw, fun w hw => h6 hw⟩, ?_⟩
    show QuantumZipper.dirichletEnergyOn _ _ = QuantumZipper.dirichletEnergyOn _ _
    rw [N30_2Around.energy_of_tsupport h3, N30_2Around.energy_of_tsupport hsub]
    unfold N30_2Around.E0 QuantumZipper.dirichletEnergyOn
    rw [setIntegral_univ, setIntegral_univ, energy_aff hr h1]

end IGBlueprint.Lib.N39_4Fin
