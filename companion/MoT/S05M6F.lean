import IGBlueprint.Lib.N30_2PatchReplay
import MoT.S05M6C
import MoT.S05M6E
import MoT.S03F1D

/-!
# 5.M6, part F: freezing a test, an event, a chart
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S05M6

open MoT.S03F1 MoT.Anc6 IGBlueprint.Lib.N21_2Fin

variable {Ω : Type}

/-! ## Locally integrable functions in a chart -/

theorem locInt_comp {U V : Window} {f : ℂ → ℂ} (hf : Conf f V U) {m : ℂ → ℝ}
    (hm : LocallyIntegrableOn m (points U)) : LocallyIntegrableOn (fun z => m (f z)) (points V) := by
  refine (locallyIntegrableOn_iff V.isOpen.isLocallyClosed).2 fun C hCV hC => ?_
  have hd : ∀ z ∈ C, DifferentiableAt ℂ f z := fun z hz => hf.diff.differentiableAt (V.isOpen.mem_nhds (hCV hz))
  have h1 : IntegrableOn m (f '' C) := hm.integrableOn_compact_subset (image_subset_iff.2 fun z hz => hf.maps (hCV hz))
    (hC.image_of_continuousOn (hf.diff.continuousOn.mono hCV))
  have h2 := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hC.measurableSet
    (fun z hz => ((hd z hz).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt) (hf.inj.mono hCV) m).1 h1
  have hc : ContinuousOn (fun z => (‖deriv f z‖ ^ 2)⁻¹) C :=
    (((hf.diff.deriv V.isOpen).continuousOn.mono hCV).norm.pow 2).inv₀
      fun z hz => pow_ne_zero 2 (norm_ne_zero_iff.2 (hf.deriv_ne (hCV hz)))
  refine (h2.continuousOn_mul hc hC).congr_fun (fun z hz => ?_) hC.measurableSet
  have h3 := pow_ne_zero 2 (norm_ne_zero_iff.2 (hf.deriv_ne (hCV hz)))
  simp only [smul_eq_mul]
  rw [QuantumZipper.abs_det_fderiv_eq_normSq (hd z hz), inv_mul_cancel_left₀ h3]

/-- The mean of the new field is locally integrable again. -/
theorem locInt_pull (γ : ℝ) {U V : Window} {f : ℂ → ℂ} (hf : Conf f V U) {m : ℂ → ℝ}
    (hm : LocallyIntegrableOn m (points U)) :
    LocallyIntegrableOn (fun z => m (f z) + corr γ f z) (points V) :=
  (locInt_comp hf hm).add ((hf.corr_cont γ).locallyIntegrableOn V.isOpen.measurableSet)

theorem locInt_log (c : ℂ) (S : Set ℂ) : LocallyIntegrableOn (fun z => Real.log ‖z - c‖) S := by
  have h1 : LocallyIntegrable (fun v : ℂ => Real.log ‖v‖) (volume.map (Homeomorph.subRight c)) := by
    rw [show volume.map (Homeomorph.subRight c) = (volume : Measure ℂ) from
      (measurePreserving_sub_right volume c).map_eq]
    exact QuantumZipper.K3.locallyIntegrable_log_norm
  exact ((locallyIntegrable_map_homeomorph (Homeomorph.subRight c)).1 h1).locallyIntegrableOn S

theorem locInt_mean' (D : Anc6.Frame) (γ r : ℝ) (u v : ℂ) :
    LocallyIntegrableOn (D.mean γ r u v) (points D.win) := by
  have h (a : ℝ) (c : ℂ) : LocallyIntegrableOn (fun z => a * Real.log ‖z - c‖) (points D.win) :=
    (locInt_log c _).smul a
  cases D
  · refine ((h (2 / γ) u).sub (h (r / γ) v)).congr (Eventually.of_forall fun z => ?_)
    simp [Frame.mean]
  · refine (((h (2 / γ) u).sub (h (r / γ) v)).sub (h (Q γ - (r - 2) / (2 * γ)) 0)).congr
      (Eventually.of_forall fun z => ?_)
    simp [Frame.mean]

theorem pair_comp {U V : Window} (K : ℂ → ℂ → ℝ) {f : ℂ → ℂ} (hf : Conf f V U) {φ : Test V} {ψ : Test U}
    (hψ : IsPush f V φ ψ) : pair K ψ ψ = pair (fun z w => K (f z) (f w)) φ φ := by
  have hpush := fun u : ℂ → ℝ => hψ.integral hf.diff hf.inj hf.maps u
  unfold pair
  have h1 : ∀ y, ∫ y', K y y' * ψ y * ψ y' = (∫ w, K y (f w) * φ w) * ψ y := by
    intro y
    rw [hpush fun y' => K y y' * ψ y, ← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun w => by simp only; ring)
  simp_rw [h1]
  rw [hpush fun y => ∫ w, K y (f w) * φ w]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  rw [← integral_mul_const]
  exact integral_congr_ae (Eventually.of_forall fun w => by simp only; ring)

section Freeze

variable {𝒟 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {E : Set Ω} {U : Window}
  {K : ℂ → ℂ → ℝ} {M : Ω → ℂ → ℝ} {h : Ω → Fld U}

theorem frz_test (hh : FreeGivenOn 𝒟 P E U K M h) (hK : Ker U K)
    (hM : ∀ᵐ ω ∂P, ω ∈ E → LocallyIntegrableOn (M ω) (points U)) {T : Ω → Test U}
    (hT : ∀ z, KnownBy 𝒟 P fun ω => T ω z) (h0 : ∀ᵐ ω ∂P, ω ∈ E → ∫ z, T ω z = 0) :
    ∀ᵐ ω ∂P, ω ∈ E → (P[E.indicator fun ω => cis (h ω (T ω)) | 𝒟]) ω =
      charGaussian (∫ z, M ω z * T ω z) (pair K (T ω) (T ω)) := by
  obtain ⟨κ, hκ, h1, h2⟩ := exists_freeLaw hh hK hM
  have h3 : Measurable[(star 𝒟 P).prod inferInstance] fun q : Ω × Fld U => cis (q.2 (T q.1)) :=
    continuous_cis.measurable.comp ((@Lib.N29_2.measurable_pairing_of_testEval Ω (star 𝒟 P) U T
      fun z => (hT z).star).comp (@measurable_swap _ _ (star 𝒟 P) _))
  filter_upwards [h1, h2 _ h3 fun q => (norm_cis _).le, h0] with ω a1 a2 a3 hω
  rw [a2 hω, a1 hω _ (a3 hω)]

theorem frz_ae (hh : FreeGivenOn 𝒟 P E U K M h) (hK : Ker U K)
    (hM : ∀ᵐ ω ∂P, ω ∈ E → LocallyIntegrableOn (M ω) (points U)) {B : Set (Ω × Fld U)}
    (hB : MeasurableSet[𝒟.prod inferInstance] B)
    (hae : ∀ᵐ ω ∂P, ω ∈ E → ∀ ν : Measure (Fld U), IsFree U K ν (fun y => y - regular U (M ω)) →
      ∀ᵐ y ∂ν, (ω, y) ∈ B) :
    ∀ᵐ ω ∂P, ω ∈ E → (ω, h ω) ∈ B := by
  obtain ⟨κ, hκ, h1, h2⟩ := exists_freeLaw hh hK hM
  have hP := hh.prob
  have hE : MeasurableSet E := hh.le _ hh.event
  let g : Ω × Fld U → ℝ := Bᶜ.indicator fun _ => 1
  have hg : Measurable[𝒟.prod inferInstance] g := measurable_const.indicator hB.compl
  have hg' : Measurable g := hg.mono (sup_le_sup (MeasurableSpace.comap_mono hh.le) le_rfl) le_rfl
  have hg0 : ∀ q, 0 ≤ g q := fun q => indicator_nonneg (fun _ _ => zero_le_one) q
  have hg1 : ∀ q, ‖(g q : ℂ)‖ ≤ 1 := fun q => by
    rw [Complex.norm_real, Real.norm_of_nonneg (hg0 q)]
    exact indicator_le' (fun _ _ => le_rfl) (fun _ _ => zero_le_one) q
  let f : Ω → ℝ := E.indicator fun ω => g (ω, h ω)
  have hfm : AEMeasurable f P :=
    (aemeasurable_indicator_iff hE).2 (hg'.comp_aemeasurable (aemeasurable_id.prodMk hh.meas))
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω => indicator_nonneg (fun _ _ => hg0 _) ω
  have hfc : (fun ω => (f ω : ℂ)) = E.indicator fun ω => (g (ω, h ω) : ℂ) := by
    funext ω
    by_cases hω : ω ∈ E
    · simp only [f, indicator_of_mem hω]
    · simp only [f, indicator_of_notMem hω, Complex.ofReal_zero]
  have hfi : Integrable (fun ω => (f ω : ℂ)) P := by
    refine Integrable.of_bound (Complex.measurable_ofReal.comp_aemeasurable hfm).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => ?_)
    by_cases hω : ω ∈ E
    · simpa only [f, indicator_of_mem hω] using hg1 _
    · simp [f, indicator_of_notMem hω]
  have h3 : P[fun ω => (f ω : ℂ) | 𝒟] =ᵐ[P] 0 := by
    have h4 := h2 (fun q => (g q : ℂ)) (Complex.measurable_ofReal.comp
      (hg.mono (sup_le_sup (MeasurableSpace.comap_mono le_star) le_rfl) le_rfl)) hg1
    have h5 : P[fun ω => (f ω : ℂ) | 𝒟] =ᵐ[P] E.indicator (P[fun ω => (f ω : ℂ) | 𝒟]) := by
      have h6 := condExp_indicator hfi hh.event
      have h7 : E.indicator (fun ω => (f ω : ℂ)) = fun ω => (f ω : ℂ) := by
        rw [hfc, indicator_indicator, inter_self]
      rwa [h7] at h6
    filter_upwards [h4, h5, h1, hae, hM] with ω a1 a2 a3 a4 a5
    rw [a2]
    by_cases hω : ω ∈ E
    · have := hκ ω
      rw [indicator_of_mem hω, hfc, a1 hω]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [a4 hω (κ ω) (free_iff (a5 hω) (a3 hω))] with y hy
      simp [g, hy]
    · rw [indicator_of_notMem hω]; rfl
  have h4 : ∫ ω, f ω ∂P = 0 := by
    have h5 := integral_condExp hh.le (f := fun ω => (f ω : ℂ)) (μ := P)
    rw [integral_congr_ae h3, integral_complex_ofReal] at h5
    simpa using h5.symm
  have hfi' : Integrable f P := by simpa using hfi.re
  filter_upwards [(integral_eq_zero_iff_of_nonneg hf0 hfi').1 h4] with ω a1 hω
  by_contra hn
  have : f ω = 1 := by simp [f, g, hω, hn]
  rw [this] at a1
  exact one_ne_zero a1

theorem frz_chart (γ : ℝ) (hh : FreeGivenOn 𝒟 P E U K M h) (hK : Ker U K)
    (hM : ∀ᵐ ω ∂P, ω ∈ E → LocallyIntegrableOn (M ω) (points U)) {V : Ω → Window} {F : Ω → ℂ → ℂ}
    (hV : KnownBy 𝒟 P V) (hF : ∀ z, KnownBy 𝒟 P fun ω => (points (V ω)).indicator (F ω) z)
    (hc : ∀ᵐ ω ∂P, ω ∈ E → Conf (F ω) (V ω) U) {T : Ω → PlaneTest}
    (hT : ∀ z, KnownBy 𝒟 P fun ω => T ω z)
    (hTV : ∀ᵐ ω ∂P, ω ∈ E → tsupport (T ω) ⊆ points (V ω)) (h0 : ∀ᵐ ω ∂P, ω ∈ E → ∫ z, T ω z = 0) :
    ∀ᵐ ω ∂P, ω ∈ E →
      (P[E.indicator fun ω => cis (chg γ (V ω) (F ω) (h ω) (asTest (V ω) (T ω))) | 𝒟]) ω =
        charGaussian (∫ z, (M ω (F ω z) + corr γ (F ω) z) * T ω z)
          (pair (fun z w => K (F ω z) (F ω w)) (T ω) (T ω)) := by
  let C : Set Ω := {ω | ω ∈ E ∧ Conf (F ω) (V ω) U ∧ tsupport (T ω) ⊆ points (V ω)}
  have hCE : ∀ᵐ ω ∂P, ω ∈ E → ω ∈ C := by
    filter_upwards [hc, hTV] with ω a1 a2 hω
    exact ⟨hω, a1 hω, a2 hω⟩
  have hC : MeasurableSet[star 𝒟 P] C :=
    ⟨E, hh.event, hCE.mono fun ω a => propext ⟨fun b => b.1, a⟩⟩
  rcases Set.eq_empty_or_nonempty C with hC0 | ⟨ω₀, h₀⟩
  · filter_upwards [hCE] with ω a hω
    exact absurd (a hω) (hC0 ▸ notMem_empty ω)
  let r := move C ω₀
  have hr : ∀ {α : Type} [MeasurableSpace α] {f : Ω → α}, KnownBy 𝒟 P f →
      Measurable[star 𝒟 P] fun ω => f (r ω) := by
    intro α _ f hf
    have e : (fun ω => f (r ω)) = fun ω => if ω ∈ C then f ω else f ω₀ := by
      funext ω; simp only [r, move]; split_ifs <;> rfl
    rw [e]
    exact Measurable.ite hC hf.star measurable_const
  have hrC : ∀ ω, r ω ∈ C := fun ω => move_mem h₀ ω
  obtain ⟨κ, hκ, h1, h2⟩ := exists_freeLaw hh hK hM
  have hfst := @measurable_fst Ω (Fld U) (star 𝒟 P) inferInstance
  have h3 : Measurable[(star 𝒟 P).prod inferInstance] fun q : Ω × Fld U =>
      cis (chg γ (V (r q.1)) (F (r q.1)) q.2 (asTest (V (r q.1)) (T (r q.1)))) := by
    have h4 := @meas_patch (Ω × Fld U) ((star 𝒟 P).prod inferInstance) γ (fun q => ⟨U, q.2⟩)
      (fun q => V (r q.1)) (fun q => F (r q.1))
      ((Lib.N30_2PatchReplay.measurable_patch_mk U).comp (@measurable_snd Ω (Fld U) (star 𝒟 P) _))
      ((hr hV).comp hfst) (fun q => (hrC q.1).2.1) fun z => (hr (hF z)).comp hfst
    exact continuous_cis.measurable.comp (@meas_eval (Ω × Fld U) ((star 𝒟 P).prod inferInstance) _ h4
      (fun q => T (r q.1)) (fun z => (hr (hT z)).comp hfst) fun q => (hrC q.1).2.2)
  have h5 : (E.indicator fun ω => cis (chg γ (V ω) (F ω) (h ω) (asTest (V ω) (T ω)))) =ᵐ[P]
      E.indicator fun ω => cis (chg γ (V (r ω)) (F (r ω)) (h ω) (asTest (V (r ω)) (T (r ω)))) := by
    filter_upwards [hCE] with ω a
    by_cases hω : ω ∈ E
    · have e : r ω = ω := move_eq (a hω)
      rw [indicator_of_mem hω, indicator_of_mem hω, e]
    · rw [indicator_of_notMem hω, indicator_of_notMem hω]
  filter_upwards [condExp_congr_ae (m := 𝒟) h5, h2 _ h3 fun q => (norm_cis _).le, h1, h0, hCE, hM]
    with ω a1 a2 a3 a4 a5 a6 hω
  have e : r ω = ω := move_eq (a5 hω)
  obtain ⟨-, hf, hs⟩ := a5 hω
  have hφ : ⇑(asTest (V ω) (T ω)) = ⇑(T ω) := Lib.N2_3.coe_asTest _ hs
  obtain ⟨ψ, hψ, -⟩ := exists_push hf.diff hf.inj hf.maps (asTest (V ω) (T ω))
  have hint := hψ.integral hf.diff hf.inj hf.maps
  have hψ0 : ∫ z, ψ z = 0 := by
    have := hint fun _ => 1
    simp only [one_mul, hφ] at this
    rw [this, a4 hω]
  rw [a1, a2 hω]
  show ∫ y, cis (chg γ (V (r ω)) (F (r ω)) y (asTest (V (r ω)) (T (r ω)))) ∂κ ω = _
  rw [e]
  have h6 : ∀ y : Fld U, cis (chg γ (V ω) (F ω) y (asTest (V ω) (T ω))) =
      cis (∫ z, corr γ (F ω) z * T ω z) * cis (y ψ) := fun y => by
    rw [← cis_add, chg, hψ.apply hf.diff hf.inj hf.maps (hf.corr_cont γ), hφ, add_comm]
  simp only [h6]
  rw [integral_const_mul, a3 hω ψ hψ0, cis_mul_charGaussian, hint, pair_comp K hf hψ, hφ]
  congr 1
  have i1 := S03F4.integrable_mul_test (locInt_comp hf (a6 hω)) (asTest (V ω) (T ω))
  have i2 := S03F4.integrable_mul_test ((hf.corr_cont γ).locallyIntegrableOn (V ω).isOpen.measurableSet)
    (asTest (V ω) (T ω))
  rw [hφ] at i1 i2
  rw [← integral_add i2 i1]
  exact integral_congr_ae (Eventually.of_forall fun z => by simp only; ring)

theorem frz_free (γ : ℝ) (hh : FreeGivenOn 𝒟 P E U K M h) (hK : Ker U K)
    (hM : ∀ᵐ ω ∂P, ω ∈ E → LocallyIntegrableOn (M ω) (points U)) {V : Window} {K' : ℂ → ℂ → ℝ}
    (hK' : Ker V K') {F : Ω → ℂ → ℂ} (hF : ∀ z ∈ points V, KnownBy 𝒟 P fun ω => F ω z)
    (hc : ∀ᵐ ω ∂P, ω ∈ E → Conf (F ω) V U)
    (hk : ∀ᵐ ω ∂P, ω ∈ E → ∃ a : ℂ → ℝ, ContinuousOn a (points V) ∧
      ∀ z ∈ points V, ∀ w ∈ points V, z ≠ w → K (F ω z) (F ω w) = K' z w + a z + a w) :
    FreeGivenOn 𝒟 P E V K' (fun ω z => M ω (F ω z) + corr γ (F ω) z)
      (fun ω => chg γ V (F ω) (h ω)) := by
  have hE : MeasurableSet E := hh.le _ hh.event
  refine ⟨hh.prob, hh.le, hh.event, ?_, fun φ hφ => ?_⟩
  · exact known_family (𝒟 := mΩ) γ hh.meas ((ae_restrict_iff' hE).2 hc) fun z hz =>
      ((hF z hz).aemeasurable hh.le).restrict
  · have hs : ⇑(asTest ⊤ φ) = ⇑φ := Lib.N2_3.coe_asTest φ (subset_univ _)
    have hi : ∀ z, KnownBy 𝒟 P fun ω => (points V).indicator (F ω) z := fun z => by
      by_cases hz : z ∈ points V
      · simpa only [indicator_of_mem hz] using hF z hz
      · simpa only [indicator_of_notMem hz] using KnownBy.of_measurable (@measurable_const _ _ _ 𝒟 _)
    have h1 := frz_chart γ hh hK hM (V := fun _ => V) (T := fun _ => asTest ⊤ φ)
      (KnownBy.of_measurable (@measurable_const _ _ _ 𝒟 _)) hi hc
      (fun z => KnownBy.of_measurable (@measurable_const _ _ _ 𝒟 _))
      (Eventually.of_forall fun ω _ => by rw [hs]; exact φ.tsupport_subset)
      (Eventually.of_forall fun ω _ => by rw [hs]; exact hφ)
    have e : asTest V φ = φ := Lib.N2_3.asTest_self φ
    simp only [hs, e] at h1
    filter_upwards [h1, hc, hk] with ω a1 a2 a3 hω
    rw [a1 hω]
    obtain ⟨a, ha, hka⟩ := a3 hω
    have hf := a2 hω
    obtain ⟨ψ, hψ, -⟩ := exists_push hf.diff hf.inj hf.maps φ
    rw [← pair_comp K hf hψ, pair_push hf hK' ha hka hφ hψ]

end Freeze

end MoT.S05M6
