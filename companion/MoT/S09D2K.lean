import MoT.S09D2J
import MoT.S09B2A
import MoT.S09CC

/-!
# Piece 9d2, part K: what holds almost surely

* `inward_circle`: `h¹` (unit circle pin) with an independent ray is the common experiment `Anc7.InwardPair`.
* `good_class`, `good_model`, `good_cone`: the fields are good for the area; `good_cone` also has the areas of the cone (4.L5) and its support.
* `thin_circle`: the vertical sections of the slit plane are null for `h¹` (from 9b2a, `S09B2A.cut_at_zero`).
* `ray_ae`: the charts of the slit plane exist, are bounded to the left, and differ by translations (8g).
* `small_ae`, `exists_sub`: along a subsequence the two missing areas of the coupling tend to zero almost surely.
* `near_ae`: then the fields of the coupling are identical off small balls in the sense of `Near`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S09D2

open Anc Anc6 Anc7 Anc8 Sk09 S08G

variable {γ w : ℝ}

/-- The law of the ray `SLE_k(w-2)`. -/
abbrev rayL (γ w : ℝ) : Measure PlaneRay := wpLaw (γ ^ 2) (w - 2) 0

theorem prob_ray (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) : IsProbabilityMeasure (rayL γ w) :=
  (Lib.N73_1Fin.wp_law (ρ := w - 2) 0 (by have := hγ.1; positivity) (by linarith)).1

theorem prob_model (θ : ℝ) : IsProbabilityMeasure (modelC θ) := by unfold modelC; infer_instance

/-! ## The common experiment -/

theorem locInt_log (θ : ℝ) : LocallyIntegrableOn (fun z : ℂ => -θ * Real.log ‖z‖) (points (⊤ : Window)) :=
  (QuantumZipper.K3.locallyIntegrable_log_norm.smul (-θ)).locallyIntegrableOn _

/-- The characters of `h¹` on tests of mass zero. -/
theorem model_char (θ : ℝ) (φ : Test (⊤ : Window)) (h0 : ∫ z, φ z = 0) :
    ∫ h, cis (h φ) ∂modelC θ = charGaussian (∫ z, -θ * Real.log ‖z‖ * φ z) (S03F1.pair S03F1.kerC φ φ) := by
  have hG := (S03F1.isGaussField_pin S03F1.Flat.plane S03F1.circ_pin.1).2 φ
  have hm : Measurable fun G : PlaneField => G + regular ⊤ fun z => -θ * Real.log ‖z‖ := Lib.N25_2.measurable_add_fld _
  have hp : S03F1.pair (S03F1.pinKer S03F1.kerC S03F1.circ) φ φ = S03F1.pair S03F1.kerC φ φ := by
    have hi : Integrable fun z => φ z * S03F1.pot S03F1.kerC S03F1.circ z :=
      ((φ.continuous.mul S03F1.circ_pin.1.cont).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_right)
    have := S03F1.pair_pin S03F1.Model.plane.ker φ (∫ u, S03F1.pot S03F1.kerC S03F1.circ u ∂S03F1.circ) hi
    exact Eq.trans rfl (this.trans (by rw [h0]; ring))
  unfold modelC
  rw [integral_map (f := fun h : PlaneField => cis (h φ)) hm.aemeasurable
    (S03F1.continuous_cis.measurable.comp (S03F1.measurable_eval φ)).aestronglyMeasurable]
  have e : ∀ G : PlaneField, cis ((G + regular ⊤ fun z => -θ * Real.log ‖z‖) φ) =
      cis (∫ z, -θ * Real.log ‖z‖ * φ z) * cis (G φ) := fun G => by
    have h1 : (G + regular ⊤ fun z => -θ * Real.log ‖z‖) φ = G φ + (regular ⊤ fun z => -θ * Real.log ‖z‖ : PlaneField) φ := rfl
    rw [h1, S03F4.regular_eval (locInt_log θ), add_comm, S05M6.cis_add]
  simp only [e]
  rw [integral_const_mul, hG, S05M6.cis_mul_charGaussian, add_zero]
  exact congrArg _ hp

/-- **`h¹` and an independent ray are the common experiment.** -/
theorem inward_circle (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) : InwardPair γ w (circleRay γ w) Prod.snd Prod.fst := by
  have := prob_ray hγ hw
  have := prob_model (Q γ - w / (2 * γ))
  refine ⟨measurable_snd, ?_, ?_⟩
  · unfold circleRay; rw [Measure.map_snd_prod]; simp
  · have hP : IsProbabilityMeasure (circleRay γ w) := by unfold circleRay; infer_instance
    refine ⟨hP, measurable_snd.comap_le, MeasurableSet.univ, measurable_fst.aemeasurable, fun φ h0 => ?_⟩
    have hind : Indep (MeasurableSpace.comap (Prod.fst : PlaneField × PlaneRay → PlaneField) inferInstance)
        (MeasurableSpace.comap (Prod.snd : PlaneField × PlaneRay → PlaneRay) inferInstance) (circleRay γ w) :=
      indepFun_prod (μ := modelC (Q γ - w / (2 * γ))) (ν := wpLaw (γ ^ 2) (w - 2) 0) measurable_id measurable_id
    have hme : Measurable fun h : PlaneField => cis (h φ) := S03F1.continuous_cis.measurable.comp (S03F1.measurable_eval φ)
    have hsm : StronglyMeasurable[MeasurableSpace.comap (Prod.fst : PlaneField × PlaneRay → PlaneField) inferInstance]
        fun p : PlaneField × PlaneRay => cis (p.1 φ) :=
      (hme.comp (comap_measurable _)).stronglyMeasurable
    have hc := condExp_indep_eq (μ := circleRay γ w) measurable_fst.comap_le measurable_snd.comap_le hsm hind
    simp only [indicator_univ]
    filter_upwards [hc] with p hp _
    rw [hp]
    have e : ∫ p, cis (p.1 φ) ∂circleRay γ w = ∫ h, cis (h φ) ∂modelC (Q γ - w / (2 * γ)) := by
      have h1 : (circleRay γ w).map Prod.fst = modelC (Q γ - w / (2 * γ)) := by
        unfold circleRay; rw [Measure.map_fst_prod]; simp
      rw [← h1, integral_map measurable_fst.aemeasurable hme.aestronglyMeasurable]
    rw [e, model_char _ φ h0]
    rfl

/-! ## The areas -/

theorem good_class (hγ : γ ∈ Ioo 0 2) {U : Window} {μ : Measure (Fld U)} (hμ : LocGFF U μ) : ∀ᵐ h ∂μ, Sk03.AreaGood γ h := by
  filter_upwards [S03A2.area_class hγ U _ hμ, S03A2M.class_test.1 U _ hμ] with h h1 h2
  have G := h1.self
  exact ⟨G.lim, G.bands, h2⟩

theorem meas_rest : Measurable (restrictField deletedPlane : PlaneField → Fld deletedPlane) := Lib.N2_3R.measurable_restrictField le_top

theorem good_model (hγ : γ ∈ Ioo 0 2) (θ : ℝ) : ∀ᵐ h ∂modelC θ, Sk03.AreaGood γ (restrictField deletedPlane h) := by
  have h1 := S09C.loc_model θ 0
  simp only [shift_zero] at h1
  exact ae_of_ae_map meas_rest.aemeasurable (good_class hγ h1)

/-- The cone: good for the area, finite on balls, infinite in total, positive on open sets. -/
theorem good_cone (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) : ∀ᵐ h ∂coneField γ w, Sk03.AreaGood γ (restrictField deletedPlane h) ∧
    (∀ r : ℝ, planeArea γ h (Metric.ball 0 r) < ⊤) ∧ planeArea γ h univ = ⊤ ∧
      ∀ B ⊆ points deletedPlane, IsOpen B → B.Nonempty → 0 < planeArea γ h B := by
  have hc : LocGFF deletedPlane ((coneField γ w).map (restrictField deletedPlane)) := by
    rw [← S04L5.off_eq]; exact (S03S2.marked_cone γ w).1
  filter_upwards [ae_of_ae_map meas_rest.aemeasurable (good_class hγ hc), (S04L5.two_ends hγ).2 w hw,
    ae_of_ae_map meas_rest.aemeasurable ((S03A5.diffuse_support hγ).1 _ _ hc)] with h h1 h2 h3
  exact ⟨h1, h2.fin, top_le_iff.1 (le_of_tendsto' h2.top fun x => measure_mono (subset_univ _)), h3.2⟩

/-- The clause on the sections, with both σ-algebras named. -/
theorem sect_of {d : ℝ} {Ω : Type} {𝒪 mΩ : MeasurableSpace Ω} {P : @Measure Ω mΩ} {H : Ω → Fld quantumStrip} (C : @CutFuture γ d Ω 𝒪 mΩ P H) :
    ∀ᵐ ω ∂P, ∀ x : ℝ, qArea γ (H ω) {z | z.re = x} = 0 := @CutFuture.sect γ d Ω 𝒪 mΩ P H C

/-- **The vertical sections are null for `h¹`.** -/
theorem thin_circle (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 ≤ w) : ∀ᵐ p ∂circleRay γ w, Thin γ p.1 p.2 := by
  have hw0 : 0 < w := lt_of_lt_of_le (by have := hγ.1; positivity) hw
  have := prob_ray hγ hw0
  obtain ⟨c, H, h1, hsec⟩ : ∃ (c : PlaneField × PlaneRay → ℝ) (H : PlaneField × PlaneRay → Fld quantumStrip),
      (∀ᵐ p ∂circleRay γ w, ∃ ψ, SlitChart p.2 ψ ∧ H p = chg γ quantumStrip ψ (shift p.1 (c p))) ∧
      ∀ᵐ p ∂circleRay γ w, ∀ x : ℝ, qArea γ (H p) {z | z.re = x} = 0 := by
    obtain ⟨c, H, -, h1, 𝒪, C⟩ := S09B2A.cut_at_zero hγ hw (inward_circle hγ hw0)
    exact ⟨c, H, h1, sect_of C⟩
  have h2 : ∀ᵐ p ∂circleRay γ w, Sk03.AreaGood γ (restrictField deletedPlane p.1) := by
    unfold circleRay; exact Measure.quasiMeasurePreserving_fst.ae (good_model hγ _)
  filter_upwards [h1, hsec, h2] with p ⟨ψ, cψ, e⟩ h3 h4
  refine ⟨ψ, cψ, fun x => ?_⟩
  obtain ⟨g1, g2⟩ := good_const hγ h4 (c p)
  have h5 := h3 x
  have hB : MeasurableSet ({z : ℂ | z.re = x} ∩ points quantumStrip) :=
    (Complex.measurable_re (measurableSet_singleton x)).inter quantumStrip.isOpen.measurableSet
  rw [e, qArea_inter, ← S03S2.chg_rest γ (conf_slit cψ) le_top, (S03A4.area_chart hγ g1 (conf_slit cψ)).2 _ inter_subset_right hB] at h5
  have h6 := (g2 (ψ '' ({z : ℂ | z.re = x} ∩ points quantumStrip))).symm.trans h5
  have h7 := (mul_eq_zero.1 h6).resolve_left (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  exact measure_mono_null (image_mono (show {z ∈ S | z.re = x} ⊆ {z : ℂ | z.re = x} ∩ points quantumStrip from fun z hz => ⟨hz.2, hz.1⟩)) h7

/-! ## The ray -/

theorem ray_ae (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 ≤ w) : ∀ᵐ a ∂rayL γ w, Free a ∧
    ∀ ψ, SlitChart a ψ → ∀ x : ℝ, Bornology.IsBounded (ψ '' {z ∈ S | z.re ≤ x}) := by
  have hk0 : 0 < γ ^ 2 := by have := hγ.1; positivity
  have hk : γ ^ 2 < 4 := by nlinarith [hγ.1, hγ.2]
  have hp : (⟨γ ^ 2, w - 2, 0⟩ : Seed).good := ⟨hk0, by show -2 < w - 2; linarith⟩
  have hlaw : (⟨γ ^ 2, w - 2, 0⟩ : Seed).rayLaw = rayL γ w := by simp [Seed.rayLaw, Seed.μ]
  have h1 := S08C.ae_ln hp hk
  have h2 := S08D.ae_none hp hk (by show γ ^ 2 / 2 - 2 ≤ w - 2; linarith)
  rw [hlaw] at h1 h2
  filter_upwards [h1, h2, (noncolliding hk0 hk hw).1] with a h3 h4 h5 using ⟨⟨h3, h4⟩, fun ψ c => (h5.2 ψ c).1⟩

/-! ## The coupling -/

/-- Borel and Cantelli: small probabilities `2^{-n}` that `X n ≥ 2^{-n}`. -/
theorem small_ae {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ≥0∞}
    (h : ∀ n, P {ω | ENNReal.ofReal ((1 / 2) ^ n) ≤ X n ω} ≤ 2⁻¹ ^ n) : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 0) := by
  have hs : ∑' n, P {ω | ENNReal.ofReal ((1 / 2) ^ n) ≤ X n ω} ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h)
    rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.ofNat_ne_top
  have h0 : Tendsto (fun n : ℕ => ENNReal.ofReal ((1 / 2) ^ n)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  filter_upwards [ae_eventually_notMem hs] with ω hω
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 (Eventually.of_forall fun _ => zero_le)
    (hω.mono fun n hn => (not_le.1 hn).le)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {hs : Ω → PlaneField} {h1 : ℝ → Ω → PlaneField} {D : ℝ → Ω → ℝ}

/-- The field `h¹ - b` in the chart `z ↦ e^{D_b} z`. -/
def far1 (γ : ℝ) (h1 : ℝ → Ω → PlaneField) (D : ℝ → Ω → ℝ) (b : ℝ) (ω : Ω) : PlaneField := rescale γ (Real.exp (D b ω)) (-b) (h1 b ω)

/-- **A subsequence along which the missing areas tend to zero almost surely.** -/
theorem exists_sub (C : ConeCoupling γ w P hs h1 D) {u : ℕ → ℝ} (hu : Tendsto u atTop atTop) : ∃ κ : ℕ → ℕ, StrictMono κ ∧ (∀ n, 0 < u (κ n)) ∧
    ∀ᵐ ω ∂P, Tendsto (fun n => planeArea γ (hs ω) (Metric.closedBall 0 (Real.exp (-D (u (κ n)) ω)))) atTop (𝓝 0) ∧
      Tendsto (fun n => planeArea γ (far1 γ h1 D (u (κ n)) ω) (Metric.closedBall 0 (Real.exp (-D (u (κ n)) ω)))) atTop (𝓝 0) := by
  have hp : ∀ n : ℕ, (0 : ℝ≥0∞) < 2⁻¹ ^ n := fun n => ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) n
  have he : ∀ n : ℕ, (0 : ℝ) < (1 / 2) ^ n := fun n => by positivity
  have hex : ∀ n : ℕ, ∀ᶠ m in atTop, 0 < u m ∧
      P {ω | ENNReal.ofReal ((1 / 2) ^ n) ≤ planeArea γ (hs ω) (Metric.closedBall 0 (Real.exp (-D (u m) ω)))} ≤ 2⁻¹ ^ n ∧
      P {ω | ENNReal.ofReal ((1 / 2) ^ n) ≤ planeArea γ (far1 γ h1 D (u m) ω) (Metric.closedBall 0 (Real.exp (-D (u m) ω)))} ≤ 2⁻¹ ^ n := fun n =>
    (hu.eventually (eventually_gt_atTop 0)).and ((hu.eventually ((C.smallCone _ (he n)).eventually (ge_mem_nhds (hp n)))).and
      (hu.eventually ((C.smallCircle _ (he n)).eventually (ge_mem_nhds (hp n)))))
  obtain ⟨κ, h2, h3⟩ := extraction_forall_of_eventually hex
  exact ⟨κ, h2, fun n => (h3 n).1, (small_ae fun n => (h3 n).2.1).and (small_ae fun n => (h3 n).2.2)⟩

/-- **The coupled fields are identical off small balls.** -/
theorem near_ae (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (C : ConeCoupling γ w P hs h1 D) {v : ℕ → ℝ} (hv : Tendsto v atTop atTop) (hv0 : ∀ n, 0 < v n)
    (h : ∀ᵐ ω ∂P, Tendsto (fun n => planeArea γ (hs ω) (Metric.closedBall 0 (Real.exp (-D (v n) ω)))) atTop (𝓝 0) ∧
      Tendsto (fun n => planeArea γ (far1 γ h1 D (v n) ω) (Metric.closedBall 0 (Real.exp (-D (v n) ω)))) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, (∀ n, Sk03.AreaGood γ (restrictField deletedPlane (h1 (v n) ω))) ∧
      Near γ (hs ω) (fun n => far1 γ h1 D (v n) ω) fun n => D (v n) ω := by
  have g0 : ∀ᵐ ω ∂P, Sk03.AreaGood γ (restrictField deletedPlane (hs ω)) :=
    ae_of_ae_map C.cone.1 (by rw [C.cone.2]; exact (good_cone hγ hw).mono fun _ h => h.1)
  have g1 : ∀ᵐ ω ∂P, ∀ n, Sk03.AreaGood γ (restrictField deletedPlane (h1 (v n) ω)) := ae_all_iff.2 fun n =>
    ae_of_ae_map (C.circle _ (hv0 n)).1 (by rw [(C.circle _ (hv0 n)).2]; exact good_model hγ _)
  filter_upwards [h, g0, g1, C.far, ae_all_iff.2 fun n => C.agree _ (hv0 n)] with ω h2 h3 h4 h5 h6
  exact ⟨h4, h3, fun n => (good_rescale hγ (h4 n) _ _).1, h5.comp hv, h6, h2.1, h2.2⟩

end MoT.S09D2
