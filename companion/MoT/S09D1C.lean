import MoT.S09D2K

/-!
# Piece 9d1, part C: a strip chart known from the ray, and its null vertical sections

* `chart_known`: a strip chart of the slit plane which is, at each point, a measurable function of the ray up to null sets (8g at the inward time zero and
  the physical chart of the current disk).
* `thin_pair`: the vertical sections are null for the common experiment; `thin_cone`: for the cone with an independent ray (3.A8 for each fixed ray).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S09D1

open Anc Anc6 Anc7 Anc8 Sk09 S08G S09D2

variable {γ w : ℝ}

/-- **A chart known from the ray.** -/
theorem chart_known (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 ≤ w) : ∃ ψ : PlaneRay → ℂ → ℂ, (∀ᵐ a ∂rayL γ w, SlitChart a (ψ a)) ∧
    ∀ z ∈ points quantumStrip, S05M6.KnownBy inferInstance (rayL γ w) fun a => ψ a z := by
  have hk0 : 0 < γ ^ 2 := pow_pos hγ.1 2
  have hk : γ ^ 2 < 4 := by nlinarith [hγ.1, hγ.2]
  have hw0 : 0 < w := (half_pos hk0).trans_le hw
  obtain ⟨G, hG, hGa⟩ := S09B2A.chart_data hk0 hk hw
  have hgen := S07I.ae_generated hγ.1 hw0
  refine ⟨fun a z => rayChart a 0 (G (a, z)), ?_, fun z hz => ?_⟩
  · filter_upwards [hGa] with a ⟨χ, h1, _, h3, _⟩
    have e : EqOn (fun z => rayChart a 0 (G (a, z))) χ S := h3
    exact ⟨h1.diff.congr e, h1.bij.congr e.symm, h1.neg.congr' (eventually_of_mem mem_endNeg fun z hz => (e hz).symm),
      h1.pos.congr' (eventually_of_mem mem_endPos fun z hz => (e hz).symm)⟩
  · refine S09B2A.known_at (D := points dWin) (fun u hu => ?_)
      (S05M6.KnownBy.of_measurable ((@S09B2A.meas_first PlaneRay (drivenBy 0) G hG z).mono (S07G.drivenBy_le 0) le_rfl)) ?_
    · obtain ⟨g, hg, he⟩ := S07I.aemeasurable_chart hgen 0 (z := u) (by rwa [S07I.pts] at hu)
      exact ⟨g, hg, he⟩
    · filter_upwards [hGa, hgen] with a ⟨_, _, _, _, h1⟩ h2
      exact ⟨h1.conf.maps hz, (S07I.conf_chart h2 0).diff.continuousOn⟩

/-- Null vertical sections in the chart give null sections of the slit plane. -/
theorem thin_of (hγ : γ ∈ Ioo 0 2) {a : PlaneRay} {h : PlaneField} (H : Sk03.AreaGood γ (restrictField deletedPlane h)) {ψ : ℂ → ℂ}
    (c : SlitChart a ψ) (h0 : ∀ x : ℝ, qArea γ (chg γ quantumStrip ψ h) {z | z.re = x} = 0) : Thin γ h a := by
  refine ⟨ψ, c, fun x => ?_⟩
  have h5 := h0 x
  have hB : MeasurableSet ({z : ℂ | z.re = x} ∩ points quantumStrip) :=
    (Complex.measurable_re (measurableSet_singleton x)).inter quantumStrip.isOpen.measurableSet
  rw [qArea_inter, ← S03S2.chg_rest γ (conf_slit c) le_top, (S03A4.area_chart hγ H (conf_slit c)).2 _ inter_subset_right hB] at h5
  exact measure_mono_null (image_mono (show {z ∈ S | z.re = x} ⊆ {z : ℂ | z.re = x} ∩ points quantumStrip from fun z hz => ⟨hz.2, hz.1⟩)) h5

/-- **Null sections for the common experiment.** -/
theorem thin_pair (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 ≤ w) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {a : Ω → PlaneRay} {h : Ω → PlaneField}
    (E : InwardPair γ w P a h) (H : ∀ᵐ ω ∂P, Sk03.AreaGood γ (restrictField deletedPlane (h ω))) : ∀ᵐ ω ∂P, Thin γ (h ω) (a ω) := by
  obtain ⟨ψ, h1, h2⟩ := chart_known hγ hw
  have h1' : ∀ᵐ ω ∂P, SlitChart (a ω) (ψ (a ω)) := ae_of_ae_map E.meas.aemeasurable (by rw [E.law]; exact h1)
  have h3 := S09B2A.sect_random hγ E (V := quantumStrip) (ψ := fun ω => ψ (a ω)) (h1'.mono fun _ c => conf_slit c) fun z hz => by
    obtain ⟨g, hg, he⟩ := h2 z hz
    have he' : ∀ᵐ x ∂P.map a, ψ x z = g x := by rw [E.law]; exact he
    exact ⟨g ∘ a, hg.comp (comap_measurable a), ae_of_ae_map E.meas.aemeasurable he'⟩
  filter_upwards [h1', h3, H] with ω c h4 h5 using thin_of hγ h5 c h4

/-- **Null sections for the cone and an independent ray.** -/
theorem thin_cone (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 ≤ w) : ∀ᵐ p ∂coneRay γ w, Thin γ p.1 p.2 := by
  have hw0 : 0 < w := lt_of_lt_of_le (by have := hγ.1; positivity) hw
  have := prob_ray hγ hw0
  obtain ⟨ψ, h1, h2⟩ := chart_known hγ hw
  obtain ⟨K, hK, hU, hf⟩ := S09B2A.fill quantumStrip
  obtain ⟨B, hBm, hB⟩ := S09B2A.version_event (𝒟 := inferInstance) γ (h1.mono fun _ c => S09B2A.conf_top (conf_slit c)) h2
    (S09B2A.secNull_borel γ quantumStrip fun i => (hK i).measurableSet)
  have hc : LocGFF deletedPlane ((coneField γ w).map (restrictField deletedPlane)) := by
    rw [← S04L5.off_eq]; exact (S03S2.marked_cone γ w).1
  have h3 : ∀ᵐ q ∂(rayL γ w).prod (coneField γ w), q ∈ B := by
    refine (Measure.ae_prod_mem_iff_ae_ae_mem hBm).2 ?_
    filter_upwards [hB, h1] with a h4 c
    have h6 := (S03A8.sections_null hγ _ _ (S03S2.locGFF_chg γ (conf_slit c) hc)).1
    have h7 := ae_of_ae_map meas_rest.aemeasurable (ae_of_ae_map (measurable_chg γ (conf_slit c)).aemeasurable h6)
    filter_upwards [h7] with y hy
    refine (h4 y).2 (S09B2A.secNull_of K ?_)
    rwa [S03S2.chg_rest γ (conf_slit c) le_top] at hy
  have h4 : ∀ᵐ p ∂coneRay γ w, (p.2, p.1) ∈ B :=
    (Measure.measurePreserving_swap (μ := coneField γ w) (ν := rayL γ w)).quasiMeasurePreserving.ae h3
  have q2 : ∀ᵐ p ∂coneRay γ w, SlitChart p.2 (ψ p.2) ∧ ∀ y, (p.2, y) ∈ B ↔ chg γ quantumStrip (ψ p.2) y ∈ S09B2A.secNull γ K :=
    Measure.quasiMeasurePreserving_snd.ae (h1.and hB)
  have q1 : ∀ᵐ p ∂coneRay γ w, Sk03.AreaGood γ (restrictField deletedPlane p.1) :=
    Measure.quasiMeasurePreserving_fst.ae ((good_cone hγ hw0).mono fun _ h => h.1)
  filter_upwards [h4, q2, q1] with p h5 h6 h7
  exact thin_of hγ h7 h6.1 (S09B2A.of_secNull hK hU hf (S09B2A.compl_null γ _) ((h6.2 _).1 h5))

end MoT.S09D1
