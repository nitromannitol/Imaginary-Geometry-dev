import MoT.S09D1A
import MoT.S09D1B
import MoT.S09D1C

/-!
# Piece 9d1: the readings of the slit plane are Borel and do not depend on the chart (case `w ≥ k/2`)

`slit_reads` has: for the common experiment, with any additive constant, and for the cone with an independent ray.

The reading: a strip chart known from the ray (part C), the pullback of the field (5.M6), the Borel area-one chart (part B). For almost every sample the area
in the chart grows continuously and strictly from `0` to `∞`, so the area-one radius is unique, and two charts differ by a dilation (part A).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S09D1

open Anc Anc6 Anc7 Anc8 Sk09 S08G S09D2

variable {γ w : ℝ}

/-- **One Borel function of ray and field** gives the area-one chart, for almost every ray and all fields at once. -/
theorem exists_read (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 ≤ w) : ∃ F : PlaneRay × PlaneField → HField, Measurable F ∧
    ∀ᵐ a ∂rayL γ w, ∃ ψ, SlitChart a ψ ∧ ∀ f, one γ (readIn γ ψ f) = F (a, f) := by
  have hw0 : 0 < w := lt_of_lt_of_le (by have := hγ.1; positivity) hw
  have := prob_ray hγ hw0
  obtain ⟨ψ, h1, h2⟩ := chart_known hγ hw
  let C : Set PlaneRay := {a | Conf (ψ a) quantumStrip ⊤}
  have hC : ∀ᵐ a ∂rayL γ w, a ∈ C := h1.mono fun _ c => S09B2A.conf_top (conf_slit c)
  obtain ⟨a₀, h₀⟩ := hC.exists
  have m1 : Measurable[(S05M6.star inferInstance (rayL γ w)).prod inferInstance] fun q : PlaneRay × PlaneField => chg γ quantumStrip (ψ (S05M6.move C a₀ q.1)) q.2 :=
    Measurable.comp (g := fun q : PlaneField × PlaneRay => chg γ quantumStrip (ψ (S05M6.move C a₀ q.2)) q.1)
      (@S05M6.meas_family PlaneRay (S05M6.star inferInstance (rayL γ w)) γ ⊤ quantumStrip (fun a => ψ (S05M6.move C a₀ a)) (fun a => S05M6.move_mem (C := C) h₀ a)
        fun z hz => (h2 z hz).move hC a₀) (@measurable_swap PlaneRay PlaneField (S05M6.star inferInstance (rayL γ w)) _)
  have m2 : Measurable fun H : Fld quantumStrip => one γ (ofStrip γ H) := (measurable_one' γ).comp (measurable_chg γ Sk08.conf_log)
  obtain ⟨F, hF, hF'⟩ := S05M6.prod_version (m2.comp m1)
  refine ⟨F, hF, ?_⟩
  filter_upwards [hF', h1, hC] with a h3 c h4
  refine ⟨ψ a, c, fun f => ?_⟩
  have h5 := h3 f
  simp only [Function.comp, S05M6.move_eq (C := C) h4] at h5
  exact h5

/-- **The reading is good** as soon as almost every sample has what part A needs. -/
theorem reads_of (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 ≤ w) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {a : Ω → PlaneRay} {h : Ω → PlaneField}
    (hr : ∀ p : PlaneRay → Prop, (∀ᵐ x ∂rayL γ w, p x) → ∀ᵐ ω ∂P, p (a ω)) (H : ∀ᵐ ω ∂P, Core γ (a ω) (h ω)) : SlitReads γ P a h := by
  have hT : ∀ᵐ ω ∂P, Tame (a ω) := hr _ (ray_ae hγ hw)
  have hc : ∀ x : PlaneRay, Tame x → SlitChart x (slitMap x) := fun x T => Classical.epsilon_spec (exists_chart T.1)
  obtain ⟨F, hF, h1⟩ := exists_read hγ hw
  refine ⟨⟨F, hF, ?_⟩, ?_, ?_⟩
  · filter_upwards [hr _ h1, hT, H] with ω ⟨ψ, c, h2⟩ T C t
    have C' := core_shift hγ C t
    obtain ⟨x, hx⟩ := core_root hγ T C' c
    rw [← h2, one_eq hx]
    exact core_unit hγ T C' c (hc _ T)
  · filter_upwards [hT, H] with ω T C
    exact ⟨⟨_, hc _ T⟩, fun ψ c t => core_unit hγ T (core_shift hγ C t) (hc _ T) c⟩
  · filter_upwards [hT, H] with ω T C using core_bead hγ T C (hc _ T)

/-- **9d1, the readings of the slit plane are Borel** and do not depend on the chart. -/
theorem slit_reads : ∀ {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 ≤ w),
    (∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {a : Ω → PlaneRay} {h : Ω → PlaneField}, InwardPair γ w P a h →
      SlitReads γ P a h) ∧
    SlitReads γ (coneRay γ w) Prod.snd Prod.fst := by
  intro γ w hγ hw
  have hw0 : 0 < w := lt_of_lt_of_le (by have := hγ.1; positivity) hw
  have := prob_ray hγ hw0
  refine ⟨fun {Ω} _ {P a h} E => ?_, ?_⟩
  · refine reads_of hγ hw (fun p hp => ae_of_ae_map E.meas.aemeasurable (by rw [E.law]; exact hp)) ?_
    have hm : AEMeasurable h P := by have := E.field.meas; rwa [Measure.restrict_univ] at this
    have h1 := ae_of_ae_map hm (S09B2A.good_plane hγ (S09B2A.isFree_of_pair E))
    filter_upwards [h1, (S08K.n8k2 hγ hw0).2.1 Ω P a h E, thin_pair hγ hw E (h1.mono fun _ h => h.1)] with ω h2 h3 h4
    have h5 := h3 0
    rw [shift_zero] at h5
    exact ⟨h2.1, h5.2.1, h5.2.2, h5.1, h2.2.2, h4⟩
  · refine reads_of hγ hw (fun p hp => Measure.quasiMeasurePreserving_snd.ae hp) ?_
    have h1 : ∀ᵐ p ∂coneRay γ w, _ := Measure.quasiMeasurePreserving_fst.ae (good_cone hγ hw0)
    filter_upwards [h1, (S08K.n8k2 hγ hw0).2.2, thin_cone hγ hw] with p h2 h3 h4
    exact ⟨h2.1, h2.2.1, h2.2.2.1, h3.1, h2.2.2.2, h4⟩

end MoT.S09D1
