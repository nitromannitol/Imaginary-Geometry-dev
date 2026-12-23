import IGBlueprint.Lib.N72_4FinMiu
import IGBlueprint.Lib.N72_3FinNulDefs

/-!
# Node 72.8, `LandMark`: the fibres of the past

`null_back`: an event which is a null set in the fibre of a point does not contain the point, almost surely. `fibre_past`: almost surely, in the fibre of `x₀` the record is constant, and the pair
after the collision has each property which is sure for the law `one`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Tlm

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit Rec T)
open IGBlueprint.Lib.N72_4Fin

/-- **From the fibres back to the space.** The event `E` is measurable; nothing is asked of the past. -/
theorem null_back {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} {F : Ω → X} {J : X → Measure Ω} (hJ : Given P F id J) {E : Set Ω} (hE : NullMeasurableSet E P) :
    ∀ᵐ x ∂P, J (F x) E = 0 → x ∉ E := by
  obtain ⟨E', hE', he⟩ := hE
  have h1 : ∀ᵐ x ∂P, J (F x) E = J (F x) E' := by
    have h := ae_of_ae_map hJ.1 (fibre_id hJ (A := fun x => x ∈ E ↔ x ∈ E') (he.mono fun x hx => iff_of_eq hx))
    exact h.mono fun x hx => measure_congr (hx.mono fun y hy => propext hy)
  have hm : AEMeasurable (fun ρ => J ρ E') (P.map F) := (Measure.measurable_coe hE').comp_aemeasurable hJ.2.2.1
  set G : Set X := (hm.mk _) ⁻¹' {0} with hG
  have hGm : MeasurableSet G := hm.measurable_mk (measurableSet_singleton 0)
  have h2 := hJ.2.2.2.2 G E' hGm hE'
  have h3 : ∀ᵐ x ∂P, J (F x) E' = hm.mk _ (F x) := ae_of_ae_map hJ.1 hm.ae_eq_mk
  have hF : NullMeasurableSet (F ⁻¹' G) P := hJ.1.nullMeasurableSet_preimage hGm
  have h4 : ∫⁻ x in F ⁻¹' G, J (F x) E' ∂P = 0 := by
    rw [← lintegral_indicator₀ hF]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [h3] with x hx
    by_cases h : x ∈ F ⁻¹' G
    · rw [indicator_of_mem h, hx]; exact h
    · exact indicator_of_notMem h _
  rw [h4] at h2
  filter_upwards [h1, h3, he, measure_eq_zero_iff_ae_notMem.1 h2] with x a1 a2 a3 a4 h0 hx
  refine a4 ⟨?_, (iff_of_eq a3).1 hx⟩
  show hm.mk _ (F x) = 0
  rw [← a2, ← a1]; exact h0

variable {p : ConeProfile}

/-- **The fibre of the past.** -/
theorem fibre_past (hp : Fit p) : ∃ J : Rec → Measure DiskPair, Given (markedLaw p) (rcd p) id J ∧ ∀ᵐ x₀ ∂markedLaw p, (∀ᵐ x ∂J (rcd p x₀), rcd p x = rcd p x₀) ∧
    ∀ A : DiskPair → Prop, (∀ w, ∀ᵐ u ∂one p w, A u) → ∀ᵐ x ∂J (rcd p x₀), x.1.fullFusion (markedWord p) (T p x.1) → Sees A (fut p x) := by
  have := prob_marked hp
  have : Nonempty DiskPair := ⟨(default, 0)⟩
  obtain ⟨J, hJ, h1⟩ := fibStep N72_3Fin.used72 p hp
  refine ⟨J, hJ, ?_⟩
  have hC : ∀ᵐ x ∂markedLaw p, recP (rcd p x) ∈ N21_3.Cset := by
    obtain ⟨ε, -, -, hg⟩ := ae_goodW hp
    rw [← N72_3Fin.marginal hp] at hg
    filter_upwards [ae_of_ae_map (N72_3Fin.ae_fst hp) hg] with x hx
    have hm : Continuous fun s : ℝ≥0 => min (collisionTime p x) s := continuous_const.min continuous_id
    exact ⟨hx.contW.comp hm, fun i => (hx.contV i).comp hm⟩
  filter_upwards [ae_of_ae_map hJ.1 h1, ae_of_ae_map hJ.1 (fibre_code hJ measurable_encR), ae_of_ae_map hJ.1 (fibre_id hJ hC), hC] with x₀ ⟨ρ', _, a1, _⟩ a2 a3 a4
  refine ⟨?_, fun A hA => a1 A (hA _)⟩
  filter_upwards [a2, a3] with x b1 b2 using encR_inj b2 a4 b1

/-- What the record of the past gives. -/
theorem rcd_eq {x x₀ : DiskPair} (h : rcd p x = rcd p x₀) : T p x.1 = T p x₀.1 ∧ (∀ u ≤ T p x₀.1, x.1.W u = x₀.1.W u) ∧
    (x₀.1.fullFusion (markedWord p) (T p x₀.1) → x.1.fullFusion (markedWord p) (T p x.1)) := by
  have e : T p x.1 = T p x₀.1 := congrArg (fun ρ : Rec => ρ.1) h
  have hW : ∀ u ≤ T p x₀.1, x.1.W u = x₀.1.W u := fun u hu => by
    have h1 : x.1.W (min (T p x.1) u) = x₀.1.W (min (T p x₀.1) u) := congrArg (fun ρ : Rec => ρ.2.1.1 u) h
    rwa [e, min_eq_right hu] at h1
  refine ⟨e, hW, fun hf i => ?_⟩
  have h1 : x.1.V i.val (min (T p x.1) (T p x₀.1)) = x₀.1.V i.val (min (T p x₀.1) (T p x₀.1)) := congrArg (fun ρ : Rec => ρ.2.1.2.1 i.val (T p x₀.1)) h
  rw [e, min_self] at h1
  have h2 := hf i
  show x.1.V i.val (T p x.1) + _ - x.1.W (T p x.1) = 0
  rw [e, h1, hW _ le_rfl]; exact h2

end IGBlueprint.Lib.N72_8Fin.Tlm
