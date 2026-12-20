import IGBlueprint.Lib.N29_2FieldIndex
import IGBlueprint.Lib.N29_2Seq
import IGBlueprint.Lib.OnGood

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Set

namespace IGBlueprint.Lib.N29_2

open IGBlueprint

/-- A Borel stopped sequence chosen from the aligned lift, on a law carried by the generated
rays with continuous force coordinate. The a.e. condition permits a measurable extension
outside that set. -/
theorem exists_measurable_alignedSequence {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {p : Seed} (hp : p.good) (e : Ω → PlaneRay) (H : Ω → PlaneField)
    (he : Measurable e) (hH : Measurable H) (hgen : ∀ᵐ ω ∂P, (e ω).generated ∧ Continuous (e ω).X) :
    ∃ S : Ω → Ray, Measurable S ∧
      ∀ᵐ ω ∂P, ∀ j : ℤ, ((e ω).addIndex j).aligned p (H ω) → S ω = ((e ω).addIndex j).sequence := by
  classical
  obtain ⟨G, hG, hGae, hGood⟩ := OnGood.exists_good hgen
  obtain ⟨J, hJ, hj⟩ := exists_measurable_alignedIndex_on_generated hp
  let b := fun ω : G => (⟨e ω.1, (hGood ω.1 ω.2).1⟩ : {e : PlaneRay // e.generated})
  let y := fun ω : G => (b ω, H ω.1)
  have hb : Measurable b := (he.comp measurable_subtype_coe).subtype_mk
  have hy : Measurable y := hb.prodMk (hH.comp measurable_subtype_coe)
  let E := fun ω : G => (e ω.1).addIndex (J (y ω))
  have hE (ω : G) : E ω ∈ N24_5.Good := by
    obtain ⟨hgen', hX⟩ := hGood ω.1 ω.2
    exact ⟨(N24_5.continuous_U_of_generated hgen').add continuous_const,
      N24_5.continuous_η_of_generated (e := e ω.1) hgen', hX⟩
  have hEm : Measurable E := by
    refine N29_2Seq.measurable_planeRay_of (fun t => ?_) (fun t => ?_) (fun t => ?_) ?_ ?_
    · exact ((N24_5.measurable_rayU t).comp (he.comp measurable_subtype_coe)).add
        (((measurable_of_countable (fun j : ℤ => (j : ℝ))).comp (hJ.comp hy)).mul_const _)
    · change Measurable (fun ω : G => (e ω.1).X t)
      exact (N24_5.measurable_rayX t).comp (he.comp measurable_subtype_coe)
    · change Measurable (fun ω : G => (e ω.1).η t)
      exact (N24_5.measurable_rayη t).comp (he.comp measurable_subtype_coe)
    · have hh : (fun ω : G => decide (Continuous (E ω).U ∧ Continuous (E ω).η)) = fun _ => true := by
        funext ω
        exact decide_eq_true ⟨(hE ω).1, (hE ω).2.1⟩
      rw [hh]
      exact measurable_const
    · have hh : (fun ω : G => decide (Continuous (E ω).X)) = fun _ => true := by
        funext ω
        exact decide_eq_true (hE ω).2.2
      rw [hh]
      exact measurable_const
  have hm : Measurable fun ω : G => (⟨E ω, hE ω⟩ : N24_5.Good) := hEm.subtype_mk
  have hS : Measurable fun ω : G => (E ω).sequence :=
    N29_2Seq.measurable_sequence.comp hm
  refine ⟨fun ω => if h : ω ∈ G then (E ⟨ω, h⟩).sequence else default, hS.dite measurable_const hG, ?_⟩
  filter_upwards [hGae] with ω hω j hjω
  have h := hj (y ⟨ω, hω⟩) j hjω
  rw [dif_pos hω]
  change ((e ω).addIndex (J (y ⟨ω, hω⟩))).sequence = _
  rw [h]


end IGBlueprint.Lib.N29_2
