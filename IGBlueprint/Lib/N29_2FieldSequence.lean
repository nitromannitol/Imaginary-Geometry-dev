import IGBlueprint.Lib.N29_2FieldIndex
import IGBlueprint.Lib.N29_2Seq
import IGBlueprint.Lib.N29_1Sampling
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

/-- At a fixed angle a sampled compact-exit sequence is recovered from the actual regular field.
The normalized version and the entrance continuity assertion are explicit inputs. -/
theorem recovers_plane_sample {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : Seed}
    {θ : ℝ} {h : Ω → PlaneField} {γ : Ω → Ray} {F : WPField p.r → PlaneRay}
    (hp : p.good) (hh : Measurable h) (hγ : RaySample (.plane p.r) p P 0 θ h γ) (hF : PlaneVersion p F)
    (hgen : ∀ᵐ x ∂entrance p, x.1.generated ∧ Continuous x.1.X) : Recovers P h γ := by
  let H := fun f : PlaneField => moveField ⊤ 0 (θ * p.σ) f
  let Y := fun f : PlaneField => reduceField p.r (H f)
  let E := fun f : PlaneField => F (Y f)
  have hH : Measurable H := by
    simp only [H, N29_1.moveField_plane_zero]
    exact N25_2.measurable_add_fld _
  have hY : Measurable Y := (N21_2.measurable_reduce p.r).comp hH
  have hE : Measurable E := hF.1.comp hY
  have hsamp := hγ
  obtain ⟨-, -, hsamp⟩ := hsamp
  simp only [show (Background.plane p.r).U = ⊤ from rfl, ite_true] at hsamp
  obtain ⟨e, hpair, -⟩ := hsamp
  have heq : ∀ᵐ ω ∂P, E (h ω) = e ω := by
    refine ae_of_ae_map (p := fun x : PlanePair p => F x.2 = x.1) hpair.1 ?_
    rw [hpair.2]
    exact hF.2
  have hJoint : (P.map h).map (fun f => (E f, Y f)) = entrance p := by
    rw [Measure.map_map (hE.prodMk hY) hh, ← hpair.2]
    exact Measure.map_congr (heq.mono fun _ h => Prod.ext h rfl)
  have hgen' : ∀ᵐ f ∂P.map h, (E f).generated ∧ Continuous (E f).X := by
    refine ae_of_ae_map (p := fun x : PlanePair p => x.1.generated ∧ Continuous x.1.X)
      (hE.prodMk hY).aemeasurable ?_
    rwa [hJoint]
  obtain ⟨S, hS, hs⟩ := exists_measurable_alignedSequence hp E H hE hH hgen'
  refine ⟨hh.aemeasurable, S, hS, ?_⟩
  filter_upwards [ae_of_ae_map hh.aemeasurable hs, N29_1.ae_sample_from_planeVersion hγ hF] with ω hsω ha
  obtain ⟨j, hj, hseq⟩ := ha
  exact (hsω j hj).trans hseq.symm

end IGBlueprint.Lib.N29_2
