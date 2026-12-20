import IGBlueprint.Lib.N29_2AlignedSequence
import IGBlueprint.Lib.N29_1Sampling

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Set

namespace IGBlueprint.Lib.N29_2

open IGBlueprint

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
