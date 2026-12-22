import IGBlueprint.Lib.N26_3_PlaneSample
import IGBlueprint.Lib.N26_3_ReadIndex

/-! 26.3: the translated geometries of a same-field family are a.e. measurable. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal Classical
namespace IGBlueprint.Lib.N26_3
open IGBlueprint IGBlueprint.Lib

theorem rays_meas {Ω : Type} [MeasurableSpace Ω] {b : Background} {k θ : ℝ}
    {P : Measure Ω} {z : ℕ → ℂ} {h : Ω → Fld b.U} {γ : Ω → ℕ → Ray}
    (hs : SameField b k P z (fun _ => θ) h γ)
    (hd : b.U = ⊤ ∨ (∀ᵐ x ∂P, ∀ i, divergent b.U (geometries b.U z (γ x) i))) :
    AEMeasurable (fun x => geometries b.U z (γ x)) P := by
  refine aemeasurable_pi_iff.2 fun i => ?_
  have hi := hs.2.2.2.2 i
  show AEMeasurable (fun x => Ray.geometry b.U (z i) (γ x i)) P
  by_cases hu : b.U = ⊤
  · have h3 := hi.2.2
    dsimp only at h3
    rw [if_pos hu] at h3
    obtain ⟨e, hl, ha⟩ := h3
    have ha' : ∀ᵐ x ∂P, ∃ j : ℤ, γ x i = ((e x).addIndex j).sequence :=
      ha.mono fun x ⟨j, _, h⟩ => ⟨j, h⟩
    have h := (plane_sample (N26_1.flow_seed_good hs.1) hl ha' (z i) 0).1
    rw [hu]
    exact h
  · have hdi : ∀ᵐ x ∂P, divergent b.U (Ray.geometry b.U (z i) (γ x i)) :=
      (hd.resolve_left hu).mono fun x hx => hx i
    exact (read_index hs.1 hs.2.1 hu hi hdi).1

end IGBlueprint.Lib.N26_3
