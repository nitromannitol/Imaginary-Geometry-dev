import IGBlueprint.Lib.N27_4_CoverDefs

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem cover_lift {δ : ℝ} {g : GatePair} {p : CorridorNestSpec g δ}
    {Ψ : Fld p.obsWin → Curve × Curve} {w : Fld p.obsWin} {j : LocalRecSpec p} {e : Side} (h : CoverParam e Ψ j w) (k : ℝ) :
    let V := (localRec_Robs Ψ j w).chart
    V.withLift (localRec_arg Ψ j w) ∧
    ∃ x y, V.realizes e (boundaryPassage k g.α (Ψ w).1) (boundaryPassage k g.β (Ψ w).2)
      (localRec_sRec Ψ j w) (localRec_tRec Ψ j w) x y := by
  intro V
  have hcf := localRec_F_conformal_of_preconnected Ψ j h.pre
  obtain ⟨-, -, -, -, hdF, -, -, -, -, -, hlift⟩ := hcf
  have hsub : halfDisk 2 ⊆ H := fun z hz => hz.1
  have hopen : IsOpen (halfDisk 2) := N26_2.isOpen_halfDisk 2
  have hEq : EqOn (localRec_Fext Ψ j w) (localRec_F Ψ j w) (halfDisk 2) := fun z hz => if_pos hz.1
  have hd : DifferentiableOn ℂ (localRec_Fext Ψ j w) (halfDisk 2) := (hdF.mono hsub).congr hEq
  have hl : Lift (halfDisk 2) (localRec_Fext Ψ j w) (localRec_arg Ψ j w) := by
    refine ⟨hlift.1.mono hsub, fun z hz => ?_⟩
    have hder : deriv (localRec_Fext Ψ j w) z = deriv (localRec_F Ψ j w) z :=
      (hEq.eventuallyEq_of_mem (hopen.mem_nhds hz)).deriv_eq
    rw [hder]
    exact hlift.2 z (hsub hz)
  have hex : ∃ L : ℂ → ℂ → ℝ, PairLift (closure (halfDisk 2)) (localRec_Fext Ψ j w) L ∧
      ∀ z ∈ halfDisk 2, Tendsto (L z) (𝓝[≠] z) (𝓝 (localRec_arg Ψ j w z)) :=
    exists_pairLift_matching_arg h.cont h.inj hd hl
  have hturn : localRec_turn Ψ j w = hex.choose := by
    funext z₁ z₂
    unfold localRec_turn
    rw [dif_pos hex]
  have hP : PairLift (closure (halfDisk 2)) (localRec_Fext Ψ j w) (localRec_turn Ψ j w) := by
    rw [hturn]; exact hex.choose_spec.1
  have ht : ∀ z ∈ halfDisk 2, Tendsto (localRec_turn Ψ j w z) (𝓝[≠] z) (𝓝 (localRec_arg Ψ j w z)) := by
    rw [hturn]; exact hex.choose_spec.2
  refine ⟨⟨hl, ht⟩, ?_⟩
  obtain ⟨x, hx0, hxe⟩ := h.front
  obtain ⟨y, hy0, hye⟩ := h.back
  exact ⟨x, y, two_pos, h.cont, h.inj, hd, hP, h.first, h.second, hx0, hy0, hxe, hye⟩

end IGBlueprint.Lib.N27_4
