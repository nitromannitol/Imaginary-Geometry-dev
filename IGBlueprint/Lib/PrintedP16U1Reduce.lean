import IGBlueprint.Lib.PrintedP16U1ZeroWeight
import IGBlueprint.Lib.PrintedIVPlane
import IGBlueprint.Lib.N34_3_PlaneShift

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

/-! # Uniqueness from the mark

`CurveUnique` follows from one statement: at nonzero weight the mark at a time is a Borel
function of the unmarked past. -/

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N34_3

/-- At each time the mark is a Borel function of the unmarked past. -/
def MarkRead : Prop :=
  ∀ p : Seed, p.good → p.ρ ≠ 0 → ∀ J : Measure (PlanePair p), CurvePrescription p J →
    ∀ t : ℝ, ∃ f : (ℝ → ℂ × ℂ) → ℝ, Measurable f ∧ ∀ᵐ x ∂J, x.1.X t = f (x.1.unmarked t)

/-- The markless law of a coupling with the Markov property at stops of the curve is the one of
the entrance coupling. -/
theorem curve_markless_law (hmark : MarkRead) (p : Seed) (hp : p.good)
    (J : Measure (PlanePair p)) (hJ : CurvePrescription p J) :
    J.map (markless p) = (entrance p).map (markless p) := by
  have hr := N21_2.seed_r_pos hp
  by_cases h0 : p.ρ = 0
  · have hJ' := curve_markless hr h0 hJ
    have hX : ∀ t : ℝ, ∃ f : (ℝ → ℂ × ℂ) → ℝ, Measurable f ∧
        ∀ᵐ x ∂J.map (markless p), x.1.X t = f (x.1.unmarked t) := by
      refine fun t => ⟨fun _ => 0, measurable_const, ?_⟩
      have := hJ.1
      have hm := N21_3Fin.measurable_markless p
      refine ae_map_of_ae' hm (stdAe_plane hr (hJ.2.2.1.mono fun _ h => good_of_admissible h))
        (stdAe_plane hr ((ae_map_iff hm.aemeasurable (measurable_fst measurableSet_good)).2
          (hJ.2.2.1.mono fun _ h => good_of_admissible (forget_admissible h))))
        (p := fun x => x.1.X t = 0) (ae_of_all _ fun _ => rfl)
    have h := (n21_3 p hp _ (plane_of_mark hr hJ' hX)).1
    rw [Measure.map_map (N21_3Fin.measurable_markless p) (N21_3Fin.measurable_markless p)] at h
    exact h
  · exact (n21_3 p hp _ (plane_of_mark hr hJ (hmark p hp h0 J hJ))).1

private theorem moveRed_back {r : ℝ} (hr : 0 < r) (w : ℂ) (q : WPField r) :
    moveRed r (-w) (moveRed r w q) = q := by
  set g := moveField ⊤ w 0 q.rep with hg
  set j : ℤ := -⌊g (unitTest ⊤) / r⌋ with hj
  have h1 : (moveRed r w q).rep = shift g (j * r) := by
    change (reduceField r g).rep = _
    rw [N21_2.rep_reduce hr]
    simp [N21_2.canon, hj]
  have h2 : moveField ⊤ (-w) 0 (shift g (j * r)) = shift q.rep (j * r) := by
    refine DFunLike.ext _ _ fun φ => ?_
    have hc : PlaneTurn.tpush w (PlaneTurn.tpush (-w) φ) = φ := by
      have hap : ∀ (u : ℂ) (ψ : Test ⊤) (y : ℂ), PlaneTurn.tpush u ψ y = ψ (y - u) := by
        intro u ψ y
        have h := PlaneTurn.tpush_add u ψ (y - u)
        rwa [sub_add_cancel] at h
      ext y
      rw [hap, hap]
      congr 1
      ring
    rw [moveField_zero_apply, N21_2.shift_apply, N21_2.shift_apply, hg, moveField_zero_apply,
      hc, mass_tpush]
  change reduceField r (moveField ⊤ (-w) 0 (moveRed r w q).rep) = q
  rw [h1, h2]
  exact ((Quot.sound ⟨j, rfl⟩ :
    reduceField r q.rep = reduceField r (shift q.rep (j * r))).symm).trans
    (N21_2.reduce_rep hr q)

/-- **The reduction of `CurveUnique` to the mark.** -/
theorem curveUnique_of_mark (hmark : MarkRead) : CurveUnique := by
  intro p hp z J J' hJ _ hJ'
  have hr := N21_2.seed_r_pos hp
  set S := seenFrom p z with hS
  set T : PlanePair p → PlanePair p := fun x => (x.1, moveRed p.r (-z) x.2) with hT
  have hTm : Measurable T :=
    measurable_fst.prodMk ((measurable_moveRed hr (-z)).comp measurable_snd)
  have hm := N21_3Fin.measurable_markless p
  have back : ∀ K : Measure (PlanePair p), AEMeasurable S K →
      K.map (markless p) = ((K.map S).map (markless p)).map T := by
    intro K hK
    rw [AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hK,
      AEMeasurable.map_map_of_aemeasurable hTm.aemeasurable (hm.comp_aemeasurable hK)]
    congr 1
    funext x
    exact Prod.ext rfl (moveRed_back hr z x.2).symm
  rw [back J' hJ'.1, back J hJ.1, curve_markless_law hmark p hp _ hJ'.2,
    (n21_3 p hp _ hJ.2).1]

end IGBlueprint.PrintedIV
