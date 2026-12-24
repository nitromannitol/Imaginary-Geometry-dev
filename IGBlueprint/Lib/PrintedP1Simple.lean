import IGBlueprint.Lib.PrintedIV1_1
import IGBlueprint.Lib.PrintedP1Closed
import IGBlueprint.Lib.PrintedP1ExhaustDefs
import IGBlueprint.Lib.N23_1Approximation

/-!
# Theorem 1.1: every printed coupling is simple or self-touching up to the boundary

The dichotomy is proved in `PrintedIV1_1` for the member named by `exitJoint`. It is a property
of the whole path, so the equality of laws given by uniqueness does not carry it over by
itself. What is carried over is the law of the stopped path, which is enough to compare it with
the plane law as for the member.

So for every coupling with the printed property, up to the exit of each window, the path is
simple for `avoid p.q ≤ p.ρ` and self-touching otherwise. The statement is for the windows; it
says nothing at the point where the path reaches the boundary.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.PrintedIV

/-- The dichotomy for any coupling with the printed property up to the exit of a window. -/
def DichotomyPrintedStmt : Prop :=
  ∀ (p : Seed) (U V : Window) (m : ℂ → ℝ), p.good → p.q < 4 → properData U m → exitWindow V U →
    ∀ J : Measure (ExitPair U), PrintedExitPrescription p m V J →
      ∀ᵐ x ∂J, dichotomyTo p x.1 (x.1.exitTime V)

/-- The dichotomy for any coupling of the whole path up to the boundary. -/
def PrintedMaximalDichotomyStmt : Prop :=
  ∀ (p : Seed) (U : Window) (m : ℂ → ℝ), p.good → p.q < 4 → properData U m →
    ∀ W : ℕ → Window, Exhausts U W → ∀ J : Measure (MaxPair U), PrintedMaximal p m W J →
      ∀ᵐ x ∂J, ∀ i, dichotomyTo p (x.1 i) ((x.1 i).exitTime (W i))

theorem dichotomyPrinted : DichotomyPrintedStmt := by
  intro p U V m hp hq hU hV J hJ
  have hK := printed_domain.1 p hp U m hU V hV
  obtain ⟨haJ, haK, he⟩ := printed_domain.2 p hp U m hU V hV J _ hJ hK
  have hη : Measurable fun x : ExitPair U => x.1.η :=
    (measurable_pi_iff.2 Lib.N24_5.measurable_rayη).comp measurable_fst
  -- on a stopped path the normalised stop does not change the path
  have key : ∀ L : Measure (ExitPair U), PrintedExitPrescription p m V L →
      (fun y : ExitPair U => y.1.η) ∘ (fun x => (x.1.noLift (x.1.exitTime V), x.2))
        =ᵐ[L] fun x => x.1.η := by
    intro L hL
    filter_upwards [hL.2.1] with x hx
    have h := congrArg PlaneRay.η hx.1.2.2
    exact h
  have hlaw : J.map (fun x => x.1.η) = (exitJoint p m V U).map (fun x => x.1.η) := by
    rw [← Measure.map_congr (key J hJ), ← Measure.map_congr (key _ hK),
      ← AEMeasurable.map_map_of_aemeasurable hη.aemeasurable haJ,
      ← AEMeasurable.map_map_of_aemeasurable hη.aemeasurable haK, he]
  have hm : AEMeasurable (fun x : ExitPair U => x.1.η) J := hη.aemeasurable
  have hc : ∀ᵐ x ∂J, Continuous x.1.η :=
    hJ.2.1.mono fun x hx => Lib.N23_1Fin.continuous_path_of_stopped hx.1 hx.2.1.1
  have hL := Lib.N24_5.planeLaw_rayLaw hp
  have := hL.1
  have hgood : ∀ᵐ e ∂p.rayLaw, e ∈ Lib.N24_5.Good := by
    filter_upwards [hL.2.1] with e he
    exact ⟨Lib.N24_5.continuous_U_of_generated he.1, Lib.N24_5.continuous_η_of_generated he.1, he.2.1⟩
  have hP : J.map (fun x => x.1.η) ≪ p.rayLaw.map fun e => (e.exitRay V).η := by
    rw [hlaw]
    exact Lib.N22_1Fin.exit_tilt p U V m hp hq hU hV
  filter_upwards [Lib.N23_1Fin.ae_exists_stopped hgood V hm hc hP
      (hL.2.1.and (dichotomyPlane p hp hq)), hJ.2.1] with x hx hJx
  obtain ⟨e, heg, ⟨he, hd⟩, hex⟩ := hx
  have hT : x.1.exitTime V = e.exitTime V := by
    rw [← Lib.N23_1Fin.exitTime_exitRay heg.2.1 (he.1 0).1 hV.1]
    unfold PlaneRay.exitTime
    rw [← hex]
  have heq : EqOn e.η x.1.η (Iic (e.exitTime V)) := fun s hs => by
    rw [← hex]
    change e.η s = e.η (min (e.exitTime V) s)
    rw [min_eq_right (mem_Iic.1 hs)]
  have hd' := hd (e.exitTime V)
  have hcross : x.1.noCrossTo (x.1.exitTime V) := Lib.N23_1.noCross_of_geometricTo hJx.2.1.1
  refine ⟨fun h => hT ▸ simpleTo_congr heq (hd'.1 h), fun h => ⟨hcross, fun T hTle hi => ?_⟩⟩
  rw [hT] at hTle
  exact (hd'.2 h).2 T hTle (hi.congr (heq.symm.mono (Iic_subset_Iic.2 hTle)))

theorem printed_maximal_dichotomy : PrintedMaximalDichotomyStmt := by
  intro p U m hp hq hU W hW J hJ
  refine ae_all_iff.2 fun i => ?_
  have hx := dichotomyPrinted p U (W i) m hp hq hU (hW.1 i).1 _ (hJ.2.2 i)
  have hm : Measurable fun x : MaxPair U => (x.1 i, x.2) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
  exact ae_of_ae_map hm.aemeasurable hx

end IGBlueprint.PrintedIV
