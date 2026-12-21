import IGBlueprint.Lib.N28_2MaximalLaw
import IGBlueprint.Lib.N28_2LiveClock
import IGBlueprint.S23

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- The original compact-exit laws and 23.1 provide a single
simultaneous geometric event at every exit level. Its live passage
has continuous physical position and an open ordered time domain. -/
theorem ae_maximal_geometry {p : Seed} {U : Window} {m : ℂ → ℝ}
    (hp : p.good) (hk : p.q < 4) (hU : properData U m) :
    ∀ᵐ x ∂maximal p U m,
      Ray.consistent (exhauster U) x.1 ∧
      ∀ n, (x.1 n).geometricTo (Ray.endTime U x.1 n) ∧
        (x.1 n).ordinaryTo (Ray.endTime U x.1 n) := by
  have hn := n22_1 p U m hp hU
  have hE : Exhausts U (exhauster U) := Classical.epsilon_spec hn.2.1
  have hMax := (maximal_reference_law hp hU).1
  refine hMax.2.1.and (ae_all_iff.2 fun n => ?_)
  obtain ⟨J,hJ,_⟩ := (hn.1 _ (hE.1 n).1).1
  have hExit : ExitPrescription p m (exhauster U n) (exitJoint p m (exhauster U n) U) :=
    Classical.epsilon_spec ⟨J,hJ⟩
  have hGeo := hExit.2.1.mono fun y hy => hy.2.1.1
  have hOrd := (n23_1 p hp hk).2.1 U (exhauster U n) m hU (hE.1 n).1
  have hnLaw := hMax.2.2 n
  exact ae_of_ae_map hnLaw.1 (hnLaw.2.symm ▸ (hGeo.and hOrd))

/-- For a genuine proper reference helper, every selected live
physical passage has the continuity and interval structure needed
by the deterministic local-rule transfer. -/
theorem ae_reference_passage_geometry {p : Seed} {V : Window} {z : ℂ} {m : ℂ → ℝ}
    (hp : p.good) (hk : p.q < 4) (hU : properData (around V z) m) (θ : ℝ) :
    ∀ᵐ x ∂maximal p (around V z) m, ∀ j : ℤ,
      let a := Passage.fromRay V z x.1 p θ j
      IsOpen a.I ∧ OrdConnected a.I ∧ ContinuousOn a.pos a.I := by
  have hE : Exhausts (around V z) (exhauster (around V z)) :=
    Classical.epsilon_spec (n22_1 p (around V z) m hp hU).2.1
  filter_upwards [ae_maximal_geometry hp hk hU] with x hx
  intro j
  exact ⟨isOpen_live_clock hE hx.1 (fun n => (hx.2 n).1),ordConnected_live_clock _ _,
    continuousOn_passage_live j hE hx.1 (fun n => (hx.2 n).1) (fun n => (hx.2 n).2.2.1)⟩

end IGBlueprint.Lib.N28_2
