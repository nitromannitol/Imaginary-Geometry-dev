import IGBlueprint.S22
import IGBlueprint.Lib.N22_1ProperFieldMarginal
import IGBlueprint.Lib.N22_1Posterior

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open LQGMetric

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N20_0

/-- The actual epsilon-selected maximal law has the prescribed full
field marginal and a simultaneous continuous-coordinate carrier.
This uses only the original uniqueness and existence premise 22.1. -/
theorem maximal_reference_law {p : Seed} {U : Window} {m : ℂ → ℝ}
    (hp : p.good) (hU : properData U m) :
    Maximal p U m (exhauster U) (maximal p U m) ∧
      (maximal p U m).map Prod.snd = gffLaw U m ∧
      ∀ᵐ x ∂maximal p U m, ∀ n, x.1 n ∈ planeCont := by
  have hn := n22_1 p U m hp hU
  have hE : Exhausts U (exhauster U) := Classical.epsilon_spec hn.2.1
  obtain ⟨J,hJ,_⟩ := hn.2.2.1 (exhauster U) hE
  have hMax : Maximal p U m (exhauster U) (maximal p U m) := Classical.epsilon_spec ⟨J,hJ⟩
  have hExit (n : ℕ) : ExitPrescription p m (exhauster U n) (exitJoint p m (exhauster U n) U) := by
    obtain ⟨Q,hQ,_⟩ := (hn.1 _ (hE.1 n).1).1
    exact Classical.epsilon_spec ⟨Q,hQ⟩
  have hField : (exitJoint p m (exhauster U 0) U).map Prod.snd = gffLaw U m :=
    N22_1.proper_field_marginal ((N25_2.continuousOn_of_harmonic hU.2.2.2.2).locallyIntegrableOn U.isOpen.measurableSet)
      hU.1.2 (hExit 0).1
  have hMap : (maximal p U m).map Prod.snd = gffLaw U m := by
    have hm := (hMax.2.2 0).2
    rw [← hField,← hm,Measure.map_map measurable_snd (((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd)]
    rfl
  refine ⟨hMax,hMap,ae_all_iff.2 fun n => ?_⟩
  have hc := N22_1.exit_continuous (hExit n)
  have h := hMax.2.2 n
  exact ae_of_ae_map h.1 (h.2.symm ▸ hc)

end IGBlueprint.Lib.N28_2
