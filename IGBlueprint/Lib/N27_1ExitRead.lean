import IGBlueprint.Lib.N27_1ExitPassive
import IGBlueprint.Lib.N27_1StoppedRead
import IGBlueprint.Lib.N22_1CutContinuity

/-! Node 27.1 (board draft, igc-c2): **under the frozen exit law the separator at any stop up to the
exit time is a Borel function of the prefix curve**, for every good seed, once the exit law has the
22.1 candidate form (`ExitPassive.CandidateRep`).

* `aemeasurable_candMap`: the candidate exit map is a.e. measurable (Lib `N22_1.aemeasurable_exitRay`).
* `ae_good_exitJoint`: a.s. the exit ray is prefix regular, continuous, and canonical to every
  `S ≤ exitTime` (from `ExitPassive.ae_canonical_exitJoint`, Lib `N22_1.continuous_stopped_plane`,
  `N22_1.prefixRegular_of_cont`, `StoppedRead.canonicalTo_mono`).
* `recovers_exit_X`: for a stop `S ≤ exitTime` a.s. (with the two measurability hypotheses of the
  reader), `X S = Ξ (prefixRead (S, ray))` a.s. under `exitJoint p m V U`. The decoded representation
  is the candidate sample itself (standard Borel), through the measurable modification of
  `candMap`. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib N21_2 N25_2 N20_0 LQGMetric N22_1

namespace ExitRead

theorem aemeasurable_candMap (p : Seed) (V : Window) {U : Window}
    (R : Measure ((N21_2.EntranceSample × ℤ) × Fld U)) :
    AEMeasurable (ExitPassive.candMap p V U) R := by
  have hE : Measurable fun x : (N21_2.EntranceSample × ℤ) × Fld U =>
      liftRay (entranceJoin p x.1.1).1 x.1.2 :=
    measurable_liftRay (measurable_fst.comp ((measurable_entranceJoin p).comp measurable_fst.fst))
      (fun x => decodePlane_cont (x.1.1.1 0).1) measurable_fst.snd
  have hC : ∀ x : (N21_2.EntranceSample × ℤ) × Fld U,
      liftRay (entranceJoin p x.1.1).1 x.1.2 ∈ planeCont :=
    fun x => liftRay_cont (decodePlane_cont (x.1.1.1 0).1) _
  exact (aemeasurable_exitRay hE (ae_of_all R hC) V).prodMk measurable_snd.aemeasurable

/-- **A.s. under the exit law, the exit ray is in the stopped good set at every stop up to its exit
time.** -/
theorem ae_good_exitJoint {p : Seed} (hp : p.good) {m : ℂ → ℝ} {U V : Window}
    (hV : exitWindow V U) (h : ExitPassive.CandidateRep p m V U) :
    ∀ᵐ x ∂exitJoint p m V U, x.1 ∈ N22_1.PrefixRegular ∧ Continuous x.1.U ∧
      Continuous x.1.X ∧ ∀ S ≤ x.1.exitTime V, x.1.canonicalTo S := by
  filter_upwards [ExitPassive.ae_canonical_exitJoint hp hV h] with x hx
  have ha : x.1.admissibleTo (x.1.exitTime V) := ⟨hx.2.1, hx.2.2.1⟩
  have hc := N22_1.continuous_stopped_plane hx.1 ha
  exact ⟨N22_1.prefixRegular_of_cont hc ha.1.1, hc.1.1, hc.2,
    fun S hS => StoppedRead.canonicalTo_mono hx.2 hS⟩

/-- **The exit ray's separator at a stop up to the exit time is a Borel function of the prefix
curve.** -/
theorem recovers_exit_X {p : Seed} (hp : p.good) {m : ℂ → ℝ} {U V : Window}
    (hV : exitWindow V U) (h : ExitPassive.CandidateRep p m V U) {S : ExitPair U → ℝ}
    (hSR : Measurable fun x : ExitPair U => (S x, x.1))
    (hX : Measurable fun x : ExitPair U => x.1.X (S x))
    (hS : ∀ᵐ x ∂exitJoint p m V U, S x ≤ x.1.exitTime V) :
    Recovers (exitJoint p m V U) (fun x => N22_1.prefixRead (S x, x.1)) (fun x => x.1.X (S x)) := by
  have hgood := ae_good_exitJoint hp hV h
  obtain ⟨Q, hQp, P, hPp, κ, hκ, hQ, hP, hJ⟩ := h
  let R := P ⊗ₘ κ
  haveI : IsProbabilityMeasure R := inferInstance
  have hI := aemeasurable_candMap p V R
  letI : StandardBorelSpace (PlaneCode × DiskField) := StandardBorelSpace.prod
  letI : ∀ n : ℕ, MeasurableSpace (PlaneCode × DiskField) := fun _ => inferInstance
  letI : ∀ n : ℕ, StandardBorelSpace (PlaneCode × DiskField) := fun _ => inferInstance
  letI : StandardBorelSpace EntranceSequence :=
    @StandardBorelSpace.pi_countable ℕ inferInstance (fun _ => PlaneCode × DiskField)
      (fun _ => inferInstance) (fun _ => StandardBorelSpace.prod)
  letI : Nonempty EntranceSequence := ⟨fun _ => (default, 0)⟩
  letI : StandardBorelSpace N21_2.EntranceSample := StandardBorelSpace.prod
  letI : StandardBorelSpace (N21_2.EntranceSample × ℤ) := StandardBorelSpace.prod
  letI : StandardBorelSpace ((N21_2.EntranceSample × ℤ) × Fld U) := StandardBorelSpace.prod
  have hLaw : R.map (hI.mk _) = exitJoint p m V U := by
    rw [hJ]
    exact Measure.map_congr hI.ae_eq_mk.symm
  haveI : IsProbabilityMeasure (exitJoint p m V U) := by
    rw [← hLaw]
    exact (Measure.isProbabilityMeasure_map_iff hI.measurable_mk.aemeasurable).2 inferInstance
  refine StoppedRead.recovers_canonical_X (R := fun x : ExitPair U => x.1) hI.measurable_mk hLaw
    hSR hX ?_
  filter_upwards [hgood, hS] with x hx hxS
  exact ⟨hx.1, hx.2.2.2 (S x) hxS, hx.2.1, hx.2.2.1⟩

end ExitRead

end IGBlueprint.Lib.N27_1
