import IGBlueprint.Lib.N22_1ExitCandidate
import IGBlueprint.Lib.N23_1ExitTransfer

/-! Node 27.1 (board draft, igc-c2): **the exit ray is canonical (passive) up to its exit time, for
every good seed**, once the exit law is the 22.1 candidate form.

Lib `N21_2.rayLaw_canonical` makes the whole-plane ray passive (`canonical`) for every good seed, not
only for `ρ = 0`. The 22.1 candidate exit law (`N22_1.exists_candidate_law`,
`N22_1.exit_candidate_geometry`) is the image of a tilted entrance sample under
`x ↦ ((liftRay (entranceJoin p x.1.1).1 x.1.2).exitRay V, x.2)`. Passivity survives the integer
lift (`N22_1.liftRay_canonical`) and the stop at the exit time (`N22_1.passiveTo_absolute`). The
frozen ExitPrescription asks for passivity only when `ρ = 0`, but the candidate has it always:

* `ae_canonical_candidate`: almost surely under the candidate, the exit ray is stopped at `V` and
  `canonicalTo` its exit time. Same steps as Lib `exit_candidate_geometry`; no field hypothesis.
* `CandidateRep p m V U`: `exitJoint p m V U` is a candidate law. This is the precise law-level
  interface, and it is the 22.1 lane's (W1's) existence step. `candidateRep_of_prescription`: the
  original 22.1 uniqueness (first clause of `n22_1`) plus ExitPrescription for the candidate gives it,
  via Lib `N23_1.exitJoint_eq_of_unique`.
* `ae_canonical_exitJoint`: under `CandidateRep`, the frozen exit law's ray is canonical up to its
  exit time a.s.

This supplies the force transport input of `PassiveReader` (separator determined by `U` and its
initial value, Lib `N22_1.passive_separator_unique_to`) for exit rays with `ρ ≠ 0` too. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib N21_2 N25_2 N20_0 LQGMetric N22_1

namespace ExitPassive

/-- The candidate exit map: the lifted entrance ray stopped at its exit from `V`, with the field. -/
def candMap (p : Seed) (V U : Window) :
    (N21_2.EntranceSample × ℤ) × Fld U → ExitPair U :=
  fun x => ((liftRay (entranceJoin p x.1.1).1 x.1.2).exitRay V, x.2)

/-- **Interface (22.1 lane, W1's existence step).** The frozen exit law is a candidate law. -/
def CandidateRep (p : Seed) (m : ℂ → ℝ) (V U : Window) : Prop :=
  ∃ (Q : Measure N21_2.EntranceSample) (_ : IsProbabilityMeasure Q)
    (P : Measure (N21_2.EntranceSample × ℤ)) (_ : IsProbabilityMeasure P)
    (κ : Kernel (N21_2.EntranceSample × ℤ) (Fld U)) (_ : IsMarkovKernel κ),
    Q.map (fun x => (entranceJoin p x).1) = p.rayLaw ∧ P ≪ Q.prod (Measure.count : Measure ℤ) ∧
    exitJoint p m V U = (P ⊗ₘ κ).map (candMap p V U)

/-- **The candidate exit ray is stopped and canonical up to its exit time, a.s., for every good
seed.** -/
theorem ae_canonical_candidate {p : Seed} (hp : p.good) {U V : Window} (hV : exitWindow V U)
    {Q : Measure N21_2.EntranceSample} [IsProbabilityMeasure Q]
    (hQ : Q.map (fun x => (entranceJoin p x).1) = p.rayLaw)
    {P : Measure (N21_2.EntranceSample × ℤ)} [IsProbabilityMeasure P]
    (hP : P ≪ Q.prod (Measure.count : Measure ℤ))
    (κ : Kernel (N21_2.EntranceSample × ℤ) (Fld U)) [IsMarkovKernel κ] :
    ∀ᵐ x ∂(P ⊗ₘ κ).map (candMap p V U),
      x.1.stoppedAt V ∧ x.1.canonicalTo (x.1.exitTime V) := by
  let R := P ⊗ₘ κ
  let Ω := (N21_2.EntranceSample × ℤ) × Fld U
  let e (x : Ω) := liftRay (entranceJoin p x.1.1).1 x.1.2
  let I (x : Ω) : ExitPair U := ((e x).exitRay V, x.2)
  have hE : Measurable e := measurable_liftRay
    (measurable_fst.comp ((measurable_entranceJoin p).comp measurable_fst.fst))
    (fun x => decodePlane_cont (x.1.1.1 0).1) measurable_fst.snd
  have hC (x : Ω) : e x ∈ planeCont := liftRay_cont (decodePlane_cont (x.1.1.1 0).1) _
  have hI : AEMeasurable I R :=
    (aemeasurable_exitRay hE (ae_of_all R hC) V).prodMk measurable_snd.aemeasurable
  haveI : IsProbabilityMeasure R := inferInstance
  have hQN : ∀ᵐ x ∂Q, (entranceJoin p x).1.canonical :=
    ae_of_ae_map (measurable_fst.comp (measurable_entranceJoin p)).aemeasurable
      (hQ.symm ▸ rayLaw_canonical p hp)
  have hProd : ∀ᵐ z ∂Q.prod (Measure.count : Measure ℤ), (entranceJoin p z.1).1.canonical := by
    have hf : ∀ᵐ z ∂(Q.prod (Measure.count : Measure ℤ)).map Prod.fst,
        (entranceJoin p z).1.canonical := by
      rw [Measure.map_fst_prod]
      exact Measure.smul_absolutelyContinuous.ae_le hQN
    exact ae_of_ae_map measurable_fst.aemeasurable hf
  have hcan : ∀ᵐ x ∂R, ∀ t, (e x).canonicalTo t := by
    have h := ae_of_ae_map measurable_fst.aemeasurable
      ((Measure.fst_compProd P κ).symm ▸ hP.ae_le hProd)
    exact h.mono fun x hx t => liftRay_canonical (hx.2 t) x.1.2
  have hIcont : ∀ᵐ x ∂R, (I x).1 ∈ planeCont := ae_of_all _ fun x =>
    ⟨⟨(hC x).1.1.comp (continuous_const.min continuous_id),
      (hC x).1.2.comp (continuous_const.min continuous_id)⟩,
      (hC x).2.comp (continuous_const.min continuous_id)⟩
  letI : StandardBorelSpace (PlaneCode × DiskField) := StandardBorelSpace.prod
  letI : ∀ n : ℕ, MeasurableSpace (PlaneCode × DiskField) := fun _ => inferInstance
  letI : ∀ n : ℕ, StandardBorelSpace (PlaneCode × DiskField) := fun _ => inferInstance
  letI : StandardBorelSpace EntranceSequence :=
    @StandardBorelSpace.pi_countable ℕ inferInstance (fun _ => PlaneCode × DiskField)
      (fun _ => inferInstance) (fun _ => StandardBorelSpace.prod)
  letI : Nonempty EntranceSequence := ⟨fun _ => (default, 0)⟩
  letI : StandardBorelSpace N21_2.EntranceSample := StandardBorelSpace.prod
  letI : StandardBorelSpace (N21_2.EntranceSample × ℤ) := StandardBorelSpace.prod
  letI : StandardBorelSpace Ω := StandardBorelSpace.prod
  apply ae_exit_source_pred hI hIcont
  filter_upwards [hcan] with x hx
  have hGe : (e x).generated := fun t => (hx t).1
  have hHit := generated_has_exit hGe hV.1 (hV.2.2.1.isBounded.subset subset_closure)
  obtain ⟨hT, hStop⟩ := exitRay_stopped_of_hit hV.1 (hC x).1.2 (hGe 0).1 hHit
  refine ⟨hStop, ?_⟩
  change ((e x).exitRay V).canonicalTo (((e x).exitRay V).exitTime V)
  rw [hT]
  exact ⟨(admissibleTo_absolute ⟨(hx ((e x).exitTime V)).1, (hx ((e x).exitTime V)).2.1⟩ le_rfl).1,
    passiveTo_absolute (hx ((e x).exitTime V)).2 le_rfl⟩

/-- **Under the candidate representation, the frozen exit ray is canonical up to its exit time.** -/
theorem ae_canonical_exitJoint {p : Seed} (hp : p.good) {m : ℂ → ℝ} {U V : Window}
    (hV : exitWindow V U) (h : CandidateRep p m V U) :
    ∀ᵐ x ∂exitJoint p m V U, x.1.stoppedAt V ∧ x.1.canonicalTo (x.1.exitTime V) := by
  obtain ⟨Q, hQp, P, hPp, κ, hκ, hQ, hP, hJ⟩ := h
  rw [hJ]
  exact ae_canonical_candidate hp hV hQ hP κ

/-- **The representation from the original 22.1 uniqueness**, once the candidate satisfies the
frozen prescription. -/
theorem candidateRep_of_prescription {p : Seed} {m : ℂ → ℝ} {U V : Window}
    (hu : ∃! J : Measure (ExitPair U), ExitPrescription p m V J)
    {Q : Measure N21_2.EntranceSample} [IsProbabilityMeasure Q]
    (hQ : Q.map (fun x => (entranceJoin p x).1) = p.rayLaw)
    {P : Measure (N21_2.EntranceSample × ℤ)} [IsProbabilityMeasure P]
    (hP : P ≪ Q.prod (Measure.count : Measure ℤ))
    (κ : Kernel (N21_2.EntranceSample × ℤ) (Fld U)) [IsMarkovKernel κ]
    (hEP : ExitPrescription p m V ((P ⊗ₘ κ).map (candMap p V U))) :
    CandidateRep p m V U :=
  ⟨Q, inferInstance, P, inferInstance, κ, inferInstance, hQ, hP, N23_1.exitJoint_eq_of_unique hu hEP⟩

end ExitPassive

end IGBlueprint.Lib.N27_1
