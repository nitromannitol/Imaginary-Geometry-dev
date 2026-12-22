import IGBlueprint.Lib.N27_1ExitRead

/-! Node 27.1 (board draft, igc-c2): **pathwise ray-law facts pass to the frozen exit law.**

Under `ExitPassive.CandidateRep p m V U` the exit law is the image of a standard Borel sample under
`candMap`, whose ray is `(liftRay g n).exitRay V` with `g` distributed as `p.rayLaw` (Q-marginal) and
`n` an integer. Hence:

* `ae_exitJoint_of_rayLaw`: if, for `p.rayLaw`-a.e. `g`, a predicate `A` holds at
  `((liftRay g n).exitRay V, f)` for every integer `n` and every field `f`, then `A` holds
  `exitJoint p m V U`-a.s. The transfer of an arbitrary (not necessarily measurable) predicate is
  Lib `N22_1.ae_exit_source_pred`.

Pathwise lemmas proved for *generated* rays (the cap chain: `CapChain`, `MapBack`, `CapExit`) thus
reach the stopped exit rays through the generated ray `liftRay g n` behind them. This avoids
restating every chain lemma for stopped rays. The field enters only through `∀ f`, so joint
ray–field identities still come from the exit law itself (InteriorTests via `RayStep`). -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib N21_2 N25_2 N20_0 LQGMetric N22_1

namespace CandidateAE

/-- **A ray-law a.s. pathwise statement about the lifted stopped ray holds under the frozen exit
law, once the exit law has the candidate form.** -/
theorem ae_exitJoint_of_rayLaw {p : Seed} {m : ℂ → ℝ} {U V : Window}
    (h : ExitPassive.CandidateRep p m V U) {A : ExitPair U → Prop}
    (hA : ∀ᵐ g ∂p.rayLaw, ∀ (n : ℤ) (f : Fld U), A ((liftRay g n).exitRay V, f)) :
    ∀ᵐ x ∂exitJoint p m V U, A x := by
  obtain ⟨Q, hQp, P, hPp, κ, hκ, hQ, hP, hJ⟩ := h
  rw [hJ]
  let R := P ⊗ₘ κ
  let Ω := (N21_2.EntranceSample × ℤ) × Fld U
  haveI : IsProbabilityMeasure R := inferInstance
  have hI := ExitRead.aemeasurable_candMap p V R
  have hC (x : Ω) : liftRay (entranceJoin p x.1.1).1 x.1.2 ∈ planeCont :=
    liftRay_cont (decodePlane_cont (x.1.1.1 0).1) _
  have hIcont : ∀ᵐ x ∂R, (ExitPassive.candMap p V U x).1 ∈ planeCont := ae_of_all _ fun x =>
    ⟨⟨(hC x).1.1.comp (continuous_const.min continuous_id),
      (hC x).1.2.comp (continuous_const.min continuous_id)⟩,
      (hC x).2.comp (continuous_const.min continuous_id)⟩
  have hQN : ∀ᵐ x ∂Q, ∀ (n : ℤ) (f : Fld U),
      A ((liftRay (entranceJoin p x).1 n).exitRay V, f) :=
    ae_of_ae_map (measurable_fst.comp (measurable_entranceJoin p)).aemeasurable (hQ.symm ▸ hA)
  have hProd : ∀ᵐ z ∂Q.prod (Measure.count : Measure ℤ), ∀ (n : ℤ) (f : Fld U),
      A ((liftRay (entranceJoin p z.1).1 n).exitRay V, f) := by
    have hf : ∀ᵐ z ∂(Q.prod (Measure.count : Measure ℤ)).map Prod.fst, ∀ (n : ℤ) (f : Fld U),
        A ((liftRay (entranceJoin p z).1 n).exitRay V, f) := by
      rw [Measure.map_fst_prod]
      exact Measure.smul_absolutelyContinuous.ae_le hQN
    exact ae_of_ae_map measurable_fst.aemeasurable hf
  have hR : ∀ᵐ x ∂R, A (ExitPassive.candMap p V U x) := by
    have h' := ae_of_ae_map measurable_fst.aemeasurable
      ((Measure.fst_compProd P κ).symm ▸ hP.ae_le hProd)
    exact h'.mono fun x hx => hx x.1.2 x.2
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
  exact ae_exit_source_pred hI hIcont hR

/-- The generated ray behind the candidate: a.s. under the ray law, every integer lift is
generated and canonical (Lib `N21_2.rayLaw_canonical`, `N22_1.liftRay_canonical`). Together with
`ae_exitJoint_of_rayLaw` this lets pathwise lemmas for generated rays be applied to `liftRay g n`. -/
theorem ae_lift_canonical {p : Seed} (hp : p.good) :
    ∀ᵐ g ∂p.rayLaw, ∀ (n : ℤ) (T : ℝ), (liftRay g n).canonicalTo T := by
  filter_upwards [rayLaw_canonical p hp] with g hg
  exact fun n T => liftRay_canonical (hg.2 T) n

end CandidateAE

end IGBlueprint.Lib.N27_1
