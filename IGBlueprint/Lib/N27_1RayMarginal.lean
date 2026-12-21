import IGBlueprint.Lib.N27_1CandidateAE

/-! Node 27.1 (board draft, igc-c2): **pathwise ray-law facts pass to the ray marginal of the
frozen exit law.**

* `ae_map_ray_pred`: a continuous-ray image of a standard Borel probability sample carries every
  almost sure path predicate, measurable or not. The ray is encoded into Lib's standard Borel plane
  code (`N21_2.encodePlane`, inverted by `decodePlane` on continuous rays), and Lib
  `N21_2.ae_map_pred_standard` descends the predicate. This is Lib `N22_1.ae_exit_source_pred`
  without the field coordinate.
* `ae_exitRay_of_rayLaw`: under `ExitPassive.CandidateRep`, a `p.rayLaw`-a.s. predicate of every
  lifted exit ray holds a.s. under the ray marginal `(exitJoint p m V U).map Prod.fst`. This is
  `CandidateAE.ae_exitJoint_of_rayLaw` for the marginal. Record stops and their witnesses are
  stated under the marginal, so the pathwise chain lemmas reach them through it.
* `ae_marginal_generated`: almost surely under the marginal, the ray is the exit ray of a
  generated ray with continuous gap (Lib `N21_3.rayLaw_planeLaw`). -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib N21_2 N25_2 N20_0 LQGMetric N22_1

namespace RayMarginal

/-- **Arbitrary path predicates descend to a continuous-ray image of a standard Borel sample.** -/
theorem ae_map_ray_pred {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {R : Ω → PlaneRay}
    (hR : AEMeasurable R P) (hc : ∀ᵐ x ∂P, R x ∈ planeCont)
    {B : PlaneRay → Prop} (hB : ∀ᵐ x ∂P, B (R x)) : ∀ᵐ a ∂P.map R, B a := by
  let R' := hR.mk R
  have hR' := hR.measurable_mk
  have hAE : ∀ᵐ x ∂P, B (decodePlane (encodePlane (R' x))) := by
    filter_upwards [hB, hc, hR.ae_eq_mk] with x hx hcx hi
    change R x = R' x at hi
    rw [← hi, decodePlane_encode hcx]
    exact hx
  have hA' : ∀ᵐ c ∂P.map (encodePlane ∘ R'), B (decodePlane c) :=
    ae_map_pred_standard (P := P) (p := B ∘ decodePlane) (measurable_encodePlane.comp hR') hAE
  rw [← Measure.map_map measurable_encodePlane hR', Measure.map_congr hR.ae_eq_mk.symm] at hA'
  have hC := (ae_map_iff hR measurableSet_planeCont).2 hc
  filter_upwards [ae_of_ae_map measurable_encodePlane.aemeasurable hA', hC] with x hx hcx
  change B (decodePlane (encodePlane x)) at hx
  rwa [decodePlane_encode hcx] at hx

/-- **A ray-law a.s. statement about every lifted exit ray holds under the ray marginal of the
frozen exit law**, once the exit law has the candidate form. -/
theorem ae_exitRay_of_rayLaw {p : Seed} {m : ℂ → ℝ} {U V : Window}
    (h : ExitPassive.CandidateRep p m V U) {B : PlaneRay → Prop}
    (hB : ∀ᵐ g ∂p.rayLaw, ∀ n : ℤ, B ((liftRay g n).exitRay V)) :
    ∀ᵐ a ∂(exitJoint p m V U).map Prod.fst, B a := by
  let A : ExitPair U → Prop := fun y => B y.1
  have hA' : ∀ᵐ g ∂p.rayLaw, ∀ (n : ℤ) (f : Fld U), A ((liftRay g n).exitRay V, f) :=
    hB.mono fun g hg n _ => hg n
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
    ae_of_ae_map (measurable_fst.comp (measurable_entranceJoin p)).aemeasurable (hQ.symm ▸ hA')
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
  have hmap : (R.map (ExitPassive.candMap p V U)).map Prod.fst =
      R.map (Prod.fst ∘ ExitPassive.candMap p V U) :=
    AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hI
  rw [hmap]
  exact ae_map_ray_pred (measurable_fst.comp_aemeasurable hI) hIcont hR

/-- **Under the ray marginal, the ray is a.s. the exit ray of a generated ray with continuous
gap.** -/
theorem ae_marginal_generated {p : Seed} {m : ℂ → ℝ} {U V : Window} (hp : p.good)
    (h : ExitPassive.CandidateRep p m V U) :
    ∀ᵐ a ∂(exitJoint p m V U).map Prod.fst,
      ∃ e : PlaneRay, e.generated ∧ Continuous e.X ∧ a = e.exitRay V :=
  ae_exitRay_of_rayLaw h (by
    filter_upwards [CandidateAE.ae_lift_canonical hp, (N21_3.rayLaw_planeLaw p hp).2.1]
      with g hg hgX n
    exact ⟨liftRay g n, fun T => (hg n T).1, hgX.2.1, rfl⟩)

end RayMarginal

end IGBlueprint.Lib.N27_1
