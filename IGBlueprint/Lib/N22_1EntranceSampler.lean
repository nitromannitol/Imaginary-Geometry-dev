import IGBlueprint.Lib.N22_1LiftIntensity
import IGBlueprint.Lib.N22_1LiftGeometry
import Mathlib.MeasureTheory.Measure.Count
import IGBlueprint.Lib.N21_2Complete

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_2 N21_3 N21_1Pair N25_2 LQGMetric

/-- The joint absolute intensity is obtained by counting all lifts of the
same normalized entrance sample and its single consistent time-zero field. -/
def absoluteSampler (p : Seed) (F : EntranceSample→PlaneField) (z : EntranceSample×ℤ) : PlaneRay×PlaneField :=
    (liftRay (entranceJoin p z.1).1 z.2,shift (F z.1) ((z.2:ℝ)*p.r))

theorem measurable_absoluteSampler (p : Seed) {F : EntranceSample→PlaneField} (hF : Measurable F) :
    Measurable (absoluteSampler p F) := by
  have he : Measurable (fun x : EntranceSample×ℤ=>(entranceJoin p x.1).1) := measurable_fst.comp ((measurable_entranceJoin p).comp measurable_fst)
  have hc (x : EntranceSample×ℤ) : (entranceJoin p x.1).1∈N20_0.planeCont := decodePlane_cont (x.1.1 0).1
  have hr := measurable_liftRay he hc (measurable_snd : Measurable (Prod.snd : EntranceSample×ℤ→ℤ))
  have hf : Measurable (fun z : EntranceSample×ℤ=>shift (F z.1) ((z.2:ℝ)*p.r)) := by
    apply measurable_distOn_iff.2
    intro φ
    simp only [shift_apply_window]
    exact ((measurable_distOn_apply φ).comp (hF.comp measurable_fst)).add
      ((((measurable_of_countable (fun n : ℤ=>(n:ℝ))).comp measurable_snd).mul_const _).mul_const _)
  exact hr.prodMk hf

/-- The zero-cut selected lift is an actual section of the quotient field
throughout the entrance assembly. -/
theorem selectedZero_reduces (p : Seed) (hp : p.good) {Q : Measure EntranceSample} [IsProbabilityMeasure Q]
    (hQ : ∀ n,(Q.map (sequenceCut n ∘ Prod.fst)).map Prod.fst=p.rayLaw)
    (hTrans : ∀ᵐ x∂Q,∀ n,(x.1 (n+1)).1=(x.1 n).1 ∧
        (x.1 n).2=shift (((sequenceCut n x.1).1.inward (-((n+1:ℕ):ℝ))).rechart p.a p.σ p.b 1 (x.1 (n+1)).2)
          (normalHeight p (((sequenceCut n x.1).1.inward (-((n+1:ℕ):ℝ))).W 1)))
    (hField : ∀ᵐ x∂Q,∀ n,restrictField (entranceWindow n) x.2=sequenceField p n x.1) :
    ∀ᵐ x∂Q,reduceField p.r (selectedStopLift p (fun _=>0) x)=reduceField p.r x.2 := by
  have hGen (n : ℕ) : ∀ᵐ x∂Q,(sequenceCut n x.1).1.generated := by
    let U := sequenceCut n ∘ (Prod.fst : EntranceSample→EntranceSequence)
    have hUm : Measurable U := (measurable_sequenceCut n).comp measurable_fst
    exact ae_of_ae_map hUm.aemeasurable (ae_of_ae_map measurable_fst.aemeasurable ((hQ n).symm ▸ (rayLaw_planeLaw p hp).2.1.mono fun _ h=>h.1))
  filter_upwards [ae_all_iff.2 hGen,hTrans,hField] with x hg ht hf
  let n := ⌈-(0:ℝ)⌉₊
  have hAbs := cutAbsoluteLift_restrict p hp n x (hg n) (assembly_exterior_eq p hp x.1 x.2 hg ht hf n)
  let w := ((sequenceCut n x.1).1.inward (-(n:ℝ))).W ((0:ℝ)+n).toNNReal
  obtain ⟨j,hj⟩ := normalTurn_int w
  have hc : normalHeight p w=((-j:ℤ):ℝ)*p.r := by rw [normalHeight,hj];push_cast;field_simp
  change reduceField p.r (shift (cutAbsoluteLift p n x) (normalHeight p w))=reduceField p.r x.2
  rw [←hAbs.1,hc]
  exact (Quot.sound ⟨-j,rfl⟩).symm

/-- The absolute entrance pair has the unpinned whole-plane field marginal
and all-time admissible marked geometry. Its total mass is an intensity. -/
theorem absolute_entrance_marginal (p : Seed) (hp : p.good) {Q : Measure EntranceSample} [IsProbabilityMeasure Q]
    (hQ : ∀ n,(Q.map (sequenceCut n ∘ Prod.fst)).map Prod.fst=p.rayLaw)
    (hQs : Q.map Prod.snd=(wpField p.r).map (anchorLift (seed_r_pos hp) mass_entrancePlaneAnchor))
    {F : EntranceSample→PlaneField} (hF : Measurable F)
    (hRed : ∀ᵐ x∂Q,reduceField p.r (F x)=reduceField p.r x.2)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω→Fld ⊤} (hh : IsWholePlaneGFF h P) :
    let J := ENNReal.ofReal p.r • (Q.prod (Measure.count : Measure ℤ)).map (absoluteSampler p F)
    J.map Prod.snd=(P.prod volume).map (model 1 h) ∧ SigmaFinite J ∧
      ∀ᵐ x∂J,∀ t,x.1.canonicalTo t := by
  intro J
  have hM := measurable_absoluteSampler p hF
  have hred : Measurable (reduceField (U:=⊤) p.r) := measurable_reduce _
  have hR : Q.map (reduceField p.r ∘ F)=wpField p.r := by
    change Q.map (fun x=>reduceField p.r (F x))=wpField p.r
    rw [Measure.map_congr hRed]
    change Q.map (reduceField p.r ∘ Prod.snd)=wpField p.r
    rw [←Measure.map_map hred measurable_snd,hQs,Measure.map_map hred (measurable_anchorLift _ _),
      show reduceField p.r ∘ anchorLift (seed_r_pos hp) mass_entrancePlaneAnchor=id from funext fun g=>reduce_anchorLift _ _ g,Measure.map_id]
  have hLaw : J.map Prod.snd=(P.prod volume).map (model 1 h) := by
    rw [show J=ENNReal.ofReal p.r • (Q.prod (Measure.count : Measure ℤ)).map (absoluteSampler p F) from rfl,
      Measure.map_smul _ measurable_snd.aemeasurable,Measure.map_map measurable_snd hM]
    exact count_lift_eq_model hh (seed_r_pos hp) mass_entrancePlaneAnchor hF hR
  refine ⟨hLaw,?_,?_⟩
  · apply SigmaFinite.of_map _ measurable_snd.aemeasurable
    rw [hLaw]
    exact sigmaFinite_unpinned_model hh.measurable mass_entrancePlaneAnchor
  · have he : Measurable (fun x : EntranceSample=>(entranceJoin p x).1) := measurable_fst.comp (measurable_entranceJoin p)
    have hEq : Q.map (fun x : EntranceSample=>(entranceJoin p x).1)=p.rayLaw := by
      change Q.map (Prod.fst ∘ sequenceCut 0 ∘ Prod.fst)=_
      rw [←Measure.map_map measurable_fst ((measurable_sequenceCut 0).comp measurable_fst)]
      exact hQ 0
    have hCan := ae_of_ae_map he.aemeasurable (hEq.symm ▸ rayLaw_canonical p hp)
    letI : StandardBorelSpace (PlaneCode×DiskField) := StandardBorelSpace.prod
    letI : ∀ n : ℕ,MeasurableSpace (PlaneCode×DiskField) := fun _=>inferInstance
    letI : ∀ n : ℕ,StandardBorelSpace (PlaneCode×DiskField) := fun _=>inferInstance
    letI : StandardBorelSpace EntranceSequence := @StandardBorelSpace.pi_countable ℕ inferInstance (fun _=>PlaneCode×DiskField) (fun _=>inferInstance) (fun _=>StandardBorelSpace.prod)
    letI : Nonempty EntranceSequence := ⟨fun _=>(default,0)⟩
    letI : StandardBorelSpace EntranceSample := StandardBorelSpace.prod
    have hi (i : ℤ) : ∀ᵐ z∂Q.map (fun x=>absoluteSampler p F (x,i)),∀ t,z.1.canonicalTo t := by
      let R (x : N21_2.EntranceSample) := absoluteSampler p F (x,i)
      have hRm : Measurable R := hM.comp measurable_prodMk_right
      have hEm : Measurable (encodePlane ∘ (Prod.fst : PlaneRay×PlaneField→PlaneRay)) := measurable_encodePlane.comp measurable_fst
      have hCont (x : N21_2.EntranceSample) : (R x).1∈N20_0.planeCont := liftRay_cont (decodePlane_cont (x.1 0).1) i
      have hC' := ae_map_pred_standard (hEm.comp hRm) (p:=fun c=>∀ t,(decodePlane c).canonicalTo t)
        (hCan.mono fun x hx t=>by
          change (decodePlane (encodePlane (R x).1)).canonicalTo t
          rw [decodePlane_encode (hCont x)]
          exact liftRay_canonical (hx.2 t) i)
      rw [←Measure.map_map hEm hRm] at hC'
      have hCont' : ∀ᵐ z∂Q.map R,z.1∈N20_0.planeCont := (ae_map_iff hRm.aemeasurable (N20_0.measurableSet_planeCont.preimage measurable_fst)).2 (ae_of_all _ hCont)
      filter_upwards [ae_of_ae_map hEm.aemeasurable hC',hCont'] with z hz hc
      change ∀ t,(decodePlane (encodePlane z.1)).canonicalTo t at hz
      rwa [decodePlane_encode hc] at hz
    have hSum : (Q.prod (Measure.count : Measure ℤ)).map (absoluteSampler p F)=
        Measure.sum (fun i : ℤ=>Q.map (fun x=>absoluteSampler p F (x,i))) := by
      rw [show (Measure.count : Measure ℤ)=Measure.sum Measure.dirac from rfl,Measure.prod_sum_right,Measure.map_sum hM.aemeasurable]
      simp_rw [Measure.prod_dirac,Measure.map_map hM measurable_prodMk_right]
      rfl
    have hA : ∀ᵐ z∂(Q.prod (Measure.count : Measure ℤ)).map (absoluteSampler p F),∀ t,z.1.canonicalTo t := by
      rw [hSum,Measure.ae_sum_iff]
      exact hi
    exact (Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _).ae_le hA

end IGBlueprint.Lib.N22_1
