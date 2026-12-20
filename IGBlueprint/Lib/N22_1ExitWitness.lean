import IGBlueprint.Lib.N22_1EntranceSampler
import IGBlueprint.Lib.N22_1ExitRead
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_2 LQGMetric

/-- The reference ray for the proper compact-exit transfer is the
normalized entrance sample. Integer lifts preserve the exit geometry,
and an absolutely continuous finite weight followed by any Markov
exterior resampling preserves the domination of the reference ray. -/
theorem exit_witness_of_resample (p : Seed) {U V : Window}
    {Q : Measure EntranceSample} [IsProbabilityMeasure Q]
    (hQ : Q.map (fun x=>(entranceJoin p x).1)=p.rayLaw)
    {P : Measure (EntranceSample×ℤ)} [IsProbabilityMeasure P]
    (hP : P≪Q.prod (Measure.count : Measure ℤ))
    (κ : Kernel (EntranceSample×ℤ) (Fld U)) [IsMarkovKernel κ] :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (_ : Nonempty Ω)
      (R : Measure Ω) (_ : IsProbabilityMeasure R) (Φ : Ω→ExitPair U) (g : Ω→PlaneRay),
      AEMeasurable Φ R ∧ AEMeasurable g R ∧
      ((P ⊗ₘ κ).map (fun x=>((liftRay (entranceJoin p x.1.1).1 x.1.2).exitRay V,x.2))) ≪ R.map Φ ∧
      R.map g≪p.rayLaw ∧
      ∀ᵐ ω∂R,(Φ ω).1∈N20_0.planeCont ∧ (Φ ω).1.η=((g ω).exitRay V).η := by
  letI : StandardBorelSpace (PlaneCode×DiskField) := StandardBorelSpace.prod
  letI : ∀ n : ℕ,MeasurableSpace (PlaneCode×DiskField) := fun _=>inferInstance
  letI : ∀ n : ℕ,StandardBorelSpace (PlaneCode×DiskField) := fun _=>inferInstance
  letI : StandardBorelSpace EntranceSequence := @StandardBorelSpace.pi_countable ℕ inferInstance (fun _=>PlaneCode×DiskField) (fun _=>inferInstance) (fun _=>StandardBorelSpace.prod)
  letI : Nonempty EntranceSequence := ⟨fun _=>(default,0)⟩
  letI : StandardBorelSpace EntranceSample := StandardBorelSpace.prod
  let Ω := (EntranceSample×ℤ)×Fld U
  letI : StandardBorelSpace (EntranceSample×ℤ) := StandardBorelSpace.prod
  letI : StandardBorelSpace Ω := StandardBorelSpace.prod
  let R := P ⊗ₘ κ
  let g (x : Ω) := (entranceJoin p x.1.1).1
  let e (x : Ω) := liftRay (g x) x.1.2
  let Φ (x : Ω) : ExitPair U := ((e x).exitRay V,x.2)
  have hg : Measurable g := measurable_fst.comp ((measurable_entranceJoin p).comp measurable_fst.fst)
  have hc (x : Ω) : g x∈N20_0.planeCont := decodePlane_cont (x.1.1.1 0).1
  have he : Measurable e := measurable_liftRay hg hc measurable_fst.snd
  have hec (x : Ω) : e x∈N20_0.planeCont := liftRay_cont (hc x) x.1.2
  have hΦ : AEMeasurable Φ R := (aemeasurable_exitRay he (ae_of_all R hec) V).prodMk measurable_snd.aemeasurable
  have hR : IsProbabilityMeasure R := inferInstance
  refine ⟨Ω,inferInstance,inferInstance,inferInstance,R,hR,Φ,g,hΦ,hg.aemeasurable,Measure.AbsolutelyContinuous.rfl,?_,?_⟩
  · have h : R.map Prod.fst=P := Measure.fst_compProd P κ
    have h2 : (P.map (Prod.fst : EntranceSample×ℤ→EntranceSample))≪Q := by
      have hh := hP.map measurable_fst
      rw [Measure.map_fst_prod] at hh
      exact hh.trans (Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _)
    have hG : Measurable (fun x : EntranceSample=>(entranceJoin p x).1) := measurable_fst.comp (measurable_entranceJoin p)
    change R.map ((fun x : EntranceSample=>(entranceJoin p x).1) ∘ (Prod.fst : EntranceSample×ℤ→EntranceSample) ∘ (Prod.fst : Ω→EntranceSample×ℤ))≪p.rayLaw
    change R.map ((fun x : EntranceSample=>(entranceJoin p x).1) ∘ Prod.fst ∘ (Prod.fst : Ω→EntranceSample×ℤ))≪p.rayLaw
    change R.map (((fun x : EntranceSample=>(entranceJoin p x).1) ∘ (Prod.fst : EntranceSample×ℤ→EntranceSample)) ∘ (Prod.fst : Ω→EntranceSample×ℤ))≪p.rayLaw
    rw [←Measure.map_map (hG.comp measurable_fst) measurable_fst,h,←Measure.map_map hG measurable_fst,←hQ]
    exact h2.map hG
  · refine ae_of_all _ fun x=>?_
    constructor
    · change (e x).absolute ((e x).exitTime V)∈N20_0.planeCont
      exact ⟨⟨(hec x).1.1.comp (continuous_const.min continuous_id),(hec x).1.2.comp (continuous_const.min continuous_id)⟩,(hec x).2.comp (continuous_const.min continuous_id)⟩
    · rfl

end IGBlueprint.Lib.N22_1
