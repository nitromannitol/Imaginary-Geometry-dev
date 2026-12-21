import IGBlueprint.Lib.N28_2ProperEntranceCarrier
import IGBlueprint.Lib.N22_1AeMapContinuousSigma

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal
open LQGMetric

namespace IGBlueprint.Lib.N28_2
open IGBlueprint IGBlueprint.Lib N22_1 N21_2 N20_0

/-- The exact entrance sampler for an absolute compact exit provides
full generated extensions of its stopped rays on one conull carrier.
The continuous ray marginal descends even if its intensity is infinite. -/
theorem absolute_exit_source_geometry {p : Seed} (hp : p.good) {U V : Window} (hV : exitWindow V U)
    {Q : Measure EntranceSample} [IsProbabilityMeasure Q] {F : EntranceSample→PlaneField}
    (hF : Measurable F) (hJoin : Q.map (entranceJoin p)=entrance p) :
    let T := ENNReal.ofReal p.r • (Q.prod (Measure.count : Measure ℤ))
    let I := absoluteSampler p F
    let L := fun y=>((I y).1.exitRay V,(I y).2)
    let S := T.map L
    AbsoluteExitLaw p V S →
      (∀ᵐ e∂S.map Prod.fst,e∈planeCont ∧ e.stoppedAt V) ∧
      (∀ᵐ y∂S,∃ g : PlaneRay,g.generated ∧ y.1=g.absolute (y.1.exitTime V)) := by
  intro T I L S hS
  letI := hS.1
  have hI := measurable_absoluteSampler p hF
  have hc : ∀ᵐ y∂T,(I y).1∈planeCont := ae_of_all _ fun y=>liftRay_cont (decodePlane_cont (y.1.1 0).1) y.2
  have hL : AEMeasurable L T := (aemeasurable_exitRay (measurable_fst.comp hI) hc V).prodMk
    (measurable_snd.comp hI).aemeasurable
  have hcL : ∀ᵐ y∂T,(L y).1∈planeCont := hc.mono fun y hy=>
    ⟨⟨hy.1.1.comp (continuous_const.min continuous_id),hy.1.2.comp (continuous_const.min continuous_id)⟩,
      hy.2.comp (continuous_const.min continuous_id)⟩
  have hGenQ : ∀ᵐ y∂Q,(entranceJoin p y).1.generated := by
    apply ae_of_ae_map (measurable_entranceJoin p).aemeasurable
    rw [hJoin]
    exact ae_of_ae_map measurable_fst.aemeasurable ((N24_5.map_fst_entrance hp).symm ▸
      (N24_5.planeLaw_rayLaw hp).2.1.mono fun _ h=>h.1)
  have hGen : ∀ᵐ y∂T,(I y).1.generated := by
    apply Measure.smul_absolutelyContinuous.ae_le
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hGenQ] with y hy
    exact fun t=>liftRay_geometric (hy t) y.2
  have hStop : ∀ᵐ y∂T,(L y).1.stoppedAt V ∧ (I y).1.exitTime V=(L y).1.exitTime V := by
    filter_upwards [hGen,hc] with y hg hcy
    have hhit := generated_has_exit hg hV.1 (hV.2.2.1.isBounded.subset subset_closure)
    obtain ⟨ht,hs⟩ := exitRay_stopped_of_hit hV.1 hcy.1.2 (hg 0).1 hhit
    exact ⟨hs,ht.symm⟩
  letI : StandardBorelSpace (PlaneCode×DiskField) := StandardBorelSpace.prod
  letI : ∀ n : ℕ,MeasurableSpace (PlaneCode×DiskField) := fun _=>inferInstance
  letI : ∀ n : ℕ,StandardBorelSpace (PlaneCode×DiskField) := fun _=>inferInstance
  letI : StandardBorelSpace EntranceSequence := @StandardBorelSpace.pi_countable ℕ inferInstance
    (fun _=>PlaneCode×DiskField) (fun _=>inferInstance) (fun _=>StandardBorelSpace.prod)
  letI : Nonempty EntranceSequence := ⟨fun _=>(default,0)⟩
  letI : StandardBorelSpace EntranceSample := StandardBorelSpace.prod
  letI : StandardBorelSpace (EntranceSample×ℤ) := StandardBorelSpace.prod
  haveI : SigmaFinite T := by
    rw [←ENNReal.coe_toNNReal (ENNReal.ofReal_ne_top (r:=p.r))]
    infer_instance
  constructor
  · have hR := ae_map_continuous_ray_sigmaFinite (measurable_fst.comp_aemeasurable hL) hcL
      (hcL.and (hStop.mono fun _ h=>h.1))
    rw [←AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hL] at hR
    exact hR
  · apply ae_map_continuous_pair_sigmaFinite hL hcL
    filter_upwards [hGen,hStop] with y hg hs
    refine ⟨(I y).1,hg,?_⟩
    change ((I y).1.exitRay V)=((I y).1).absolute (((I y).1.exitRay V).exitTime V)
    rw [←hs.2]
    rfl

end IGBlueprint.Lib.N28_2
