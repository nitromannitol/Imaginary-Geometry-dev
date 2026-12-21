import IGBlueprint.Lib.N21_1PairConditionalRestart
import IGBlueprint.Lib.N21_3Third
import IGBlueprint.Lib.N25_6AbsoluteRawStopped
import IGBlueprint.Lib.N22_1LiftGeometry

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N22_1 LQGMetric

/-- One global raw kernel is obtained from the original disk word
kernel. Every actual normalized stopped record has an ordered word,
so the measurable extension has exactly the required disk law there. -/
theorem exists_raw_cut_kernel (p : Seed) (hp : p.good)
    {Q : Measure N21_2.EntranceSample} [IsProbabilityMeasure Q]
    (hQ : Q.map (fun x=>(entranceJoin p x).1)=p.rayLaw)
    (F : N21_2.EntranceSample→PlaneField)
    {L : CircleWord→Measure DiskPair} (hL : DiskKernels p.q p.b p.C L)
    (hData : ∀ τ : PlaneRay→ℝ,RecordStop p.rayLaw PlaneRay.past τ →
      let e := fun x : N21_2.EntranceSample=>(entranceJoin p x).1
      let t := τ∘e
      Given Q (fun x=>(e x).record p.ρ (t x))
        (fun x=>((e x).inward (t x),rawDiskField p (e x) (t x)
          (shift (F x) (-((e x).index (t x):ℝ)*p.r))))
        (fun z=>(L z.2.2).map (fun x : DiskPair=>(x.1,restrictField punctured x.2)))) :
    ∃ K : Kernel CutRec RawDiskPair,∃ _ : IsMarkovKernel K,
      (∀ c,c.2.2.ordered→K c=(L c.2.2).map (fun x : DiskPair=>(x.1,restrictField punctured x.2))) ∧
      ∀ τ : PlaneRay→ℝ,RecordStop p.rayLaw PlaneRay.past τ →
        let e := fun x : N21_2.EntranceSample=>(entranceJoin p x).1
        let t := τ∘e
        Given Q (fun x=>(e x).record p.ρ (t x))
          (fun x=>((e x).inward (t x),rawDiskField p (e x) (t x)
            (shift (F x) (-((e x).index (t x):ℝ)*p.r)))) K := by
  obtain ⟨K,hK,hKL⟩ := exists_diskKernel_markov p hL
  letI := hK
  let R (x : DiskPair) : RawDiskPair := (x.1,restrictField punctured x.2)
  have hsub : punctured≤dWin := by
    change points punctured⊆points dWin
    rw [points_punctured_disk,N21_1Pair.points_diskWin]
    exact fun _ hz=>hz.1
  have hR : Measurable R := measurable_fst.prodMk
    ((N2_3R.measurable_restrictField hsub).comp measurable_snd)
  let KR : Kernel CutRec RawDiskPair := (K.comap (fun z : CutRec=>z.2.2) measurable_snd.snd).map R
  letI : IsMarkovKernel KR := Kernel.IsMarkovKernel.map _ hR
  have hKR (c : CutRec) (hc : c.2.2.ordered) : KR c=(L c.2.2).map R := by
    rw [Kernel.map_apply _ hR,Kernel.comap_apply,hKL _ hc]
  refine ⟨KR,inferInstance,hKR,?_⟩
  intro τ hτ
  have h := hData τ hτ
  let H := fun x : N21_2.EntranceSample=>(entranceJoin p x).1.record p.ρ (τ (entranceJoin p x).1)
  have hGen : ∀ᵐ x∂Q,(entranceJoin p x).1.generated :=
    ae_of_ae_map (measurable_fst.comp (measurable_entranceJoin p)).aemeasurable
      (hQ.symm ▸ (N21_3.rayLaw_planeLaw p hp).2.1.mono fun _ h=>h.1)
  have hOrd : ∀ᵐ z∂Q.map H,z.2.2.ordered := by
    apply (ae_map_iff h.1 (measurable_snd.snd measurableSet_circleOrdered)).2
    filter_upwards [hGen] with x hx
    exact initial_ordered ((hx _).2.2.2 _ le_rfl).1 p.ρ
  apply N20_0.given_kernel_congr h
  filter_upwards [hOrd] with z hz
  exact (hKR z hz).symm

/-- For the absolute experiment the full stopped raw law is exactly
the punctured restriction of the disk kernel at the lifted word.
The scalar intensity factor does not alter the conditional law. -/
theorem absolute_raw_law_at (p : Seed) (hp : p.good)
    {Q : Measure N21_2.EntranceSample} [IsProbabilityMeasure Q]
    {F : N21_2.EntranceSample→PlaneField} (hF : Measurable F)
    (hQ : Q.map (fun x=>(entranceJoin p x).1)=p.rayLaw)
    {L : CircleWord→Measure DiskPair} (hL : DiskKernels p.q p.b p.C L)
    (K : Kernel CutRec RawDiskPair) [IsMarkovKernel K]
    (hK : ∀ c,c.2.2.ordered→K c=(L c.2.2).map (fun x : DiskPair=>(x.1,restrictField punctured x.2)))
    (hData : ∀ τ : PlaneRay→ℝ,RecordStop p.rayLaw PlaneRay.past τ →
      let e := fun x : N21_2.EntranceSample=>(entranceJoin p x).1
      let t := τ∘e
      Given Q (fun x=>(e x).record p.ρ (t x))
        (fun x=>((e x).inward (t x),rawDiskField p (e x) (t x)
          (shift (F x) (-((e x).index (t x):ℝ)*p.r)))) K)
    (hGeom : ∀ᵐ x∂(ENNReal.ofReal p.r • (Q.prod (Measure.count : Measure ℤ)).map
      (absoluteSampler p F)),∀ t,x.1.canonicalTo t)
    {τ : PlaneRay→ℝ}
    (hτ : RecordStop ((ENNReal.ofReal p.r • (Q.prod (Measure.count : Measure ℤ)).map
      (absoluteSampler p F)).map Prod.fst) PlaneRay.absolute τ) :
    let J := ENNReal.ofReal p.r • (Q.prod (Measure.count : Measure ℤ)).map (absoluteSampler p F)
    Given J (markedObservation τ) (fun x=>absoluteDiskRead p (τ x.1) x) (rawMarkedKernel p K) ∧
      ∀ᵐ x∂J,rawMarkedKernel p K (markedObservation τ x)=
        (L (x.1.lifted p.ρ (τ x.1))).map (fun y : DiskPair=>(y.1,restrictField punctured y.2)) := by
  intro J
  let I := (Q.prod (Measure.count : Measure ℤ)).map (absoluteSampler p F)
  have hpos : ENNReal.ofReal p.r≠0 := ENNReal.ofReal_ne_zero_iff.2 (seed_r_pos hp)
  have hIJ : I≪J := by
    intro A hA
    change ENNReal.ofReal p.r*I A=0 at hA
    exact (mul_eq_zero.1 hA).resolve_left hpos
  have hτ' := recordStop_mono_ac (hIJ.map measurable_fst) hτ
  have hGiven := absolute_raw_stopped_given p hp hF hQ K hData hτ'
  refine ⟨N21_1Pair.given_smul hGiven _,?_⟩
  have hCont : ∀ᵐ x∂J,x.1∈planeCont :=
    Measure.smul_absolutelyContinuous.ae_le (absolute_sampler_cont p hF)
  filter_upwards [hGeom,hCont] with x hg hc
  let z := markedObservation τ x
  have hz : z.2∈planeCont := ⟨⟨hc.1.1.comp (continuous_const.min continuous_id),
    hc.1.2.comp (continuous_const.min continuous_id)⟩,hc.2.comp (continuous_const.min continuous_id)⟩
  have hX : z.2.X z.1∈Icc 0 fullTurn := by
    change (x.1.absolute (τ x.1)).X (τ x.1)∈Icc 0 fullTurn
    simpa [PlaneRay.absolute] using ((hg (τ x.1)).1.2.2.2 (τ x.1) le_rfl).1
  have hread : (quotientHistory p z).2.2=z.2.initial p.ρ z.1 := by
    simp [quotientHistory,planeContinuous,hz,PlaneRay.record]
  have hword : z.2.lifted p.ρ z.1=x.1.lifted p.ρ (τ x.1) := by
    simp [z,markedObservation,PlaneRay.lifted,PlaneRay.absolute,PlaneRay.V]
  rw [←hword]
  apply rawMarkedKernel_lifted hp hL K z hz hX
  rw [hK _ (hread.symm ▸ initial_ordered hX p.ρ),hread]

end IGBlueprint.Lib.N25_6
