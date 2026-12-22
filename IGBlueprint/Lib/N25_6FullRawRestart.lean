import IGBlueprint.Lib.N25_6ProperInteriorCore
import IGBlueprint.Lib.N25_6AbsoluteRawLaw

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N21_2 N22_1

/-- The one actual entrance source supplies the full stopped raw
kernel and the original sigma-finite marked observation exhaustion. -/
theorem full_raw_restart_of_entrance (p : Seed) (hp : p.good)
    {Q : Measure EntranceSample} [IsProbabilityMeasure Q]
    {F : EntranceSample→PlaneField} (hF : Measurable F)
    (hQ : Q.map (fun x=>(entranceJoin p x).1)=p.rayLaw)
    {L : CircleWord→Measure DiskPair} (hL : DiskKernels p.q p.b p.C L)
    (hData : ∀ τ : PlaneRay→ℝ,RecordStop p.rayLaw PlaneRay.past τ →
      let e := fun x : EntranceSample=>(entranceJoin p x).1
      let t := τ∘e
      Given Q (fun x=>(e x).record p.ρ (t x))
        (fun x=>((e x).inward (t x),rawDiskField p (e x) (t x)
          (shift (F x) (-((e x).index (t x):ℝ)*p.r))))
        (fun z=>(L z.2.2).map (fun x : DiskPair=>(x.1,restrictField punctured x.2))))
    (hGeom : ∀ᵐ x∂(ENNReal.ofReal p.r • (Q.prod (Measure.count : Measure ℤ)).map
      (absoluteSampler p F)),∀ t,x.1.canonicalTo t) :
    FullRawRestart p (ENNReal.ofReal p.r • (Q.prod (Measure.count : Measure ℤ)).map (absoluteSampler p F)) L := by
  let I := (Q.prod (Measure.count : Measure ℤ)).map (absoluteSampler p F)
  let J := ENNReal.ofReal p.r • I
  have hpos : ENNReal.ofReal p.r≠0 := ENNReal.ofReal_ne_zero_iff.2 (seed_r_pos hp)
  have hIJ : I≪J := by
    intro A hA
    change ENNReal.ofReal p.r*I A=0 at hA
    exact (mul_eq_zero.1 hA).resolve_left hpos
  obtain ⟨K,hK,hKL,hRaw⟩ := exists_raw_cut_kernel p hp hQ F hL hData
  letI := hK
  intro τ hτ
  have hτ' := recordStop_mono_ac (hIJ.map measurable_fst) hτ
  have hFin := sigmaFinite_markedObservation p hF hτ'.1
  obtain ⟨hGiven,hCond⟩ := absolute_raw_law_at p hp hF hQ hL K hKL hRaw hGeom hτ
  have hFin' : SigmaFinite (J.map (markedObservation τ)) := by
    rw [show J=ENNReal.ofReal p.r • I from rfl,Measure.map_smul _ (hGiven.1.mono_ac hIJ)]
    letI : SigmaFinite (I.map (markedObservation τ)) := hFin
    refine ⟨⟨{ set := spanningSets (I.map (markedObservation τ)), set_mem := fun _ => trivial, finite := fun i => ?_, spanning := iUnion_spanningSets _ }⟩⟩
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_spanningSets_lt_top _ i)
  exact ⟨hFin',rawMarkedKernel p K,inferInstance,hGiven,hCond⟩

end IGBlueprint.Lib.N25_6
