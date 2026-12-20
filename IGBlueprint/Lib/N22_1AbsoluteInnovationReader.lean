import IGBlueprint.Lib.N22_1DecodedFiberRead
import IGBlueprint.Lib.N22_1CPathCode
import IGBlueprint.Lib.N22_1TruncatedInnovationUnique
import IGBlueprint.Lib.N22_1CanonicalMarkedClock
import IGBlueprint.Lib.N22_1CompletedCenterRead
import LQGMetric.Field.StandardBorelRange

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 OneRad QuantumZipper.RS
open InteractingSLE.Sec2.Assembly (PCode)

/-- A scalar Borel reader of the marked record at a finite horizon
is itself a Borel function of the initial continuous ray code and
the truncated completed Brownian innovation. -/
theorem absolute_innovation_reader {p : Seed} (hp : p.good) {V : Window} {s : ℝ}
    {P : Measure ((PlaneRay×PlaneField)×(CPath×CPath))} [IsProbabilityMeasure P]
    (hGood : ∀ᵐ z∂P,z.1.1∈planeCont ∧ z.1.1.stoppedAt V ∧ z.1.1.admissibleTo (z.1.1.exitTime V) ∧
      (p.ρ=0→z.1.1.passiveTo (z.1.1.exitTime V)) ∧ s≤z.1.1.exitTime V)
    {C X : ℝ→((PlaneRay×PlaneField)×(CPath×CPath))→ℝ}
    (hInit : ∀ᵐ z∂P,C s z=centerValue z.1.1 p s)
    (hPre : ∀ᵐ z∂P,∀ t : ℝ,t≤z.1.1.exitTime V→
      extendedDriver p (fun u=>C u z) (fun u=>X u z) t=z.1.1.U t ∧ (p.ρ≠0→X t z=z.1.1.X t))
    (hGap : ∀ᵐ z∂P,p.ρ≠0→GoodGap p.q p.ρ p.μ (z.1.1.X s)
      (fun u=>C (s+u) z-C s z) (fun u=>X (s+u) z))
    {B : ℝ≥0→((PlaneRay×PlaneField)×(CPath×CPath))→ℝ}
    (hBm : ∀ u,Measurable (B u)) (hBc : ∀ z,Continuous (B · z))
    (hB : ∀ᵐ z∂P,∀ u : ℝ≥0,B u z-B 0 z=C (s+u) z-C s z)
    (H : ℝ≥0) (D : MarkedHistory→ℝ) (hD : Measurable D) :
    let A (z : (PlaneRay×PlaneField)×(CPath×CPath)) :=
      encodePlane (canonicalMarkedClock V s 0 z.1.1).2
    let W (u : ℝ≥0) (z : (PlaneRay×PlaneField)×(CPath×CPath)) := B (min (0+u) H) z-B 0 z
    let hW (z : (PlaneRay×PlaneField)×(CPath×CPath)) : Continuous (W · z) :=
      ((hBc z).comp ((continuous_const.add continuous_id).min continuous_const)).sub continuous_const
    ∃ f : PlaneCode×CPath→ℝ,Measurable f ∧
      (fun z=>D (canonicalMarkedClock V s H z.1.1))=ᵐ[P] fun z=>f (A z,toCPath W hW z) := by
  intro A W hW
  let E (z : (PlaneRay×PlaneField)×(CPath×CPath)) :=
    ((encodePlane z.1.1,z.1.2),(codeCPath z.2.1,codeCPath z.2.2))
  let d (z : (PlaneCode×PlaneField)×(PCode×PCode)) : (PlaneRay×PlaneField)×(CPath×CPath) :=
    ((decodePlane z.1.1,z.1.2),(decodeCPath z.2.1,decodeCPath z.2.2))
  have hE : Measurable E :=
    ((measurable_encodePlane.comp measurable_fst.fst).prodMk measurable_fst.snd).prodMk
      ((measurable_codeCPath.comp measurable_snd.fst).prodMk (measurable_codeCPath.comp measurable_snd.snd))
  have hd : Measurable d :=
    ((measurable_decodePlane.comp measurable_fst.fst).prodMk measurable_fst.snd).prodMk
      ((measurable_decodeCPath.comp measurable_snd.fst).prodMk (measurable_decodeCPath.comp measurable_snd.snd))
  let Q := P.map E
  haveI : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hE.aemeasurable).2 inferInstance
  have hLaw : Q.map d=P := by
    rw [show Q=P.map E from rfl,Measure.map_map hd hE]
    conv_rhs => rw [←Measure.map_id (μ:=P)]
    apply Measure.map_congr
    filter_upwards [hGood] with z hz
    exact Prod.ext (Prod.ext (decodePlane_encode hz.1) rfl)
      (Prod.ext (decodeCPath_codeCPath _) (decodeCPath_codeCPath _))
  have hAm : Measurable A := measurable_encodePlane.comp (measurable_snd.comp
    ((measurable_canonicalMarkedClock V s 0).comp measurable_fst.fst))
  have hWm : Measurable (toCPath W hW) := measurable_toCPath (fun u=>(hBm _).sub (hBm _)) hW
  have hDm : Measurable (fun z : (PlaneRay×PlaneField)×(CPath×CPath)=>D (canonicalMarkedClock V s H z.1.1)) :=
    hD.comp ((measurable_canonicalMarkedClock V s H).comp measurable_fst.fst)
  let S := {z | (z.1.1∈planeCont ∧ z.1.1.stoppedAt V ∧ z.1.1.admissibleTo (z.1.1.exitTime V) ∧
      (p.ρ=0→z.1.1.passiveTo (z.1.1.exitTime V)) ∧ s≤z.1.1.exitTime V) ∧
      C s z=centerValue z.1.1 p s ∧
      (∀ t : ℝ,t≤z.1.1.exitTime V→
        extendedDriver p (fun u=>C u z) (fun u=>X u z) t=z.1.1.U t ∧ (p.ρ≠0→X t z=z.1.1.X t)) ∧
      (p.ρ≠0→GoodGap p.q p.ρ p.μ (z.1.1.X s) (fun u=>C (s+u) z-C s z) (fun u=>X (s+u) z)) ∧
      ∀ u : ℝ≥0,B u z-B 0 z=C (s+u) z-C s z}
  have hS : ∀ᵐ z∂P,z∈S := by
    filter_upwards [hGood,hInit,hPre,hGap,hB] with z h1 h2 h3 h4 h5
    exact ⟨h1,h2,h3,h4,h5⟩
  obtain ⟨_,f,hf,hRead⟩ := recovers_of_decoded_conull_fiber_unique hd hLaw
    (hAm.prodMk (measurable_codeCPath.comp hWm)) hDm hS (fun a ha b hb hSame=>by
      have hCode := congrArg Prod.fst hSame
      have hNoiseCode := congrArg Prod.snd hSame
      have hNoise : toCPath W hW a=toCPath W hW b := by
        have hh := congrArg decodeCPath hNoiseCode
        change decodeCPath (codeCPath (toCPath W hW a))=decodeCPath (codeCPath (toCPath W hW b)) at hh
        simpa only [decodeCPath_codeCPath] using hh
      rcases ha with ⟨ha,haI,haP,haG,haB⟩
      rcases hb with ⟨hb,hbI,hbP,hbG,hbB⟩
      have hInitA : A a=encodePlane (a.1.1.absolute s) := by
        simp [A,canonicalMarkedClock_eq V s 0 ha.1,min_eq_left ha.2.2.2.2]
      have hInitB : A b=encodePlane (b.1.1.absolute s) := by
        simp [A,canonicalMarkedClock_eq V s 0 hb.1,min_eq_left hb.2.2.2.2]
      rw [hInitA,hInitB] at hCode
      have hAC : a.1.1.absolute s∈planeCont :=
        ⟨⟨ha.1.1.1.comp (continuous_const.min continuous_id),ha.1.1.2.comp (continuous_const.min continuous_id)⟩,
          ha.1.2.comp (continuous_const.min continuous_id)⟩
      have hBC : b.1.1.absolute s∈planeCont :=
        ⟨⟨hb.1.1.1.comp (continuous_const.min continuous_id),hb.1.1.2.comp (continuous_const.min continuous_id)⟩,
          hb.1.2.comp (continuous_const.min continuous_id)⟩
      have hInitEq : a.1.1.absolute s=b.1.1.absolute s := by
        have h := congrArg decodePlane hCode
        simpa only [decodePlane_encode hAC,decodePlane_encode hBC] using h
      have hNoiseEq (u : ℝ≥0) (hu : u≤H) : C (s+u) a-C s a=C (s+u) b-C s b := by
        have h := congrArg (fun w : CPath=>w.1 u) hNoise
        change W u a=W u b at h
        simpa only [W,zero_add,min_eq_left hu,haB u,hbB u] using h
      have h := truncated_innovation_unique hp ha.2.2.2.2 hb.2.2.2.2 H
        ha.2.1 hb.2.1 ha.2.2.1.1 hb.2.2.1.1 ha.1 hb.1
        ha.2.2.2.1 hb.2.2.2.1 hInitEq haI hbI hNoiseEq haP hbP haG hbG
      rw [canonicalMarkedClock_eq V s H ha.1,canonicalMarkedClock_eq V s H hb.1,h])
  refine ⟨fun z=>f (z.1,codeCPath z.2),hf.comp (measurable_fst.prodMk (measurable_codeCPath.comp measurable_snd)),?_⟩
  filter_upwards [hRead] with z hz
  exact hz.symm

end IGBlueprint.Lib.N22_1
