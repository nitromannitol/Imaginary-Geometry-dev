import IGBlueprint.Lib.N21_2GreenTransport
import IGBlueprint.Lib.N21_2TurnRead

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib.N21_3

/-- A whole angular turn shifts both conditional fields by the same
single height period and transports their stopped radial records. -/
theorem greenGiven_turn {P : Measure DiskPair} [IsProbabilityMeasure P]
    (p : Seed) (w v : ℝ) (k : ℤ) (t : ℝ≥0) {M : Radial→DiskField}
    (hG : GreenGiven P (readSigma P (fun x : DiskPair=>x.1.record (CircleWord.reciprocal w v p.ρ) t))
      Prod.snd (M ∘ Prod.fst) (fun x=>x.1.residual t)) :
    let T := turnPair (2*π*k) (-(k:ℝ)*p.r)
    let Q := P.map T
    let a := CircleWord.reciprocal (w+2*π*k) (v+2*π*k) p.ρ
    let N (r : Radial) := shift (M (turnRadial (-(2*π*k)) r)) (-(k:ℝ)*p.r)
    GreenGiven Q (readSigma Q (fun x : DiskPair=>x.1.record a t)) Prod.snd
      (N ∘ Prod.fst) (fun x=>x.1.residual t) := by
  intro T Q a N
  let S := turnPair (-(2*π*k)) (-(-(k:ℝ)*p.r))
  have hT : Measurable T := measurable_turnPair _ _
  have hS : Measurable S := measurable_turnPair _ _
  have hST (x : DiskPair) : S (T x)=x := turnPair_inverse _ _ x
  have hTS (x : DiskPair) : T (S x)=x := by simpa only [T,S,neg_neg] using turnPair_inverse (-(2*π*k)) (-(-(k:ℝ)*p.r)) x
  have hQ : Q.map S=P := by
    change (P.map T).map S=P
    rw [Measure.map_map hS hT,show S ∘ T=id from funext hST,Measure.map_id]
  letI : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance
  have hMP : MeasurePreserving S Q P := ⟨hS,hQ⟩
  have hMQ : MeasurePreserving T P Q := ⟨hT,rfl⟩
  let R (x : DiskPair) := x.1.past t
  have hTm : Measurable[readSigma P R,readSigma Q R] T :=
    readSigma_transport hMQ R R (turnPast (2*π*k)) (measurable_turnPast _) (ae_of_all _ fun x=>turnRadial_past _ _ _)
  have hSm : Measurable[readSigma Q R,readSigma P R] S :=
    readSigma_transport hMP R R (turnPast (-(2*π*k))) (measurable_turnPast _) (ae_of_all _ fun x=>turnRadial_past _ _ _)
  have hG' : GreenGiven P (readSigma P R) Prod.snd (M ∘ Prod.fst) (fun x=>x.1.residual t) := by
    rw [← reciprocal_record_past_sigma p P w v t]
    exact hG
  have hh (y : DiskPair) : y.2=shift (S y).2 (-(k:ℝ)*p.r) := (congrArg Prod.snd (hTS y)).symm
  have hA : (fun x : DiskPair=>x.1.residual t) ∘ S = (fun x : DiskPair=>x.1.residual t) := by
    funext y
    calc (S y).1.residual t=(T (S y)).1.residual t := (turnRadial_residual (S y).1 k t).symm
      _=y.1.residual t := congrArg (fun x : DiskPair=>x.1.residual t) (hTS y)
  have h := greenGiven_transport_shift (m:=readSigma P R) (n:=readSigma Q R)
    (readSigma_le P R) (readSigma_le Q R) hMQ hMP hTm hSm (ae_of_all _ hST)
    (-(k:ℝ)*p.r) measurable_snd hh hG'
  rw [hA] at h
  rw [reciprocal_record_past_sigma p Q (w+2*π*k) (v+2*π*k) t]
  exact h

end IGBlueprint.Lib.N21_2
