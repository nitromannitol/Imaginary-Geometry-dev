import IGBlueprint.Lib.N21_2JointRead
import IGBlueprint.Lib.N21_2RecordCompare
import IGBlueprint.Lib.N21_2ReciprocalRead

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib.N21_1Pair LQGMetric

/-- The finite-record Gaussian and field martingale clauses determine
the entire joint on an infinite-lifetime radial experiment. -/
theorem disk_joint_unique_live {P₁ P₂ : Measure DiskPair} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {a : CircleWord} {q b C : ℝ}
    (hpath : P₁.map Prod.fst=P₂.map Prod.fst)
    (hc : ∀ᵐ r∂P₁.map Prod.fst,r∈IGBlueprint.Lib.RadTransfer.Cont ∧ r.life=⊤)
    (hR : ∀ t : ℝ≥0,Measurable (fun r : Radial=>r.record a t))
    {M₁ M₂ : Radial→ℝ≥0→DiskField}
    (h₁ : ∀ t : ℝ≥0,
      GreenGiven P₁ (readSigma P₁ (fun x : DiskPair=>x.1.record a t)) Prod.snd
        (fun x=>M₁ x.1 t) (fun x=>x.1.residual t) ∧
      FieldMartAt P₁ (fun u x=>x.1.innovation a q b u) (fun _=>(t:ℝ≥0∞))
        (fun x u=>x.1.poisson u) (a.harmonic q C) (fun x=>x.1.residual t) (fun x=>M₁ x.1 t))
    (h₂ : ∀ t : ℝ≥0,
      GreenGiven P₂ (readSigma P₂ (fun x : DiskPair=>x.1.record a t)) Prod.snd
        (fun x=>M₂ x.1 t) (fun x=>x.1.residual t) ∧
      FieldMartAt P₂ (fun u x=>x.1.innovation a q b u) (fun _=>(t:ℝ≥0∞))
        (fun x u=>x.1.poisson u) (a.harmonic q C) (fun x=>x.1.residual t) (fun x=>M₂ x.1 t)) :
    P₁=P₂ := by
  apply jointRead_eq_of_record
  · intro t
    let m₁ (r : Radial) := M₁ r t
    let m₂ (r : Radial) := M₂ r t
    let R (r : Radial) := r.record a t
    let A (r : Radial) := r.residual t
    obtain ⟨Q,hQ,hQ₁,hQ₂,hEq⟩ := exists_common_disk_mean (a:=a) (q:=q) (b:=b) (C:=C) (t:=t) (M₁:=m₁) (M₂:=m₂)
      hpath (hc.mono fun _ h=>h.1) (h₁ t).1.1 (h₂ t).1.1 (h₁ t).2 (h₂ t).2
    letI := hQ
    have h := disk_record_joint_eq (P₁:=P₁) (P₂:=P₂) (Q:=Q) (R:=R) (A:=A) (M₁:=m₁) (M₂:=m₂) hQ₁ hQ₂ (hR t) hEq (h₁ t).1 (h₂ t).1
    let G (x : IGBlueprint.Lib.RMk.Rec × DiskField) := (x.1.2.1,x.2)
    have hm : Measurable G := measurable_fst.snd.fst.prodMk measurable_snd
    have h' := congrArg (fun μ : Measure (IGBlueprint.Lib.RMk.Rec × DiskField)=>μ.map G) h
    have hmR : Measurable (fun x : DiskPair=>(R x.1,x.2)) := ((hR t).comp measurable_fst).prodMk measurable_snd
    rw [Measure.map_map hm hmR,Measure.map_map hm hmR] at h'
    exact h'
  · exact ae_of_ae_map measurable_fst.aemeasurable hc
  · exact ae_of_ae_map measurable_fst.aemeasurable (hpath ▸ hc)

end IGBlueprint.Lib.N21_2
