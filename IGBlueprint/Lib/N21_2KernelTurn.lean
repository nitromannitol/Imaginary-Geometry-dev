import IGBlueprint.Lib.N21_2DiskUnique
import IGBlueprint.Lib.N21_2KernelLive
import IGBlueprint.Lib.N21_2TurnGreen
import IGBlueprint.Lib.N21_2TurnMart

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint

/-- Every kernel satisfying the frozen radial-field specification is
equivariant under a common integer turn of the two starting angles. -/
theorem diskKernel_reciprocal_turn (p : Seed) (hp : p.good)
    {L : CircleWord→Measure DiskPair} (hL : DiskKernels p.q p.b p.C L)
    {w v : ℝ} (hw : w-v∈Icc 0 (2*π)) (k : ℤ) :
    (L (CircleWord.reciprocal w v p.ρ)).map (turnPair (2*π*k) (-(k:ℝ)*p.r)) =
      L (CircleWord.reciprocal (w+2*π*k) (v+2*π*k) p.ρ) := by
  let P := L (CircleWord.reciprocal w v p.ρ)
  let P' := L (CircleWord.reciprocal (w+2*π*k) (v+2*π*k) p.ρ)
  let T := turnPair (2*π*k) (-(k:ℝ)*p.r)
  let Q := P.map T
  have hw' : w+2*π*k-(v+2*π*k)∈Icc 0 (2*π) := by rwa [show w+2*π*k-(v+2*π*k)=w-v by ring]
  obtain ⟨hP,hPf,hPc,M,hM⟩ := disk_kernel_live p hp hL hw
  obtain ⟨hP',hP'f,hP'c,M',hM'⟩ := disk_kernel_live p hp hL hw'
  letI : IsProbabilityMeasure P := hP
  letI : IsProbabilityMeasure P' := hP'
  have hT : Measurable T := measurable_turnPair _ _
  letI : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance
  have hpath : Q.map Prod.fst=P'.map Prod.fst := by
    change (P.map T).map Prod.fst=P'.map Prod.fst
    rw [Measure.map_map measurable_fst hT]
    change P.map (turnRadial (2*π*k) ∘ Prod.fst)=P'.map Prod.fst
    rw [← Measure.map_map (measurable_turnRadial _) measurable_fst]
    change (P.map Prod.fst).map (turnRadial (2*π*k))=P'.map Prod.fst
    have hf : P.map Prod.fst=radial p.q (-p.μ) (CircleWord.reciprocal w v p.ρ) := hPf
    have hf' : P'.map Prod.fst=radial p.q (-p.μ) (CircleWord.reciprocal (w+2*π*k) (v+2*π*k) p.ρ) := hP'f
    rw [hf,hf',radial_reciprocal_shift p hp hw]
  have hc : ∀ᵐ r∂Q.map Prod.fst,r∈IGBlueprint.Lib.RadTransfer.Cont ∧ r.life=⊤ := by rw [hpath];exact hP'c
  let N (r : Radial) (t : ℝ≥0) := shift (M (turnRadial (-(2*π*k)) r) t) (-(k:ℝ)*p.r)
  let a := CircleWord.reciprocal (w+2*π*k) (v+2*π*k) p.ρ
  have hR (t : ℝ≥0) : Measurable (fun r : Radial=>r.record a t) := measurable_radial_record_reciprocal _ _ _ _
  have hAll (t : ℝ≥0) :
      GreenGiven Q (readSigma Q (fun x : DiskPair=>x.1.record a t)) Prod.snd
        (fun x=>N x.1 t) (fun x=>x.1.residual t) ∧
      FieldMartAt Q (fun u x=>x.1.innovation a p.q p.b u) (fun _=>(t:ℝ≥0∞))
        (fun x u=>x.1.poisson u) (a.harmonic p.q p.C) (fun x=>x.1.residual t) (fun x=>N x.1 t) := by
    have hG := greenGiven_turn (P:=P) p w v k t (M:=fun r=>M r t) (hM t).1
    have hMart := fieldMart_turn (P:=P) p hp w v k t (M:=fun r=>M r t) (hM t).1.1 (hM t).2 (hc.mono fun _ h=>h.1)
    exact ⟨hG,hMart⟩
  change Q=P'
  exact disk_joint_unique_live (P₁:=Q) (P₂:=P') (a:=a)
    (q:=p.q) (b:=p.b) (C:=p.C) hpath hc hR (M₁:=N) (M₂:=M') hAll hM'

end IGBlueprint.Lib.N21_2
