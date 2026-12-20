import IGBlueprint.Lib.N21_2ReciprocalRead
import IGBlueprint.S21Radial

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib.N21_1Pair

/-- A reciprocal-word disk kernel lives forever and the deterministic
stopped laws therefore hold on its whole measure. -/
theorem disk_kernel_live (p : Seed) (hp : p.good)
    {L : CircleWord→Measure DiskPair} (hL : DiskKernels p.q p.b p.C L)
    {w v : ℝ} (hw : w-v∈Icc 0 (2*π)) :
    let a := CircleWord.reciprocal w v p.ρ
    let P := L a
    IsProbabilityMeasure P ∧ P.map Prod.fst=radial p.q (-p.μ) a ∧
    (∀ᵐ r∂P.map Prod.fst,r∈IGBlueprint.Lib.RadTransfer.Cont ∧ r.life=⊤) ∧
    ∃ M : Radial→ℝ≥0→DiskField,
      ∀ t : ℝ≥0,
        GreenGiven P (readSigma P (fun x : DiskPair=>x.1.record a t)) Prod.snd (fun x=>M x.1 t) (fun x=>x.1.residual t) ∧
        FieldMartAt P (fun u x=>x.1.innovation a p.q p.b u) (fun _=>(t:ℝ≥0∞))
          (fun x u=>x.1.poisson u) (a.harmonic p.q p.C) (fun x=>x.1.residual t) (fun x=>M x.1 t) := by
  intro a P
  have ha : a.ordered := reciprocal_ordered hw
  have hP : IsProbabilityMeasure P := hL.1.2 a ha
  have h := hL.2 a ha
  have hf : P.map Prod.fst=radial p.q (-p.μ) a := by rw [IGBlueprint.Lib.N21_3.neg_seed_μ];exact h.1.1
  have hc : ∀ᵐ r∂P.map Prod.fst,r∈IGBlueprint.Lib.RadTransfer.Cont ∧ r.life=⊤ := by rw [hf]; exact ae_reciprocal_cont_live p hp hw
  obtain ⟨M,hSealed,hStop⟩ := h.2.2
  refine ⟨hP,hf,hc,M,fun t=>?_⟩
  have hT := hStop (fun _=>t) (radialRecordStop_const _ t)
  have he : ∀ᵐ x∂P,(t:ℝ≥0∞)<x.1.life := by
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hc] with x hx
    rw [hx.2]
    exact ENNReal.coe_lt_top
  have hν : P.restrict {x : DiskPair | (t:ℝ≥0∞)<x.1.life}=P :=
    Measure.restrict_eq_self_of_ae_mem he
  dsimp only at hT
  rw [hν] at hT
  exact ⟨hT.1,hT.2.1⟩

end IGBlueprint.Lib.N21_2
