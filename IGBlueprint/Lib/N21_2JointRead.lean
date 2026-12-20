import IGBlueprint.Lib.N21_2CommonMean
import IGBlueprint.Lib.N21_1PairRecordCode
import Mathlib.MeasureTheory.Constructions.Projective

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair LQGMetric
open InteractingSLE.Sec2.Assembly (PCode dyad enc)

abbrev JointReadCoord := (Option ℕ × ℕ × ℕ) ⊕ CoordJ

def radialValue (r : Radial) (i : Option ℕ) (t : ℝ≥0) : ℝ :=
  i.elim (r.W t) (fun j=>r.V j t)

def jointRead (x : DiskPair) : JointReadCoord→ℝ
  | .inl (i,m,n) => radialValue x.1 i (dyad m n)
  | .inr c => pairJ dWin x.2 c

theorem measurable_jointRead : Measurable jointRead := by
  apply Measurable.of_eval
  intro i
  cases i with
  | inl i =>
    obtain ⟨i,m,n⟩ := i
    cases i with
    | none => exact (RadTransfer.measurable_W (dyad m n)).comp measurable_fst
    | some j => exact (RadTransfer.measurable_V j (dyad m n)).comp measurable_fst
  | inr c => exact ((measurable_pi_apply c).comp (measurable_pairJ dWin)).comp measurable_snd

def jointDecode (c : JointReadCoord→ℝ) : DiskPair :=
  (decodeRadial (fun m n=>c (.inl (none,m,n)),fun j m n=>c (.inl (some j,m,n)),⊤),
    pairJInv dWin (fun j=>c (.inr j)))

theorem measurable_jointDecode : Measurable jointDecode := by
  apply Measurable.prodMk
  · exact measurable_decodeRadial.comp ((Measurable.of_eval fun m=>Measurable.of_eval fun n=>measurable_pi_apply _).prodMk
      ((Measurable.of_eval fun j=>Measurable.of_eval fun m=>Measurable.of_eval fun n=>measurable_pi_apply _).prodMk measurable_const))
  · exact (measurable_pairJInv dWin).comp (Measurable.of_eval fun j=>measurable_pi_apply _)

theorem jointDecode_jointRead {x : DiskPair} (hc : x.1∈RadTransfer.Cont) (hl : x.1.life=⊤) :
    jointDecode (jointRead x)=x := by
  unfold jointDecode
  have he : (fun m n=>jointRead x (.inl (none,m,n)),fun j m n=>jointRead x (.inl (some j,m,n)),(⊤:ℝ≥0∞))=encodeRadial x.1 := by
    rw [← hl]
    rfl
  rw [he,decodeRadial_encode hc]
  exact Prod.ext rfl (pairJInv_pairJ _ _)

theorem jointRead_eq_of_record {P₁ P₂ : Measure DiskPair} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (hrec : ∀ t : ℝ≥0,
      P₁.map (fun x=>(x.1.past t,x.2))=P₂.map (fun x=>(x.1.past t,x.2)))
    (hcont₁ : ∀ᵐ x∂P₁,x.1∈RadTransfer.Cont ∧ x.1.life=⊤)
    (hcont₂ : ∀ᵐ x∂P₂,x.1∈RadTransfer.Cont ∧ x.1.life=⊤) : P₁=P₂ := by
  let μ (J : Finset JointReadCoord) := (P₁.map jointRead).map J.restrict
  haveI (J : Finset JointReadCoord) : IsFiniteMeasure (μ J) := inferInstance
  have hpast (t : ℝ≥0) : Measurable (fun x : DiskPair=>x.1.past t) := by
    have hm : Measurable (fun r : Radial=>r.past t) :=
      (Measurable.of_eval fun s=>RadTransfer.measurable_W (min t s)).prodMk
        ((Measurable.of_eval fun i=>Measurable.of_eval fun s=>RadTransfer.measurable_V i (min t s)).prodMk
          (Measurable.ite (measurableSet_le (RadTransfer.measurable_obs.snd.snd.fst) measurable_const)
            RadTransfer.measurable_obs.snd.snd.fst measurable_const))
    exact hm.comp measurable_fst
  have hPJ : (P₁.map jointRead)=(P₂.map jointRead) := by
    apply IsProjectiveLimit.unique (P:=μ) (fun J=>rfl)
    intro J
    let time : JointReadCoord→ℝ≥0 := fun i=>i.elim (fun j=>dyad j.2.1 j.2.2) (fun _=>0)
    let t := J.sup time
    let H (x : ((ℝ≥0→ℝ)×(ℕ→ℝ≥0→ℝ)×ℝ≥0∞) × DiskField) (j : J) : ℝ :=
      match j.1 with
      | .inl (i,m,n)=> i.elim (x.1.1 (dyad m n)) (fun k=>x.1.2.1 k (dyad m n))
      | .inr c=>pairJ dWin x.2 c
    have hH : Measurable H := by
      apply Measurable.of_eval
      rintro ⟨i,hi⟩
      cases i with
      | inl i =>
        obtain ⟨i,m,n⟩ := i
        cases i with
        | none => exact (measurable_pi_apply _).comp measurable_fst.fst
        | some k => exact (measurable_pi_apply _).comp ((measurable_pi_apply k).comp measurable_fst.snd.fst)
      | inr c => exact ((measurable_pi_apply c).comp (measurable_pairJ dWin)).comp measurable_snd
    have hEq : J.restrict ∘ jointRead=H ∘ fun x : DiskPair=>(x.1.past t,x.2) := by
      funext x j
      obtain ⟨i,hi⟩ := j
      cases i with
      | inl i =>
        obtain ⟨i,m,n⟩ := i
        have hle : dyad m n≤t := Finset.le_sup (f:=time) hi
        cases i <;> simp [Finset.restrict,jointRead,radialValue,H,Radial.past,min_eq_right hle]
      | inr c => rfl
    have hm := (hpast t).prodMk measurable_snd
    change (P₂.map jointRead).map J.restrict=(P₁.map jointRead).map J.restrict
    rw [Measure.map_map (Finset.measurable_restrict J) measurable_jointRead,
      Measure.map_map (Finset.measurable_restrict J) measurable_jointRead,hEq,
      ← Measure.map_map hH hm,← Measure.map_map hH hm,hrec t]
  have hD := congrArg (fun μ : Measure (JointReadCoord→ℝ)=>μ.map jointDecode) hPJ
  have he₁ : jointDecode ∘ jointRead =ᵐ[P₁] id := hcont₁.mono fun x hx=>jointDecode_jointRead hx.1 hx.2
  have he₂ : jointDecode ∘ jointRead =ᵐ[P₂] id := hcont₂.mono fun x hx=>jointDecode_jointRead hx.1 hx.2
  rw [Measure.map_map measurable_jointDecode measurable_jointRead,Measure.map_map measurable_jointDecode measurable_jointRead,
    Measure.map_congr he₁,Measure.map_congr he₂,Measure.map_id,Measure.map_id] at hD
  exact hD

end IGBlueprint.Lib.N21_2
