import IGBlueprint.Lib.N4_6BankSample

/-! At almost every paired sample, the actual stopped generation and the
reference-graph test are simultaneously available for the fixed countable
receiving family. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical NNReal ENNReal

namespace IGBlueprint.Lib.N4_6ReceiverSample

open IGBlueprint InteractingSLE InteractingSLE.LocalExt
open IGBlueprint.Lib.N4_6ReceiverIndex IGBlueprint.Lib.N4_6ReceiverCharts
open IGBlueprint.Lib.N4_6BoundaryFamily IGBlueprint.Lib.N4_6BankSample
open IGBlueprint.Lib.N4_6HistoryRead IGBlueprint.Lib.N4_6TurnGraph
open IGBlueprint.Lib.N4_6 IGBlueprint.Lib.N2_8
open QuantumZipper (Hbar)

abbrev ReferenceGraphs := ∀ j : FlaredIndex × ℤ, Fld (nest j.1).middle.inside → Curve

/-- The local conditional graph test on all genuine launches represented
by one fixed rational chart family and the stopped history. -/
def ReceivingTests {C : Cap} {A : BankView}
    {D : ∀ i : DiskIndex C, DiskCharts C A i}
    (R : ∀ i : ChartIndex C, ReceiverCharts C A A.w i (D i.1))
    (G : ReferenceGraphs) (k v : ℝ) (s : Side)
    (a : Stage) (h : HField) (t : ℝ≥0) (K : IGBlueprint.Lib.N4_6ReceiverCharts.History A.w) (b : Stage) : Prop :=
    ∀ (i : ReceiverIndex C) (L : Launch), L.word = a.reword A.w t →
      L.valid (nest i.2.1) →
      (turnLaunch (Word.one s 0 v) i.2.2).matchesOn (nest i.2.1) k L →
      EqOn ((R i.1).F K) (localCoord L.embed) (points (nest i.2.1).middle.inside) →
      EqOn ((R i.1).arg K) L.arg (points (nest i.2.1).middle.inside) →
      (∀ z ∈ closure (onSphere (nest i.2.1).outer.inside), value z ∈ Hbar ∧
        Tendsto (fun u => pt ((R i.1).F K u)) (𝓝[QuantumZipper.H] (value z)) (𝓝 (L.embed z))) →
      G i.2 (L.localField (nest i.2.1) k (a.active k h t)) = L.segment (nest i.2.1) b.path

/-- The actual stopped data, including the measured history, generating
restarted stage and all the reference graph tests. -/
def LandingSample {C : Cap} {A : BankView} {D : ∀ i : DiskIndex C, DiskCharts C A i}
    (R : ∀ i : ChartIndex C, ReceiverCharts C A A.w i (D i.1))
    (G : ReferenceGraphs) (k v : ℝ) (s : Side) (a : Stage) (h : HField) (t : ℝ≥0)
    (K : IGBlueprint.Lib.N4_6ReceiverCharts.History A.w) (b : Stage) : Prop :=
    histPrefix K = a.segment t ∧ histChart K = N37_3.lchart a.toDrive.realDriver t ∧
    b.generated ∧ Continuous b.W ∧ b.W 0 = 0 ∧ b.life = a.life-t ∧
    (∀ u : ℝ≥0, (u : ℝ≥0∞) < b.life → b.W u = a.W (t+u)-a.W t) ∧
    b.path = a.liftedFuture t ∧ ReceivingTests R G k v s a h t K b

/-- The original sample with its actual path and available restarted
samples at every genuine landing. -/
def BankSample {C : Cap} {A : BankView} {D : ∀ i : DiskIndex C, DiskCharts C A i}
    (R : ∀ i : ChartIndex C, ReceiverCharts C A A.w i (D i.1))
    (G : ReferenceGraphs) (k v : ℝ) (s : Side) (a : Stage) (h : HField) : Prop :=
    a.generated ∧ Continuous a.W ∧ a.W 0 = 0 ∧ 0 < a.life ∧ SimpleStage a ∧
    (∃ B : ℝ≥0 → ℝ, IsIntegratedSLEPath k A.w.xL A.w.xR A.w.ρL A.w.ρR a.W
       (fun i => a.toDrive.left A.w i) (fun j => a.toDrive.right A.w j) B a.life) ∧
    ∀ t : ℝ≥0, a.landingEnd A.w s v t →
      ∃ K : IGBlueprint.Lib.N4_6ReceiverCharts.History A.w, ∃ b : Stage, LandingSample R G k v s a h t K b

theorem ae_receiver_sample {C : Cap} {A : BankView} {k v : ℝ} {s : Side} (hk : ordinary k)
    (hA : A.good C v s) {D : ∀ i : DiskIndex C, DiskCharts C A i}
    (R : ∀ i : ChartIndex C, ReceiverCharts C A A.w i (D i.1))
    (G : ReferenceGraphs)
    (hGm : ∀ i, Measurable (G i))
    (hG : ∀ i (L : Launch), L.valid (nest i.1) →
      (turnLaunch (Word.one s 0 v) i.2).matchesOn (nest i.1) k L →
      ∀ᵐ z ∂paired k L.word, G i (L.localField (nest i.1) k z.2) = L.segment (nest i.1) z.1) :
    ∀ᵐ z ∂paired k A.w, ∃ a : Stage, a.path = z.1 ∧ BankSample R G k v s a z.2 := by
  have htest := ae_boundary_receiving_family (ι := ReceiverIndex C) (s := s) (v := v) hk.1 hA.1.1
    (fun i => nest i.2.1) (fun i => nest_valid i.2.1)
    (fun i => turnLaunch (Word.one s 0 v) i.2.2) (fun i => G i.2)
    (fun i => hGm i.2) (fun i => hG i.2) (fun i => (R i.1).F) (fun i => (R i.1).arg)
    (fun i => (R i.1).Fm) (fun i => (R i.1).argm)
  refine ae_paired_exists_stage hk.1 hA.1.1 ?_
  filter_upwards [ae_bank_stage hk hA.1,htest] with p hp ht
  exact ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,hp.2.2.2.2.1,hp.2.2.2.2.2,ht⟩

end IGBlueprint.Lib.N4_6ReceiverSample
