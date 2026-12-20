import IGBlueprint.Lib.N6_4RestartFamily
import IGBlueprint.Lib.N4_6ReceiverSample

/-! Node 6.4, interior tips. At almost every paired sample the actual stopped
generation and the reference-graph tests are available at every fresh cut of a
fixed countable family of valid prefix stops, for the fixed countable
receiving family of a cap. The interior reference launches are the turned
launches of the zero-weight one-point word, the receiving graphs of
`N4_6ReceiverCharts.exists_receiver_graphs` at `v = 0`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical NNReal ENNReal

namespace IGBlueprint.Lib.N6_4

open IGBlueprint InteractingSLE InteractingSLE.LocalExt
open IGBlueprint.Lib.N4_6ReceiverIndex IGBlueprint.Lib.N4_6ReceiverCharts
open IGBlueprint.Lib.N4_6ReceiverSample IGBlueprint.Lib.N4_6BankSample
open IGBlueprint.Lib.N4_6HistoryRead IGBlueprint.Lib.N4_6TurnGraph
open IGBlueprint.Lib.N4_6 IGBlueprint.Lib.N2_8

/-- The original sample with its actual path and the restarted samples at
every fresh cut of the prefix stops `S`. -/
def InteriorSample {κ : Type} (S : κ → PrefixStop) {C : Cap} {A : BankView}
    {D : ∀ i : DiskIndex C, DiskCharts C A i}
    (R : ∀ i : ChartIndex C, ReceiverCharts C A A.w i (D i.1))
    (G : ReferenceGraphs) (k : ℝ) (s : Side) (a : Stage) (h : HField) : Prop :=
  a.generated ∧ Continuous a.W ∧ a.W 0 = 0 ∧ 0 < a.life ∧ SimpleStage a ∧
    (∃ B : ℝ≥0 → ℝ, IsIntegratedSLEPath k A.w.xL A.w.xR A.w.ρL A.w.ρR a.W
       (fun i => a.toDrive.left A.w i) (fun j => a.toDrive.right A.w j) B a.life) ∧
    ∀ (j : κ) (t : ℝ≥0), 0 < t → (t : ℝ≥0∞) < a.life → a.path ∈ (S j).hits →
      a.segment t = (S j).cut a.path →
      ∃ K : IGBlueprint.Lib.N4_6ReceiverCharts.History A.w, ∃ b : Stage,
        LandingSample R G k 0 s a h t K b

/-- **Interior samples, almost surely.** -/
theorem ae_interior_sample {κ : Type} [Countable κ] (S : κ → PrefixStop) (hS : ∀ j, (S j).Valid)
    {C : Cap} {A : BankView} {k v : ℝ} {s : Side} (hk : ordinary k)
    (hA : A.good C v s) {D : ∀ i : DiskIndex C, DiskCharts C A i}
    (R : ∀ i : ChartIndex C, ReceiverCharts C A A.w i (D i.1))
    (G : ReferenceGraphs)
    (hGm : ∀ i, Measurable (G i))
    (hG : ∀ i (L : Launch), L.valid (nest i.1) →
      (turnLaunch (Word.one s 0 0) i.2).matchesOn (nest i.1) k L →
      ∀ᵐ z ∂paired k L.word, G i (L.localField (nest i.1) k z.2) = L.segment (nest i.1) z.1) :
    ∀ᵐ z ∂paired k A.w, ∃ a : Stage, a.path = z.1 ∧ InteriorSample S R G k s a z.2 := by
  have htest := ae_interior_receiving_family (ι := ReceiverIndex C) hk.1 hA.1.1 S hS
    (fun i => nest i.2.1) (fun i => nest_valid i.2.1)
    (fun i => turnLaunch (Word.one s 0 0) i.2.2) (fun i => G i.2)
    (fun i => hGm i.2) (fun i => hG i.2) (fun i => (R i.1).F) (fun i => (R i.1).arg)
    (fun i => (R i.1).Fm) (fun i => (R i.1).argm)
  refine ae_paired_exists_stage hk.1 hA.1.1 ?_
  filter_upwards [ae_bank_stage hk hA.1,htest] with p hp ht
  exact ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,hp.2.2.2.2.1,hp.2.2.2.2.2,ht⟩

/-- The interior reference graphs are the zero-weight receiving graphs. -/
theorem exists_interior_graphs {k : ℝ} (hk : 0 < k) (h41 : Launch41 k) (s : Side) :
    ∃ G : ReferenceGraphs, (∀ i, Measurable (G i)) ∧
      ∀ i (L : Launch), L.valid (nest i.1) →
        (turnLaunch (Word.one s 0 0) i.2).matchesOn (nest i.1) k L →
        ∀ᵐ z ∂paired k L.word, G i (L.localField (nest i.1) k z.2) = L.segment (nest i.1) z.1 :=
  exists_receiver_graphs hk (by norm_num) h41 s

end IGBlueprint.Lib.N6_4
