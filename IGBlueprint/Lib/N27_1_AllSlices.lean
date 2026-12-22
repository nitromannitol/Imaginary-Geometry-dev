import IGBlueprint.Lib.N27_1_ProperStageSource
import IGBlueprint.Lib.N27_1_StageStop
import IGBlueprint.Lib.N27_1_StageSlice
import IGBlueprint.Lib.N27_1_RecordSupport
import IGBlueprint.Lib.N27_1_LocateRecord
import IGBlueprint.Lib.N27_1_LabelRegular
import IGBlueprint.Lib.N27_1_StageOrder

/-! Node 27.1: every eligible record lies in one field slice. The plane stage
source (piece 9.07) is the only hypothesis. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6

namespace Items

variable {Ω : Type} [MeasurableSpace Ω] {k : ℝ} {d : Exp Ω} {j : ℕ} {p : d.Plan}

theorem allSlices_of (hk : flowing k) (seven : I7 k) (eight : I8 k)
    (hd : d.valid k) (hp : d.prepared k j p)
    (planeStage : ∀ n : ℕ, d.b.U = ⊤ → ∃ J, StageSource d k n J) :
    ∀ᵐ r ∂d.P.map d.rc, r ∈ p.E → ∃ n, FieldSlice d k p n r ∧
      located d r (restored n r) ∧ (∀ᵐ x ∂p.R r, follows d k (restored n r) x.2) := by
  have h : ∀ n : ℕ, ∃ A : Set Rc, MeasurableSet A ∧
      (∀ᵐ x ∂d.P, d.rc x ∈ A ↔ strictAt d n x) ∧
      ∀ᵐ r ∂d.P.map d.rc, r ∈ A → r ∈ p.E → FieldSlice d k p n r ∧
        located d r (restored n r) ∧ (∀ᵐ x ∂p.R r, follows d k (restored n r) x.2) := by
    intro n
    obtain ⟨J,hs⟩ : ∃ J, StageSource d k n J := by
      by_cases hu : d.b.U = ⊤
      · exact planeStage n hu
      · exact properStageSource hk seven eight hd hu n
    obtain ⟨τ,ht,he⟩ := stageStop hd hs.1
    obtain ⟨A,Y,B,ha,hy,hb,hr⟩ := stageCode hd n
    have hsup := recordSupport hd hp ha hy hb hr
    have hc := hsup.mono fun r h hA => (h hA).1
    have hsl := stageSlice hd hp hs ht he ha hy hb hr hc
    have hlo := locateRecord hd hp ha hy
      (hr.mono fun x h => ⟨h.1, fun hA => (h.2 hA).1⟩) hc
    refine ⟨A,ha,hr.mono (fun x h => h.1),?_⟩
    filter_upwards [hsup,hsl,hlo] with r h1 h2 h3
    intro hA hE
    refine ⟨h2 hA,h3 hA hE ?_,(h1 hA).2⟩
    obtain ⟨_,⟨_,hM,_⟩,_⟩ := h2 hA
    exact hM.1
  choose A ha he hh using h
  have hcov : ∀ᵐ r ∂d.P.map d.rc, ∃ n, r ∈ A n := by
    have hm : AEMeasurable d.rc d.P := hp.2.2.2.2.2.2.2.2.1.1
    apply (ae_map_iff hm (by simp only [setOf_exists]; exact MeasurableSet.iUnion ha)).2
    obtain ⟨h1,h2,h3⟩ := LabelRegular hd.1 0
    filter_upwards [ae_all_iff.2 he,hd.2.1.2,h1,h2] with x hx ht hc hr
    obtain ⟨n,hn⟩ := ht
    exact ⟨n+1,(hx _).2 (lt_of_le_of_lt hn (StageOrder h3 hr hc n).1)⟩
  filter_upwards [hcov,ae_all_iff.2 hh] with r hr h
  intro hE
  obtain ⟨n,hn⟩ := hr
  exact ⟨n,h n hn hE⟩

end Items

end IGBlueprint.Lib.N27_1.Q025
