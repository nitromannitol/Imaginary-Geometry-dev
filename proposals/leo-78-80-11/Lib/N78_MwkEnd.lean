import IGBlueprint.Lib.N78_MwkBnk
import IGBlueprint.Lib.N78_MseEnd
import IGBlueprint.Lib.N78_MocEnd

/-!
# Node 78.1, the Markov step: `LinesLocal'`

`oneContinueStep'_of`: one seed line has a continuation with the weaker clause. `cont_kern'`: the same with both seed lines, with the kernel of the three lines (the
proof of `N78_Mse.cont_kern`). `linesLocal'_of_agree`: `LinesLocal'` from `SeedThinStep`, `BankAgreeStep`, `JoinReadStep`. The continuation is `contLine`, as before.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N78_Mwk

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Mct IGBlueprint.Lib.N78_Mco IGBlueprint.Lib.N78_Moc IGBlueprint.Lib.N78_Mse
open IGBlueprint.Lib.N43_5Fin (Kern)

/-- `N78_Mco.OneContinued` with the weaker clause. -/
def OneContinued' (p : PairParameters) (j : Bool) (z : ℂ) (Cn : HField → Curve) : Prop :=
  let w := movingWord p j
  let F := fun h : HField => (seedLine p.q w z 0 h, Cn h)
  Measurable Cn ∧
  (∀ᵐ h ∂w.field p.q, Merged (graphPath p.q w h) (seedCurve p.q w z 0 h) →
    AgreeToBank (afterEnd (graphPath p.q w h) (seedCurve p.q w z 0 h)) (Cn h) (seedCurve p.q w z 0 h)) ∧
  (∃ T : HField → HField, Kern (w.field p.q) F (contSet z) T) ∧
  ∀ᵐ h ∂w.field p.q, ThinIn (Cn h).finiteTrace ∧ Attached (contSet z (F h))

/-- One seed line has a continuation, with the weaker clause; it is `contLine`. -/
def OneContinueStep' : Prop :=
  ∀ p : PairParameters, p.good → ∀ (j : Bool) (z : ℂ), z ∈ H →
    ∃ Cn : HField → Curve, OneContinued' p j z Cn ∧ ∀ᵐ h ∂(movingWord p j).field p.q, Cn h = contLine p.q (movingWord p j) z h

/-- **`OneContinueStep'`**. -/
theorem oneContinueStep'_of (hS : SeedThinStep) (hM : BankAgreeStep) : OneContinueStep' := by
  intro p hp j z hz
  obtain ⟨Cn, T, hCn, hae, k⟩ := contKernStep p.q (movingWord p j) z hp.1 (N78_Moc.moving_legal hp j) hz
  refine ⟨Cn, ⟨hCn, ?_, ⟨T, k⟩, ?_⟩, hae.mono fun _ a => a.1⟩
  · filter_upwards [hae, hM p hp j z hz] with h a b c
    rw [a.1]; exact b c
  · filter_upwards [hae, N78_Mot.contThinStep hS p hp j z hz, seed_finish (w := movingWord p j) (θ := 0) hp.1 hz,
      seedCurve_eq (w := movingWord p j) (θ := 0) hp.1 hz] with h a b c d
    refine ⟨by rw [a.1]; exact b, ?_⟩
    show Attached ((N62_2Fin.curveOf z (seedLine p.q (movingWord p j) z 0 h)).finiteTrace ∪ (Cn h).finiteTrace)
    rw [d]
    exact attached_union c a.2

/-- **The continuation, with the kernel of the three lines.** -/
theorem cont_kern' (hT : SeedThinStep) (hC : OneContinueStep') (hJ : JoinReadStep) {p : PairParameters} (hp : p.good) (j σ : Bool) {zm zh : ℂ}
    (hm : zm ∈ H) (hh : zh ∈ H) : ∃ Cn, Continued' p j σ zm zh Cn ∧ ThreeKern p j σ zm zh Cn ∧
      ∀ᵐ h ∂(movingWord p j).field p.q, Cn h = contLine p.q (movingWord p j) zm h := by
  obtain ⟨Cn, ⟨hCn, hmer, ⟨T₁, k₁⟩, hreg⟩, hcl⟩ := hC p hp j zm hm
  set w := movingWord p j with hw
  have hq := hp.1
  obtain ⟨T₂, k₂⟩ := seed_kern (w := w) (θ := turn p j σ) hq hh
  have m₁ := (N78_Msp.seedLine_all hq w hm 0).1
  have m₂ := (N78_Msp.seedLine_all hq w hh (turn p j σ)).1
  have hr : ∀ᵐ h ∂w.field p.q, (ThinIn (contSet zm (seedLine p.q w zm 0 h, Cn h)) ∧ Attached (contSet zm (seedLine p.q w zm 0 h, Cn h))) ∧
      ThinIn (N62_2Fin.curveOf zh (seedLine p.q w zh (turn p j σ) h)).finiteTrace ∧
      Attached (N62_2Fin.curveOf zh (seedLine p.q w zh (turn p j σ) h)).finiteTrace := by
    filter_upwards [hreg, seed_finish (w := w) (θ := turn p j σ) hq hh, seedCurve_eq (w := w) (θ := 0) hq hm,
      seedCurve_eq (w := w) (θ := turn p j σ) hq hh, hT p.q hq w zm hm 0, hT p.q hq w zh hh (turn p j σ)] with h a b c d e f
    refine ⟨⟨?_, a.2⟩, by rw [d]; exact f, by rw [d]; exact N43_5Fin.connected_off b⟩
    show ThinIn ((N62_2Fin.curveOf zm (seedLine p.q w zm 0 h)).finiteTrace ∪ (Cn h).finiteTrace)
    rw [c]
    exact e.union a.1
  obtain ⟨M, k⟩ := kern_pair hJ hq (m₁.prodMk hCn) m₂ k₁ k₂ hr
  have hK := three_meas hp j σ hm hh hCn
  have k3 : Kern (w.field p.q) (three p j σ zm zh Cn) (threeSet zm zh) M :=
    kern_change k (f := fun y : Ray × Curve × Ray => ((y.1, y.2.1), y.2.2)) (f' := fun y => (y.1.1, y.1.2, y.2)) hK.aemeasurable
      (fun O hO _ => threeSet_meas zm zh hO) (by fun_prop) (by fun_prop) (ae_of_all _ fun _ => rfl) (ae_of_all _ fun _ => rfl)
      (ae_of_all _ fun _ => rfl)
  have ht : ∀ᵐ h ∂w.field p.q, ThinIn (threeSet zm zh (three p j σ zm zh Cn h)) ∧ Attached (threeSet zm zh (three p j σ zm zh Cn h)) :=
    hr.mono fun h a => ⟨a.1.1.union a.2.1, Attached.union a.1.2 a.2.2⟩
  refine ⟨Cn, ⟨hCn, hmer, ?_⟩, ⟨⟨M, k3⟩, ht⟩, hcl⟩
  obtain ⟨g, ⟨h1, L', h2, h3, h4⟩, h5⟩ := local_of_kernel (S := threeSet zm zh) hK (fun O hO => threeSet_meas zm zh hO)
    (three_open zm zh) k3.green k3.harm (ht.mono fun _ a => a.1)
  have hTS := three_line hp j σ hm hh Cn
  refine ⟨g, ⟨?_, L', h2, h3, h4.1, h4.2.1, fun φ => (h4.2.2 φ).trans ?_⟩, ?_⟩
  · filter_upwards [h1, hTS] with h a b
    show Harmonic (H \ lineSet zm zh (three p j σ zm zh Cn h)) _
    rw [b]; exact a
  · filter_upwards [h3, hTS] with h a b
    rw [a, b]
  · filter_upwards [h5, hTS] with h a b
    show WallValues p.q w (lineSet zm zh (three p j σ zm zh Cn h)) _
    rw [b]; exact a

/-- **`LinesLocal'`** from the three statements. -/
theorem linesLocal'_of_agree (hT : SeedThinStep) (hM : BankAgreeStep) (hJ : JoinReadStep) : LinesLocal' := by
  intro p hp j σ zm zh hm hh
  obtain ⟨Cn, hCn, hk, -⟩ := cont_kern' hT (oneContinueStep'_of hT hM) hJ hp j σ hm hh
  exact ⟨Cn, hCn, fun C hCc => cut_of_kern hJ hp j σ hm hh hCn.1 hk hCc⟩

end IGBlueprint.Lib.N78_Mwk
