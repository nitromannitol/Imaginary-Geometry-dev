import IGBlueprint.Lib.N78_MvaCls
import IGBlueprint.Lib.N78_MvaRec
import IGBlueprint.Lib.N78_MwkEnd

/-!
# Node 78.1: `LinesValued'` from the steps

`three_kern`: `N78_Mse.cont_kern` for a given continuation (its proof). `cut_rec`: the record of `CutLocal`, with a density as harmonic part.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mva

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Mco IGBlueprint.Lib.N78_Mse
open IGBlueprint.Lib.N78_Mct (SetRec Loc setRec_const setRec_trace)
open IGBlueprint.Lib.N43_5Fin (Kern)

/-- The three lines have a kernel, for each continuation of the one seed line. -/
theorem three_kern (hT : SeedThinStep) (hJ : JoinReadStep) {p : PairParameters} (hp : p.good) (j σ : Bool) {zm zh : ℂ}
    (hm : zm ∈ H) (hh : zh ∈ H) {Cn : HField → Curve} (hC : N78_Mwk.OneContinued' p j zm Cn) : Continued' p j σ zm zh Cn ∧ ThreeKern p j σ zm zh Cn := by
  obtain ⟨hCn, hmer, ⟨T₁, k₁⟩, hreg⟩ := hC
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
  refine ⟨⟨hCn, hmer, ?_⟩, ⟨M, k3⟩, ht⟩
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

/-- The closed set at which the boundary line stops, read from the three lines. -/
def stopSet (zm zh : ℂ) (C : Set Sph) (k : Ray × Curve × Ray) : Set Sph := C ∪ triSet zm zh k

/-- The record of the cut, with the measurable curves of the rays. -/
def cutRec (p : PairParameters) (j σ : Bool) (zm zh : ℂ) (Cn : HField → Curve) (C : Set Sph) (h : HField) : (Ray × Curve × Ray) × Curve :=
  (three p j σ zm zh Cn h, (graphPath p.q (movingWord p j) h).through (stopSet zm zh C (three p j σ zm zh Cn h)))

/-- The set of the cut. -/
def cutSet (zm zh : ℂ) (k : (Ray × Curve × Ray) × Curve) : Set ℂ := threeSet zm zh k.1 ∪ k.2.finiteTrace

theorem setRec_stop (zm zh : ℂ) {C : Set Sph} (hC : IsClosed C) : SetRec (stopSet zm zh C) := (setRec_const hC).union (setRec_triSet zm zh)

/-- The record of the text. -/
def textRec (p : PairParameters) (j σ : Bool) (zm zh : ℂ) (Cn : HField → Curve) (C : Set Sph) (h : HField) : (Ray × Curve × Ray) × Curve :=
  (three p j σ zm zh Cn h, (graphPath p.q (movingWord p j) h).through
    (C ∪ (seedCurve p.q (movingWord p j) zm 0 h).trace ∪ (Cn h).trace ∪ (seedCurve p.q (movingWord p j) zh (turn p j σ) h).trace))

section Cut

variable {p : PairParameters} (hp : p.good) (j σ : Bool) {zm zh : ℂ} (hm : zm ∈ H) (hh : zh ∈ H) {Cn : HField → Curve} {C : Set Sph}

include hp hm hh in
theorem text_eq : ∀ᵐ h ∂(movingWord p j).field p.q, textRec p j σ zm zh Cn C h = cutRec p j σ zm zh Cn C h ∧
    lineSet zm zh (three p j σ zm zh Cn h) = threeSet zm zh (three p j σ zm zh Cn h) := by
  filter_upwards [seedCurve_eq (w := movingWord p j) (θ := 0) hp.1 hm, seedCurve_eq (w := movingWord p j) (θ := turn p j σ) hp.1 hh,
    three_line hp j σ hm hh Cn] with h a b c
  refine ⟨?_, c⟩
  unfold textRec cutRec stopSet
  have e : triSet zm zh (three p j σ zm zh Cn h) = (seedCurve p.q (movingWord p j) zm 0 h).trace ∪ (Cn h).trace ∪
      (seedCurve p.q (movingWord p j) zh (turn p j σ) h).trace := by rw [← a, ← b]; rfl
  rw [e, ← union_assoc, ← union_assoc]

theorem cut_meas (hCn : Measurable Cn) (hC : IsClosed C) (hp : p.good) (hm : zm ∈ H) (hh : zh ∈ H) : Measurable (cutRec p j σ zm zh Cn C) := by
  have hK := three_meas hp j σ hm hh hCn
  exact hK.prodMk (N78_Mct.stop_meas (D := stopSet zm zh C) (setRec_stop zm zh hC) hK (N78_Msp.graphStep p hp j).1)

/-- **The record of the cut**, with a density as harmonic part and the values of the word on the walls. -/
theorem cut_rec (hJ : JoinReadStep) (hCn : Measurable Cn) (hk : ThreeKern p j σ zm zh Cn) (hC : IsClosed C) (hp : p.good) (hm : zm ∈ H) (hh : zh ∈ H) :
    ∃ g, Rec ((movingWord p j).field p.q) (cutRec p j σ zm zh Cn C) (cutSet zm zh) g ∧
      ∀ᵐ h ∂(movingWord p j).field p.q, WallValues p.q (movingWord p j) (cutSet zm zh (cutRec p j σ zm zh Cn C h)) (g (cutRec p j σ zm zh Cn C h)) := by
  have hrd := N78_Mst.moving_ready p hp j
  have hG := N78_Msp.graphStep p hp j
  have hte := text_eq (Cn := Cn) (C := C) hp j σ hm hh
  obtain ⟨g₀, ⟨h1, L', h2, h3, h4⟩, -⟩ := cut_of_kern hJ hp j σ hm hh hCn hk hC
  have hS : SetRec fun k : (Ray × Curve × Ray) × Curve => triSet zm zh k.1 ∪ k.2.trace :=
    ((setRec_triSet zm zh).comp measurable_fst).union (setRec_trace.comp measurable_snd)
  refine rec_of_loc (S := fun k : (Ray × Curve × Ray) × Curve => triSet zm zh k.1 ∪ k.2.trace) (cut_meas j σ hCn hC hp hm hh) hS
    ⟨g₀, ?_, L', h2, ?_, h4.1, h4.2.1, fun φ => (h4.2.2 φ).trans ?_⟩ ?_
  · filter_upwards [h1, hte] with h a b
    have a' : Harmonic (H \ (lineSet zm zh (textRec p j σ zm zh Cn C h).1 ∪ (textRec p j σ zm zh Cn C h).2.finiteTrace)) (g₀ (textRec p j σ zm zh Cn C h)) := a
    rw [b.1] at a'
    have e : lineSet zm zh (cutRec p j σ zm zh Cn C h).1 = threeSet zm zh (cutRec p j σ zm zh Cn C h).1 := b.2
    rw [e] at a'
    exact a'
  · filter_upwards [h3, hte] with h a b
    exact a.trans b.1
  · filter_upwards [h3, hte] with h a b
    have a' : L' h = cutRec p j σ zm zh Cn C h := a.trans b.1
    have e : lineSet zm zh (cutRec p j σ zm zh Cn C h).1 = threeSet zm zh (cutRec p j σ zm zh Cn C h).1 := b.2
    show charGaussian _ (greenCov (H \ (lineSet zm zh (L' h).1 ∪ (L' h).2.finiteTrace)) φ φ) = _
    rw [a', e]
    rfl
  · filter_upwards [hk.2, graph_thin hp.1.1 hp.1.2 hrd hG, N5_4.ae_graph_geom hp.1.1 (N78_Msp.moving_ordered p j)] with h a b c
    have b' : ThinIn ((graphPath p.q (movingWord p j) h).through (stopSet zm zh C (three p j σ zm zh Cn h))).finiteTrace :=
      ThinIn.mono (preimage_mono (N78_Mct.trace_through _ _)) b
    refine ⟨a.1.union b', Attached.union a.2 (attached_curve ?_)⟩
    show ((graphPath p.q (movingWord p j) h).through _).start ∉ half
    rw [N78_Mct.start_through, show (graphPath p.q (movingWord p j) h).start = pt 0 from c.1]
    exact zero_not_half

end Cut

end IGBlueprint.Lib.N78_Mva
