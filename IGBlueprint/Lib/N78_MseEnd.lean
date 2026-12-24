import IGBlueprint.Lib.N78_MseCut
import IGBlueprint.Lib.N78_MstWll

/-!
# Node 78.1, the Markov step: `LinesLocal` without `SepStep`

`cont_kern`: the continuation of `ContinueStep`, with the kernel of the three lines. `cut_of_kern`: `CutLocal` for each continuation with such a kernel.
`linesLocal_of`: `LinesLocal` from `SeedThinStep`, `OneContinueStep`, `JoinReadStep`; `limitStep'`, `areaStep'`, `wallFix`, `stop_loc` are proved.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N78_Mse

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Mct IGBlueprint.Lib.N78_Mco
open IGBlueprint.Lib.N43_5Fin (Kern)

/-- The record of the three lines. -/
def three (p : PairParameters) (j σ : Bool) (zm zh : ℂ) (Cn : HField → Curve) (h : HField) : Ray × Curve × Ray :=
  (seedLine p.q (movingWord p j) zm 0 h, Cn h, seedLine p.q (movingWord p j) zh (turn p j σ) h)

/-- The three lines have a kernel, and their set is thin and attached. -/
def ThreeKern (p : PairParameters) (j σ : Bool) (zm zh : ℂ) (Cn : HField → Curve) : Prop :=
  (∃ T, Kern ((movingWord p j).field p.q) (three p j σ zm zh Cn) (threeSet zm zh) T) ∧
  ∀ᵐ h ∂(movingWord p j).field p.q, ThinIn (threeSet zm zh (three p j σ zm zh Cn h)) ∧ Attached (threeSet zm zh (three p j σ zm zh Cn h))

theorem threeSet_meas (zm zh : ℂ) {O : Set ℂ} (hO : IsOpen O) : MeasurableSet {y | Disjoint (threeSet zm zh y) O} := by
  have h1 : Measurable fun y : Ray × Curve × Ray => ((y.1, y.2.1), y.2.2) := by fun_prop
  convert h1 ((measurable_fst (contSet_meas zm hO)).inter (measurable_snd (α := Ray × Curve) (trace_meas zh hO))) using 1
  ext y
  simp only [threeSet, mem_ofPred_eq, disjoint_union_left, mem_inter_iff, mem_preimage]

theorem three_open (zm zh : ℂ) (y : Ray × Curve × Ray) : IsOpen (H \ threeSet zm zh y) :=
  QuantumZipper.isOpen_H.sdiff (((ChartChoice.isClosed_finiteTrace _).union (ChartChoice.isClosed_finiteTrace _)).union
    (ChartChoice.isClosed_finiteTrace _))

theorem three_meas {p : PairParameters} (hp : p.good) (j σ : Bool) {zm zh : ℂ} (hm : zm ∈ H) (hh : zh ∈ H) {Cn : HField → Curve}
    (hCn : Measurable Cn) : Measurable (three p j σ zm zh Cn) :=
  (N78_Msp.seedLine_all hp.1 _ hm 0).1.prodMk (hCn.prodMk (N78_Msp.seedLine_all hp.1 _ hh (turn p j σ)).1)

theorem three_line {p : PairParameters} (hp : p.good) (j σ : Bool) {zm zh : ℂ} (hm : zm ∈ H) (hh : zh ∈ H) (Cn : HField → Curve) :
    ∀ᵐ h ∂(movingWord p j).field p.q, lineSet zm zh (three p j σ zm zh Cn h) = threeSet zm zh (three p j σ zm zh Cn h) := by
  filter_upwards [seedCurve_eq (w := movingWord p j) (θ := 0) hp.1 hm, seedCurve_eq (w := movingWord p j) (θ := turn p j σ) hp.1 hh] with h a b
  show _ = ((N62_2Fin.curveOf zm (seedLine p.q _ zm 0 h)).finiteTrace ∪ _) ∪ (N62_2Fin.curveOf zh (seedLine p.q _ zh (turn p j σ) h)).finiteTrace
  rw [a, b]
  rfl

/-- **The continuation, with the kernel of the three lines.** -/
theorem cont_kern (hT : SeedThinStep) (hC : OneContinueStep) (hJ : JoinReadStep) {p : PairParameters} (hp : p.good) (j σ : Bool) {zm zh : ℂ}
    (hm : zm ∈ H) (hh : zh ∈ H) : ∃ Cn, Continued p j σ zm zh Cn ∧ ThreeKern p j σ zm zh Cn := by
  obtain ⟨Cn, hCn, hmer, ⟨T₁, k₁⟩, hreg⟩ := hC p hp j zm hm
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
  refine ⟨Cn, ⟨hCn, hmer, ?_⟩, ⟨M, k3⟩, ht⟩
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

/-- The three lines on the sphere, by the measurable curves of the rays. -/
def triSet (zm zh : ℂ) (k : Ray × Curve × Ray) : Set Sph := (N62_2Fin.curveOf zm k.1).trace ∪ k.2.1.trace ∪ (N62_2Fin.curveOf zh k.2.2).trace

theorem setRec_triSet (zm zh : ℂ) : SetRec (triSet zm zh) :=
  ((setRec_trace.comp ((N62_2Fin.measurable_curveOf zm).comp measurable_fst)).union
    (setRec_trace.comp (measurable_fst.comp measurable_snd))).union
    (setRec_trace.comp ((N62_2Fin.measurable_curveOf zh).comp (measurable_snd.comp measurable_snd)))

/-- **`CutLocal`** for a continuation with the kernel of the three lines. -/
theorem cut_of_kern (hJ : JoinReadStep) {p : PairParameters} (hp : p.good) (j σ : Bool)
    {zm zh : ℂ} (hm : zm ∈ H) (hh : zh ∈ H) {Cn : HField → Curve} (hCn : Measurable Cn) (hk : ThreeKern p j σ zm zh Cn) {C : Set Sph}
    (hC : IsClosed C) : CutLocal p j σ zm zh Cn C := by
  obtain ⟨⟨T, k⟩, ht⟩ := hk
  set w := movingWord p j with hw
  have hq := hp.1
  have hP : IsProbabilityMeasure (gffLaw hWin (w.mean p.q)) := N15_8Fin.isProb_field p.q w
  have hmH : Harmonic H (w.mean p.q) := N78_Msp.mean_harmonic p.q w
  have hG := N78_Msp.graphStep p hp j
  have hrd := N78_Mst.moving_ready p hp j
  have hK := three_meas hp j σ hm hh hCn
  have hX0 : ∀ᵐ h ∂gffLaw hWin (w.mean p.q), (graphPath p.q w h).start = pt 0 :=
    (N5_4.ae_graph_geom hq.1 (N78_Msp.moving_ordered p j)).mono fun _ h => h.1
  have hL : Loc (w.mean p.q) (three p j σ zm zh Cn) (triSet zm zh) := by
    obtain ⟨g, h1, -⟩ := local_of_kernel (S := threeSet zm zh) hK (fun O hO => threeSet_meas zm zh hO) (three_open zm zh) k.green k.harm
      (ht.mono fun _ a => a.1)
    exact ⟨g, h1⟩
  have hJt : ∀ F, IsClosed F → Loc (w.mean p.q) (fun h => (three p j σ zm zh Cn h, (graphPath p.q w h).through F))
      (fun k : (Ray × Curve × Ray) × Curve => triSet zm zh k.1 ∪ k.2.trace) := by
    intro F hF
    obtain ⟨T', k'⟩ := stop_kern hq.1 hq.2 hrd hG hF
    have hXF : Measurable fun h => (graphPath p.q w h).through F := fix_meas hG.1 hF
    have hr : ∀ᵐ h ∂w.field p.q, (ThinIn (threeSet zm zh (three p j σ zm zh Cn h)) ∧ Attached (threeSet zm zh (three p j σ zm zh Cn h))) ∧
        ThinIn ((graphPath p.q w h).through F).finiteTrace ∧ Attached ((graphPath p.q w h).through F).finiteTrace := by
      filter_upwards [ht, graph_thin hq.1 hq.2 hrd hG, hX0] with h a b c
      refine ⟨a, ThinIn.mono (preimage_mono (N78_Mct.trace_through _ _)) b, attached_curve ?_⟩
      rw [start_through, c]
      exact zero_not_half
    obtain ⟨M, k2⟩ := kern_pair hJ hq hK hXF k k' hr
    obtain ⟨g, h1, -⟩ := local_of_kernel (S := fun y : (Ray × Curve × Ray) × Curve => threeSet zm zh y.1 ∪ y.2.finiteTrace) (hK.prodMk hXF)
      (fun O hO => by
        convert (measurable_fst (threeSet_meas zm zh hO)).inter (measurable_snd (α := Ray × Curve × Ray) (curve_sets hO)) using 1
        ext y
        simp only [mem_ofPred_eq, disjoint_union_left, mem_inter_iff, mem_preimage])
      (fun y => by
        rw [← sdiff_inter_sdiff]
        exact (three_open zm zh y.1).inter (QuantumZipper.isOpen_H.sdiff (ChartChoice.isClosed_finiteTrace _)))
      k2.green k2.harm (hr.mono fun _ a => a.1.1.union a.2.1)
    exact ⟨g, h1⟩
  have hcut := cut_loc' hmH hP hK hG.1 (setRec_triSet zm zh) hC (N78_Mli.areaStep' p hp j) hL hJt
  set R' := fun h => (three p j σ zm zh Cn h, (graphPath p.q w h).through (C ∪ triSet zm zh (three p j σ zm zh Cn h))) with hR'
  have hRm : Measurable R' := hK.prodMk (stop_meas (D := fun k => C ∪ triSet zm zh k) ((setRec_const hC).union (setRec_triSet zm zh)) hK hG.1)
  obtain ⟨g, hg, hwall⟩ := N78_Mst.wallFix _ hmH _ R' _ hRm (((setRec_triSet zm zh).comp measurable_fst).union (setRec_trace.comp measurable_snd)) hcut
  obtain ⟨hg1, R, hR, hRe, hGG⟩ := hg
  have hset : ∀ᵐ h ∂gffLaw hWin (w.mean p.q), triSet zm zh (three p j σ zm zh Cn h) =
      (seedCurve p.q w zm 0 h).trace ∪ (Cn h).trace ∪ (seedCurve p.q w zh (turn p j σ) h).trace := by
    filter_upwards [seedCurve_eq (w := w) (θ := 0) hq hm, seedCurve_eq (w := w) (θ := turn p j σ) hq hh] with h a b
    rw [← a, ← b]; rfl
  have hrec : ∀ᵐ h ∂gffLaw hWin (w.mean p.q), R' h = (three p j σ zm zh Cn h, (graphPath p.q w h).through
      (C ∪ (seedCurve p.q w zm 0 h).trace ∪ (Cn h).trace ∪ (seedCurve p.q w zh (turn p j σ) h).trace)) := by
    filter_upwards [hset] with h h2
    show (three p j σ zm zh Cn h, (graphPath p.q w h).through (C ∪ triSet zm zh (three p j σ zm zh Cn h))) = _
    rw [h2, ← union_assoc, ← union_assoc]
  have hTT : ∀ᵐ h ∂gffLaw hWin (w.mean p.q), pt ⁻¹' (triSet zm zh (R' h).1 ∪ (R' h).2.trace) =
      lineSet zm zh (R' h).1 ∪ (R' h).2.finiteTrace := by
    filter_upwards [three_line hp j σ hm hh Cn] with h h2
    show threeSet zm zh (three p j σ zm zh Cn h) ∪ _ = lineSet zm zh (three p j σ zm zh Cn h) ∪ _
    rw [h2]; rfl
  refine ⟨g, ⟨?_, R, hR, hRe.trans hrec, hGG.1, hGG.2.1, fun φ => ?_⟩, ?_⟩
  · filter_upwards [hg1, hrec, hTT] with h h1 h2 h3
    have h4 : Harmonic (H \ pt ⁻¹' (triSet zm zh (R' h).1 ∪ (R' h).2.trace)) (g (R' h)) := h1
    rw [h3, h2] at h4
    exact h4
  · filter_upwards [hGG.2.2 φ, hRe, hTT] with h h1 h2 h3
    refine h1.trans ?_
    show charGaussian _ (greenCov (H \ pt ⁻¹' (triSet zm zh (R h).1 ∪ (R h).2.trace)) φ φ) =
      charGaussian _ (greenCov (H \ (lineSet zm zh (R h).1 ∪ (R h).2.finiteTrace)) φ φ)
    rw [h2, h3]
  · filter_upwards [hwall, hrec, hTT] with h h1 h2 h3 t ht
    have h4 := h1 t
    rw [h3, h2] at h4
    exact h4 ht

/-- **`LinesLocal`** without `SepStep`. -/
theorem linesLocal_of (hT : SeedThinStep) (hC : OneContinueStep) (hJ : JoinReadStep) : LinesLocal := by
  intro p hp j σ zm zh hm hh
  obtain ⟨Cn, hCn, hk⟩ := cont_kern hT hC hJ hp j σ hm hh
  exact ⟨Cn, hCn, fun C hCc => cut_of_kern hJ hp j σ hm hh hCn.1 hk hCc⟩

end IGBlueprint.Lib.N78_Mse
