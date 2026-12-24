import IGBlueprint.Lib.N78_MyrJoi
import IGBlueprint.Lib.N78_MxuFin
import IGBlueprint.Lib.N78_MxwStp
import IGBlueprint.Lib.N78_MyrCht
import IGBlueprint.Lib.N79_1RulPstStp
import IGBlueprint.Lib.N7_2Girsanov
import IGBlueprint.Lib.N43_5FinOddP
import IGBlueprint.Lib.N78_MliVar

/-!
# Node 78.1, `VanishStep`, 5: from the head to the record

`rec_kern`: the given record, in a measurable version, has a kernel. `head_to_rec`: where the line is alive after the stop, the density of the record and that
of the head have the same boundary values in every chart at a bank of the head which stays off the record. The two records are joined (`joinStep`); on the event of
the record that the head misses the three lines the joint mean is that of the record (`agree_on`); by 25.5 (`oddStep`) it is odd at the banks of the head.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Myr

open IGBlueprint IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxw IGBlueprint.Lib.N78_Mxf
open IGBlueprint.Lib.N78_Mxu (headOf ruleOf headRec headRec_meas atStart start_valid)
open IGBlueprint.Lib.N78_Mva (Rec cutSet)
open IGBlueprint.Lib.N78_Mco (threeSet)
open IGBlueprint.Lib.N78_Mse (triSet setRec_triSet three_open threeSet_meas three_line curve_sets)
open IGBlueprint.Lib.N43_5Fin (Kern)

attribute [-instance] IGBlueprint.curveTopology

variable {p : PairParameters} {j σ : Bool} {zm zh : ℂ} {Cn : HField → Curve} {S : Stop}

/-- A curve which does not end on a closed set when it is stopped there misses it (half of `N78_Mxw.miss_iff` in `N78_MxwPic`). -/
theorem miss_of {c : Curve} {K : Set Sph} (hK : IsClosed K) (h : (c.through K).finish ∉ K) : Disjoint c.trace K := by
  refine disjoint_left.2 fun z hz hzK => ?_
  obtain ⟨t, ht, rfl⟩ := hz
  rw [N79_1RulPst.through_finish] at h
  exact h (N79_1RulPst.first_hit hK ht hzK).1

theorem three_closed (zm zh : ℂ) (k : Three) : IsClosed (threeTrace zm zh k) :=
  ((N9_8.isClosed_trace _).union (N9_8.isClosed_trace _)).union (N9_8.isClosed_trace _)

theorem miss_head {S : Stop} {E : Set Sph} {X : Curve} (h : S.alive E X) : Disjoint (S.head X).trace E := by
  cases S with
  | none =>
    show Disjoint (Curve.const (pt 0)).trace E
    rw [DefectA06.trace_const, disjoint_singleton_left]; exact h
  | some S =>
    rw [show Stop.head (some S) X = S.cut X from ite_eq_left h.1.1]; exact h.2.1

theorem goes_alive {S : Stop} {E : Set Sph} {X : Curve} (h : S.alive E X) : goes S X := by
  cases S with
  | none => trivial
  | some S => exact ⟨h.1, h.2.2⟩

theorem rule_valid (hS : S.good) : (ruleOf S).Valid := by
  cases S with
  | none => exact start_valid
  | some S => exact hS.1

theorem head_rule {X : Curve} (h0 : X.start = pt 0) : S.head X = headOf (ruleOf S) X := by
  cases S with
  | none => exact (ite_eq_left (show X.start = pt 0 from h0)).symm
  | some S => rfl

/-- The record of the text and its measurable version. -/
theorem text_rec (hp : p.good) (hm : zm ∈ H) (hh : zh ∈ H) : ∀ᵐ h ∂(movingWord p j).field p.q,
    record p j σ zm zh Cn S h = headRec p j σ zm zh Cn (ruleOf S) h ∧ recSet zm zh (record p j σ zm zh Cn S h) = cutSet zm zh (record p j σ zm zh Cn S h) ∧
      threeTrace zm zh (record p j σ zm zh Cn S h).1 = triSet zm zh (record p j σ zm zh Cn S h).1 ∧ (graphPath p.q (movingWord p j) h).start = pt 0 := by
  filter_upwards [N78_Mco.seedCurve_eq (w := movingWord p j) (θ := 0) hp.1 hm, N78_Mco.seedCurve_eq (w := movingWord p j) (θ := turn p j σ) hp.1 hh,
    three_line hp j σ hm hh Cn, N79_1PosSta.ae_graph hp.1 (N78_Mst.moving_ready p hp j)] with h a b c d
  have e1 : threeTrace zm zh (three p j σ zm zh Cn h) = triSet zm zh (three p j σ zm zh Cn h) := by
    show (seedCurve p.q (movingWord p j) zm 0 h).trace ∪ (Cn h).trace ∪ (seedCurve p.q (movingWord p j) zh (turn p j σ) h).trace = _
    rw [← a, ← b]; rfl
  refine ⟨?_, ?_, e1, d.2.1⟩
  · show (three p j σ zm zh Cn h, (S.head (graphPath p.q (movingWord p j) h)).through (threeTrace zm zh (three p j σ zm zh Cn h))) = _
    rw [e1, head_rule d.2.1]; rfl
  · show lineSet zm zh (three p j σ zm zh Cn h) ∪ _ = threeSet zm zh (three p j σ zm zh Cn h) ∪ _
    exact congrArg (· ∪ _) c

theorem cut_open (zm zh : ℂ) (y : Three × Curve) : IsOpen (H \ cutSet zm zh y) := by
  show IsOpen (H \ (threeSet zm zh y.1 ∪ y.2.finiteTrace))
  rw [← sdiff_inter_sdiff]
  exact (three_open zm zh y.1).inter (QuantumZipper.isOpen_H.sdiff (ChartChoice.isClosed_finiteTrace _))

/-- **The given record has a kernel**, in a measurable version. -/
theorem rec_kern (hRep : RepStep) (hp : p.good) (hm : zm ∈ H) (hh : zh ∈ H) (hCn : Continued' p j σ zm zh Cn) (hS : S.good) {g : Three × Curve → ℂ → ℝ}
    (hg : RecValued p j σ zm zh Cn S g) : ∃ L : HField → Three × Curve, Measurable L ∧ L =ᵐ[(movingWord p j).field p.q] record p j σ zm zh Cn S ∧
      Kern ((movingWord p j).field p.q) L (cutSet zm zh) fun h => regular hWin (g (L h)) := by
  have hP : IsProbabilityMeasure ((movingWord p j).field p.q) := (N78_Mco.gff_word p.q _).1
  obtain ⟨⟨h1, L, hL, hLe, hgr⟩, hside⟩ := hg
  have hte := text_rec (S := S) (Cn := Cn) (j := j) (σ := σ) hp hm hh
  refine ⟨L, hL, hLe, hL.aemeasurable, fun O hO _ => ?_, ae_of_all _ fun h => cut_open zm zh _, ⟨hgr.1, fun B hB => ?_, fun φ => ?_⟩, ?_⟩
  · convert (measurable_fst (threeSet_meas zm zh hO)).inter (measurable_snd (α := Ray × Curve × Ray) (curve_sets hO)) using 1
    ext y
    simp only [cutSet, mem_ofPred_eq, disjoint_union_left, mem_inter_iff, mem_preimage]
  · obtain ⟨A, hA, h⟩ := hgr.2.1 B hB
    exact ⟨A, N42_1Fin.observed_le_readSigma hL _ hA, h⟩
  · refine (N42_1Fin.condExp_readSigma hL (N42_1Fin.integrable_cis (LQGMetric.measurable_distOn_apply φ).aestronglyMeasurable)).trans
      ((hgr.2.2 φ).trans ?_)
    filter_upwards [hLe, hte] with h a b
    rw [a, b.2.1]
  · filter_upwards [hLe, hte, h1, hRep p hp j σ zm zh hm hh Cn hCn S hS g ⟨⟨h1, L, hL, hLe, hgr⟩, hside⟩] with h a b c d
    rw [a, ← b.2.1]
    exact ⟨_, c, fun φ _ => d φ⟩

/-- **From the head to the record.** -/
theorem head_to_rec (hRep : RepStep) (hp : p.good) (hm : zm ∈ H) (hh : zh ∈ H) (hCn : Continued' p j σ zm zh Cn) (hS : S.good) {g : Three × Curve → ℂ → ℝ}
    (hg : RecValued p j σ zm zh Cn S g) {g₀ : Curve → ℂ → ℝ}
    (R₀ : Rec ((movingWord p j).field p.q) (fun h => headOf (ruleOf S) (graphPath p.q (movingWord p j) h)) Curve.finiteTrace g₀) :
    ∀ᵐ h ∂(movingWord p j).field p.q, S.alive (threeTrace zm zh (three p j σ zm zh Cn h)) (graphPath p.q (movingWord p j) h) →
      (record p j σ zm zh Cn S h).2 = S.head (graphPath p.q (movingWord p j) h) ∧
      ∀ (r : ℝ) (f : ℂ → ℂ), bankChart (H \ (S.head (graphPath p.q (movingWord p j) h)).finiteTrace) r f →
        MapsTo f (halfDisk r) (H \ recSet zm zh (record p j σ zm zh Cn S h)) →
        Tendsto (fun u => g (record p j σ zm zh Cn S h) (f u) - g₀ (S.head (graphPath p.q (movingWord p j) h)) (f u)) (𝓝[H] (0 : ℂ)) (𝓝 0) := by
  set w := movingWord p j with hw
  have hgff := N78_Mco.gff_word p.q w
  have hP : IsProbabilityMeasure (w.field p.q) := hgff.1
  have hmn := N43_5Fin.mean_word p.q w
  obtain ⟨L, hL, hLe, k₂⟩ := rec_kern hRep hp hm hh hCn hS hg
  have hte := text_rec (S := S) (Cn := Cn) (j := j) (σ := σ) hp hm hh
  have k₁ := R₀.kern
  obtain ⟨M, hM, k⟩ := N43_5Fin.joinStep (w.field p.q) (w.mean p.q) _ _ _ _ _ _ hmn hgff k₁ k₂
  -- the head is a function of the joint record, and so is the given record
  have s₁ : readSigma (w.field p.q) (fun h => headOf (ruleOf S) (graphPath p.q w h)) ≤ readSigma (w.field p.q)
      fun h => ((headOf (ruleOf S) (graphPath p.q w h), L h), M h) :=
    N26_1Fin.readSigma_mono (f := fun y => y.1.1) (measurable_fst.comp measurable_fst) (ae_of_all _ fun _ => rfl)
  have s₂ : readSigma (w.field p.q) L ≤ readSigma (w.field p.q) fun h => ((headOf (ruleOf S) (graphPath p.q w h), L h), M h) :=
    N26_1Fin.readSigma_mono (f := fun y => y.1.2) (measurable_snd.comp measurable_fst) (ae_of_all _ fun _ => rfl)
  -- the event that the head misses the three lines
  let B : Set (Three × Curve) := {y | (triSet zm zh y.1 ∩ y.2.trace).Nonempty}ᶜ
  have hB : MeasurableSet B := (N78_Mxu.meet_meas (N78_Mct.SetRec.comp (setRec_triSet zm zh) measurable_fst)
    (N78_Mct.SetRec.comp N78_Mct.setRec_trace measurable_snd)).compl
  have hA : MeasurableSet[readSigma (w.field p.q) L] (L ⁻¹' B) := N42_1Fin.observed_le_readSigma hL _ ⟨B, hB, rfl⟩
  have key : ∀ {h : HField}, L h = record p j σ zm zh Cn S h → threeTrace zm zh (record p j σ zm zh Cn S h).1 = triSet zm zh (record p j σ zm zh Cn S h).1 →
      h ∈ L ⁻¹' B → (record p j σ zm zh Cn S h).2 = S.head (graphPath p.q w h) := fun {h} a b hh => by
    have h1 : ¬ (triSet zm zh (L h).1 ∩ (L h).2.trace).Nonempty := hh
    rw [a, ← b, not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at h1
    have h2 : Disjoint ((S.head (graphPath p.q w h)).through (threeTrace zm zh (three p j σ zm zh Cn h))).trace (threeTrace zm zh (three p j σ zm zh Cn h)) := h1.symm
    have h3 := miss_of (three_closed zm zh _) (disjoint_left.1 h2 ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
    exact N7_2Girsanov.through_eq_self_of_disjoint h3
  have hv : ∀ᵐ h ∂w.field p.q, h ∈ L ⁻¹' B → H \ cutSet zm zh (L h) = H \ ((headOf (ruleOf S) (graphPath p.q w h)).finiteTrace ∪ cutSet zm zh (L h)) := by
    filter_upwards [hLe, hte] with h a b hh
    have h1 := key a b.2.2.1 hh
    have h2 : (headOf (ruleOf S) (graphPath p.q w h)).finiteTrace ⊆ cutSet zm zh (L h) := by
      rw [← head_rule b.2.2.2, ← h1, a]; exact subset_union_right
    rw [union_eq_self_of_subset_left h2]
  have hag := agree_on k₂ k s₂ hA hv
  have hodd := N43_5Fin.oddStep (w.field p.q) (w.mean p.q) _ _ _ _ _ M hmn hgff k₁ k s₁ (R₀.thin.mono fun h a => ⟨subset_union_left, a.2⟩)
  filter_upwards [hLe, hte, hv, hag, hodd, R₀.harm, R₀.int, hg.1.1, hRep p hp j σ zm zh hm hh Cn hCn S hS g hg] with h a b c d e f₁ f₂ f₃ f₄ hal
  have hmiss := miss_head hal
  have h1 : (record p j σ zm zh Cn S h).2 = S.head (graphPath p.q w h) := N7_2Girsanov.through_eq_self_of_disjoint hmiss
  have hhB : h ∈ L ⁻¹' B := by
    show ¬ (triSet zm zh (L h).1 ∩ (L h).2.trace).Nonempty
    rw [a, ← b.2.2.1, h1, not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty]
    exact hmiss.symm
  refine ⟨h1, fun r f hf hmf => ?_⟩
  have hset : H \ recSet zm zh (record p j σ zm zh Cn S h) = H \ ((headOf (ruleOf S) (graphPath p.q w h)).finiteTrace ∪ cutSet zm zh (L h)) := by
    rw [← c hhB, a, b.2.1]
  have hhd : S.head (graphPath p.q w h) = headOf (ruleOf S) (graphPath p.q w h) := head_rule b.2.2.2
  rw [hhd] at hf ⊢
  rw [hset] at hmf f₃
  have hO : IsOpen (H \ ((headOf (ruleOf S) (graphPath p.q w h)).finiteTrace ∪ cutSet zm zh (L h))) := by
    rw [← sdiff_inter_sdiff]
    exact (QuantumZipper.isOpen_H.sdiff (ChartChoice.isClosed_finiteTrace _)).inter (cut_open zm zh _)
  refine inherit_chart hO (sdiff_subset_sdiff_right subset_union_left) sdiff_subset f₁ f₃ (fun φ _ => N25_2.regular_apply f₂ φ) (fun φ _ => ?_) e hf hmf
  rw [d hhB, a]
  exact f₄ φ

end IGBlueprint.Lib.N78_Myr
