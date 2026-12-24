import IGBlueprint.Lib.N78_MxwStp
import IGBlueprint.Lib.N78_McoCon
import IGBlueprint.Lib.N79_1RulPstStp
import IGBlueprint.Lib.N7_2Girsanov
import IGBlueprint.Lib.DefectA06Cut
import IGBlueprint.Lib.N77_3FinSpb
import IGBlueprint.Lib.S2_N11_4GateMarkov
import IGBlueprint.Lib.N78_Mae
import IGBlueprint.Lib.N17_2Ends
import IGBlueprint.Lib.N78_MpkLaw

/-!
# Node 78.1, `ChordStepB`: the picture on a fibre

`alive_fibre`: whether the line is stopped before the edge, and its head, are read from the lines and the head up to the lines. `ae_line`: seed lines of any angle.
`alive_null`, `rest_meas`: measurability of the event and of the rest up to the edge.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mxw
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf

attribute [-instance] IGBlueprint.curveTopology

theorem fin_mem (c : Curve) : c.finish ∈ c.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩

/-- A curve misses a closed set iff it does not end there when it is stopped there. -/
theorem miss_iff {c : Curve} {K : Set Sph} (hK : IsClosed K) : Disjoint c.trace K ↔ (c.through K).finish ∉ K := by
  constructor
  · intro h
    rw [N7_2Girsanov.through_eq_self_of_disjoint h]
    exact disjoint_left.1 h (fin_mem c)
  · intro h
    refine disjoint_left.2 fun z hz hzK => ?_
    obtain ⟨t, ht, rfl⟩ := hz
    rw [N79_1RulPst.through_finish] at h
    exact h (N79_1RulPst.first_hit hK ht hzK).1

theorem trace_sub_three (zm zh : ℂ) (k : Three) : IsClosed (threeTrace zm zh k) :=
  ((N9_8.isClosed_trace _).union (N9_8.isClosed_trace _)).union (N9_8.isClosed_trace _)

/-- **Event and head are the same on a fibre.** -/
theorem alive_fibre {S : Stop} {X X' : Curve} {TT E : Set Sph} (hT : IsClosed TT) (hTE : TT ⊆ E) (ha : S.alive E X)
    (hf : X'.finish ∉ half) (he : (S.head X').through TT = (S.head X).through TT) :
    S.alive E X' ∧ S.head X' = S.head X ∧ (S.head X).through TT = S.head X := by
  cases S with
  | none =>
    refine ⟨ha, rfl, N7_2Girsanov.through_eq_self_of_disjoint ?_⟩
    show Disjoint (Curve.const (pt 0)).trace TT
    rw [DefectA06.trace_const, disjoint_singleton_left]
    exact fun h => ha (hTE h)
  | some S =>
    obtain ⟨hl, hd, ht⟩ := ha
    have e1 : Stop.head (some S) X = S.cut X := ite_eq_left hl.1
    have hdT : Disjoint (S.cut X).trace TT := hd.mono_right hTE
    have e2 := N7_2Girsanov.through_eq_self_of_disjoint hdT
    rw [e1, e2] at he
    have hd' : Disjoint (Stop.head (some S) X').trace TT := by
      rw [miss_iff hT, he]
      exact disjoint_left.1 hdT (fin_mem _)
    rw [N7_2Girsanov.through_eq_self_of_disjoint hd'] at he
    have hX' : X' ∈ S.hits := by
      by_contra h
      have e3 : Stop.head (some S) X' = X' := ite_eq_right h
      rw [e3] at he
      exact hf (he ▸ ht)
    have e3 : Stop.head (some S) X' = S.cut X' := ite_eq_left hX'
    rw [e3] at he
    refine ⟨⟨⟨hX', fun h => hf ?_⟩, he ▸ hd, he ▸ ht⟩, by rw [e3, e1, he], by rw [e1, e2]⟩
    rw [← h, he]; exact ht

theorem goes_of_alive {S : Stop} {E : Set Sph} {X : Curve} (h : S.alive E X) : goes S X := by
  cases S with
  | none => trivial
  | some S => exact ⟨h.1, h.2.2⟩

theorem alive_mono {S : Stop} {E T : Set Sph} {X : Curve} (hT : T ⊆ E) (h : S.alive E X) : S.alive T X := by
  cases S with
  | none => exact fun h1 => h (hT h1)
  | some S => exact ⟨h.1, h.2.1.mono_right hT, h.2.2⟩

/-- The head of a live line misses the edge. -/
theorem head_miss {S : Stop} {E : Set Sph} {X : Curve} (h : S.alive E X) : Disjoint (S.head X).trace E := by
  cases S with
  | none =>
    show Disjoint (Curve.const (pt 0)).trace E
    rw [DefectA06.trace_const, disjoint_singleton_left]; exact h
  | some S =>
    rw [show Stop.head (some S) X = S.cut X from ite_eq_left h.1.1]; exact h.2.1

variable {q θ : ℝ} {w : Word} {z : ℂ}

/-- Seed lines of any angle stay in the closed half plane and end on its boundary. -/
theorem ae_line (hq : flowing q) (hz : z ∈ H) : ∀ᵐ h ∂w.field q, LineOK z (seedLine q w z θ h) := by
  have hW := N62_2Fin.ae_wlk (θ := θ) hq (N7_1H.stepsOf_valid q w) hz
  rw [N43_2Fin.law_stepsOf w] at hW
  filter_upwards [hW, N78_Mco.seed_finish (θ := θ) (w := w) hq hz] with h ⟨p, h1⟩ h2
  refine ⟨?_, h2⟩
  show (seedCurve q w z θ h).trace ⊆ _
  rw [show seedCurve q w z θ h = halfPath q θ (N7_1H.stepsOf q w) z h from congrFun (N78_Mpk.seedCurve_eq hz) h]
  intro x hx
  rcases (h1.trace x).1 hx with e | e | ⟨s, hs, e⟩
  · exact e ▸ h1.front.1
  · exact e ▸ subset_closure ⟨z, hz, rfl⟩
  · exact e ▸ subset_closure ⟨_, (N43_2Fin.path_of_fine h1.fine).maps hs, rfl⟩

variable {ν : Measure HField} {K : HField → Three} {X : HField → Curve} {E : Three → Set Sph}

theorem half_meas : MeasurableSet half := (OnePoint.isOpenEmbedding_coe.isOpenMap _ QuantumZipper.isOpen_H).measurableSet

section generic
variable {T : Type} [MeasurableSpace T] {e : T → Set Sph} {Φ : T × Curve → Curve}

theorem live_gen (h1 : MeasurableSet {z : T × Sph | z.2 ∈ e z.1}) (h2 : Measurable Φ) {f : Curve → Curve} (hf : Measurable f)
    {L : Set Curve} (hL : MeasurableSet L) :
    MeasurableSet {z : T × Curve | z.2 ∈ L ∧ (Φ (z.1, f z.2)).finish ∉ e z.1 ∧ (f z.2).finish ∈ half} := by
  have g1 : Measurable fun z : T × Curve => (z.1, f z.2) := measurable_fst.prodMk (hf.comp measurable_snd)
  have m1 : Measurable fun z : T × Curve => (z.1, (Φ (z.1, f z.2)).finish) := measurable_fst.prodMk (N1_1.measurable_finish.comp (h2.comp g1))
  have a1 : MeasurableSet {z : T × Curve | z.2 ∈ L} := measurable_snd hL
  have a3 : MeasurableSet {z : T × Curve | (f z.2).finish ∈ half} := (N1_1.measurable_finish.comp (hf.comp measurable_snd)) half_meas
  exact a1.inter ((m1 h1).compl.inter a3)

theorem join_meas (h2 : Measurable Φ) {μ : Measure HField} {A : Set HField}
    {k : HField → T} {f : HField → Curve} (hk : AEMeasurable k μ) (hf : AEMeasurable f (μ.restrict A)) : AEMeasurable (fun h => Φ (k h, f h)) (μ.restrict A) :=
  h2.comp_aemeasurable (hk.restrict.prodMk hf)

end generic

theorem live_set (hE : EdgeMeas E) {S : PrefixStop} (hS : S.Valid) :
    MeasurableSet {z : Three × Curve | z.2 ∈ S.live ∧ ((S.cut z.2).through (E z.1)).finish ∉ E z.1 ∧ (S.cut z.2).finish ∈ half} :=
  live_gen (Φ := fun z => z.2.through (E z.1)) hE.2.1 hE.2.2 hS.2.1 (StrongMarkov.measurableSet_live hS)

theorem alive_null (hK : AEMeasurable K ν) (hX : Measurable X) (hE : EdgeMeas E) {S : Stop} (hS : S.good) :
    NullMeasurableSet {h | S.alive (E (K h)) (X h)} ν := by
  cases S with
  | none =>
    have h1 : MeasurableSet {k : Three | pt 0 ∉ E k} := (hE.2.1.preimage (measurable_id.prodMk measurable_const : Measurable fun k : Three => (k, pt 0))).compl
    exact hK.nullMeasurable h1
  | some S =>
    refine (hK.prodMk hX.aemeasurable).nullMeasurable (live_set hE hS.1) |>.congr ?_
    exact Filter.EventuallyEq.of_eq (Set.ext fun h => and_congr_right fun _ => and_congr_left fun _ => (miss_iff (hE.1 _)).symm)

theorem tail_meas (hq : ordinary q) (hw : w.ready) {S : PrefixStop} (hS : S.Valid) (h0 : StrongMarkov.c0 ∉ S.hits) :
    AEMeasurable (fun h => S.tail (graphPath q w h)) ((w.field q).restrict (graphPath q w ⁻¹' S.live)) := by
  have hX : Measurable (graphPath q w) := (N15_6.fieldGraph_graphPath hq.1 hw.1).1
  obtain ⟨-, -, -, -, ht⟩ := N11_4Gate.prefix_core hq hw hS h0 (Q := fun _ => True) (Eventually.of_forall fun _ _ _ _ => trivial)
  rw [← N78_Mae.graph_law hq.1 hw.1, Measure.restrict_map hX (StrongMarkov.measurableSet_live hS)] at ht
  exact ht.comp_measurable hX

theorem rest_meas₀ (hq : ordinary q) (hw : w.ready) {S : Stop} (hS : S.good) (e : HField → Set Sph) :
    AEMeasurable (fun h => S.rest (graphPath q w h)) ((w.field q).restrict {h | S.alive (e h) (graphPath q w h)}) := by
  cases S with
  | none => exact (N15_6.fieldGraph_graphPath hq.1 hw.1).1.aemeasurable
  | some S => exact (tail_meas hq hw hS.1 hS.2).mono_measure (Measure.restrict_mono (fun h hh => hh.1) le_rfl)

theorem rest_meas (hq : ordinary q) (hw : w.ready) (hK : AEMeasurable K (w.field q)) (hE : EdgeMeas E) {S : Stop} (hS : S.good) :
    AEMeasurable (fun h => (S.rest (graphPath q w h)).through (E (K h))) ((w.field q).restrict {h | S.alive (E (K h)) (graphPath q w h)}) :=
  join_meas (Φ := fun z => z.2.through (E z.1)) hE.2.2 hK (rest_meas₀ hq hw hS fun h => E (K h))

end IGBlueprint.Lib.N78_Mxw
