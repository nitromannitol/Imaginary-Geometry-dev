import IGBlueprint.Lib.N63_3FinSeg
import IGBlueprint.Lib.N62_4RestartCarrier
import IGBlueprint.Lib.N4_6BoundaryContinuation

/-!
# Node 63.3: continuation at real points, uniformly in the views

`Cnt k V s v w a h`: what 4.6 uses about one sample, when the restarts at the landings lie in the set `V` of `launch_unique`.
`cnt_ae`: almost every sample has it. `cnt_step`: the second clause of 4.6 for two samples, with views which are chosen after the samples.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Classical NNReal ENNReal

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE InteractingSLE.LocalExt
open IGBlueprint.Lib.N4_6ReceiverIndex IGBlueprint.Lib.N4_6ReceiverCharts IGBlueprint.Lib.N4_6ReceiverSample
open IGBlueprint.Lib.N4_6HistoryRead IGBlueprint.Lib.N4_6TurnGraph IGBlueprint.Lib.N4_6Active IGBlueprint.Lib.N2_8

variable {k v : ℝ} {s : Side}

/-- One graph for all launches on the nests of 4.6. -/
def Uni (k : ℝ) (V : Set (Word × (Curve × HField))) : Prop :=
  ∀ p ∈ V, ∀ q ∈ V, ∀ (j : FlaredIndex) (w₀ : Word) (n : ℤ) (A B : Launch), A.word = p.1 → B.word = q.1 → A.valid (nest j) → B.valid (nest j) →
    (turnLaunch w₀ n).matchesOn (nest j) k A → (turnLaunch w₀ n).matchesOn (nest j) k B →
    A.localField (nest j) k p.2.2 = B.localField (nest j) k q.2.2 → A.segment (nest j) p.2.1 = B.segment (nest j) q.2.1

/-- The sample of a stage for 4.6. -/
structure Cnt (k : ℝ) (V : Set (Word × (Curve × HField))) (s : Side) (v : ℝ) (w : Word) (a : Stage) (h : HField) : Prop where
  gen : a.generated
  cont : Continuous a.W
  zero : a.W 0 = 0
  life : 0 < a.life
  simple : SimpleStage a
  evol : ∃ B : ℝ≥0 → ℝ, IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR a.W (fun i => a.toDrive.left w i) (fun j => a.toDrive.right w j) B a.life
  land : ∀ t : ℝ≥0, a.landingEnd w s v t →
    ∃ K : DrivingHist w.left.length w.right.length, ∃ b : Stage,
      histPrefix K = a.segment t ∧ histChart K = N37_3.lchart a.toDrive.realDriver t ∧
      b.generated ∧ Continuous b.W ∧ b.W 0 = 0 ∧ b.life = a.life-t ∧
      (∀ u : ℝ≥0, (u : ℝ≥0∞) < b.life → b.W u = a.W (t+u)-a.W t) ∧
      b.path = a.liftedFuture t ∧ (a.reword w t,(b.path,a.active k h t)) ∈ V

/-- **Almost every sample.** -/
theorem cnt_ae (hk : ordinary k) {V : Set (Word × (Curve × HField))} (hV : MeasurableSet V)
    (hf : ∀ w, w.ready → ∀ᵐ x ∂paired k w, (w, x) ∈ V) {w : Word} (hw : w.ready) (s : Side) (v : ℝ) :
    ∀ᵐ p ∂coupled k w, Cnt k V s v w p.1 p.2 := by
  filter_upwards [N4_6BankSample.ae_bank_stage hk hw, N62_4.ae_landing_carrier hk.1 hw.1 (s := s) (v := v) hV hf] with p h1 h2
  exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2, h2⟩

/-- The graph read from the samples in `V`. -/
def ref (k v : ℝ) (s : Side) (V : Set (Word × (Curve × HField))) : ReferenceGraphs := fun j φ =>
  if h : ∃ q : (Word × (Curve × HField)) × Launch, q.1 ∈ V ∧ q.2.word = q.1.1 ∧ q.2.valid (nest j.1) ∧
      (turnLaunch (Word.one s 0 v) j.2).matchesOn (nest j.1) k q.2 ∧ q.2.localField (nest j.1) k q.1.2.2 = φ then
    h.choose.2.segment (nest j.1) h.choose.1.2.1
  else Curve.const pole

theorem ref_eq {V : Set (Word × (Curve × HField))} (hU : Uni k V) {p : Word × (Curve × HField)} (hp : p ∈ V) {j : FlaredIndex × ℤ} {L : Launch}
    (h1 : L.word = p.1) (h2 : L.valid (nest j.1)) (h3 : (turnLaunch (Word.one s 0 v) j.2).matchesOn (nest j.1) k L) :
    ref k v s V j (L.localField (nest j.1) k p.2.2) = L.segment (nest j.1) p.2.1 := by
  have h : ∃ q : (Word × (Curve × HField)) × Launch, q.1 ∈ V ∧ q.2.word = q.1.1 ∧ q.2.valid (nest j.1) ∧
      (turnLaunch (Word.one s 0 v) j.2).matchesOn (nest j.1) k q.2 ∧ q.2.localField (nest j.1) k q.1.2.2 = L.localField (nest j.1) k p.2.2 :=
    ⟨(p, L), hp, h1, h2, h3, rfl⟩
  unfold ref
  rw [dite_eq_left h]
  obtain ⟨g1, g2, g3, g4, g5⟩ := h.choose_spec
  exact hU _ g1 p hp j.1 (Word.one s 0 v) j.2 _ L g2 h1 g3 h2 g4 h3 g5

/-- **The sample passes all tests.** -/
theorem Cnt.bank {V : Set (Word × (Curve × HField))} (hU : Uni k V) {C : Cap} {A : BankView} {D : ∀ i : DiskIndex C, DiskCharts C A i}
    (R : ∀ i : ChartIndex C, ReceiverCharts C A A.w i (D i.1)) {a : Stage} {h : HField} (H : Cnt k V s v A.w a h) :
    BankSample R (ref k v s V) k v s a h := by
  refine ⟨H.gen, H.cont, H.zero, H.life, H.simple, H.evol, fun t ht => ?_⟩
  obtain ⟨K, b, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := H.land t ht
  refine ⟨K, b, h1, h2, h3, h4, h5, h6, h7, h8, fun i L g1 g2 g3 _ _ _ => ?_⟩
  exact ref_eq hU h9 (j := i.2) g1 g2 g3

/-- **Continuation at a real point**, for views chosen after the samples. -/
theorem cnt_step {V : Set (Word × (Curve × HField))} (hU : Uni k V) {C : Cap} (hC : C.valid) {A B : BankView} (hv : -2 < v)
    (hA : A.good C v s) (hB : B.good C v s)
    (hangle : ∀ x ∈ Ioo C.l C.r, ∃ l, Tendsto A.a (𝓝[points C.inside] (x : ℂ)) (𝓝 l) ∧ Tendsto B.a (𝓝[points C.inside] (x : ℂ)) (𝓝 l))
    {a b : Stage} {h h' : HField} (ha : Cnt k V s v A.w a h) (hb : Cnt k V s v B.w b h') (hf : A.read C k h = B.read C k h') :
    BankView.agreesPast C A B a.path b.path := by
  let D (i : DiskIndex C) := Classical.choice (exists_disk_charts hC hA i)
  let D' (i : DiskIndex C) := Classical.choice (exists_disk_charts hC hB i)
  let R (i : ChartIndex C) := Classical.choice (exists_receiver_charts hC hA A.w i (D i.1))
  let S (i : ChartIndex C) := Classical.choice (exists_receiver_charts hC hB B.w i (D' i.1))
  exact N4_6BoundaryContinuation.agreesPast_of_samples hC hv hA hB hangle D D' R S (ref k v s V) (ha.bank hU R) (hb.bank hU S) hf

end IGBlueprint.Lib.N63_3Fin
