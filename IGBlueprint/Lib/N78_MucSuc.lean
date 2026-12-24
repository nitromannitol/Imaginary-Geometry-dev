import IGBlueprint.Lib.N78_MucCrs
import IGBlueprint.Lib.N78_1FinHdt

/-!
# Node 78.1: the success outcomes are good data for `held_aemeasurable_good`

`held_clauses`: the cut of a success has `stubMark` and its full paths are proper. `seen_success_of`: the crossing read from the full path is the
crossing of the trial (the words of `seen_success` of MeansFlowRoot.lean, 43f34445, l. 853).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.E3

open IGBlueprint.Lib.N78_Muc

variable {p : PairParameters} {P J : Measure DirectedPair} {e : Exp}

/-- The two clauses which `held_aemeasurable_good` asks beside those of `held_success`. -/
theorem held_clauses (hp : p.good) (hP : OrderedResampling p P) (hJ : J = P) (S : Source p J e) {δ : Decor} {u D : ℝ}
    (hae : AEMeasurable (S.trial δ u D) S.μ) (j : Bool) :
    ∀ᵐ z ∂(onSuccess (S.R δ u D)).map (heldOf j), z.2.1.stubMark ∧ z.2.2 ∈ properCurves := by
  obtain ⟨_, _, _, hq⟩ := success_reader S hae (a := fun x => (x.data, pr x.full j)) (k := fun _ => ())
    (measurable_trial_data.prodMk ((measurable_pr j).comp measurable_trial_full))
    measurable_const code_curve.1 code_curve.2 (won_ae hp hP hJ S δ u D) fun _ _ _ _ _ => rfl
  have h := hq (fun z _ => z.1.stubMark ∧ z.2 ∈ properCurves) fun t ht => ⟨ht.stubMark, ht.proper j⟩
  have e1 : (fun x : OuterTrial => (x.data, pr x.full j)) = Prod.snd ∘ heldOf j := rfl
  rw [e1, ← Measure.map_map measurable_snd (measurable_heldOf j)] at h
  exact ae_of_ae_map measurable_snd.aemeasurable h

/-- **`seen_success`**: the crossing of a success is the one read from the held path. -/
theorem seen_success_of (hp : p.good) (hP : OrderedResampling p P) (hJ : J = P) (S : Source p J e) {δ : Decor} {u D : ℝ}
    (hae : AEMeasurable (S.trial δ u D) S.μ) (j : Bool) :
    ∀ᵐ z ∂(onSuccess (S.R δ u D)).map (seenOf j), z.1.marked ∧ HeldPath z.1 z.2.2 (!j) ∧ heldCross z.1 j z.2.1 = z.2.2 := by
  obtain ⟨_, _, _, hq⟩ := success_reader S hae (a := seenOf j) (k := fun _ => ()) (measurable_seenOf j) measurable_const
    (c := (Prod.map encodeCut id : AnnularCut × (Curve × Curve) → CutCode × (Curve × Curve))) code_curve.1 code_curve.2
    (won_ae hp hP hJ S δ u D) fun _ _ _ _ _ => rfl
  refine hq (fun z _ => z.1.marked ∧ HeldPath z.1 z.2.2 (!j) ∧ heldCross z.1 j z.2.1 = z.2.2) fun t ht => ?_
  have hA : HeldCross t.data j (pr t.full j) (pr t.crossing j) := by
    cases j
    · exact ⟨⟨t.crossing.2, ht.cross.1.1⟩, ht.cross.2.2.2.1⟩
    · exact ⟨⟨t.crossing.1, ht.cross.1.1⟩, ht.cross.2.2.2.2.1⟩
  exact ⟨ht.marked, hA.1, cross_one ht.marked ht.stubMark (ht.proper j) hA (Classical.epsilon_spec (p := HeldCross t.data j (pr t.full j)) ⟨_, hA⟩)⟩

end IGBlueprint.E3
