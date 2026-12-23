import IGBlueprint.Lib.N72_7FinFtuInd

/-!
# Node 72.7, `TurnStep` from the parts

`turnStep_of_parts`: the plans of `sim_all` for all stages are the countable set. The old program reaches `q` in some stage `M` (`FindStep`); the plan for the stage `M` is
linked there, its strand ends at `q` (`Lst`), and `EndStep` gives the run along the line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Fot.Tu

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N72_5Fin (WalkTests Full)

theorem safe_le {k m : ℝ} {b : Steps} {U : BoundaryPlan} {h : HField} (hk : flowing k) (hU : ∀ i ∈ U, ∀ j ∈ U, |i.θ - j.θ| ≤ π) (hp : Path k b U h) {M : ℕ}
    (hs : Safe m (Outward.atStage k b U h M)) : ∀ j ≤ M, Safe m (Outward.atStage k b U h j) := by
  induction M with
  | zero => intro j hj; obtain rfl := Nat.le_zero.1 hj; exact hs
  | succ M ih =>
    intro j hj
    rcases Nat.le_succ_iff.1 hj with h7 | rfl
    · exact ih (safe_prev hk hU hp hs) j h7
    · exact hs

/-- The end of the first part of a program. -/
theorem first_part {k θ : ℝ} {s : Side} {b : Steps} {v : BoundaryPlan} {g : HField} {N : ℕ}
    (h1 : ∀ n < N, ¬ (Outward.atStage k b (up v θ s) g n).ended v) (h2 : (Outward.atStage k b (up v θ s) g N).ended v) :
    (Outward.atStage k b (up v θ s) g N).state.past = cu k b v g := by
  have key : ∀ j ≤ N, Outward.atStage k b (up v θ s) g j = Outward.atStage k b v g j := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      exact N47_2Fin.atStage_append g j fun i hi => by rw [← ih i hi (hi.le.trans hj)]; exact h1 i (hi.trans_le hj)
  have h3 : Outward.count k b v g = N := by
    refine le_antisymm (Nat.sInf_le ?_) (le_csInf ⟨N, ?_⟩ fun n hn => not_lt.1 fun hlt => h1 n hlt ?_)
    · show (Outward.atStage k b v g N).ended v; rw [← key N le_rfl]; exact h2
    · show (Outward.atStage k b v g N).ended v; rw [← key N le_rfl]; exact h2
    · rw [key n hlt.le]; exact hn
  unfold cu Outward.result
  rw [h3, key N le_rfl]

/-- **Two fixed words**: `w` seen from infinity, `w'` the same data seen from `e` in the scale `κ`. The strands of the field `g` and of `tf e κ k g` are matched. If the sum
of `w` beyond `e` is `k - 4` (so that the sum of `w'` beyond `-e/κ` is `-2`), the new strand ends at the first visit of the old one to the line beyond `e`. -/
def PairStep : Prop := ∀ (k e κ : ℝ) (w w' : Word), flowing k → 0 < e → 0 < κ → w.ready → w'.ready →
  (∃ E : Set ℝ, E.Finite ∧ ∀ x ∉ E, w'.heights k x = w.heights k (mr e κ x) + if e + κ * x < 0 then 2 * π * chi k else 0) →
  ∀ r : ℝ, (∃ E : Set ℝ, E.Finite ∧ ∀ y ∉ E, e < y → w.heights k y = r) →
    ∀ᵐ g ∂w.field k, Cmp e κ (sampleStage (k, w, g)) (sampleStage (k, w', tf e κ k g)) ∧
      (r = lam k * (k - 3) → Lst e κ (sampleStage (k, w, g)) (sampleStage (k, w', tf e κ k g)))

/-- **From two fixed words to the states of the two programs**: the words and the numbers are read from the log of the new program. -/
def LiftStep : Prop := PairStep → StrandStep

/-- **`TurnStep` from its parts.** -/
theorem turnStep_of_parts (h1 : InitStep) (h2 : PairStep) (h2' : LiftStep) (h3 : TestStep) (h4 : ReadStep) (h5 : FlowStep) (h6 : WalkStep) (h7 : FindStep) (h8 : EndStep) :
    TurnStep := by
  intro k b u θ s m hk hb hU ha hθ hm hF
  obtain ⟨b', hb', hlaw, hp, h0⟩ := h1 k θ m b hk hb hm hF
  have key := fun n => sim_all (s := s) (u := u) (h2' h2) h3 h4 h5 h6 hk hb hb' hm hF hlaw hU ha hθ hp h0 n
  choose v L p W K using key
  have hV := fun n => (K n).cv.valid hU
  have hper := fun n => (K n).cv.permits (s := s) ha hθ hp
  refine ⟨b', range v, hb', countable_range v, ?_, fun S hS => ?_⟩
  · rintro _ ⟨n, rfl⟩; exact ⟨hV n, hper n⟩
  have hmt : AEMeasurable (targetField k m) b.law := (N33_1FinBd.measurable_targetField hm.ne').aemeasurable
  have a1 : ∀ᵐ h ∂b.law, ∀ n, targetField k m h ∈ S b' (up (v n) θ s) ∧ Path k b' (up (v n) θ s) (targetField k m h) :=
    ae_all_iff.2 fun n => ae_of_ae_map hmt (by rw [hlaw]; exact (hS _ _ hb' (hV n) (hper n)).and (ae_path hk hb' (hV n) (hper n)))
  have a2 := ae_all_iff.2 fun n => h2' h2 k θ m s b b' u (v n) hk hb hb' hm hF hlaw hU ha (hV n) (hper n) (K n).cv n (L n) (p n) (W n) (K n).mL (K n).mp (K n).mW (K n).sim
  filter_upwards [ae_path hk hb hU ha, a1, a2, ae_all_iff.2 fun n => (K n).sim, ae_all_iff.2 fun n => (K n).idx] with h e1 e2 e3 e4 e5 c q hA
  obtain ⟨N, M, hNM, f1, f2, hs, hidx, hrun, T, y, f3, f4, f5, f6, f7⟩ := h7 k θ m c q s b u h hk hb hU hm hF e1 hA
  have hS := e4 M hs
  have hsj := safe_le hk hU.2.2 e1 hs
  have hlen := (K M).cv.len
  have hi : (up u θ s)[(Outward.atStage k b (up u θ s) h M).index]? = some (foreverTurn θ s) := by rw [hidx]; exact up_last
  have hend := hS.lnk.end_eq (((e2 M).2.st M).live hS.lnk.live').1.geo.inf
  obtain ⟨g1, g2⟩ := f6 _ hS.lnk.pe hend
  have hrun' := (turn_ready (e1.st M) ((e2 M).2.st M) hS.lnk θ).1 hrun
  obtain ⟨T', g3, g4⟩ := (e3 M hs _ hi hrun).2 rfl T y f3 g1 f4 g2
  have hpast := first_part (k := k) (θ := θ) (s := s) (b := b') (v := v M) (g := targetField k m h) (N := N)
    (fun n hn he => by
      obtain ⟨d1, d2⟩ := e5 M n (hn.le.trans hNM) (hsj n (hn.le.trans hNM))
      rcases he with he | he
      · rw [d1] at he; exact Bool.false_ne_true he
      · rw [d2, hlen] at he; exact f1 n hn (Or.inr he))
    (by
      obtain ⟨-, d2⟩ := e5 M N hNM (hsj N hNM)
      refine Or.inr ?_
      rw [d2, hlen]
      exact f2.resolve_left fun he => by rw [(hsj N hNM).1] at he; exact Bool.false_ne_true he)
  refine ⟨v M, ⟨M, rfl⟩, (e2 M).1, ?_⟩
  rw [f7]
  exact h8 k θ m _ _ q y s b' (v M) _ _ N M T T' hk hb' (hV M) (e2 M).2 hm hA.2.1 hNM hpast (by rw [hS.idx, hidx, hlen]) hS.lnk hrun hrun'
    (e1.launch M _ hi hrun).ok f3 f4 g1 f5 g2 g3 g4

end IGBlueprint.Lib.N72_7Fin.Fot.Tu
