import IGBlueprint.Lib.N69_1FinRchDef
import IGBlueprint.Lib.N69_1FinDic
import IGBlueprint.Lib.N69_1FinSam

/-!
# Node 69.1 for any alphabet: the programs in one gap

The lemmas of `N69_1FinRun`, `N69_1FinSam`, `N69_1FinChn` on the pool of the programs, for the pool of any alphabet; the proofs are the same.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_1Rch

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_4Fin IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N47_3Fin (planOf planOf_length planOf_get mem_planOf hitTurn hitTurn_valid after mv)
open IGBlueprint.Lib.N42_3Fin (hK_dual chord)
open IGBlueprint.Lib.N69_1Fin (Prg ae_plan tb sg sg_mono run_at first_go hit_empty tr_map ae_out on_chord wall_chord chord_same)

variable {A : Set ℝ} [Alph A] {K : ℝ} {D : HitBook} {F : SphereMap} {q : HitProgram} {G : HField}

theorem countable_pool : (Pool A).Countable := by
  have : Countable A := (Alph.count (A := A)).to_subtype
  let f : A × HitName → ℝ × HitName := fun q => ((q.1 : ℝ), q.2)
  let F : List (A × HitName) × Option A → HitProgram := fun q => ⟨q.1.map f, q.2.map (fun x : A => (x : ℝ))⟩
  refine (countable_range F).mono fun p hp => ?_
  have h2 : p.tests ∈ range (List.map f) := by
    rw [Set.range_list_map]
    intro x hx
    exact ⟨(⟨x.1, hp.1.2 x.1 (List.mem_append_left _ (List.mem_map_of_mem hx))⟩, x.2), rfl⟩
  obtain ⟨l, hl⟩ := h2
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hp.2
  refine ⟨(l, some ⟨x, hp.1.2 x (List.mem_append_right _ (by simp [hx]))⟩), ?_⟩
  simp only [F, hl, Option.map_some]
  rw [← hx]

theorem str_abs {θ : ℝ} (h : θ ∈ A) : |θ - π| < π / 2 := by
  have h1 : θ ∈ Ioo (π / 2) (3 * π / 2) := Alph.strict h
  rw [abs_lt]; constructor <;> linarith [h1.1, h1.2]

theorem plan_abs (hq : q ∈ Pool A) : ∀ i ∈ planOf q D F, |i.θ| < π / 2 := fun i hi => by
  obtain ⟨j, hj, rfl⟩ := mem_planOf hi
  refine str_abs (A := A) (hq.1.2 _ ?_)
  rw [List.getElem?_eq_getElem hj]; exact List.getElem_mem hj

theorem pool_valid (hF : ContinuousOn F half) (hq : q ∈ Pool A) : (planOf q D F).valid := by
  refine N47_2Fin.plan_valid (fun h => hq.1.1 ?_) (fun i hi => ?_) fun i hi => (plan_abs hq i hi).le
  · rw [← List.length_eq_zero_iff, ← planOf_length (D := D) (F := F), h]; rfl
  · obtain ⟨j, -, rfl⟩ := mem_planOf hi
    exact hitTurn_valid hF _ _

theorem ae_prg (hK : 4 < K) (hF : ContinuousOn F half) : ∀ᵐ G ∂(wallB K).law, ∀ q ∈ Pool A, Prg K (planOf q D F) G :=
  (ae_ball_iff (countable_pool (A := A))).2 fun _ hq => ae_plan hK (pool_valid hF hq) (plan_abs hq)

omit [Alph A] in
theorem ended_done (hq : q ∈ Pool A) {n : ℕ} (he : (sg K (planOf q D F) G n).ended (planOf q D F)) : (sg K (planOf q D F) G n).state.done = true := by
  have e : after (planOf q D F) [] = planOf q D F := (List.map_congr_left fun i _ => rfl).trans (List.map_id _)
  have hc := N47_3Fin.planOf_complete (D := D) (F := F) hq.2 []
  rw [e] at hc
  exact he.elim id fun h => complete_done hc _ h

/-- **A program ends at the pole.** -/
theorem prg_facts (hK : 4 < K) (hF : Chart F) (hq : q ∈ Pool A) {h : HField} (hP : Prg K (planOf q D F) (centeredOut (dual K) h)) :
    (runG D K F q h).state.done = true ∧ (wayG D K F q h).Simple ∧ (wayG D K F q h).start = pt 0 ∧ (wayG D K F q h).finish = pole ∧
      (wayG D K F q h).trace ⊆ closure half := by
  obtain ⟨N, h1, h2, -⟩ := run_at hK hF hP
  have h3 := hP.path.st N
  have h4 := ended_done hq h2
  unfold wayG
  rw [h1]
  refine ⟨h4, h3.tame.simple ⟨pt 0, ?_, pole, ?_, (OnePoint.infty_ne_coe _).symm⟩, h3.tame.start, h3.dead h4, h3.tame.sub⟩
  · rw [← h3.tame.start]; exact N7_3Fin.start_mem _
  · rw [← h3.dead h4]; exact N7_3Fin.finish_mem _

omit [Alph A] in
theorem held_in {θ : ℝ} (hθ : θ ∈ A) : held θ ∈ Pool A := ⟨⟨by simp [held, HitProgram.letters], fun θ' h' => by
    simp only [held, HitProgram.letters, List.map_nil, Option.toList_some, List.nil_append, List.mem_singleton] at h'; exact h' ▸ hθ⟩, rfl⟩

/-- **A program which misses its first test.** -/
theorem same_prg (hK : 4 < K) (hF : Chart F) (hq : q ∈ Pool A) {h : HField} (hP : ∀ p ∈ Pool A, Prg K (planOf p D F) (centeredOut (dual K) h))
    {θ : ℝ} {j : HitName} {l : List (ℝ × HitName)} (ht : q.tests = (θ, j) :: l)
    (hd : Disjoint ((wayG D K F (held θ) h).map F).trace (pt '' D.tests j) ∨ Disjoint ((wayG D K F q h).map F).trace (pt '' D.tests j)) :
    wayG D K F q h = wayG D K F (held θ) h := by
  have hl : q.letters = θ :: (l.map Prod.fst ++ q.last.toList) := by unfold HitProgram.letters; rw [ht]; rfl
  have hθ : θ ∈ A := hq.1.2 θ (by rw [hl]; exact List.mem_cons_self)
  have hq' := held_in hθ
  have ha : q.aim D 0 = pt '' D.tests j := by unfold HitProgram.aim; rw [ht]; rfl
  have ha' : (held θ).aim D 0 = ∅ := rfl
  obtain ⟨-, -, -, -, hs⟩ := prg_facts hK hF hq (hP q hq)
  obtain ⟨-, -, -, -, hs'⟩ := prg_facts hK hF hq' (hP _ hq')
  obtain ⟨N, a1, a2, a3⟩ := run_at hK hF (hP q hq)
  obtain ⟨N', b1, b2, b3⟩ := run_at hK hF (hP _ hq')
  have P1 := hP q hq
  have P2 := hP _ hq'
  generalize centeredOut (dual K) h = G at *
  obtain ⟨c1, c2, c3, c4, c5⟩ := first_go (v := []) hK hF (q := q) (θ := θ) (by rw [hl]; exact Nat.succ_pos _) (by rw [hl]; rfl) P1
  obtain ⟨-, -, d3, d4, -⟩ := first_go (v := []) hK hF (q := held θ) (θ := θ) Nat.one_pos rfl P2
  obtain ⟨e1, e2, e3⟩ := d4 (by rw [ha']; exact hit_empty _)
  have hN' : N' = 1 := by
    refine le_antisymm (not_lt.1 fun h1 => b3 1 h1 (Or.inl e1)) (Nat.one_le_iff_ne_zero.2 fun h1 => d3 (h1 ▸ b2))
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.2 fun h1 => c3 (h1 ▸ a2)
  have w1 : wayG D K F q h = (sg K (planOf q D F) G N).state.past := by unfold wayG; rw [a1]
  have w2 : wayG D K F (held θ) h = (sg K (planOf (held θ) D F) G 1).state.past := by unfold wayG; rw [b1, hN']
  rw [tr_map (hF.cont.mono hs), tr_map (hF.cont.mono hs')] at hd
  rw [ha] at c4 c5
  set X := (sg K [] G 0).state.strand (dual K) (θ - π)
  have hc : Continuous fun t => F (pt (X.η t)) :=
    hF.cont.comp_continuous (OnePoint.continuous_coe.comp c1.cont) fun t => N47_3Fin.mem_cl (N47_3Fin.eta_im c1 t)
  by_cases hT : HitProgram.firstHit (pt '' D.tests j) (fun t => F (pt (X.η t))) = ⊤
  · obtain ⟨f1, f2, -⟩ := c4 hT
    have hN1 : N = 1 := le_antisymm (not_lt.1 fun h1 => a3 1 h1 (Or.inl f1)) hN
    rw [w1, w2, hN1, f2, e2]
  · exfalso
    obtain ⟨t₀, h0⟩ : ∃ t₀, F (pt (X.η t₀)) ∈ pt '' D.tests j := by
      by_contra hn
      push Not at hn
      refine hT ?_
      unfold HitProgram.firstHit
      rw [show {t | F (pt (X.η t)) ∈ pt '' D.tests j} = ∅ from Set.eq_empty_of_forall_notMem hn, image_empty, sInf_empty]
    obtain ⟨s, -, h1, h2, -⟩ := N47_4Fin.firstHit_spec (N47_4Fin.isClosed_test D j) hc h0
    rcases hd with hd | hd
    · exact disjoint_left.1 hd ⟨_, by rw [w2]; exact e3 s, rfl⟩ h1
    · exact disjoint_left.1 hd ⟨_, by rw [w1]; exact sg_mono hK P1 hN (c5 s h2), rfl⟩ h1

/-- **The programs run on the chord.** -/
theorem chord_ae (h42 : Open42_2) (hK : narrow K) (hF : Chart F) : ∀ᵐ h ∂(criticalPair K).field K, (chordG K h).trace ⊆ closure half ∧
    ∀ q ∈ Pool A, (wayG D K F q h).trace ⊆ (chordG K h).trace := by
  have hK4 : 4 < K := hK.1
  have hF' : ContinuousOn F half := hF.cont.mono subset_closure
  have h1 := ae_out ((ae_ball_iff (countable_pool (A := A))).2 fun q hq => on_chord h42 hK4 (pool_valid (D := D) hF' hq) (plan_abs hq))
  filter_upwards [h1, ae_out (ae_prg (A := A) (D := D) hK4 hF'), ae_out (wall_chord hK4), chord_same hK] with h a1 a2 a3 ⟨b1, b2, b3⟩
  refine ⟨b1 ▸ a3.half, fun q hq => ?_⟩
  obtain ⟨N, h2, -⟩ := run_at hK4 hF (a2 q hq)
  unfold wayG
  rw [h2, b1]
  exact a1 q hq (b1 ▸ b2) (b1 ▸ b3) N

end IGBlueprint.Lib.N69_1Rch
