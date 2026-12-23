import IGBlueprint.Lib.N69_1FinRun
import IGBlueprint.Lib.N69_1FinGap
import IGBlueprint.Lib.N47_4FinVDen

/-!
# Node 69.1: a program which misses its first test

`sg_mono`: the past of a stage grows. `same_prg`: if the path of a program or the path of its first angle misses the first test, the two paths are the same.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N47_3Fin (planOf planOf_get planOf_length hitTurn robT logG robT_eq robT_empty mv)
open IGBlueprint.Lib.N42_3Fin (hK_dual)

variable {K : ℝ} {v : BoundaryPlan} {D : HitBook} {F : SphereMap} {q : HitProgram} {G : HField} {i : BoundaryTurn}

theorem held_in {θ : ℝ} (hθ : θ ∈ rationalAngles) : held θ ∈ Pool := ⟨⟨by simp [held, HitProgram.letters], fun θ' h' => by
    simp only [held, HitProgram.letters, List.map_nil, Option.toList_some, List.nil_append, List.mem_singleton] at h'; exact h' ▸ hθ⟩, rfl⟩

/-- The trace after one step. -/
theorem step_trace (hK : 4 < K) (hP : Prg K v G) {n : ℕ} (hi : i ∈ v) (hd : (sg K v G n).state.done = false)
    (hg : N42_1Fin.Good (dual K) ((sg K v G n).state.turn (dual K) i.θ) ((sg K v G n).state.strand (dual K) i.θ))
    (hl : ((sg K v G n).state.strand (dual K) i.θ).life = ⊤) :
    (ftime (sg K v G n) (dual K) i = ⊤ → ((sg K v G n).flow (dual K) i).state.past.trace =
      (sg K v G n).state.past.trace ∪ (sg K v G n).state.chart '' ((sg K v G n).state.strand (dual K) i.θ).path.trace) ∧
    (∀ t : ℝ≥0, ftime (sg K v G n) (dual K) i = t → ((sg K v G n).flow (dual K) i).state.past.trace =
      (sg K v G n).state.past.trace ∪ (sg K v G n).state.chart '' (((sg K v G n).state.strand (dual K) i.θ).segment t).trace) := by
  have hk := hK_dual hK
  have hf := ((hP.path.st n).live hd).1
  refine ⟨fun h => ?_, fun t h => ?_⟩
  · rw [N42_1Fin.flow_top h]; exact (flow_path hk hf hi hg.ok hl).2.2
  · rw [flow_fin (h ▸ ENNReal.coe_lt_top)]
    have h1 := (flow_fit hk (ang_pi hP.ang) hf hi hg.ok (t := t) (by rw [hl]; exact le_top)).2
    rw [h]; exact h1

theorem sg_mono (hK : 4 < K) (hP : Prg K v G) {m n : ℕ} (hmn : m ≤ n) : (sg K v G m).state.past.trace ⊆ (sg K v G n).state.past.trace := by
  induction n, hmn using Nat.le_induction with
  | base => exact Subset.rfl
  | succ n _ ih =>
    by_cases he : (sg K v G n).ended v
    · rw [show sg K v G (n + 1) = sg K v G n from atStage_ended n.le_succ he]; exact ih
    · obtain ⟨i, hi, -, hd, -, hg, hl, e⟩ := hP.go hK he
      obtain ⟨h1, h2⟩ := step_trace hK hP hi hd hg hl
      rw [e]
      rcases eq_or_ne (ftime (sg K v G n) (dual K) i) ⊤ with h | h
      · rw [h1 h]; exact ih.trans subset_union_left
      · rw [h2 _ (ENNReal.coe_toNNReal h).symm]; exact ih.trans subset_union_left

/-- The first hit of the first strand. -/
theorem test_zero (hF : Chart F) {A : Set Sph} (hA : IsClosed A) {θ : ℝ} {w : Word} {a : Stage} (ha : Reg w a) :
    (hitTurn F A θ).test (sg K v G 0).log a = HitProgram.firstHit A fun t => F (pt (a.η t)) := by
  show robT A (logG F []) a.η = _
  exact robT_eq (Γ := fun z : ℂ => F (pt z)) hA (hF.cont.comp OnePoint.continuous_coe.continuousOn fun z hz => N47_3Fin.mem_cl hz)
    (fun z => rfl) ha.cont (N47_3Fin.eta_im ha)

theorem chart_zero (z : ℂ) : (sg K v G 0).state.chart (pt z) = pt z := by
  show pt (z + ((0 : ℝ) : ℂ)) = pt z
  rw [Complex.ofReal_zero, add_zero]

/-- The first step of a program. -/
theorem first_go (hK : 4 < K) (hF : Chart F) {θ : ℝ} (h0 : 0 < q.letters.length) (hθ : q.letters[0]?.getD 0 = θ) (hP : Prg K (planOf q D F) G) :
    Reg ((sg K v G 0).state.turn (dual K) (θ - π)) ((sg K v G 0).state.strand (dual K) (θ - π)) ∧
    ((sg K v G 0).state.strand (dual K) (θ - π)).life = ⊤ ∧
    ¬ (sg K (planOf q D F) G 0).ended (planOf q D F) ∧
    (HitProgram.firstHit (q.aim D 0) (fun t => F (pt (((sg K v G 0).state.strand (dual K) (θ - π)).η t))) = ⊤ →
      (sg K (planOf q D F) G 1).state.done = true ∧
      (sg K (planOf q D F) G 1).state.past = (sg K v G 0).state.past.join (((sg K v G 0).state.strand (dual K) (θ - π)).path.map (sg K v G 0).state.chart) ∧
      ∀ r : ℝ≥0, pt (((sg K v G 0).state.strand (dual K) (θ - π)).η r) ∈ (sg K (planOf q D F) G 1).state.past.trace) ∧
    (∀ t : ℝ≥0, HitProgram.firstHit (q.aim D 0) (fun t => F (pt (((sg K v G 0).state.strand (dual K) (θ - π)).η t))) = t →
      pt (((sg K v G 0).state.strand (dual K) (θ - π)).η t) ∈ (sg K (planOf q D F) G 1).state.past.trace) := by
  have he : ¬ (sg K (planOf q D F) G 0).ended (planOf q D F) := by
    rintro (h | h)
    · exact Bool.noConfusion h
    · rw [planOf_length] at h; exact absurd h (not_le.2 h0)
  obtain ⟨i, hi, hidx, hd, -, hg, hl, e⟩ := hP.go hK he
  have hi' : i = hitTurn F (q.aim D 0) (θ - π) := by
    have h1 : (planOf q D F)[0]? = some i := hidx
    rw [planOf_get h0, hθ] at h1; exact (Option.some_injective _ h1).symm
  subst hi'
  have hg' : N42_1Fin.Good (dual K) ((sg K v G 0).state.turn (dual K) (θ - π)) ((sg K v G 0).state.strand (dual K) (θ - π)) := hg
  have hl' : ((sg K v G 0).state.strand (dual K) (θ - π)).life = ⊤ := hl
  have ht : ftime (sg K (planOf q D F) G 0) (dual K) (hitTurn F (q.aim D 0) (θ - π)) =
      HitProgram.firstHit (q.aim D 0) (fun t => F (pt (((sg K v G 0).state.strand (dual K) (θ - π)).η t))) := by
    unfold ftime
    rw [test_zero hF (isClosed_aim q D 0) hg.ok.reg, hl, min_top_right]; rfl
  obtain ⟨h1, h2⟩ := step_trace hK hP hi hd hg hl
  rw [ht] at h1 h2
  rw [← e] at h1 h2
  have hc : ∀ {S : Set Sph} {z : ℂ}, pt z ∈ S → pt z ∈ (sg K (planOf q D F) G 0).state.chart '' S := fun hz => ⟨_, hz, chart_zero _⟩
  refine ⟨hg'.ok.reg, hl', he, fun h => ?_, fun t h => ?_⟩
  · have e' := e
    rw [N42_1Fin.flow_top (ht.trans h)] at e'
    exact ⟨by rw [e'], by rw [e']; rfl, fun r => (h1 h).symm.subset (Or.inr (hc (mem_path hg'.ok.reg.gen r)))⟩
  · exact (h2 t h).symm.subset (Or.inr (hc (mem_segment hg'.ok.reg t le_rfl)))

/-- **A program which misses its first test.** -/
theorem same_prg (hK : 4 < K) (hF : Chart F) (hq : q ∈ Pool) {h : HField} (hP : ∀ p ∈ Pool, Prg K (planOf p D F) (centeredOut (dual K) h))
    {θ : ℝ} {j : HitName} {l : List (ℝ × HitName)} (ht : q.tests = (θ, j) :: l)
    (hd : Disjoint ((wayG D K F (held θ) h).map F).trace (pt '' D.tests j) ∨ Disjoint ((wayG D K F q h).map F).trace (pt '' D.tests j)) :
    wayG D K F q h = wayG D K F (held θ) h := by
  have hl : q.letters = θ :: (l.map Prod.fst ++ q.last.toList) := by unfold HitProgram.letters; rw [ht]; rfl
  have hθ : θ ∈ rationalAngles := hq.1.2 θ (by rw [hl]; exact List.mem_cons_self)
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

end IGBlueprint.Lib.N69_1Fin
