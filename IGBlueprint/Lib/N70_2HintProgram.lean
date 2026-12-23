import IGBlueprint.HitPrograms

/-! A program cut after one of its tests reads the same walk as the program itself, as long
as the program does not meet that test. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N70_2Hint

open IGBlueprint

/-- `q` is `p` cut after the test `m`: the same letters up to `m`, the same tests before
`m`, and no test from `m` on. -/
structure CutAt (p q : HitProgram) (D : HitBook) (m : ℕ) : Prop where
  letter : ∀ i ≤ m, q.letters[i]? = p.letters[i]?
  aim : ∀ i < m, q.aim D i = p.aim D i
  stop : q.aim D m = ∅
  short : q.letters.length = m + 1
  long : m + 1 ≤ p.letters.length

private theorem advance_eq (x : SwitchState) (k θ : ℝ) (a : Stage) {τ σ : ℝ≥0∞}
    (h : a.life ≤ τ) (h' : a.life ≤ σ) :
    x.advance k (θ, fun _ _ => τ) a = x.advance k (θ, fun _ _ => σ) a := by
  unfold SwitchState.advance
  simp only [min_eq_right h, min_eq_right h', h, h']

private theorem flow_eq {c c' : Outward} {m : ℕ} {i j : BoundaryTurn} (k : ℝ)
    (hs : c.state = c'.state) (hm : c.index = m) (hm' : c'.index = m)
    (hθ : i.θ = j.θ) (ht : ∀ r a, j.test r a = ⊤)
    (hno : (c.flow k i).index ≤ m ∨ (c.flow k i).state.done = true) :
    (c.flow k i).state = (c'.flow k j).state ∧
      ((c.flow k i).state.done = true ∨
        (c.flow k i).index = (c'.flow k j).index ∧ (c.flow k i).index ≤ m) := by
  simp only [Outward.flow, Outward.push, ← hs, ← hθ, ht, hm, hm'] at hno ⊢
  set a := c.state.strand k i.θ with ha
  set τ := i.test c.log a with hτ
  by_cases hle : τ ≤ a.life
  · rw [if_pos hle] at hno ⊢
    have htop : min τ a.life = ⊤ := by
      rcases hno with h | h
      · omega
      · exact of_decide_eq_true h
    have h1 : τ = ⊤ := top_le_iff.1 (htop ▸ min_le_left _ _)
    have h2 : a.life = ⊤ := top_le_iff.1 (htop ▸ min_le_right _ _)
    refine ⟨?_, Or.inl (decide_eq_true htop)⟩
    simp only [h1, h2]
  · have hlt : a.life < τ := lt_of_not_ge hle
    have h1 : min τ a.life = a.life := min_eq_right hlt.le
    have h2 : min (⊤ : ℝ≥0∞) a.life = a.life := min_eq_right le_top
    have h3 : ¬ (⊤ : ℝ≥0∞) ≤ a.life := fun h => hle (le_top.trans h)
    rw [if_neg hle, if_neg h3]
    refine ⟨?_, Or.inr ⟨rfl, le_rfl⟩⟩
    rw [advance_eq c.state k i.θ a hlt.le le_top, h1, h2]

private theorem go_eq {c c' : Outward} {m : ℕ} {i j : BoundaryTurn} (k : ℝ)
    (hs : c.state = c'.state) (hm : c.index = m) (hm' : c'.index = m)
    (hθ : i.θ = j.θ) (hside : i.atTie = j.atTie) (hw : ∀ r s, j.walk r s = ⊤)
    (hno : (c.goAlong k i).index ≤ m ∨ (c.goAlong k i).state.done = true) :
    (c.goAlong k i).state = (c'.goAlong k j).state ∧
      ((c.goAlong k i).state.done = true ∨
        (c.goAlong k i).index = (c'.goAlong k j).index ∧ (c.goAlong k i).index ≤ m) := by
  simp only [Outward.goAlong, Outward.push, ← hs, ← hθ, ← hside, hw, hm, hm'] at hno ⊢
  set s := Outward.forward (c.state.turn k i.θ) i.atTie with hsd
  set L := Outward.lengthToVertex (c.state.turn k i.θ) s with hL
  set τ := i.walk c.log s with hτ
  by_cases hle : τ ≤ L
  · rw [if_pos hle] at hno ⊢
    have htop : min τ L = ⊤ := by
      rcases hno with h | h
      · omega
      · exact of_decide_eq_true h
    have h1 : τ = ⊤ := top_le_iff.1 (htop ▸ min_le_left _ _)
    have h2 : L = ⊤ := top_le_iff.1 (htop ▸ min_le_right _ _)
    refine ⟨?_, Or.inl (decide_eq_true htop)⟩
    simp only [h1, h2]
  · have hlt : L < τ := lt_of_not_ge hle
    have h1 : min τ L = L := min_eq_right hlt.le
    have h2 : min (⊤ : ℝ≥0∞) L = L := min_eq_right le_top
    have h3 : ¬ (⊤ : ℝ≥0∞) ≤ L := fun h => hle (le_top.trans h)
    rw [if_neg hle, if_neg h3]
    refine ⟨?_, Or.inr ⟨rfl, le_rfl⟩⟩
    simp only [h1, h2]

private theorem step_eq {p q : HitProgram} {D : HitBook} {m : ℕ} (h : CutAt p q D m)
    (F : SphereMap) (k : ℝ) {c c' : Outward} (hs : c.state = c'.state)
    (hi : c.index = c'.index) (hm : c.index ≤ m) (hd : ¬ c.state.done = true)
    (hno : (p.step D F k c).index ≤ m ∨ (p.step D F k c).state.done = true) :
    (p.step D F k c).state = (q.step D F k c').state ∧
      ((p.step D F k c).state.done = true ∨
        (p.step D F k c).index = (q.step D F k c').index ∧ (p.step D F k c).index ≤ m) := by
  have hp : ¬ p.ended c := by
    rintro (h' | h')
    · exact hd h'
    · have := h.long; omega
  have hq : ¬ q.ended c' := by
    rintro (h' | h')
    · exact hd (hs ▸ h')
    · have := h.short; omega
  have hl : q.letters[c'.index]? = p.letters[c.index]? := by
    rw [← hi]; exact h.letter _ hm
  have hθ : (p.instruction D F c).θ = (q.instruction D F c').θ := by
    simp only [HitProgram.instruction, hl]
  have hside : (p.instruction D F c).atTie = (q.instruction D F c').atTie := by
    simp only [HitProgram.instruction, hl]
  have hstep : p.step D F k c = if c.state.runs k (p.instruction D F c).θ then
      c.flow k (p.instruction D F c) else c.goAlong k (p.instruction D F c) := by
    simp only [HitProgram.step, if_neg hp]
  have hstep' : q.step D F k c' = if c.state.runs k (p.instruction D F c).θ then
      c'.flow k (q.instruction D F c') else c'.goAlong k (q.instruction D F c') := by
    simp only [HitProgram.step, if_neg hq, ← hs, ← hθ]
  rw [hstep] at hno ⊢
  rw [hstep']
  rcases hm.lt_or_eq with hlt | heq
  · have hsame : q.instruction D F c' = p.instruction D F c := by
      have hl' : q.letters[c.index]? = p.letters[c.index]? := h.letter _ hm
      simp only [HitProgram.instruction, ← hs, ← hi, hl', h.aim _ hlt]
    rw [hsame]
    have e : c' = ⟨c.state, c'.log, c.index⟩ := by
      cases c'; simp only [Outward.mk.injEq]; exact ⟨hs.symm, trivial, hi.symm⟩
    set i := p.instruction D F c
    have key : ∀ d : Outward, d = ⟨c.state, c'.log, c.index⟩ →
        (c.flow k i).state = (d.flow k i).state ∧ (c.flow k i).index = (d.flow k i).index ∧
        (c.goAlong k i).state = (d.goAlong k i).state ∧
        (c.goAlong k i).index = (d.goAlong k i).index := by
      rintro d rfl
      exact ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨h1, h2, h3, h4⟩ := key c' e
    split_ifs at hno ⊢
    · exact ⟨h1, hno.symm.imp id fun hle => ⟨h2, hle⟩⟩
    · exact ⟨h3, hno.symm.imp id fun hle => ⟨h4, hle⟩⟩
  · have hstop : q.aim D c'.index = ∅ := by rw [← hi, heq]; exact h.stop
    have ht : ∀ r a, (q.instruction D F c').test r a = ⊤ := by
      intro r a; simp [HitProgram.instruction, hstop, HitProgram.firstHit]
    have hw : ∀ r s, (q.instruction D F c').walk r s = ⊤ := by
      intro r s; simp [HitProgram.instruction, hstop, HitProgram.firstHit]
    split_ifs at hno ⊢
    · exact flow_eq k hs heq (hi ▸ heq) hθ ht hno
    · exact go_eq k hs heq (hi ▸ heq) hθ hside hw hno

/-- The cut program reads the same state as the program, if the program never leaves the
test `m` behind before it is done. -/
theorem result_state_eq {p q : HitProgram} {D : HitBook} {m : ℕ} (h : CutAt p q D m)
    (F : SphereMap) (k : ℝ) (c : Outward)
    (hno : ∀ n, (p.atStep D F k c n).index ≤ m ∨ (p.atStep D F k c n).state.done = true) :
    (p.result D F k c).state = (q.result D F k c).state := by
  have hsucc : ∀ (r : HitProgram) (n : ℕ),
      r.atStep D F k c (n+1) = r.step D F k (r.atStep D F k c n) := by
    intro r n
    simp only [HitProgram.atStep, Function.iterate_succ_apply']
  have inv : ∀ n, (p.atStep D F k c n).state = (q.atStep D F k c n).state ∧
      ((p.atStep D F k c n).state.done = true ∨
        (p.atStep D F k c n).index = (q.atStep D F k c n).index ∧
          (p.atStep D F k c n).index ≤ m) := by
    intro n
    induction n with
    | zero => exact ⟨rfl, Or.inr ⟨rfl, Nat.zero_le _⟩⟩
    | succ n ih =>
      have hn := hno (n+1)
      rw [hsucc] at hn
      rw [hsucc, hsucc]
      obtain ⟨hs, hd | ⟨hi, hm⟩⟩ := ih
      · have e1 : p.step D F k (p.atStep D F k c n) = p.atStep D F k c n :=
          if_pos (Or.inl hd)
        have e2 : q.step D F k (q.atStep D F k c n) = q.atStep D F k c n :=
          if_pos (Or.inl (hs ▸ hd))
        rw [e1, e2]
        exact ⟨hs, Or.inl hd⟩
      by_cases hd : (p.atStep D F k c n).state.done = true
      · have e1 : p.step D F k (p.atStep D F k c n) = p.atStep D F k c n :=
          if_pos (Or.inl hd)
        have e2 : q.step D F k (q.atStep D F k c n) = q.atStep D F k c n :=
          if_pos (Or.inl (hs ▸ hd))
        rw [e1, e2]
        exact ⟨hs, Or.inl hd⟩
      exact step_eq h F k hs hi hm hd hn
  have hend : {n | p.ended (p.atStep D F k c n)} = {n | q.ended (q.atStep D F k c n)} := by
    ext n
    obtain ⟨hs, hd | ⟨hi, hm⟩⟩ := inv n
    · exact iff_of_true (Or.inl hd) (Or.inl (hs ▸ hd))
    · change (_ ∨ _) ↔ (_ ∨ _)
      rw [hs]
      have h1 := h.long
      have h2 := h.short
      exact or_congr_right (iff_of_false (by omega) (by omega))
  change (p.atStep D F k c (sInf {n | p.ended (p.atStep D F k c n)})).state =
    (q.atStep D F k c (sInf {n | q.ended (q.atStep D F k c n)})).state
  rw [← hend]
  exact (inv _).1

end IGBlueprint.Lib.N70_2Hint
