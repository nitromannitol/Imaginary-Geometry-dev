import IGBlueprint.Lib.N7_3FinDone

/-!
# Node 7.3: a pass with regular stages is good

`st_all`: the cursors of a pass whose stages are regular are in the state `St` until the pass ends.
`exists_end`: the pass ends. `end_at`: the pass is good, and the noise and the remaining wall are read
off the last chart.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Classical NNReal ENNReal

namespace IGBlueprint.Lib.N7_3Fin

open IGBlueprint
open N17_2Chart (aff)

/-- The stages used by the pass are regular. -/
def Regular (p : Pass) : Prop :=
  ∀ n, (p.cursor n).done = false → (p.cursor n).w.ready →
    Fit p.side (p.cursor n).w (sampleStage (p.k, (p.cursor n).w, (p.cursor n).h))

variable {p : Pass}

theorem cursor_succ (p : Pass) (n : ℕ) : p.cursor (n + 1) = (p.cursor n).step p.k p.side :=
  Function.iterate_succ_apply' _ _ _

theorem cursor_done {n : ℕ} (h : (p.cursor n).done = true) : ∀ m, n ≤ m → p.cursor m = p.cursor n := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m _ ih =>
    rw [cursor_succ, ih, Cursor.step, ite_eq_left h]

theorem not_done_of_succ {n : ℕ} (h : (p.cursor (n + 1)).done = false) : (p.cursor n).done = false := by
  by_contra hc
  rw [Bool.not_eq_false] at hc
  rw [cursor_done hc _ (Nat.le_succ n), hc] at h
  exact Bool.noConfusion h

theorem done_of_last {n : ℕ} (h : (p.cursor n).done = false)
    (hl : isLast p.k p.side (p.cursor n)) :
    p.cursor (n + 1) = (p.cursor n).complete (lastCurve p.k p.side (p.cursor n)) := by
  rw [cursor_succ, step_last h hl]

theorem not_last {n : ℕ} (h : (p.cursor (n + 1)).done = false) :
    ¬ isLast p.k p.side (p.cursor n) := fun hl => by
  rw [done_of_last (not_done_of_succ h) hl] at h
  exact Bool.noConfusion h

theorem st_all (hk : ordinary p.k) (hu : p.data.valid) (hR : Regular p) (n : ℕ)
    (h : (p.cursor n).done = false) : St p.k p.side p.data p.field (p.cursor n) ∧
      n + (ahead (p.cursor n).w p.side).card ≤ (ahead (p.cursor 0).w p.side).card := by
  induction n with
  | zero => exact ⟨st_begin hu, (Nat.zero_add _).le⟩
  | succ n ih =>
    have h0 := not_done_of_succ h
    obtain ⟨h1, h2⟩ := ih h0
    obtain ⟨h3, h4⟩ := st_step hk h1 (hR n h0) (not_last h)
    rw [← cursor_succ] at h3 h4
    exact ⟨h3, by omega⟩

theorem exists_end (hk : ordinary p.k) (hu : p.data.valid) (hR : Regular p) :
    ∃ n, (p.cursor n).done = false ∧ (p.cursor (n + 1)).done = true := by
  by_contra hc
  push Not at hc
  have h1 : ∀ n, (p.cursor n).done = false := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => exact Bool.eq_false_iff.2 (hc n ih)
  have h2 := (st_all hk hu hR ((ahead (p.cursor 0).w p.side).card + 1) (h1 _)).2
  omega

theorem last_of_done (hk : ordinary p.k) (hu : p.data.valid) (hR : Regular p) {n : ℕ}
    (h0 : (p.cursor n).done = false) (h1 : (p.cursor (n + 1)).done = true) :
    isLast p.k p.side (p.cursor n) := by
  by_contra hl
  have h3 := (st_step hk (st_all hk hu hR n h0).1 (hR n h0) hl).1.run
  rw [← cursor_succ, h1] at h3
  exact Bool.noConfusion h3

theorem length_eq {n : ℕ} (h0 : (p.cursor n).done = false) (h1 : (p.cursor (n + 1)).done = true) :
    p.length = n + 1 := by
  refine le_antisymm (Nat.sInf_le h1) ?_
  by_contra hc
  have hne : {n | (p.cursor n).done = true}.Nonempty := ⟨n + 1, h1⟩
  have h2 : (p.cursor p.length).done = true := Nat.sInf_mem hne
  rw [← cursor_done h2 n (by omega), h0] at h2
  exact Bool.noConfusion h2

/-- **The end of a pass with regular stages.** -/
theorem end_at (hk : ordinary p.k) (hu : p.data.valid) (hR : Regular p) {n : ℕ}
    (h0 : (p.cursor n).done = false) (h1 : (p.cursor (n + 1)).done = true) :
    p.good ∧ p.arc = (p.cursor n).past.join
        ((lastCurve p.k p.side (p.cursor n)).map (p.cursor n).chart) ∧
    ∃ a b : ℝ, 0 < a ∧
      EqOn p.retained.chart ((p.cursor n).chart ∘ lastChart p.k p.side (p.cursor n) ∘ aff a b)
        (closure half) ∧
      p.noise = pullAdd hWin (fun z => (a : ℂ) * z + b) (fun _ => 0)
        (lastField p.k p.side (p.cursor n)) ∧
      ∃ S : Set ℝ, S.Finite ∧ ∀ y ∉ S,
        (passWord p.k p.side p.remaining).heights p.k y =
          lastHeights p.k p.side (p.cursor n) (a * y + b) := by
  have hl := last_of_done hk hu hR h0 h1
  have harc : p.arc = (p.cursor n).past.join
      ((lastCurve p.k p.side (p.cursor n)).map (p.cursor n).chart) := by
    unfold Pass.arc
    rw [length_eq h0 h1, done_of_last h0 hl]
    rfl
  obtain ⟨⟨g1, g2, g3, g4, g5, g6, g7⟩, g8⟩ :=
    st_end hk (st_all hk hu hR n h0).1 (hR n h0) hl rfl rfl rfl rfl harc
  exact ⟨⟨⟨n + 1, h1⟩, g1, g2, g3, g4, g5, g6, g7⟩, harc, g8⟩

end IGBlueprint.Lib.N7_3Fin
