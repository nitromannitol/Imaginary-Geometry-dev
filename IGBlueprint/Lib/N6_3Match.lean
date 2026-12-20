import IGBlueprint.Lib.N6_3Nest
import IGBlueprint.Lib.N6_3Open

/-!
# Node 6.3: matching a launch of the adjacent word with the identity launch

The adjacent word has the single mark `0` (`adj_marks`) and heights that depend only on the
sign (`adj_heights`). So a launch of the adjacent word matches the identity launch as soon as its
wall keeps signs and its argument tends to `0` at the real line (`matches_adjacent`).

With the half-disk nest of N6_3Nest this reduces the segment launch of node 6.3 to the launch
itself (`SemiLaunch`, `segLaunch_of_semi`, `n6_3_of_hid_semi`).
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real NNReal

namespace IGBlueprint.Lib.N6_3Nest

open IGBlueprint IGBlueprint.Lib.StageMarkov

theorem adj_xL (l r : ℝ) : ∀ i, (Word.adjacent l r).xL i = 0 := by
  rintro ⟨i, hi⟩
  have : i = 0 := by simp [Word.adjacent] at hi; omega
  subst this
  rfl

theorem adj_xR (l r : ℝ) : ∀ i, (Word.adjacent l r).xR i = 0 := by
  rintro ⟨i, hi⟩
  have : i = 0 := by simp [Word.adjacent] at hi; omega
  subst this
  rfl

theorem adj_marks (l r : ℝ) : (Word.adjacent l r).marks = {0} := by
  show InteractingSLE.forceJumpSet _ _ = _
  unfold InteractingSLE.forceJumpSet
  ext x
  simp only [mem_insert_iff, mem_union, mem_range, mem_singleton_iff]
  constructor
  · rintro (h | ⟨i, hi⟩ | ⟨i, hi⟩)
    · exact h
    · rw [← hi, adj_xL]
    · rw [← hi, adj_xR]
  · exact Or.inl

theorem adj_heights (q l r x : ℝ) : (Word.adjacent l r).heights q x =
    if x < 0 then -(π / √q) * (1 + l) else (π / √q) * (1 + r) := by
  show InteractingSLE.forceBoundaryData q _ _ _ _ x = _
  unfold InteractingSLE.forceBoundaryData
  split_ifs with h
  · rw [Finset.sum_filter, N37_3.sum_fin_one (n := (Word.adjacent l r).left.length) rfl _
      ⟨0, by simp [Word.adjacent]⟩, if_pos (by rw [adj_xL]; exact h)]
    rfl
  · rw [Finset.sum_filter, N37_3.sum_fin_one (n := (Word.adjacent l r).right.length) rfl _
      ⟨0, by simp [Word.adjacent]⟩, if_pos (by rw [adj_xR]; exact not_lt.1 h)]
    rfl

theorem idLaunch_wall (w : Word) (x : ℝ) : (N37_3.idLaunch w).wall x = x := rfl

/-- **Matching with the identity launch** for a launch of the adjacent word whose wall keeps
signs and whose argument tends to `0` at the real line. -/
theorem matches_adjacent {N : Nest} {q l r : ℝ} {B : Launch} (hBw : B.word = Word.adjacent l r)
    (hsign : ∀ x ∈ Ioo N.outer.l N.outer.r, (x < 0 ↔ B.wall x < 0) ∧ (x = 0 ↔ B.wall x = 0))
    (harg : ∀ x ∈ Ioo N.outer.l N.outer.r,
      Tendsto B.arg (𝓝[points N.outer.inside] (x : ℂ)) (𝓝 0)) :
    (N37_3.idLaunch (Word.adjacent l r)).matchesOn N q B := by
  intro x hx
  obtain ⟨hneg, hzero⟩ := hsign x hx
  refine ⟨?_, ⟨0, tendsto_const_nhds, harg x hx⟩, fun _ => ?_⟩
  · show x ∈ (Word.adjacent l r).marks ↔ B.wall x ∈ B.word.marks
    rw [hBw, adj_marks, mem_singleton_iff, mem_singleton_iff]
    exact hzero
  · show (Word.adjacent l r).heights q x = B.word.heights q (B.wall x)
    rw [hBw, adj_heights, adj_heights]
    simp only [hneg]

/-! ### The launch on the half-disk nest -/

/-- **The half-disk launch of a chart**: a launch `B` of the adjacent word, valid on the
half-disk nest of some radius, whose wall keeps signs and whose argument tends to `0` at the
real line, with a measurable experiment, and whose segment is the image of the chord under
`conjX f` on small stubs. -/
def SemiLaunch (k u v : ℝ) (f : SphereMap) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∃ B : Launch, B.word = Word.adjacent u v ∧ B.valid (semiNest ρ) ∧
    (∀ x ∈ Ioo (-(3 * ρ)) (3 * ρ), (x < 0 ↔ B.wall x < 0) ∧ (x = 0 ↔ B.wall x = 0)) ∧
    (∀ x ∈ Ioo (-(3 * ρ)) (3 * ρ),
      Tendsto B.arg (𝓝[points (hCap (3 * ρ))] (x : ℂ)) (𝓝 0)) ∧
    AEMeasurable (fun x : Curve × HField => (B.segment (semiNest ρ) x.1,
      B.localField (semiNest ρ) k x.2)) (paired k (Word.adjacent u v)) ∧
    ∃ M₁ : ℕ, ∀ M ≥ M₁, ∀ c : Curve, c.start = pt 0 → c.trace ⊆ closure half →
      (B.segment (semiNest ρ) c).stub (N6_3.rad M) = (c.map (N6_3.conjX f)).stub (N6_3.rad M)

theorem segLaunch_of_semi {k u v : ℝ} {f : SphereMap} (h : SemiLaunch k u v f) :
    N6_3.SegLaunch k u v f := by
  obtain ⟨ρ, hρ, B, hBw, hB, hsign, harg, hm, M₁, hM₁⟩ := h
  exact ⟨semiNest ρ, semiNest_valid hρ, B, hBw, hB, matches_adjacent hBw hsign harg, hm, M₁, hM₁⟩

/-- **Node 6.3 from the terminal identification and the half-disk launch of every unzipping
chart.** -/
theorem n6_3_of_hid_semi (k : ℝ) (w : Word) (hk : flowing k) (hw : w.legal)
    (hid : ∀ w' : Word, w'.legal → N6_3.TermIdent k w')
    (hsemi : ∀ t : ℝ≥0, 0 < t → N6_3.RunAe k w fun a =>
      SemiLaunch k (w.total .right) (w.total .left) (N6_3Inv.uzChart a.toDrive.realDriver t)) :
    EndTrivial (chordal k w) ∧ CommonGerm (twoEnds (chordal k w)) (endReference k w) :=
  N6_3.n6_3_of_hid_seg k w hk hw hid fun t ht => (hsemi t ht).mono fun _ h => segLaunch_of_semi h

end IGBlueprint.Lib.N6_3Nest
