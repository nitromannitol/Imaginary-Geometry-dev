import IGBlueprint.CounterBands
import IGBlueprint.Lib.N4_3Start
import IGBlueprint.Lib.PathMeasurable

/-!
# Node 15.1: the deterministic parts of the chord clauses

* `times_zero_of_endScreen`: the screening clause and the start at `0` give a single visit to `0`
  (`c.times (pt 0) = {0}`), the "never revisited" part of IG.tex 7058-7061.
* `ae_start_ready`: chordal curves of a ready word start at `0`.
* `chord_clauses_of_parts`: the first conjunct of node 15.1 from the two analytic statements
  (no simple piece; rays visited early and screening at launch).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N15_1

open IGBlueprint

theorem sdist_zero_zero : sdist (pt 0) (pt 0) = 0 := by
  show 2 * Real.arcsin (‖(0 : ℂ) - 0‖ / (Real.sqrt (1 + ‖(0 : ℂ)‖ ^ 2) *
    Real.sqrt (1 + ‖(0 : ℂ)‖ ^ 2))) = 0
  simp

/-- **Screening forbids a return to the opening.** -/
theorem times_zero_of_endScreen {c : Curve} (hE : EndScreen c) (h0 : c.start = pt 0) :
    c.times (pt 0) = {0} := by
  ext t
  simp only [Curve.times, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨ht, hrun⟩
    by_contra hne
    have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm hne)
    obtain ⟨ε, hε, hdisj, -⟩ := hE t ⟨htpos, ht.2⟩
    have hmem : c.run t ∈ c.run '' Icc t 1 := ⟨t, ⟨le_rfl, ht.2⟩, rfl⟩
    have hball : c.run t ∈ sBall (pt 0) ε := by
      rw [hrun]
      show sdist (pt 0) (pt 0) < ε
      rw [sdist_zero_zero]
      exact hε
    exact Set.disjoint_left.1 hdisj hmem hball
  · rintro rfl
    exact ⟨⟨le_rfl, zero_le_one⟩, h0⟩

/-- Chordal curves of a ready word start at the origin. -/
theorem ae_start_ready {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ready) :
    ∀ᵐ c ∂chordal K w, c.start = pt 0 := by
  filter_upwards [IGBlueprint.Lib.N4_3Start.ae_start hK hw.1
    (IGBlueprint.Lib.PathMeasurable.aemeasurable_path hK hw.1)] with c hc
  rw [hc]
  simp [realPt]

/-- **The chord clauses of node 15.1** from the two analytic statements. -/
theorem chord_clauses_of_parts {K : ℝ} (hK : 4 < K)
    (hNS : ∀ w : Word, w.ready → ∀ᵐ c ∂chordal K w, NoSimplePiece c)
    (hRS : ∀ w : Word, w.ready → (∀ s, w.cum s 0 ∈ Ioo (-2) (avoid K)) →
      ∀ᵐ c ∂chordal K w, RayStart c ∧ EndScreen c) :
    ∀ w : Word, w.ready → ∀ᵐ c ∂chordal K w,
      NoSimplePiece c ∧ ((∀ s, w.cum s 0 ∈ Ioo (-2) (avoid K)) →
        RayStart c ∧ EndScreen c ∧ c.times (pt 0) = {0}) := by
  intro w hw
  by_cases hl : ∀ s, w.cum s 0 ∈ Ioo (-2) (avoid K)
  · filter_upwards [hNS w hw, hRS w hw hl, ae_start_ready (by linarith) hw] with c h1 h2 h3
    exact ⟨h1, fun _ => ⟨h2.1, h2.2, times_zero_of_endScreen h2.2 h3⟩⟩
  · filter_upwards [hNS w hw] with c h1
    exact ⟨h1, fun h => absurd h hl⟩

end IGBlueprint.Lib.N15_1
