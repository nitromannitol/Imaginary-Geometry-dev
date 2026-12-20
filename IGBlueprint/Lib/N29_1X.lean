import IGBlueprint.Lib.N29_1V
import IGBlueprint.Lib.N29_1W

/-!
# Node 29.1, betweenness clause from one-sidedness

Almost surely the log lines of the first sampled ray are deck translates of one proper line
(`ae_isLine'`, `logLine_pos`). If each log line of the second ray lies, for each deck index, in
the closure of one side of the corresponding line of the first ray, then it lies between two
consecutive lines (`exists_between`). The sets `upSet`, `downSet` are `Passage.above`,
`Passage.below` written out.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N29_1

open IGBlueprint

theorem properLine_of_isLine {a : Passage} (h : IsLine a) : ProperLine a.pos :=
  ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- **The betweenness clause of node 29.1 from one-sidedness.** -/
theorem ae_between_of_sides {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω}
    {z : Fin 2 → ℂ} {θ : Fin 2 → ℝ} {h : Ω → Fld (Background.plane p.r).U}
    {γ : Ω → Fin 2 → Ray} (hp : p.good) (hq : p.q < 4)
    (hg : RayFamily (Background.plane p.r) p P z θ h γ)
    (hside : ∀ᵐ x ∂P, ∀ j i : ℤ,
      range (Passage.logLine ⊤ (γ x 1) p (θ 1) j).pos ⊆
          closure (upSet (Passage.logLine ⊤ (γ x 0) p (θ 0) i).pos) ∨
        range (Passage.logLine ⊤ (γ x 1) p (θ 1) j).pos ⊆
          closure (downSet (Passage.logLine ⊤ (γ x 0) p (θ 0) i).pos)) :
    ∀ᵐ x ∂P, ∀ j : ℤ, ∃ i : ℤ,
      range (Passage.logLine ⊤ (γ x 1) p (θ 1) j).pos ⊆
        closure (upSet (Passage.logLine ⊤ (γ x 0) p (θ 0) i).pos) ∩
          closure (downSet (Passage.logLine ⊤ (γ x 0) p (θ 0) (i + 1)).pos) := by
  filter_upwards [ae_isLine' hp hq hg, ae_sample_shift hp hg (ae_logProps hp hq), hside]
    with x hL hS hs
  intro j
  obtain ⟨e, he, k, hk⟩ := hS 0
  set F : ℤ → ℝ → ℂ := fun i => (Passage.logLine ⊤ (γ x 0) p (θ 0) i).pos with hF
  have hFi : ∀ i, F i = deck (k + i) ∘ e.tipLog := fun i => by
    simp only [hF, hk]
    exact logLine_pos he.toTipProps k i ⊤ rfl p (θ 0)
  have htr : ∀ i t, F i t = F 0 t + ((fullTurn * i : ℝ) : ℂ) * Complex.I := by
    intro i t
    rw [hFi, hFi]
    simp only [Function.comp, deck]
    push_cast
    ring
  exact exists_between (fun i => properLine_of_isLine (hL 0 (θ 0) i))
    (by unfold fullTurn; positivity) htr ⟨_, 0, rfl⟩ (hs j)

end IGBlueprint.Lib.N29_1
