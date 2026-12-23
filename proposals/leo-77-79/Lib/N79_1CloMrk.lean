import IGBlueprint.Lib.N79_1CloCov
import IGBlueprint.Lib.N79_1RulMrkWrd

/-!
# Node 79.1, lines in small windows: no contact at a jump

`markHalf`: a flow line of a half-plane field does not meet the real line at a true jump of the data after its start and before its end. The
jumps are finitely many given points, and a given point is visited at most at the end (`N79_1RulMrk.ae_point`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N79_1Clo

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_2Fin (limL limR lim_eq_of_notMem)

attribute [-instance] curveTopology

/-- A given point off the start is not visited by the line before its end. -/
theorem ae_miss {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) {x θ : ℝ} (hr : (b.word k x θ).ready) {y : ℝ} (hy : y ≠ x) :
    ∀ᵐ h ∂b.law, ∀ τ ∈ Ico (0:ℝ) 1, (b.line k x θ h).run τ ≠ realPt y := by
  have h1 := N79_1RulMrk.ae_point ⟨hk.1, hk.2.le⟩ hr (sub_ne_zero.2 hy)
  have hg := N15_6.hasLawOn_graphPath hk.1 hr.1
  have hl := moved_law hk hb hr
  rw [← hg.2] at h1
  have h2 := ae_of_ae_map hg.1 h1
  rw [← hl.2] at h2
  filter_upwards [ae_of_ae_map hl.1 h2, line_geom hk hb hr] with g g1 g2 τ hτ e
  have hc := N30_2Trace.continuous_translate (x : ℂ)
  set G := graphPath k (b.word k x θ) (pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => θ * chi k) g) with hG
  have hline : b.line k x θ g = G.map (translate x) := rfl
  have hmem : realPt y ∈ (G.map (translate x)).trace := by
    rw [← hline, ← e]; exact ⟨τ, ⟨hτ.1, hτ.2.le⟩, rfl⟩
  rw [N30_2Trace.trace_map _ hc] at hmem
  obtain ⟨u, hu, hue⟩ := hmem
  have hty : translate (x : ℂ) (realPt (y - x)) = realPt y := by
    show pt (((y - x : ℝ) : ℂ) + (x : ℂ)) = pt (y : ℂ)
    congr 1; push_cast; ring
  have hu' : u = realPt (y - x) := HalfDiscLine.translate_injective _ (hue.trans hty.symm)
  have hfin := g1 (hu' ▸ hu)
  have hend : (b.line k x θ g).run 1 = realPt y := by
    rw [hline]
    show (G.map (translate x)).finish = _
    rw [N6_3Fin.map_finish_of hc, hfin, hty]
  exact hτ.2.ne (g2.1 ⟨hτ.1, hτ.2.le⟩ ⟨zero_le_one, le_rfl⟩ (e.trans hend.symm))

/-- **No contact at a jump.** -/
theorem markHalf : MarkHalf := by
  intro k hk b hb x θ hr
  have h1 : ∀ᵐ h ∂b.law, ∀ y ∈ b.changes, y ≠ x → ∀ τ ∈ Ico (0:ℝ) 1, (b.line k x θ h).run τ ≠ realPt y :=
    (ae_ball_iff b.changes.countable_toSet).2 fun y _ => by
      by_cases hy : y = x
      · exact .of_forall fun h h' => absurd hy h'
      · exact (ae_miss hk hb hr hy).mono fun h hh _ => hh
  filter_upwards [h1, line_geom hk hb hr] with h h1 h2 τ hτ y₀ e
  by_contra hne
  have hm : y₀ ∈ b.changes := by
    by_contra hn
    exact hne ((lim_eq_of_notMem hb hn).1.trans (lim_eq_of_notMem hb hn).2.symm)
  by_cases hy : y₀ = x
  · subst hy
    exact hτ.1.ne' (h2.1 ⟨hτ.1.le, hτ.2.le⟩ ⟨le_rfl, zero_le_one⟩ (e.trans h2.2.1.symm))
  · exact h1 y₀ hm hy τ ⟨hτ.1.le, hτ.2⟩ e

end IGBlueprint.Lib.N79_1Clo

#print axioms IGBlueprint.Lib.N79_1Clo.markHalf
