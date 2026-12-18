import IGBlueprint.Lib.N30_1PhysicalClock
import IGBlueprint.Lib.N30_1ClockConsistency
import IGBlueprint.Lib.N29_1B

/-! The actual physical clock of a survey part reads the projected
Passage.fromRay coordinate, with no change of the chosen sheet. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N30_1PassagePosition

/-- The actual projected zero-sheet passage reads the ray cursor,
using the existing strictly proved log-tip exponential identity. -/
theorem passage_pos_atClock {U : Window} {z : ℂ} {γ : Ray} {p : Seed} {θ t : ℝ}
    (hgeo : (Ray.atClock (around U z) γ t).geometricTo t)
    (hne : (Ray.atClock (around U z) γ t).η t ≠ 0) :
    (Passage.fromRay U z γ p θ 0).pos t = Ray.atPoint U z γ t := by
  have h := IGBlueprint.Lib.N29_1.exp_tipLog ((hgeo.2.2.2 t le_rfl).2.1) hne
  unfold Passage.fromRay Passage.project Passage.logLine Ray.logPath Ray.atPoint
  simp only [Function.comp_apply,deck,Int.cast_zero,mul_zero,zero_mul,add_zero]
  rw [h]

/-- Under simultaneous compact-exit geometry and consistency, every
actual nondegenerate part has a continuous directed local time
identification with its own projected passage. -/
theorem part_passage_clock {U : Window} {z : ℂ} {γ : Ray} {p : Seed} {θ T : ℝ}
    (hl : Ray.live (around U z) γ T)
    (hV : ∀ i, points (exhauster (around U z) i) ⊆ points (exhauster (around U z) (i+1)))
    (hc : Ray.consistent (exhauster (around U z)) γ)
    (hgeo : ∀ n, (γ n).geometricTo (Ray.endTime (around U z) γ n))
    (hlog : ∀ n, (γ n).simpleLiftTo (Ray.endTime (around U z) γ n))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    let c := (Ray.front U z γ T).part a b
    ∃ g : ℝ → ℝ, ContinuousOn g (Ioo 0 1) ∧ StrictMonoOn g (Ioo 0 1) ∧
      ∀ r ∈ Ioo (0 : ℝ) 1, g r < T ∧ value (c.run r) = (Passage.fromRay U z γ p θ 0).pos (g r) := by
  obtain ⟨g,hgc,hgm,hg⟩ := N30_1PhysicalClock.exists_part_physical_clock
    (N30_1SelectedCut.atClock_geometricTo hl hgeo) (N30_1SelectedCut.atClock_simpleLiftTo hl hlog) z ha hab hb
  refine ⟨g,hgc,hgm,fun r hr => ⟨(hg r hr).1,?_⟩⟩
  have hlt := (hg r hr).1
  obtain ⟨k,hk⟩ := hl
  have hlive : Ray.live (around U z) γ (g r) := ⟨k,hlt.le.trans hk⟩
  obtain ⟨w,-,-,hw⟩ := N30_1SelectedCut.atClock_simpleLiftTo hlive hlog
  have hne : (Ray.atClock (around U z) γ (g r)).η (g r) ≠ 0 := by
    rw [← hw _ le_rfl]
    exact Complex.exp_ne_zero _
  rw [passage_pos_atClock (N30_1SelectedCut.atClock_geometricTo hlive hgeo) hne,Ray.atPoint]
  exact (hg r hr).2.trans (congrArg (·+z) (N30_1ClockConsistency.atClock_past_eq hV hc hlt.le ⟨k,hk⟩))

end IGBlueprint.Lib.N30_1PassagePosition
