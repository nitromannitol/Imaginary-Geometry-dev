import IGBlueprint.SectorGaps
import IGBlueprint.OccupiedStrip
import IGBlueprint.Lib.N46_1ArmStart

/-! 46.1, the piece `arms` from one statement about the walls: each regular ray from a label of the strip has a tail
on the facing wall (`hmerge`), and the walls are lines. Then both rays go to infinity; they start at the label. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter

namespace IGBlueprint.Lib.N46_1

open IGBlueprint

/-- A ray with a tail on a line goes to infinity. -/
theorem toInfinity_of_tail (a : OffRay) (w : Passage) (hw : w.line)
    (h : ∃ T : ℝ, ∃ σ : ℝ → ℝ, Tendsto σ atTop atTop ∧ ∀ t ≥ T, a.u t = w.pos (σ t)) :
    a.toInfinity := by
  obtain ⟨T, σ, hσ, he⟩ := h
  refine (hw.2.2.2.2.comp hσ).congr' ?_
  filter_upwards [eventually_ge_atTop T] with t ht
  simp only [Function.comp_apply, he t ht]

theorem arms_of_merger (p : Seed) (hp : p.good) (hq : p.q < 4) (u : ℂ)
    (h29 : type_of% @IGBlueprint.n29_12)
    (hline : ∀ᵐ x ∂wpField p.r, stripInside p u x.rep →
      (wallLines p (sectorWalls p x.rep)).1.line ∧ (wallLines p (sectorWalls p x.rep)).2.line)
    (hmerge : ∀ᵐ x ∂wpField p.r, stripInside p u x.rep →
      (∃ T : ℝ, ∃ σ : ℝ → ℝ, Tendsto σ atTop atTop ∧
        ∀ t ≥ T, (regularArms p x.rep u).1.u t = (wallLines p (sectorWalls p x.rep)).1.pos (σ t)) ∧
      (∃ T : ℝ, ∃ σ : ℝ → ℝ, Tendsto σ atTop atTop ∧
        ∀ t ≥ T, (regularArms p x.rep u).2.u t = (wallLines p (sectorWalls p x.rep)).2.pos (σ t))) :
    ∀ᵐ x ∂wpField p.r, stripInside p u x.rep →
      (regularArms p x.rep u).1.toInfinity ∧ (regularArms p x.rep u).2.toInfinity ∧
        (regularArms p x.rep u).1.u 0 = u ∧ (regularArms p x.rep u).2.u 0 = u := by
  filter_upwards [hline, hmerge, ae_arms_continuation p hp hq u h29] with x hl hm hc hin
  obtain ⟨l1, l2⟩ := hl hin
  obtain ⟨m1, m2⟩ := hm hin
  exact ⟨toInfinity_of_tail _ _ l1 m1, toInfinity_of_tail _ _ l2 m2,
    hc.1.1.2.1 0 le_rfl, hc.2.1.2.1 0 le_rfl⟩

end IGBlueprint.Lib.N46_1
