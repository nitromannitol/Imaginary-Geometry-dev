import IGBlueprint.S28Loops

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- The clean loop premise supplies an entire simple fresh stretch
from the old flank up to closure. In particular its base at the
first visit is not in any earlier history. -/
theorem clean_loop_fresh_before_close {e : PlaneRay} {t : ℝ} (h : e.clean t) :
    ∃ s u, s < u ∧ e.closes u t ∧
      (∀ v ∈ Ico u t, ∀ w < v, e.η w ≠ e.η v) ∧
      Disjoint (e.η '' Icc u t) (e.trace s) ∧ InjOn e.η (Icc s u) := by
  obtain ⟨s,u,hsu,hclose,hdis,happroach,hloop⟩ := h
  have hut := hclose.1
  refine ⟨s,u,hsu,hclose,?_,hdis,happroach⟩
  intro v hv w hw he
  by_cases hwu : u ≤ w
  · exact hw.ne (hclose.2.2.1 ⟨hwu,hw.trans hv.2⟩ hv he)
  · have hwu' : w < u := lt_of_not_ge hwu
    by_cases hvu : v = u
    · subst v
      by_cases hws : w ≤ s
      · have hwold : e.η w ∈ e.trace s := Or.inr ⟨w,hws,rfl⟩
        have hnew : e.η u ∈ e.η '' Icc u t := ⟨u,⟨le_rfl,hut.le⟩,rfl⟩
        exact Set.disjoint_left.1 hdis hnew (he ▸ hwold)
      · exact hwu'.ne (happroach ⟨(lt_of_not_ge hws).le,hwu'.le⟩ ⟨hsu.le,le_rfl⟩ he)
    · have hvu' : u < v := lt_of_le_of_ne hv.1 (Ne.symm hvu)
      have hwold : e.η w ∈ e.trace u := Or.inr ⟨w,hwu'.le,rfl⟩
      have hvnew : e.η v ∈ e.η '' Ioo u t := ⟨v,⟨hvu',hv.2⟩,rfl⟩
      exact Set.disjoint_left.1 hloop hvnew (he ▸ hwold)

end IGBlueprint.Lib.N28_2
