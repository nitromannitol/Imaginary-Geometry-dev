import IGBlueprint.Lib.N21_2CutClosure

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Real NNReal ENNReal
namespace IGBlueprint.Lib.N21_2
open IGBlueprint

/-- The stationary marked plane law has the required canonical
geometric separator, including persistence and extremal loss. -/
theorem rayLaw_canonical (p : Seed) (hp : p.good) :
    ∀ᵐ e∂p.rayLaw,e.canonical := by
  have hPL := IGBlueprint.Lib.N21_3.rayLaw_planeLaw p hp
  filter_upwards [hPL.2.1,IGBlueprint.Lib.N21_3.ae_passive p hp] with e he hpass
  obtain ⟨hgen,hX,hnorm⟩ := he
  obtain ⟨hU,hpas⟩ := hpass
  refine ⟨hnorm,fun T=>⟨hgen T,?_⟩⟩
  constructor
  · intro s t hst _ x y hxy
    obtain ⟨g,hg0,hg1,hg⟩ := hxy
    have ht : t∈Icc s t := ⟨hst.le,le_rfl⟩
    have hh := old_cut_strict_order hst.le hU hX (hpas s) hg
    rw [← hg0,← hg1]
    exact ⟨fun hs=>hh.1 hs t ht,fun hs=>hh.2 hs t ht⟩
  · intro s t hst htT S hS
    have hcut : ∀ u∈Icc s t,e.cut u∈Icc 0 fullTurn := by
      intro u hu
      have h := ((hgen T).2.2.2 u (hu.2.trans htT)).1
      exact ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩
    refine ⟨cut_mem_closure_old hst.le hU hX (hpas s) hcut hS,?_⟩
    intro y hy
    obtain ⟨g,hg0,hg1,hg⟩ := hy
    have hh := old_cut_weak_order hst.le hU hX (hpas s) hg
    rw [hg0] at hh
    rw [← hg1]
    exact le_antisymm (hh.2 le_rfl t ⟨hst.le,le_rfl⟩) (hh.1 le_rfl t ⟨hst.le,le_rfl⟩)

end IGBlueprint.Lib.N21_2
