import IGBlueprint.Fields
import LQGMetric.Field.StandardBorelDistOn
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Common smooth cutoffs of the initial ambient tests on the surviving
open component. They eventually equal one at every surviving point and
vanish outside that component, including on the lost trace. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory Set Filter Topology Metric LQGMetric
namespace IGBlueprint.Lib.N4_1

/-- A single sequence of smooth cutoffs for all ambient tests in an open
active observation. No regularity of the boundary is used. -/
theorem exists_active_cutoffs (D : Window) :
    ∃ χ : ℕ → Test D, (∀ n z, χ n z ∈ Icc 0 1) ∧
      ∀ z ∈ points D, ∀ᶠ n in atTop, χ n z = 1 := by
  have hex (n : ℕ) : ∃ χ : Test D, (∀ z, χ z ∈ Icc 0 1) ∧ EqOn χ 1 (exhaustK D n) := by
    obtain ⟨W,hWo,hKW,hWU,hWc⟩ := exists_open_between_and_isCompact_closure
      (exhaustK D n).isCompact D.isOpen (exhaustK_subset D n)
    obtain ⟨χ,hχ,hχrange,hχsupp,hχone⟩ := exists_contDiff_support_eq_eq_one_iff
      (n := (⊤ : ℕ∞)) hWo (exhaustK D n).isCompact.isClosed hKW
    have hts : tsupport χ = closure W := by rw [tsupport,hχsupp]
    refine ⟨⟨χ,hχ,by rwa [HasCompactSupport,hts],by rwa [hts]⟩,fun z => hχrange ⟨z,rfl⟩,?_⟩
    exact fun z hz => (hχone z).1 hz
  choose χ hχ hOne using hex
  refine ⟨χ,hχ,fun z hz => ?_⟩
  have hz' : ({z} : Set ℂ) ⊆ D := singleton_subset_iff.2 hz
  obtain ⟨n,hn⟩ := exists_exhaustK_superset D isCompact_singleton hz'
  filter_upwards [eventually_ge_atTop n] with m hm
  exact hOne m ((exhaustK_mono D hm) (hn (mem_singleton z)))

end IGBlueprint.Lib.N4_1
