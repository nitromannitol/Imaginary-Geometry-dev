import IGBlueprint.Lib.N25_3FinRead
import InteractingSLE.GFF.Markov

/-!
# Node 25.3: countably many Laplacians decide harmonicity

`harmonic_of_count`: a distribution on `U` is harmonic in the window `V` if it kills the Laplacians
of the countably many tests `genU s j`, for the sets `s` of the chain with `kSet s ⊆ V`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped Real

namespace IGBlueprint.Lib.N25_3Fin

open LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm LQGMetric.MarkovExt LQGMetric.MarkovGerm
  LQGMetric.MarkovAsm N25_1Fin N2_3

/-- A test of a smaller window. -/
def incl {U V : Window} (hVU : V ≤ U) (f : zsSub (V : Set ℂ)) : zsSub (U : Set ℂ) :=
  ⟨f.1, f.2.1, f.2.2.1, f.2.2.2.trans hVU⟩

theorem restrict_lap {U V : Window} (hVU : V ≤ U) (T : Fld U) (f : zsSub (V : Set ℂ)) :
    restrictField V T (cmTestOn f) = T (cmTestOn (incl hVU f)) := by
  have h1 := fld_apply_cut hVU T (cmTestOn (incl hVU f))
    ((tsupport_cmTest_subset (incl hVU f).2).trans f.2.2.2)
  rw [← h1]
  exact congrArg (restrictField V T) (DFunLike.ext _ _ fun z => rfl)

theorem harmonic_kills {U V : Window} (hVU : V ≤ U) (T : Fld U)
    (hT : ∀ j : ℕ × ℕ, T (cmTestOn (incl hVU (toZs (distGen V j)))) = 0) :
    ∃ g, Harmonic (points V) g ∧ ∀ φ : Test V, restrictField V T φ = ∫ z, g z * φ z :=
  InteractingSLE.GFF.exists_harmonic_of_distGen (restrictField V T) fun j =>
    (restrict_lap hVU T _).trans (hT j)

/-- A distribution that kills all Laplacians of the tests in `V` is harmonic in `V`. -/
theorem harmonic_of_lap {U V : Window} (hVU : V ≤ U) (T : Fld U)
    (hT : ∀ f : zsSub (V : Set ℂ), T (cmTestOn (incl hVU f)) = 0) :
    HarmonicDist T (points V) := by
  obtain ⟨g, hg, hgT⟩ := harmonic_kills hVU T fun j => hT _
  exact ⟨g, hg, fun φ hφ => (fld_apply_cut hVU T φ hφ).symm.trans (hgT _)⟩

/-- Countably many Laplacians suffice. -/
theorem harmonic_of_count {U V : Window} (hVU : V ≤ U) (T : Fld U)
    (hT : ∀ (s : Finset ℕ) (hs : oWin s ≤ U) (j : ℕ × ℕ), kSet s ⊆ points V →
      T (cmTestOn (incl hs (toZs (distGen (oWin s) j)))) = 0) :
    HarmonicDist T (points V) := by
  refine harmonic_of_lap hVU T fun f => ?_
  obtain ⟨n, hn⟩ := exists_sn f.2.2.1.isCompact f.2.2.2
  have hsU : oWin (sn V n) ≤ U := (oWin_sn_le V n).trans hVU
  obtain ⟨g, hg, hgT⟩ := harmonic_kills hsU T fun j => hT (sn V n) hsU j (kSet_sn_subset V n)
  let f' : zsSub (oWin (sn V n) : Set ℂ) := ⟨f.1, f.2.1, f.2.2.1, hn⟩
  have h1 := restrict_lap hsU T f'
  rw [hgT] at h1
  refine Eq.trans ?_ (h1.symm.trans
    (HarmLoc.integral_mul_cmTest_of_harmonic (oWin (sn V n)).isOpen hg (zsTest f'.2) hn))
  rfl

end IGBlueprint.Lib.N25_3Fin
