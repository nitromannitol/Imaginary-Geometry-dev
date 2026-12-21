import IGBlueprint.Lib.N37_3MC
import IGBlueprint.Lib.N5_4PrefixLanding
import Mathlib.Topology.Compactness.Lindelof

/-! Countably many strictly buffered prefix windows suffice. The
selection uses the compact-open topology of raw paths and their two
cut parameters. It does not require an enumeration of polygonal arcs. -/

set_option autoImplicit false
noncomputable section

open Set Topology Filter

namespace IGBlueprint.Lib.N5_4

attribute [local instance] sphMetric sph_secondCountable

local notation "I" => unitInterval

/-- The proper prefix at the first time lies in the open buffer,
and the point at the second time lies outside the closed enclosure. -/
def windowTest (V F : Set Sph) : Set (RawCurve × ℝ × I) :=
  {z | range (N37_3.cutRaw (z.1,z.2.1)) ⊆ V ∧ z.1 z.2.2 ∉ F}

theorem isOpen_windowTest {V F : Set Sph} (hV : IsOpen V) (hF : IsClosed F) :
    IsOpen (windowTest V F) := by
  have h₁ : Continuous (fun z : RawCurve × ℝ × I => N37_3.cutRaw (z.1,z.2.1)) :=
    N37_3.continuous_cutRaw.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have h₂ : Continuous (fun z : RawCurve × ℝ × I => z.1 z.2.2) :=
    continuous_eval.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  exact ((ContinuousMap.isOpen_setOfPred_range_subset hV).preimage h₁).inter
    (hF.isOpen_compl.preimage h₂)

/-- An arbitrary family of successful open-buffer tests has a
countable subfamily covering every successful test. -/
theorem countable_window_tests {ι : Type} (V F : ι → Set Sph)
    (hV : ∀ i, IsOpen (V i)) (hF : ∀ i, IsClosed (F i)) :
    ∃ C : Set ι, C.Countable ∧
      ∀ z : RawCurve × ℝ × I,
        (∃ i, z ∈ windowTest (V i) (F i)) →
          ∃ i ∈ C, z ∈ windowTest (V i) (F i) := by
  let Z := ⋃ i, windowTest (V i) (F i)
  have hZ : IsLindelof Z := HereditarilyLindelofSpace.isLindelof Z
  obtain ⟨C,hCc,hC⟩ := hZ.elim_countable_subcover
    (fun i => windowTest (V i) (F i)) (fun i => isOpen_windowTest (hV i) (hF i)) subset_rfl
  refine ⟨C,hCc,fun z hz => ?_⟩
  obtain ⟨i,hi⟩ := hz
  have h := hC (show z ∈ Z from mem_iUnion.2 ⟨i,hi⟩)
  simpa only [mem_iUnion] using h

end IGBlueprint.Lib.N5_4
