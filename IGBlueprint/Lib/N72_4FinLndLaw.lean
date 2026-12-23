import IGBlueprint.Lib.N72_4FinMrgDefs
import IGBlueprint.Lib.N72_5FinTpd
import IGBlueprint.Lib.N61_1After
import IGBlueprint.Lib.N42_1FinMWord
import IGBlueprint.Lib.N6_3Open
import IGBlueprint.Lib.N6_3Match
import IGBlueprint.Lib.N5_3FinFour

/-!
# Node 72.4, `LandEnd`: the landings of a flat word

`full_one`: a property which holds almost surely for one word is contained in a full test family. `ae_lands`: a sample of the flat word visits the real line in
outward order, and its landings after a jump miss a given null set (61.1).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_4Fin.Lnd

open IGBlueprint IGBlueprint.Lib

/-! ### One word is a measurable set -/

theorem option_sing {α : Type} [MeasurableSpace α] [MeasurableSingletonClass α] (o : Option α) : MeasurableSet ({o} : Set (Option α)) := by
  cases o with
  | none => exact MeasurableSpace.measurableSet_generateFrom (mem_insert _ _)
  | some a =>
    refine MeasurableSpace.measurableSet_generateFrom (mem_insert_of_mem _ ⟨{a}, measurableSet_singleton a, ?_⟩)
    rw [image_singleton]

theorem list_sing {α : Type} [MeasurableSpace α] [MeasurableSingletonClass α] (l : List α) : MeasurableSet ({l} : Set (List α)) := by
  have : MeasurableSingletonClass (Option α) := ⟨option_sing⟩
  refine ⟨{fun i : ℕ => l[i]?}, measurableSet_singleton _, ?_⟩
  ext m
  simp only [mem_preimage, mem_singleton_iff]
  exact ⟨fun h => List.ext_getElem? fun i => congrFun h i, fun h => by rw [h]⟩

theorem word_sing (w : Word) : MeasurableSet ({w} : Set Word) := by
  have : MeasurableSingletonClass (List (ℝ × ℝ)) := ⟨list_sing⟩
  refine ⟨{(w.left, w.right)}, measurableSet_singleton _, ?_⟩
  ext v
  simp only [mem_preimage, mem_singleton_iff, Prod.mk.injEq]
  exact ⟨fun h => by cases v; cases w; simp_all, fun h => by rw [h]; exact ⟨rfl, rfl⟩⟩

/-- **A property of one word is contained in a full test family.** -/
theorem full_one {k : ℝ} {W : Word} {P : Curve × HField → Prop} (h : ∀ᵐ u ∂paired k W, P u) :
    ∃ T : TestFamily, Full k T ∧ ∀ u : Curve × HField, (W, u) ∈ T → P u := by
  set B := toMeasurable (paired k W) {u | ¬ P u}
  have hB : paired k W B = 0 := by rw [measure_toMeasurable]; exact ae_iff.1 h
  refine ⟨({W} ×ˢ B)ᶜ, ⟨((word_sing W).prod (measurableSet_toMeasurable _ _)).compl, fun V _ => ?_⟩, fun u hu => ?_⟩
  · by_cases hV : V = W
    · subst hV
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hB] with u hu h2 using hu h2.2
    · exact ae_of_all _ fun u h2 => hV h2.1
  · by_contra hn
    exact hu ⟨rfl, subset_toMeasurable _ _ hn⟩

/-! ### The landings -/

/-- What is used of the sample. -/
structure LandsOff (N : Set ℝ) (C : Curve) : Prop where
  order : ∀ (s : Side) (x z t : ℝ), 0 < s.sign * z → s.sign * z < s.sign * x → t ∈ unitInterval → C.run t = realPt x → realPt z ∈ C.trace →
    ∃ t' ∈ Ico 0 t, C.run t' = realPt z
  miss : ∀ s t x, N61_1.skips C s t x → x ∉ N

theorem adj_legal {l r : ℝ} (h : (Word.adjacent l r).ready) : (Word.adjacent l r).legal := by
  obtain ⟨h1, h2⟩ := N42_1Fin.ready_iff.1 h
  refine ⟨h1, fun s t ht => ?_⟩
  have := h2 s
  rw [N5_3Fin.cum_adjacent _ _ _ le_rfl] at this
  rwa [N5_3Fin.cum_adjacent _ _ _ ht]

/-- **The landings of the flat word miss a null set.** -/
theorem ae_lands {k l r : ℝ} (hk : 0 < k) (h : (Word.adjacent l r).ready) {N : Set ℝ} (hN : volume N = 0) :
    ∀ᵐ u ∂paired k (.adjacent l r), LandsOff N u.1 := by
  have hl := adj_legal h
  have h1 : ∀ᵐ C ∂chordal k (.adjacent l r), LandsOff N C := by
    filter_upwards [N72_5Fin.ae_order hk hl, N61_1.ae_jump_null hk hl N hN] with C a b
    refine ⟨a, fun s t x hs => b s t x hs ?_⟩
    rw [N6_3Nest.adj_marks]
    rintro rfl
    have : 0 < s.sign * (0 : ℝ) := hs.2.2.1
    simp at this
  rw [← N6_3.paired_fst hk h.1] at h1
  exact ae_of_ae_map measurable_fst.aemeasurable h1

end IGBlueprint.Lib.N72_4Fin.Lnd
