import IGBlueprint.Lib.N8_1_ConnectSite
import IGBlueprint.Lib.N8_1_PassCases
import IGBlueprint.Lib.N42_1RootCode

/-!
# One-sided heights at a mark do not change under an increasing move (8.1, card 09).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N8_1StageAlign

open IGBlueprint IGBlueprint.Lib N8_2PassPrem N7_3Base
open InteractingSLE InteractingSLE.PiecewiseConstantBoundaryData N42_1RootCode

theorem mark_limits {k : ℝ} {w u : Word} {f : ℝ → ℝ} (h0 : f 0 = 0)
    (he : ∀ d, u.atSide d = (w.atSide d).map (fun p => (f p.1,p.2)))
    (ho : StrictMonoOn f (↑w.breaks : Set ℝ))
    {z : ℝ} (hz : z ∈ w.breaks) :
    leftLim (u.heights k) (f z) = leftLim (w.heights k) z ∧
    rightLim (u.heights k) (f z) = rightLim (w.heights k) z := by
  have hbr : ∀ d, ∀ m ∈ w.atSide d, m.1 ∈ w.breaks := by
    intro d m hm
    rw [Word.breaks, Finset.mem_insert, List.mem_toFinset, List.mem_map]
    refine Or.inr ⟨m, ?_, rfl⟩
    rw [List.mem_append]
    cases d
    · exact Or.inl hm
    · exact Or.inr hm
  have h0br : (0 : ℝ) ∈ w.breaks := Finset.mem_insert_self _ _
  have hcmp : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ a ∈ w.breaks, (f z + t < f a ↔ z + t < a) := by
    rw [Finset.eventually_all]
    intro a ha
    rcases lt_trichotomy z a with h | h | h
    · have hf : f z < f a := ho hz ha h
      filter_upwards [Iio_mem_nhds (sub_pos.mpr hf), Iio_mem_nhds (sub_pos.mpr h)] with t h1 h2
      simp only [mem_Iio] at h1 h2
      exact iff_of_true (by linarith) (by linarith)
    · subst h
      exact Eventually.of_forall fun t => by simp
    · have hf : f a < f z := ho ha hz h
      filter_upwards [Ioi_mem_nhds (sub_neg.mpr hf), Ioi_mem_nhds (sub_neg.mpr h)] with t h1 h2
      simp only [mem_Ioi] at h1 h2
      exact iff_of_false (by linarith) (by linarith)
  have heq : ∀ᶠ t in 𝓝 (0 : ℝ), u.heights k (f z + t) = w.heights k (z + t) := by
    filter_upwards [hcmp] with t ht
    have hneg : f z + t < 0 ↔ z + t < 0 := by
      have h := ht 0 h0br
      rwa [h0] at h
    have hl : u.left = w.left.map (fun p => (f p.1,p.2)) := he .left
    have hr : u.right = w.right.map (fun p => (f p.1,p.2)) := he .right
    rw [N7_1H.heights_eq, N7_1H.heights_eq, hl, hr, List.map_map, List.map_map]
    have e1 : w.left.map ((fun m : ℝ × ℝ => if f z + t < m.1 then m.2 else 0) ∘
          fun p => (f p.1,p.2)) = w.left.map (fun m => if z + t < m.1 then m.2 else 0) :=
      List.map_congr_left fun m hm => by simp only [Function.comp, ht m.1 (hbr .left m hm)]
    have e2 : w.right.map ((fun m : ℝ × ℝ => if m.1 ≤ f z + t then m.2 else 0) ∘
          fun p => (f p.1,p.2)) = w.right.map (fun m => if m.1 ≤ z + t then m.2 else 0) :=
      List.map_congr_left fun m hm => by
        simp only [Function.comp, ← not_lt, ht m.1 (hbr .right m hm)]
    simp only [hneg, e1, e2]
  have htr : ∀ (a : ℝ) (S T : Set ℝ), (fun t => a + t) '' S = T →
      Filter.map (fun t => a + t) (𝓝[S] (0 : ℝ)) = 𝓝[T] a := by
    intro a S T h
    have h1 := (Homeomorph.addLeft a).isEmbedding.map_nhdsWithin_eq S 0
    rw [show ⇑(Homeomorph.addLeft a) = (fun t => a + t) from rfl] at h1
    rw [h1, h]
    simp only [add_zero]
  have key : ∀ (S T T' : Set ℝ), (fun t => f z + t) '' S = T → (fun t => z + t) '' S = T' →
      limUnder (𝓝[T] (f z)) (u.heights k) = limUnder (𝓝[T'] z) (w.heights k) := by
    intro S T T' h1 h2
    rw [← htr (f z) S T h1, ← htr z S T' h2]
    unfold limUnder
    rw [Filter.map_map, Filter.map_map]
    exact congrArg _ (Filter.map_congr (heq.filter_mono nhdsWithin_le_nhds))
  unfold PiecewiseConstantBoundaryData.leftLim PiecewiseConstantBoundaryData.rightLim
  exact ⟨key (Iio 0) (Iio (f z)) (Iio z) (by simp) (by simp),
    key (Ioi 0) (Ioi (f z)) (Ioi z) (by simp) (by simp)⟩

end IGBlueprint.Lib.N8_1StageAlign
