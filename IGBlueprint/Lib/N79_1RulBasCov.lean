import IGBlueprint.Lib.N79_1RulBas
import IGBlueprint.Lib.N79_1CloNea

/-!
# Step 1b of 79.1: `BaseStep` and `CopyBaseStep` from `CoverHalf`

`nearEdges_of`: near the inner edge every graph follows the lines of the edge in windows as small as one likes, from `CoverHalf` alone (`RayStep` is not
needed, since only contacts on the edge count). `baseStep_of`, `copyBaseStep_of`: the two exact texts.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N79_1RulBas

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N79_1Cov (CoverHalf)
open IGBlueprint.Lib.N79_1RulOrd (BaseStep)
open IGBlueprint.Lib.N79_1RulHld (CopyBaseStep)

theorem nearEdges_of (hCov : CoverHalf) : NearEdges := by
  intro p hp hL I hI hs
  have h1 : ∀ᵐ h ∂I.gaussian p, ∀ (s : Bool) (n : ℕ), 1/((n:ℝ)+1) < I.modulus → ∃ A, I.lineBefore p h s A ∧
      ∃ w, A.finish = pt w ∧ w.re = I.modulus - 1/((n:ℝ)+1) :=
    ae_all_iff.2 fun s => ae_all_iff.2 fun n => by
      by_cases hn : 1/((n:ℝ)+1) < I.modulus
      · filter_upwards [(hL I hI hs).2.1 s n hn] with h h2 _
        obtain ⟨A, h3, h4, -⟩ := h2
        exact ⟨A, h3, h4⟩
      · exact Eventually.of_forall fun h h' => absurd h' hn
  filter_upwards [h1, (hL I hI hs).2.2.1, ae_all_iff.2 fun s : Bool => N79_1Clo.ae_edges hCov hp hI s] with h h2 h3 hE s G hG
  intro t ht hst N hN'
  -- a piece of the graph beyond the time `t`
  obtain ⟨n, hn, hlt⟩ := N79_1Rul.Loc.below_level hI hG ht
  obtain ⟨A, hA, w, hw, hwr⟩ := h2 s n hn
  obtain ⟨T, hT, rfl⟩ := h3 s A G hA hG
  have htT : t < T := by
    by_contra hc
    have h4 := hlt T ⟨hT.1, not_lt.1 hc⟩
    rw [N31_6.finish_part] at hw
    rw [hw, show (value (pt w)).re = w.re from rfl, hwr] at h4
    exact lt_irrefl _ h4
  have hT0 : 0 < T := ht.1.trans_lt htT
  have hTI : T ∈ unitInterval := ⟨hT0.le, hT.2⟩
  have hu : t / T ∈ Ico (0:ℝ) 1 := ⟨div_nonneg ht.1 hT0.le, (div_lt_one hT0).2 htT⟩
  have hr : (G.part 0 T).run (t / T) = G.run t := by
    rw [N48_3Fin.part_run G hTI ⟨hu.1, hu.2.le⟩, mul_div_cancel₀ _ hT0.ne']
  obtain ⟨c, ε, y, a, b, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := N79_1Clo.near_base hI.2.2.2.1 (hE s) hA.1 hA.2.1 hA.2.2.2.1 hA.2.2.2.2 hu (hr ▸ hst) (hr ▸ hN')
  have hb0 : 0 < b := hu.1.trans_lt g7
  have ha : a ∈ Icc (0:ℝ) 1 := by
    rcases g5 with ⟨-, h', -⟩ | ⟨h', h'', -⟩
    · rw [h']; simp
    · exact ⟨h'.le, (h''.trans hu.2).le⟩
  rw [N50_2Fin.TailE.part_part G hTI ha ⟨hb0.le, g8.le⟩] at g9
  refine ⟨c, ε, y, T * a, T * b, g1, g2, g3, g4, ?_, g6, by rwa [div_lt_iff₀' hT0] at g7,
    (mul_le_of_le_one_left hb0.le hT.2).trans_lt g8, g9⟩
  rcases g5 with ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩
  · exact Or.inl ⟨(div_eq_zero_iff.1 h4).resolve_right hT0.ne', by rw [h5, mul_zero], h6⟩
  · exact Or.inr ⟨mul_pos hT0 h4, by rwa [lt_div_iff₀' hT0] at h5, h6⟩

/-- **`BaseStep`** from `CoverHalf`. -/
theorem baseStep_of (hCov : CoverHalf) : BaseStep := baseStep_of_edges (nearEdges_of hCov)

/-- **`CopyBaseStep`** from `CoverHalf`. -/
theorem copyBaseStep_of (hCov : CoverHalf) : CopyBaseStep := copyBaseStep_of_edges (nearEdges_of hCov)

end IGBlueprint.Lib.N79_1RulBas
