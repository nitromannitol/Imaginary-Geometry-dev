import IGBlueprint.Lib.N79_1RulLocAsm
import IGBlueprint.Lib.N79_1RulFst
import IGBlueprint.Lib.N79_1GwgCrv
import IGBlueprint.Lib.N79_1Clo

/-!
# `LocStep`: reduction to one line for each level

`NearLines` is the one open part: up to every level there is a line which follows its rays and edge lines in windows as small as we like.
`nearGraphs_of`: then every graph does, because the lines of one field are pieces of its graph. `locStep_of_lines`: `LocStep` from `NearLines`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1Rul.Loc

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul IGBlueprint.Lib.N79_1Rul.Law
open IGBlueprint.Lib.N79_1Clo (FollowsNear)

/-- **Lines in small windows.** The second clause of `linesGiven`, for both lines, with windows in every neighborhood of the point:
`FollowsNear` in place of `follows`. -/
def NearLines : Prop := ∀ (p : PairParameters) (I : AnnularCut), p.good → (∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) →
  I.marked → I.separated →
  ∀ (s : Bool) (n : ℕ), 1/((n:ℝ)+1) < I.modulus → ∀ᵐ h ∂I.gaussian p, ∃ A, I.lineBefore p h s A ∧
    (∃ w, A.finish = pt w ∧ w.re = I.modulus - 1/((n:ℝ)+1)) ∧ FollowsNear p I h s A

variable {p : PairParameters} {I : AnnularCut} {h : Fld I.window} {s : Bool} {G : Curve}

/-- Before its end a graph stays away from the outer edge. -/
theorem below_level (hI : I.marked) (hG : I.graphAt p h s G) {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    ∃ n : ℕ, 1/((n:ℝ)+1) < I.modulus ∧ ∀ u ∈ Icc (0:ℝ) t, (value (G.run u)).re < I.modulus - 1/((n:ℝ)+1) := by
  have hM : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨-, -, -, h4, h5, -⟩ := hG
  have hsb : ∀ u ∈ Icc (0:ℝ) t, G.run u ∈ I.strip ∪ I.base := fun u hu => by
    have hu1 : u ∈ unitInterval := ⟨hu.1, hu.2.trans ht.2.le⟩
    exact (h5 ⟨u, hu1, rfl⟩).resolve_right fun h' => ((hu.2.trans_lt ht.2).ne (edge_only h4 hu1 h')).elim
  have htr : (G.part 0 t).trace ⊆ I.strip ∪ I.base := by
    rw [N15_1.trace_part G le_rfl ht.1 ht.2.le]
    rintro _ ⟨u, hu, rfl⟩; exact hsb u hu
  have hc : ContinuousOn (fun u => (value ((G.part 0 t).run u)).re) (Icc 0 1) :=
    Complex.continuous_re.comp_continuousOn (N79_1Gwg.run_contOn hM htr)
  obtain ⟨v, hv, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, by simp⟩ hc
  have hvM : (value ((G.part 0 t).run v)).re < I.modulus := by
    rcases htr ⟨v, hv, rfl⟩ with ⟨w, hw, e⟩ | ⟨w, hw, e⟩
    · rw [← e]; exact hw.2
    · rw [← e]; show w.re < _; rw [show w.re = 0 from hw]; exact hM
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hM (sub_pos.2 hvM))
  refine ⟨n, hn.trans_le (min_le_left _ _), fun u hu => ?_⟩
  have h6 : (value (G.run u)).re ≤ (value ((G.part 0 t).run v)).re := by
    rcases ht.1.eq_or_lt with h0 | h0
    · have hu0 : u = 0 := le_antisymm (hu.2.trans h0.symm.le) hu.1
      have h7 := hmax (show (0:ℝ) ∈ Icc (0:ℝ) 1 by simp)
      have h8 : (G.part 0 t).run 0 = G.run u := by
        rw [N48_3Fin.part_run G ⟨ht.1, ht.2.le⟩ ⟨le_rfl, zero_le_one⟩, mul_zero, hu0]
      rw [← h8]; exact h7
    · have h7 := hmax (show u / t ∈ Icc (0:ℝ) 1 from ⟨div_nonneg hu.1 h0.le, (div_le_one h0).2 hu.2⟩)
      have h8 : (G.part 0 t).run (u / t) = G.run u := by
        rw [N48_3Fin.part_run G ⟨ht.1, ht.2.le⟩ ⟨div_nonneg hu.1 h0.le, (div_le_one h0).2 hu.2⟩, mul_div_cancel₀ _ h0.ne']
      rw [← h8]; exact h7
  have h9 := hn.trans_le (min_le_right _ _)
  linarith

/-- **All graphs from one line for each level.** -/
theorem nearGraphs_of (hN : NearLines) : NearGraphs := by
  intro p I hp hL hI hs
  have h1 : ∀ᵐ h ∂I.gaussian p, ∀ (s : Bool) (n : ℕ), 1/((n:ℝ)+1) < I.modulus → ∃ A, I.lineBefore p h s A ∧
      (∃ w, A.finish = pt w ∧ w.re = I.modulus - 1/((n:ℝ)+1)) ∧ FollowsNear p I h s A :=
    ae_all_iff.2 fun s => ae_all_iff.2 fun n => by
      by_cases hn : 1/((n:ℝ)+1) < I.modulus
      · exact (hN p I hp hL hI hs s n hn).mono fun h hh _ => hh
      · exact Eventually.of_forall fun h h' => absurd h' hn
  filter_upwards [h1, (hL I hI hs).2.2.1] with h h2 h3 s G hG
  -- a piece of the graph beyond the time `t`
  have key : ∀ t ∈ Ico (0:ℝ) 1, ∃ T ∈ Ioc t 1, FollowsNear p I h s (G.part 0 T) := fun t ht => by
    obtain ⟨n, hn, hlt⟩ := below_level hI hG ht
    obtain ⟨A, hA, ⟨w, hw, hwr⟩, hF⟩ := h2 s n hn
    obtain ⟨T, hT, rfl⟩ := h3 s A G hA hG
    refine ⟨T, ⟨?_, hT.2⟩, hF⟩
    by_contra hc
    have h4 := hlt T ⟨hT.1, not_lt.1 hc⟩
    rw [N31_6.finish_part] at hw
    rw [hw, show (value (pt w)).re = w.re from rfl, hwr] at h4
    exact lt_irrefl _ h4
  have cut : ∀ {T a b : ℝ}, T ∈ unitInterval → a ∈ Icc (0:ℝ) 1 → b ∈ Icc (0:ℝ) 1 → (G.part 0 T).part a b = G.part (T * a) (T * b) :=
    fun hT ha hb => N50_2Fin.TailE.part_part G hT ha hb
  constructor
  · intro t ht hst N hN'
    obtain ⟨T, hT, hF⟩ := key t ⟨ht.1.le, ht.2⟩
    have hT0 : 0 < T := ht.1.trans hT.1
    have hTI : T ∈ unitInterval := ⟨hT0.le, hT.2⟩
    have hu : t / T ∈ Ioo (0:ℝ) 1 := ⟨div_pos ht.1 hT0, (div_lt_one hT0).2 hT.1⟩
    have hr : (G.part 0 T).run (t / T) = G.run t := by
      rw [N48_3Fin.part_run G hTI ⟨hu.1.le, hu.2.le⟩, mul_div_cancel₀ _ hT0.ne']
    obtain ⟨c, z, δ, η, ε, a, b, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13⟩ := hF.1 (t / T) hu (hr ▸ hst) N (hr ▸ hN')
    have hb0 : 0 < b := hu.1.trans g11
    rw [cut hTI ⟨g9.le, (g10.trans hu.2).le⟩ ⟨hb0.le, g12.le⟩] at g13
    exact ⟨c, z, δ, η, ε, T * a, T * b, g1, g2, g3, g4, g5, g6, g7, g8, mul_pos hT0 g9, by rwa [lt_div_iff₀' hT0] at g10,
      by rwa [div_lt_iff₀' hT0] at g11, (mul_le_of_le_one_left hb0.le hT.2).trans_lt g12, g13⟩
  · intro t ht hst N hN'
    obtain ⟨T, hT, hF⟩ := key t ht
    have hT0 : 0 < T := ht.1.trans_lt hT.1
    have hTI : T ∈ unitInterval := ⟨hT0.le, hT.2⟩
    have hu : t / T ∈ Ico (0:ℝ) 1 := ⟨div_nonneg ht.1 hT0.le, (div_lt_one hT0).2 hT.1⟩
    have hr : (G.part 0 T).run (t / T) = G.run t := by
      rw [N48_3Fin.part_run G hTI ⟨hu.1, hu.2.le⟩, mul_div_cancel₀ _ hT0.ne']
    obtain ⟨c, ε, y, a, b, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := hF.2 (t / T) hu (hr ▸ hst) N (hr ▸ hN')
    have hb0 : 0 < b := hu.1.trans_lt g7
    have ha : a ∈ Icc (0:ℝ) 1 := by
      rcases g5 with ⟨-, h', -⟩ | ⟨h', h'', -⟩
      · rw [h']; simp
      · exact ⟨h'.le, (h''.trans hu.2).le⟩
    rw [cut hTI ha ⟨hb0.le, g8.le⟩] at g9
    refine ⟨c, ε, y, T * a, T * b, g1, g2, g3, g4, ?_, g6, by rwa [div_lt_iff₀' hT0] at g7,
      (mul_le_of_le_one_left hb0.le hT.2).trans_lt g8, g9⟩
    rcases g5 with ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩
    · exact Or.inl ⟨(div_eq_zero_iff.1 h4).resolve_right hT0.ne', by rw [h5, mul_zero], h6⟩
    · exact Or.inr ⟨mul_pos hT0 h4, by rwa [lt_div_iff₀' hT0] at h5, h6⟩

/-- **`LocStep` from the lines in small windows.** -/
theorem locStep_of_lines (hN : NearLines) : LocStep := locStep_of (nearGraphs_of hN)

/-- `NearStep` of `N79_1Clo`, asked for both lines, is enough. -/
theorem nearLines_of_before (hN : ∀ p : PairParameters, p.good → ∀ I : AnnularCut, I.marked → I.separated → ∀ᵐ h ∂I.gaussian p,
      ∀ (s : Bool) (A : Curve), I.lineBefore p h s A → FollowsNear p I h s A) : NearLines := by
  intro p I hp hL hI hs s n hn
  filter_upwards [hN p hp I hI hs, (hL I hI hs).2.1 s n hn] with h h1 h2
  obtain ⟨A, h3, h4, -⟩ := h2
  exact ⟨A, h3, h4, h1 s A h3⟩

end IGBlueprint.Lib.N79_1Rul.Loc
