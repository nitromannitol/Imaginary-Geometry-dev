import IGBlueprint.Lib.N27_1Pieces
import IGBlueprint.Lib.RationalBallCover

/-! Rational connected windows exhaust the image of the trial disk (Node 27.1, piece 12g). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open IGBlueprint.Lib.N14_1 (ballsU exists_ballsU_cover)

namespace Items

namespace Transfer

variable {k : ℝ} {e : Side} {U : Window} {z : ℂ} {g : ℂ → ℂ} {a : ℂ → ℝ} {L : ℂ → ℂ → ℝ}

/-- Compact convex pieces of the trial disk. -/
def diskPiece (m : ℕ) : Set ℂ :=
  closedBall 0 (3 - 1 / (m + 1)) ∩ {w | 1 / ((m : ℝ) + 1) ≤ w.im}

theorem diskPiece_facts (m : ℕ) :
    IsCompact (diskPiece m) ∧ IsPreconnected (diskPiece m) ∧ Complex.I ∈ diskPiece m ∧
      diskPiece m ⊆ trialDisk := by
  have h1 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  have h2 : 1 / ((m : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hconv : Convex ℝ (diskPiece m) :=
    (convex_closedBall _ _).inter (convex_halfSpace_ge Complex.imLm.isLinear _)
  refine ⟨(isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const Complex.continuous_im), hconv.isPreconnected, ⟨?_, ?_⟩, ?_⟩
  · rw [mem_closedBall, dist_zero_right, Complex.norm_I]
    linarith
  · simpa only [mem_setOf_eq, Complex.I_im] using h2
  · rintro w ⟨hw, hwi⟩
    refine ⟨lt_of_lt_of_le h1 hwi, ?_⟩
    rw [mem_closedBall] at hw
    rw [mem_ball]
    exact lt_of_le_of_lt hw (by linarith)

theorem diskPiece_cover {w : ℂ} (hw : w ∈ trialDisk) : ∃ m, w ∈ diskPiece m := by
  have hwi : 0 < w.im := hw.1
  have hw3 : dist w 0 < 3 := mem_ball.1 hw.2
  have hε : 0 < min w.im (3 - dist w 0) := lt_min hwi (by linarith)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  refine ⟨m, ?_, ?_⟩
  · rw [mem_closedBall]
    have := lt_of_lt_of_le hm (min_le_right _ _)
    linarith
  · exact (lt_of_lt_of_le hm (min_le_left _ _)).le

theorem rationalNest {U : Window} {z : ℂ} {g a L}
    (h : capOK U k e z g a L) :
    ∃ V, nestAt V z (g '' trialDisk) := by
  obtain ⟨hgc, -, -, hgI, hopen, -⟩ := h
  set Ω : Set ℂ := g '' trialDisk with hΩ
  have hpiece : ∀ m, IsCompact (g '' diskPiece m) ∧ IsPreconnected (g '' diskPiece m) ∧
      z ∈ g '' diskPiece m ∧ g '' diskPiece m ⊆ Ω := by
    intro m
    obtain ⟨hc, hp, hI, hs⟩ := diskPiece_facts m
    have hco : ContinuousOn g (diskPiece m) := hgc.mono (hs.trans subset_closure)
    exact ⟨hc.image_of_continuousOn hco, hp.image _ hco, ⟨Complex.I, hI, hgI⟩, image_mono hs⟩
  set Good : Finset (ℚ × ℚ × ℚ) → Prop := fun S =>
    IsPreconnected (ballsU S) ∧ z ∈ ballsU S ∧
      ∀ b ∈ S, closedBall (N14_1.ctr b) (b.2.2 : ℝ) ⊆ Ω with hGood
  have hcover : ∀ (K : Set ℂ), IsCompact K → IsPreconnected K → z ∈ K → K ⊆ Ω →
      ∃ S, Good S ∧ K ⊆ ballsU S := by
    intro K hK hKp hz hKΩ
    obtain ⟨S, h1, h2, h3⟩ := exists_ballsU_cover hK hKp ⟨z, hz⟩ hopen hKΩ
    exact ⟨S, ⟨h2, h1 hz, h3⟩, h1⟩
  have hcl : ∀ S, Good S → IsCompact (closure (ballsU S)) ∧ closure (ballsU S) ⊆ Ω ∧
      IsPreconnected (closure (ballsU S)) := by
    intro S hS
    have hsub : closure (ballsU S) ⊆ ⋃ b ∈ S, closedBall (N14_1.ctr b) (b.2.2 : ℝ) := by
      refine closure_minimal ?_ (isClosed_biUnion_finset fun _ _ => isClosed_closedBall)
      exact iUnion₂_mono fun b _ => ball_subset_closedBall
    have hcpt : IsCompact (⋃ b ∈ S, closedBall (N14_1.ctr b) (b.2.2 : ℝ)) :=
      S.isCompact_biUnion fun b _ => isCompact_closedBall _ _
    exact ⟨hcpt.of_isClosed_subset isClosed_closure hsub, hsub.trans (iUnion₂_subset hS.2.2),
      hS.1.closure⟩
  have hstep : ∀ (S : {S // Good S}) (m : ℕ), ∃ T : {S // Good S},
      closure (ballsU S.1) ⊆ ballsU T.1 ∧ g '' diskPiece m ⊆ ballsU T.1 := by
    intro S m
    obtain ⟨c1, c2, c3⟩ := hcl S.1 S.2
    obtain ⟨p1, p2, p3, p4⟩ := hpiece m
    obtain ⟨T, hT, hsub⟩ := hcover (closure (ballsU S.1) ∪ g '' diskPiece m) (c1.union p1)
      (IsPreconnected.union z (subset_closure S.2.2.1) p3 c3 p2) (Or.inr p3) (union_subset c2 p4)
    exact ⟨⟨T, hT⟩, subset_union_left.trans hsub, subset_union_right.trans hsub⟩
  choose next hnext1 hnext2 using hstep
  obtain ⟨S0, hS0, hS0sub⟩ := hcover _ (hpiece 0).1 (hpiece 0).2.1 (hpiece 0).2.2.1 (hpiece 0).2.2.2
  let S : ℕ → {S // Good S} := Nat.rec ⟨S0, hS0⟩ (fun m T => next T (m + 1))
  have hSsucc : ∀ m, S (m + 1) = next (S m) (m + 1) := fun m => rfl
  have hpieces : ∀ m, g '' diskPiece m ⊆ ballsU (S m).1 := by
    intro m
    cases m with
    | zero => exact hS0sub
    | succ m => rw [hSsucc]; exact hnext2 _ _
  have hopenS : ∀ m, IsOpen (ballsU (S m).1) := fun m =>
    isOpen_biUnion fun _ _ => isOpen_ball
  refine ⟨fun m => ⟨ballsU (S m).1, hopenS m⟩, fun m => ⟨?_, (S m).2.2.1,
    ⟨⟨z, (S m).2.2.1⟩, (S m).2.1⟩, ?_⟩, ?_⟩
  · refine ⟨(S m).1, ?_⟩
    change ballsU (S m).1 = _
    refine iUnion₂_congr fun b _ => ?_
    congr 1
  · refine ⟨(hcl _ (S m).2).1, ?_⟩
    change closure (ballsU (S m).1) ⊆ ballsU (S (m + 1)).1
    rw [hSsucc]
    exact hnext1 _ _
  · change (⋃ m, ballsU (S m).1) = Ω
    refine Subset.antisymm (iUnion_subset fun m => ?_) ?_
    · exact subset_closure.trans (hcl _ (S m).2).2.1
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨m, hm⟩ := diskPiece_cover hw
      exact mem_iUnion.2 ⟨m, hpieces m (mem_image_of_mem g hm)⟩

end Transfer
end Items
end IGBlueprint.Lib.N27_1.Q025
