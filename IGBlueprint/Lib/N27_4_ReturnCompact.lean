import IGBlueprint.Lib.N27_4_FirstZero
import IGBlueprint.Lib.N27_4_CapBasics
import IGBlueprint.Lib.N1_1LiftMeas

/-!
# Node 27.4: a return is a first hit of a compact image

A return of a curve to `f '' (K ∩ H)` is the first hit, after some rational time, of the image of one of
countably many compact pieces of `K ∩ H`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

/-- The part of `K` in a closed ball and at positive distance from the real line. -/
def compactPiece (K : Set ℂ) (j : ℕ) : Set ℂ :=
  K ∩ closedBall 0 (j : ℝ) ∩ {z | 1 / ((j : ℝ) + 1) ≤ z.im}

theorem compactPiece_spec {K : Set ℂ} (hK : IsClosed K) :
    (∀ j, IsCompact (compactPiece K j) ∧ compactPiece K j ⊆ K ∩ H) ∧
    K ∩ H ⊆ ⋃ j, compactPiece K j := by
  refine ⟨fun j => ⟨?_, fun z hz => ⟨hz.1.1, ?_⟩⟩, fun z hz => ?_⟩
  · have h1 : IsCompact (closedBall (0 : ℂ) (j : ℝ)) := isCompact_closedBall _ _
    exact (h1.inter_left hK).inter_right (isClosed_le continuous_const continuous_im)
  · have h1 : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    exact lt_of_lt_of_le h1 hz.2
  · have him : 0 < z.im := hz.2
    obtain ⟨j, hj⟩ := exists_nat_gt (max (dist z 0) (1 / z.im))
    have h1 : dist z 0 < j := (le_max_left _ _).trans_lt hj
    have h2 : 1 / z.im < (j : ℝ) + 1 := ((le_max_right _ _).trans_lt hj).trans (lt_add_one _)
    refine mem_iUnion.2 ⟨j, ⟨hz.1, h1.le⟩, ?_⟩
    change 1 / ((j : ℝ) + 1) ≤ z.im
    exact ((one_div_lt him (by positivity)).1 h2).le

/-- The first hit of the image of `C` after the rational time `r`. -/
def compactClock (C : Set ℂ) (r : ℚ) (a : Curve) (f : ℂ → ℂ) : ℝ :=
  firstZero r fun q => infDist (value (a.run q)) (f '' C)

theorem compactClock_covers {K : Set ℂ} (hK : IsClosed K) {f : ℂ → ℂ} (hf : ContinuousOn f H)
    {a : Curve} (hs : a.Simple) (ha : halfChord a) {u k θ : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hr : (boundaryPassage k θ a).returning u (f '' (K ∩ H))) :
    ∃ (j : ℕ) (r : ℚ), compactClock (compactPiece K j) r a f = u := by
  obtain ⟨hp, hcov⟩ := compactPiece_spec hK
  obtain ⟨⟨y, hy, hyu⟩, hout⟩ := hr
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov hy)
  obtain ⟨l, hl, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hu.1).1 hout
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (max_lt hl hu.1)
  have hrl : l < (r : ℝ) := (le_max_left _ _).trans_lt hr1
  have hr0 : 0 < (r : ℝ) := (le_max_right _ _).trans_lt hr1
  have hfin : ∀ t ∈ Ico (0 : ℝ) 1, a.run t ≠ pole := fun t ht h1 =>
    ht.2.ne (hs ⟨ht.1, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ (h1.trans ha.2.1.symm))
  refine ⟨j, r, ?_⟩
  refine firstZero_infDist_eq (γ := (boundaryPassage k θ a).pos) hr2 hu.2 ?_ ?_ ?_ ?_ ?_
  · exact (continuousOn_boundaryPassage_pos hfin).mono fun t ht =>
      ⟨hr0.le.trans ht.1, ht.2.trans_lt hu.2⟩
  · exact ((hp j).1.image_of_continuousOn (hf.mono fun z hz => ((hp j).2 hz).2)).isClosed
  · exact ⟨f y, y, hj, rfl⟩
  · intro t ht h1
    exact hsub ⟨hrl.trans_le ht.1, ht.2⟩ (image_mono (hp j).2 h1)
  · exact ⟨y, hj, hyu⟩

end IGBlueprint.Lib.N27_4
