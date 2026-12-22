import IGBlueprint.Lib.N7_4RandomLocality
import IGBlueprint.Lib.N7_4OppFactor
import IGBlueprint.Lib.N7_4DownFiber
import IGBlueprint.Lib.N7_4TwoWallOrderB
import IGBlueprint.Lib.N7_4ZipConj
import IGBlueprint.Lib.N7_4SampleStage
import IGBlueprint.Lib.N7_4PocketReader
import IGBlueprint.Lib.N42_1StrandGeometry
import IGBlueprint.Lib.N42_1OutwardCode
import IGBlueprint.Lib.N4_5CapacityRead
import IGBlueprint.Lib.N6_1Thr
import IGBlueprint.Lib.N15_3Up
import IGBlueprint.Lib.N4_1Stage
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.N30_1Subparts
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N17_2Close
import IGBlueprint.Lib.N14_3Strict
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N5_3FieldShift
import IGBlueprint.Lib.N6_4Bank
import IGBlueprint.Lib.N42_1UpdateExact
import IGBlueprint.Lib.N42_1JoinGeometry
import IGBlueprint.Lib.N42_1StageCurve
import IGBlueprint.Lib.LiftedFuture
import IGBlueprint.Lib.N4_5E
import IGBlueprint.Lib.N14_1LocalField
import IGBlueprint.Lib.N6_4Tip
import IGBlueprint.Lib.N4_6LandingDensity
import IGBlueprint.Lib.N22_1CurveParts
import IGBlueprint.Lib.N4_6ClosedHit
import IGBlueprint.Lib.N3_2FullBranch
import IGBlueprint.Lib.N42_1ClosedChart
import IGBlueprint.Lib.N42_1PhysicalMarks
import IGBlueprint.Lib.N42_1SurvivingMarks
import InteractingSLE.Spec.Supplement.GB7aB
import IGBlueprint.S05
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import IGBlueprint.Lib.N7_4CurveTools

/-!
# Node 7.4: Marks and cumulative weights at a new root, and stage paths
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex Metric
open scoped NNReal ENNReal Real Classical BigOperators

namespace IGBlueprint.Lib.N7_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2
open QuantumZipper (H Hbar)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

local instance : CompactSpace N42_1ChartRead.K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
local instance : Nonempty N42_1ChartRead.K := ⟨⟨pole, N1_1.pole_mem_closure_half⟩⟩

theorem mem_marks_atNewRoot_iff_jump {k : ℝ} (w : Word) (y x : ℝ) (hx : x ≠ 0) :
    x ∈ (w.atNewRoot k y).marks ↔
      x + y ∈ InteractingSLE.PiecewiseConstantBoundaryData.jumpSet (w.heights k) (N7_1H.marksF w) := by
  let b := N7_1H.stepsOf k w
  have he : w.atNewRoot k y = b.word k y 0 := by
    unfold Word.atNewRoot b N7_1H.stepsOf; rw [N42_1Connector.breaks_eq_marksF]
  rw [he, N42_1WordField.word_marks]
  unfold InteractingSLE.forceJumpSet
  simp only [mem_insert_iff, mem_union, mem_range, hx, false_or]
  constructor
  · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
    · rcases InteractingSLE.Supp8.flowLineXL_cases y i with h0 | ⟨z, hz, _, hzx⟩
      · exact (hx (hi.symm.trans h0)).elim
      · have : x + y = z := by linarith [hi.symm.trans hzx]
        simpa [b, N7_1H.stepsOf, this] using hz
    · rcases InteractingSLE.Supp8.flowLineXR_cases y j with h0 | ⟨z, hz, _, hzx⟩
      · exact (hx (hj.symm.trans h0)).elim
      · have : x + y = z := by linarith [hj.symm.trans hzx]
        simpa [b, N7_1H.stepsOf, this] using hz
  · intro hz
    have hxy : x + y ≠ y := fun h => hx (by linarith)
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · left
      have hmem : x + y ∈ (InteractingSLE.PiecewiseConstantBoundaryData.jumpSet b.value b.changes).filter (· < y) :=
        Finset.mem_filter.2 ⟨hz, hlt⟩
      obtain ⟨i, hi⟩ : x + y ∈ Set.range (((InteractingSLE.PiecewiseConstantBoundaryData.jumpSet b.value b.changes).filter (· < y)).orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact hmem
      refine ⟨Fin.succ (Fin.rev i), ?_⟩
      refine (Fin.cons_succ (α := fun _ => ℝ) _ _ _).trans ?_
      change _ - y = x
      rw [Fin.rev_rev, hi]; ring
    · right
      have hmem : x + y ∈ (InteractingSLE.PiecewiseConstantBoundaryData.jumpSet b.value b.changes).filter (y < ·) :=
        Finset.mem_filter.2 ⟨hz, hgt⟩
      obtain ⟨j, hj⟩ : x + y ∈ Set.range (((InteractingSLE.PiecewiseConstantBoundaryData.jumpSet b.value b.changes).filter (y < ·)).orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact hmem
      refine ⟨Fin.succ j, ?_⟩
      refine (Fin.cons_succ (α := fun _ => ℝ) _ _ _).trans ?_
      change _ - y = x
      rw [hj]; ring

theorem cum_same_atNewRoot {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) {s : Side}
    {y x : ℝ} (hy : y ∈ s.ray) (hx : x ∈ s.ray) :
    (w.atNewRoot k y).cum s |x| = w.cum s |x + y| := by
  have hNew : (w.atNewRoot k y).ordered := N5_2.word_ordered _ _ _ _
  -- Pick `δ > 0` small enough that `(x, x + s.sign * δ]` avoids marks of `w.atNewRoot k y` and `(x+y, x+y+s.sign*δ]` avoids `w.marks`!
  have hfin : ((w.atNewRoot k y).marks ∪ (fun z => z - y) '' w.marks).Finite :=
    (N4_1.marks_finite _).union ((N4_1.marks_finite _).image _)
  obtain ⟨ε, hε, hno⟩ : ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε,
      x + s.sign * t ∉ (w.atNewRoot k y).marks ∧ (x + s.sign * t) + y ∉ w.marks := by
    have hfin' : ((fun z => s.sign * (z - x)) '' ((w.atNewRoot k y).marks ∪ (fun z => z - y) '' w.marks) ∩ Ioi 0).Finite :=
      (hfin.image _).inter_of_left _
    by_cases hne : ((fun z => s.sign * (z - x)) '' ((w.atNewRoot k y).marks ∪ (fun z => z - y) '' w.marks) ∩ Ioi 0).Nonempty
    · obtain ⟨m, hm_mem, hm_min⟩ := hfin'.exists_minimalFor id _ hne
      refine ⟨m, hm_mem.2, fun t ht => ?_⟩
      have hnot : x + s.sign * t ∉ (w.atNewRoot k y).marks ∪ (fun z => z - y) '' w.marks := fun hmem => by
        have htm : t ∈ (fun z => s.sign * (z - x)) '' ((w.atNewRoot k y).marks ∪ (fun z => z - y) '' w.marks) ∩ Ioi 0 :=
          ⟨⟨x + s.sign * t, hmem, by show s.sign * (x + s.sign * t - x) = t; rw [add_sub_cancel_left, ← mul_assoc, N4_5G.sign_sq, one_mul]⟩, ht.1⟩
        exact (not_lt_of_ge (hm_min htm ht.2.le)) ht.2
      exact ⟨fun h => hnot (Or.inl h), fun h => hnot (Or.inr ⟨_, h, by ring⟩)⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, one_pos, fun t ht => ?_⟩
      have hnot : x + s.sign * t ∉ (w.atNewRoot k y).marks ∪ (fun z => z - y) '' w.marks := fun hmem => by
        have htm : t ∈ (fun z => s.sign * (z - x)) '' ((w.atNewRoot k y).marks ∪ (fun z => z - y) '' w.marks) ∩ Ioi 0 :=
          ⟨⟨x + s.sign * t, hmem, by show s.sign * (x + s.sign * t - x) = t; rw [add_sub_cancel_left, ← mul_assoc, N4_5G.sign_sq, one_mul]⟩, ht.1⟩
        rw [hne] at htm; exact htm
      exact ⟨fun h => hnot (Or.inl h), fun h => hnot (Or.inr ⟨_, h, by ring⟩)⟩
  set t := ε / 2
  have ht : t ∈ Ioo (0 : ℝ) ε := ⟨half_pos hε, half_lt_self hε⟩
  set x' := x + s.sign * t
  have hx'_r : x' ∈ s.ray := by
    show 0 < s.sign * (x + s.sign * t); rw [mul_add, ← mul_assoc, N4_5G.sign_sq, one_mul]; exact add_pos hx ht.1
  have hxy'_r : x' + y ∈ s.ray := by show 0 < s.sign * (x' + y); rw [mul_add]; exact add_pos hx'_r hy
  have hx'0 : x' ≠ 0 := fun h0 => by rw [h0] at hx'_r; simp [Side.ray] at hx'_r
  have hht := N42_1ConnectorRead.atNewRoot_heights hk w x' y hx'0 (hno t ht).2
  rw [N42_1ConnectorRead.heights_side hNew k hx'_r (hno t ht).1,
      N42_1ConnectorRead.heights_side hw k hxy'_r (hno t ht).2] at hht
  have hlam : lam k ≠ 0 := (div_pos Real.pi_pos (Real.sqrt_pos.2 hk)).ne'
  have hcum_eq' : (w.atNewRoot k y).cum s |x'| = w.cum s |x' + y| := by
    have hsne : s.sign * lam k ≠ 0 := mul_ne_zero (by cases s <;> simp [Side.sign]) hlam
    have := mul_left_cancel₀ hsne hht
    linarith
  have habs_x' : |x'| = |x| + t := by
    cases s with
    | left =>
      have h1 : x < 0 := by simpa [Side.ray, Side.sign] using hx
      have h2 : x' < 0 := by simpa [Side.ray, Side.sign] using hx'_r
      rw [abs_of_neg h1, abs_of_neg h2]; dsimp [x']; simp [Side.sign] <;> ring
    | right =>
      have h1 : 0 < x := by simpa [Side.ray, Side.sign] using hx
      have h2 : 0 < x' := by simpa [Side.ray, Side.sign] using hx'_r
      rw [abs_of_pos h1, abs_of_pos h2]; dsimp [x']; simp [Side.sign]
  have habs_xy' : |x' + y| = |x + y| + t := by
    have hxy_r : x + y ∈ s.ray := by show 0 < s.sign * (x + y); rw [mul_add]; exact add_pos hx hy
    cases s with
    | left =>
      have h1 : x + y < 0 := by simpa [Side.ray, Side.sign] using hxy_r
      have h2 : x' + y < 0 := by simpa [Side.ray, Side.sign] using hxy'_r
      rw [abs_of_neg h1, abs_of_neg h2]; dsimp [x']; simp [Side.sign] <;> ring
    | right =>
      have h1 : 0 < x + y := by simpa [Side.ray, Side.sign] using hxy_r
      have h2 : 0 < x' + y := by simpa [Side.ray, Side.sign] using hxy'_r
      rw [abs_of_pos h1, abs_of_pos h2]; dsimp [x']; simp [Side.sign] <;> ring
  have h1 : (w.atNewRoot k y).cum s |x| = (w.atNewRoot k y).cum s |x'| := by
    rw [habs_x']
    refine cum_const_of_noMarks_Ioc hNew s (abs_nonneg x) (by linarith [ht.1]) fun r hr1 hr2 => ?_
    have hr_eq : s.sign * r = x + s.sign * (r - |x|) := by
      cases s with
      | left => have hx1 : x < 0 := by simpa [Side.ray, Side.sign] using hx
                rw [abs_of_neg hx1]; simp [Side.sign] <;> ring
      | right => have hx1 : 0 < x := by simpa [Side.ray, Side.sign] using hx
                 rw [abs_of_pos hx1]; simp [Side.sign] <;> ring
    rw [hr_eq]
    exact (hno (r - |x|) ⟨by linarith, by linarith [ht.2]⟩).1
  have h2 : w.cum s |x + y| = w.cum s |x' + y| := by
    rw [habs_xy']
    refine cum_const_of_noMarks_Ioc hw s (abs_nonneg _) (by linarith [ht.1]) fun r hr1 hr2 => ?_
    have hxy_r : x + y ∈ s.ray := by show 0 < s.sign * (x + y); rw [mul_add]; exact add_pos hx hy
    have hr_eq : s.sign * r = (x + s.sign * (r - |x + y|)) + y := by
      cases s with
      | left => have hx1 : x + y < 0 := by simpa [Side.ray, Side.sign] using hxy_r
                rw [abs_of_neg hx1]; simp [Side.sign] <;> ring
      | right => have hx1 : 0 < x + y := by simpa [Side.ray, Side.sign] using hxy_r
                 rw [abs_of_pos hx1]; simp [Side.sign] <;> ring
    rw [hr_eq]
    exact (hno (r - |x + y|) ⟨by linarith, by linarith [ht.2]⟩).2
  rw [h1, hcum_eq', ← h2]

theorem cum_same_zero_atNewRoot {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) {s : Side}
    {y : ℝ} (hy : y ∈ s.ray) :
    (w.atNewRoot k y).cum s 0 = w.cum s |y| := by
  have hNew : (w.atNewRoot k y).ordered := N5_2.word_ordered _ _ _ _
  have hfin : ((w.atNewRoot k y).marks ∪ (fun z => z - y) '' w.marks).Finite :=
    (N4_1.marks_finite _).union ((N4_1.marks_finite _).image _)
  obtain ⟨ε, hε, hno⟩ : ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε,
      s.sign * t ∉ (w.atNewRoot k y).marks ∧ s.sign * t + y ∉ w.marks := by
    have hfin' : ((fun z => s.sign * z) '' ((w.atNewRoot k y).marks ∪ (fun z => z - y) '' w.marks) ∩ Ioi 0).Finite :=
      (hfin.image _).inter_of_left _
    by_cases hne : ((fun z => s.sign * z) '' ((w.atNewRoot k y).marks ∪ (fun z => z - y) '' w.marks) ∩ Ioi 0).Nonempty
    · obtain ⟨m, hm_mem, hm_min⟩ := hfin'.exists_minimalFor id _ hne
      refine ⟨m, hm_mem.2, fun t ht => ?_⟩
      have hnot : s.sign * t ∉ (w.atNewRoot k y).marks ∪ (fun z => z - y) '' w.marks := fun hmem => by
        have htm : t ∈ (fun z => s.sign * z) '' ((w.atNewRoot k y).marks ∪ (fun z => z - y) '' w.marks) ∩ Ioi 0 :=
          ⟨⟨s.sign * t, hmem, by show _ * (_ * t) = t; rw [← mul_assoc, N4_5G.sign_sq, one_mul]⟩, ht.1⟩
        exact (not_lt_of_ge (hm_min htm ht.2.le)) ht.2
      exact ⟨fun h => hnot (Or.inl h), fun h => hnot (Or.inr ⟨_, h, by ring⟩)⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, one_pos, fun t ht => ?_⟩
      have hnot : s.sign * t ∉ (w.atNewRoot k y).marks ∪ (fun z => z - y) '' w.marks := fun hmem => by
        have htm : t ∈ (fun z => s.sign * z) '' ((w.atNewRoot k y).marks ∪ (fun z => z - y) '' w.marks) ∩ Ioi 0 :=
          ⟨⟨s.sign * t, hmem, by show _ * (_ * t) = t; rw [← mul_assoc, N4_5G.sign_sq, one_mul]⟩, ht.1⟩
        rw [hne] at htm; exact htm
      exact ⟨fun h => hnot (Or.inl h), fun h => hnot (Or.inr ⟨_, h, by ring⟩)⟩
  set t := ε / 2
  have ht : t ∈ Ioo (0 : ℝ) ε := ⟨half_pos hε, half_lt_self hε⟩
  have hst_r : s.sign * t ∈ s.ray := by show 0 < s.sign * (s.sign * t); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact ht.1
  have habs_st : |s.sign * t| = t := by rw [abs_mul, N14_1.abs_sign, one_mul, abs_of_pos ht.1]
  have habs_sty : |s.sign * t + y| = |y| + t := by
    cases s with
    | left => have hy1 : y < 0 := by simpa [Side.ray, Side.sign] using hy
              rw [abs_of_neg hy1, abs_of_neg (by simp [Side.sign]; linarith [ht.1])]; simp [Side.sign] <;> ring
    | right => have hy1 : 0 < y := by simpa [Side.ray, Side.sign] using hy
               rw [abs_of_pos hy1, abs_of_pos (by simp [Side.sign]; linarith [ht.1])]; simp [Side.sign] <;> ring
  have h1 : (w.atNewRoot k y).cum s 0 = (w.atNewRoot k y).cum s t :=
    cum_const_of_noMarks_Ioc hNew s le_rfl ht.1.le fun r hr1 hr2 => (hno r ⟨hr1, hr2.trans_lt ht.2⟩).1
  have h2 : w.cum s |y| = w.cum s (|y| + t) := by
    refine cum_const_of_noMarks_Ioc hw s (abs_nonneg y) (by linarith [ht.1]) fun r hr1 hr2 => ?_
    have hr_eq : s.sign * r = s.sign * (r - |y|) + y := by
      cases s with
      | left => have hy1 : y < 0 := by simpa [Side.ray, Side.sign] using hy
                rw [abs_of_neg hy1]; simp [Side.sign] <;> ring
      | right => have hy1 : 0 < y := by simpa [Side.ray, Side.sign] using hy
                 rw [abs_of_pos hy1]; simp [Side.sign] <;> ring
    rw [hr_eq]; exact (hno (r - |y|) ⟨by linarith, by linarith [ht.2]⟩).2
  rw [h1, ← habs_st, cum_same_atNewRoot hk hw hy hst_r, habs_sty, ← h2]

theorem cum_opp_zero_atNewRoot_of_noMarks {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered)
    {s : Side} {y : ℝ} (hy : y ∈ s.ray) (hnm : ∀ z ∈ s.ray, |z| < |y| → z ∉ w.marks) :
    (w.atNewRoot k y).cum s.opp 0 = -2 - w.cum s 0 := by
  have hNew : (w.atNewRoot k y).ordered := N5_2.word_ordered _ _ _ _
  have hy_pos : 0 < |y| := abs_pos.2 fun h0 => by rw [h0] at hy; simp [Side.ray] at hy
  have hy_eq : y = s.sign * |y| := by
    cases s with
    | left => have hy1 : y < 0 := by simpa [Side.ray, Side.sign] using hy
              rw [abs_of_neg hy1]; simp [Side.sign]
    | right => have hy1 : 0 < y := by simpa [Side.ray, Side.sign] using hy
               rw [abs_of_pos hy1]; simp [Side.sign]
  have hvert : ENNReal.ofReal |y| ≤ sInf (ENNReal.ofReal ∘ abs '' (w.sites s ∩ s.ray)) := by
    refine le_sInf fun r hr => ?_
    obtain ⟨z, ⟨hzs, hzr⟩, rfl⟩ := hr
    refine ENNReal.ofReal_le_ofReal ?_
    by_contra hlt; push_neg at hlt
    have hzm : z ∈ w.marks := by
      obtain ⟨b, hb⟩ := hzs
      obtain ⟨i, hi⟩ := List.mem_iff_get.1 hb
      cases s with
      | left => exact Or.inr (Or.inl ⟨i, by simpa [Word.xL, Word.atSide, Side.select] using congrArg Prod.fst hi⟩)
      | right => exact Or.inr (Or.inr ⟨i, by simpa [Word.xR, Word.atSide, Side.select] using congrArg Prod.fst hi⟩)
    exact hnm z hzr hlt hzm
  obtain ⟨ε, hε, hno⟩ : ∃ ε > 0, ε < |y| ∧ ∀ t ∈ Ioo (0 : ℝ) ε, s.opp.sign * t ∉ (w.atNewRoot k y).marks := by
    have hfin' : ((fun z => s.opp.sign * z) '' (w.atNewRoot k y).marks ∩ Ioo 0 |y|).Finite :=
      ((N4_1.marks_finite _).image _).inter_of_left _
    by_cases hne : ((fun z => s.opp.sign * z) '' (w.atNewRoot k y).marks ∩ Ioo 0 |y|).Nonempty
    · obtain ⟨m, hm_mem, hm_min⟩ := hfin'.exists_minimalFor id _ hne
      refine ⟨m, hm_mem.2.1, hm_mem.2.2, fun t ht hmem => ?_⟩
      have htm : t ∈ (fun z => s.opp.sign * z) '' (w.atNewRoot k y).marks ∩ Ioo 0 |y| :=
        ⟨⟨s.opp.sign * t, hmem, by show _ * (_ * t) = t; rw [← mul_assoc, N4_5G.sign_sq, one_mul]⟩, ht.1, ht.2.trans hm_mem.2.2⟩
      exact (not_lt_of_ge (hm_min htm ht.2.le)) ht.2
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨|y| / 2, half_pos hy_pos, half_lt_self hy_pos, fun t ht hmem => ?_⟩
      have htm : t ∈ (fun z => s.opp.sign * z) '' (w.atNewRoot k y).marks ∩ Ioo 0 |y| :=
        ⟨⟨s.opp.sign * t, hmem, by show _ * (_ * t) = t; rw [← mul_assoc, N4_5G.sign_sq, one_mul]⟩, ht.1, ht.2.trans (half_lt_self hy_pos)⟩
      rw [hne] at htm; exact htm
  set t := ε / 2
  have ht : t ∈ Ioo (0 : ℝ) ε := ⟨half_pos hε, half_lt_self hε⟩
  have h1 : (w.atNewRoot k y).cum s.opp 0 = (w.atNewRoot k y).cum s.opp t :=
    cum_const_of_noMarks_Ioc hNew s.opp le_rfl ht.1.le fun r hr1 hr2 => hno.2 r ⟨hr1, hr2.trans_lt ht.2⟩
  have hst_r : s.opp.sign * t ∈ s.opp.ray := by show 0 < s.opp.sign * (s.opp.sign * t); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact ht.1
  have habs_st : |s.opp.sign * t| = t := by rw [abs_mul, N14_1.abs_sign, one_mul, abs_of_pos ht.1]
  rw [h1, ← habs_st]
  have := N42_1ConnectorRead.rear_cum_of_advance hk hw s hy_pos hst_r (by rw [habs_st]; exact ht.2.trans hno.1) hvert
    (by rw [← hy_eq]; exact hno.2 t ht)
  rwa [← hy_eq] at this

theorem through_part_eq_of_hits (c : Curve) {E : Set Sph} (hEc : IsClosed E)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hhits : ∃ u ∈ unitInterval, (c.part 0 t).run u ∈ E) :
    (c.part 0 t).through E = c.through E := by
  have hne : {s ∈ unitInterval | c.run s ∈ E}.Nonempty := by
    obtain ⟨u, hu, huE⟩ := hhits
    have hmem : (c.part 0 t).run u ∈ (c.part 0 t).trace := ⟨u, hu, rfl⟩
    rw [N15_1.trace_part c le_rfl ht0 ht1] at hmem
    obtain ⟨s, hs, hse⟩ := hmem
    exact ⟨s, ⟨hs.1, hs.2.trans ht1⟩, hse.symm ▸ huE⟩
  have hfirst_le : c.firstTime E ≤ t := by
    obtain ⟨u, hu, huE⟩ := hhits
    have hmem : (c.part 0 t).run u ∈ (c.part 0 t).trace := ⟨u, hu, rfl⟩
    rw [N15_1.trace_part c le_rfl ht0 ht1] at hmem
    obtain ⟨s, hs, hse⟩ := hmem
    have hset : s ∈ insert (1 : ℝ) {r ∈ unitInterval | c.run r ∈ E} :=
      Or.inr ⟨⟨hs.1, hs.2.trans ht1⟩, hse.symm ▸ huE⟩
    have hbdd : BddBelow (insert (1 : ℝ) {r ∈ unitInterval | c.run r ∈ E}) := by
      refine ⟨0, fun r hr => ?_⟩
      rcases hr with h | ⟨h, -⟩
      exacts [h ▸ zero_le_one, h.1]
    exact (csInf_le hbdd hset).trans hs.2
  have hmem_first : c.run (c.firstTime E) ∈ E := by
    obtain ⟨u0, hu0, hu0e⟩ := N6_1C.exists_first hEc c (by
      obtain ⟨s, hs, hsE⟩ := hne; exact ⟨⟨s, hs⟩, by rwa [← N17_2Chart.run_coe]⟩)
    rw [← hu0, N17_2Chart.run_coe]; exact hu0e
  exact N4_6ClosedHit.through_part ⟨ht0, ht1⟩ hfirst_le hmem_first

theorem const_of_continuous_int_mul {U : Set ℂ} (hU : IsPreconnected U) {g : ℂ → ℝ}
    (hg : ContinuousOn g U) {c : ℝ} (hc : c ≠ 0) (hint : ∀ z ∈ U, ∃ n : ℤ, g z = (n : ℝ) * c) :
    ∃ C : ℝ, ∀ z ∈ U, g z = C := by
  by_cases hne : U.Nonempty
  · obtain ⟨z₀, hz₀⟩ := hne
    refine ⟨g z₀, fun z hz => ?_⟩
    have hconn : IsPreconnected ((fun w => g w / c) '' U) :=
      hU.image _ (hg.div_const c)
    have hsub : (fun w => g w / c) '' U ⊆ Set.range (Int.cast : ℤ → ℝ) := by
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨n, hn⟩ := hint w hw
      exact ⟨n, by show (n : ℝ) = g w / c; rw [hn, mul_div_cancel_right₀ _ hc]⟩
    obtain ⟨n₀, hn₀⟩ := hint z₀ hz₀
    have hmem₀ : (n₀ : ℝ) ∈ (fun w => g w / c) '' U := ⟨z₀, hz₀, by show g z₀ / c = n₀; rw [hn₀, mul_div_cancel_right₀ _ hc]⟩
    have hmemz : g z / c ∈ (fun w => g w / c) '' U := ⟨z, hz, rfl⟩
    -- Any preconnected subset of `ℤ ⊆ ℝ` is a subsingleton!
    have heq : g z / c = (n₀ : ℝ) := by
      by_contra hne'
      obtain ⟨n₁, hn₁⟩ := hint z hz
      have hdiv : g z / c = (n₁ : ℝ) := by rw [hn₁, mul_div_cancel_right₀ _ hc]
      rw [hdiv] at hne'
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · have hmid : ((n₁ : ℝ) + 1 / 2) ∈ (fun w => g w / c) '' U :=
          hconn.Icc_subset (hdiv ▸ hmemz) hmem₀ ⟨by linarith, by
            have : (n₁ : ℝ) + 1 ≤ (n₀ : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 (by exact_mod_cast hlt)
            linarith⟩
        obtain ⟨m, hm⟩ := hsub hmid
        have hm1 : n₁ < m := by exact_mod_cast (show (n₁ : ℝ) < (m : ℝ) by linarith)
        have hm2 : m < n₁ + 1 := by exact_mod_cast (show (m : ℝ) < (n₁ : ℝ) + 1 by linarith)
        omega
      · have hmid : ((n₀ : ℝ) + 1 / 2) ∈ (fun w => g w / c) '' U :=
          hconn.Icc_subset hmem₀ (hdiv ▸ hmemz) ⟨by linarith, by
            have : (n₀ : ℝ) + 1 ≤ (n₁ : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 (by exact_mod_cast hgt)
            linarith⟩
        obtain ⟨m, hm⟩ := hsub hmid
        have hm1 : n₀ < m := by exact_mod_cast (show (n₀ : ℝ) < (m : ℝ) by linarith)
        have hm2 : m < n₀ + 1 := by exact_mod_cast (show (m : ℝ) < (n₀ : ℝ) + 1 by linarith)
        omega
    rw [hn₀]; exact (div_eq_iff hc).1 heq
  · rw [Set.not_nonempty_iff_eq_empty] at hne; exact ⟨0, fun _ hz => (hne ▸ hz).elim⟩

theorem forwardDist_ne_zero {w : Word} (hw : w.ordered) (s : Side) :
    forwardDist s w ≠ 0 := by
  rw [forwardDist_eq]
  intro h0
  by_cases hne : (w.sites s ∩ s.ray).Nonempty
  · have hfin : (w.sites s ∩ s.ray).Finite :=
      (((w.atSide s).map Prod.fst).toFinset).finite_toSet.subset fun x hx => by
        obtain ⟨b, hb⟩ := hx.1; simpa using ⟨b, hb⟩
    have hpos : ∀ x ∈ w.sites s ∩ s.ray, (0 : ℝ≥0∞) < ENNReal.ofReal |x| := fun x hx =>
      ENNReal.ofReal_pos.2 (abs_pos.2 fun hx0 => by have := hx.2; rw [hx0] at this; simp [Side.ray] at this)
    have hfin_im : ((fun x : ℝ => ENNReal.ofReal |x|) '' (w.sites s ∩ s.ray)).Finite := hfin.image _
    have hne_im : ((fun x : ℝ => ENNReal.ofReal |x|) '' (w.sites s ∩ s.ray)).Nonempty := hne.image _
    obtain ⟨m, hm_mem, hm_le⟩ := hfin_im.exists_minimalFor id _ hne_im
    obtain ⟨x₀, hx₀, rfl⟩ := hm_mem
    have hle : ENNReal.ofReal |x₀| ≤ sInf ((fun x : ℝ => ENNReal.ofReal |x|) '' (w.sites s ∩ s.ray)) :=
      le_sInf fun y hy => by
        by_contra hlt; push_neg at hlt
        exact (not_lt_of_ge (hm_le hy hlt.le)) hlt
    exact not_le_of_gt (hpos x₀ hx₀) (hle.trans h0.le)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, image_empty, sInf_empty] at h0; exact ENNReal.top_ne_zero h0

theorem cl_zero {a : Stage} (hg : a.generated) (hW : Continuous a.W)
    (h0 : a.W 0 = 0) (hl : 0 < a.life) : StrongMarkov.cl a 0 = 0 := by
  unfold StrongMarkov.cl
  have hL := N4_6PrefixGeom.clock_raw_pos_alive hg hW h0 hl
  simpa using StrongMarkov.phr_zero hL

theorem ae_simple_halfChord_legal {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal) :
    ∀ᵐ c ∂chordal k w, c.Simple ∧ halfChord c :=
  (N4_5I.C3a k w hk ⟨hw.1, fun hth => by
    rw [N15_1.threshold_iff_cum] at hth
    rcases hth with hL | hR
    · linarith [hw.2 .left 0 le_rfl]
    · linarith [hw.2 .right 0 le_rfl]⟩ hw).mono fun _ hc => ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩

theorem stage_path_start_eq_zero {a : Stage} (hg : a.generated) : a.path.start = pt 0 := by
  have hgood := PathMeasurable.good_of_generated hg
  rw [PathMeasurable.path_eq_raw hgood, N4_3Rep.start_ofRaw]
  change PathMeasurable.raw a 0 = pt 0
  rw [PathMeasurable.raw_apply, if_pos hgood]
  simp [Stage.fromTime, hg.1.1]

theorem stage_path_trace_sub_closure_half {a : Stage} (hg : a.generated) :
    a.path.trace ⊆ closure half := by
  have hgood := PathMeasurable.good_of_generated hg
  rw [PathMeasurable.path_eq_raw hgood, N19_2.trace_ofRaw]
  rintro _ ⟨u, rfl⟩
  have him : ∀ t : ℝ≥0, 0 ≤ (a.η t).im := fun t => by
    rcases le_total (t : ℝ≥0∞) a.life with h | h
    · exact hg.2.1 t h
    · rw [hg.2.2.1 t h]; exact hg.2.1 _ ENNReal.coe_toNNReal_le_self
  rw [PathMeasurable.raw_apply, if_pos hgood]
  unfold Stage.fromTime
  by_cases hu : (u : ℝ) < 1
  · rw [if_pos hu]
    exact N1_1.pt_mem_cl (him _)
  · rw [if_neg hu]
    unfold Stage.endPoint
    split_ifs
    · exact N17_2Chart.pole_mem
    · exact N1_1.pt_mem_cl (him _)

end IGBlueprint.Lib.N7_4
