import IGBlueprint.Lib.N51_2FinSid
import IGBlueprint.Lib.N51_2FinExs
import IGBlueprint.Lib.N51_2FinExp

/-!
# Node 51.2: the branches to the points of an arc form a family

`branch_side`: a branch starts at `0` and stays in the closed half-plane.  `fam_ae`: almost surely the branches to finitely many points of an
arc without special points form a family (`Fam`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N51_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N16_1Fin (Mob)

local notation "I" => unitInterval

theorem pt_zero : pt 0 = realPt 0 := by simp [realPt]

theorem real_inj {x y : ℝ} (h : realPt x = realPt y) : x = y := Complex.ofReal_injective (OnePoint.coe_injective h)

/-- **The start and the side of a branch.** -/
theorem branch_side {K : ℝ} {w : Word} (hK : narrow K) (hw : w.branching K) {v : Sph} (hv : v ∈ frontier half) (h0 : v ≠ pt 0) :
    ∀ᵐ g ∂w.field K, (targetBranch K w v g).run 0 = pt 0 ∧ (targetBranch K w v g).trace ⊆ closure half := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hstart : ∀ c : Curve, c.start = pt 0 → c.run 0 = pt 0 := fun c h => h
  rcases N17_2Far.frontier_half_cases hv with rfl | ⟨x, rfl⟩
  · have h1 := chord_side hK0 hw.1
    rw [← N7_4Fin.chordal_map hK0 hw.1.1] at h1
    filter_upwards [ae_of_ae_map (N7_4Fin.meas_graph hK0 hw.1.1).aemeasurable h1] with g hg
    rw [branch_pole]
    exact ⟨hstart _ hg.1, hg.2.2⟩
  · have hx : x ≠ 0 := fun h => h0 (by rw [h]; simp)
    have hl := N35_3.sums35 K w hK.1 hw x hx
    have h1 := chord_side hK0 hl
    rw [← N7_4Fin.chordal_map hK0 hl.1, ← N49_3Fin.target_law hK0 hw.1.1 hx] at h1
    have h2 := ae_of_ae_map (N33_1FinBd.measurable_targetField hx).aemeasurable
      (ae_of_ae_map (N7_4Fin.meas_graph hK0 hl.1).aemeasurable h1)
    filter_upwards [h2] with g hg
    have hm := N33_1FinBd.mob_target hx
    have e : targetBranch K w (pt (x : ℂ)) g = _ := branch_real K w hx g
    rw [e]
    constructor
    · have h3 := hstart _ hg.1
      have h4 : ContinuousOn (targetMap x ∘ (graphPath K (w.retarget K x) (targetField K x g)).run) I :=
        (hm.cont.comp (N17_2Window.continuous_run _)).continuousOn
      show (Curve.ofFun _).start = _
      rw [N4_3Rep.start_ofFun h4]
      show targetMap x ((graphPath K (w.retarget K x) (targetField K x g)).run 0) = _
      rw [h3, pt_zero, target_real (by simpa using hx)]
      simp
    · rw [N54_1Fin.trace_map_on hm.cont.continuousOn]
      rintro _ ⟨q, hq, rfl⟩
      exact hm.closed (hg.2.2 hq)

theorem arc_image {χ : SphereMap} (hχ : Mob χ) (x y : ℝ) : arc χ x y = hχ.homeo.symm '' (realPt '' Icc x y) := by
  rw [Homeomorph.image_symm]
  rfl

theorem arc_conn {χ : SphereMap} (hχ : Mob χ) (x y : ℝ) : IsPreconnected (arc χ x y) := by
  rw [arc_image hχ]
  exact (isPreconnected_Icc.image _ continuous_realPt.continuousOn).image _ hχ.homeo.symm.continuous.continuousOn

theorem coord_real {χ : SphereMap} (hχ : Coord χ) {q : Sph} {s : ℝ} (h : χ q = realPt s) : q ∈ frontier half := by
  have hb := hχ.mob.bij.1
  rcases hχ with ⟨a, rfl⟩ | rfl
  · have : q = realPt (s - a) := hb (by rw [h, translate_real]; congr 1; ring)
    rw [this]; exact real_front _
  · by_cases hs : s = 0
    · have h1 : exchange (pt 0) = pole := by simp [exchange, invert, dilation, atInfinity, pt, pole]
      have : q = pole := by rw [← N3_2.exchange_exchange q, h, hs, ← pt_zero, h1]
      rw [this]; exact N17_2Far.pole_mem_frontier
    · have : q = realPt (-s⁻¹) := by rw [← N3_2.exchange_exchange q, h, DefectA03.exchange_realPt hs]
      rw [this]; exact real_front _

theorem arc_half {χ : SphereMap} (hχ : Coord χ) (x y : ℝ) : arc χ x y ⊆ closure half := by
  rintro q ⟨s, _, h⟩
  exact frontier_subset_closure (coord_real hχ h.symm)

theorem arc_exit {χ : SphereMap} {l u r M : ℝ} (hr : 0 < r) (hl : -r ≤ l) (hu : u ≤ r) (hM : 1 < M) : Disjoint (arc χ l u) (exitSet χ (M * r)) := by
  rw [disjoint_left]
  rintro q ⟨s, hs, h⟩ h1
  refine h1 ?_
  show χ q ∈ _
  rw [← h]
  refine ⟨(s : ℂ), ?_, rfl⟩
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
  have h1 : r < M * r := by nlinarith
  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- **The family of the branches.** -/
theorem fam_ae (h35 : Open35_3) {K : ℝ} (hK : narrow K) {w : Word} (hw : w.branching K) {χ : SphereMap} (hχ : Coord χ) {l u r M : ℝ} (hr : 0 < r)
    (hl : -r ≤ l) (hu : u ≤ r) (hM : 1 < M) (hsp : ∀ q ∈ special w, χ q ∉ realPt '' Ioo l u) {ι : Type} [Finite ι] {x y : ι → ℝ}
    (hx : ∀ i, x i ∈ Ioo l u) (hxi : Function.Injective x) (hy : ∀ i, χ (realPt (y i)) = realPt (x i)) :
    ∀ᵐ g ∂w.field K, Fam χ (exitSet χ (M * r)) x fun i => targetBranch K w (realPt (y i)) g := by
  have hm := hχ.mob
  have hF : IsClosed (exitSet χ (M * r)) := isClosed_exit hm.cont _
  have h0 : ∀ i, realPt (y i) ≠ pt 0 := fun i h => hsp (pt 0) (Or.inl (Or.inl rfl)) (by rw [← h, hy]; exact ⟨_, hx i, rfl⟩)
  have hAr : ∀ i j, Ar χ x (i, j) ⊆ arc χ l u := fun i j => arc_mono (le_min (hx i).1.le (hx j).1.le) (max_le (hx i).2.le (hx j).2.le)
  have hd : ∀ a, Disjoint (Ar χ x a) (exitSet χ (M * r)) := fun a => (arc_exit hr hl hu hM).mono_left (hAr a.1 a.2)
  have hQ : ∀ a, IsClosed (Ar χ x a) := fun a => isClosed_arc hm.cont _ _
  have hmem : ∀ i, realPt (y i) ∉ exitSet χ (M * r) := fun i h => disjoint_left.1 (hd (i, i)) ⟨x i, ⟨min_le_left _ _, le_max_left _ _⟩, (hy i).symm⟩ h
  have hs : ∀ᵐ g ∂w.field K, ∀ i j, realPt (y i) ≠ realPt (y j) →
      (targetBranch K w (realPt (y i)) g).toSplit half (realPt (y i)) (realPt (y j)) =
        (targetBranch K w (realPt (y j)) g).toSplit half (realPt (y i)) (realPt (y j)) := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    by_cases h : realPt (y i) = realPt (y j)
    · exact ae_of_all _ fun g h' => absurd h h'
    · filter_upwards [N51_1Fin.Tre.split_ae h35 hK hw (frontier_subset_closure (real_front (y i))) (frontier_subset_closure (real_front (y j))) h]
        with g hg _ using hg
  filter_upwards [ae_all_iff.2 fun i => N51_1Fin.Tre.branch_runs hK hw (real_front (y i)) (h0 i),
    ae_all_iff.2 fun i => branch_side hK hw (real_front (y i)) (h0 i), hs] with g hruns hside hs
  have hini : ∀ i j, Disjoint (cut (exitSet χ (M * r)) (Ar χ x) 0 (targetBranch K w (realPt (y i)) g)).trace (Ar χ x (i, j)) := by
    intro i j
    rw [disjoint_left]
    intro q hq hq'
    have hq : q ∈ ((targetBranch K w (realPt (y i)) g).part 0 0).trace := hq
    rw [N49_3Fin.trace_part _ ⟨le_rfl, zero_le_one⟩, Icc_self, image_singleton, (hside i).1] at hq
    obtain rfl : q = pt 0 := hq
    obtain ⟨s, hs, h⟩ := hq'
    refine hsp (pt 0) (Or.inl (Or.inl rfl)) ⟨s, ⟨?_, ?_⟩, h⟩
    · exact (lt_min (hx i).1 (hx j).1).trans_le hs.1
    · exact hs.2.trans_lt (max_lt (hx i).2 (hx j).2)
  refine ⟨hxi, hm.cont, hF, hd, fun i j t ht h => ?_, fun i j m k hj hm' hre h1 h2 => ?_, fun k i hre => ?_, hini⟩
  · by_cases hij : realPt (y i) = realPt (y j)
    · show ((targetBranch K w (realPt (y i)) g).part 0 t).Prefix (targetBranch K w (realPt (y j)) g)
      rw [← hij]; exact ⟨t, ht, rfl⟩
    · exact couple (hs i j hij).symm (arc_conn hm _ _) (arc_half hχ _ _) ⟨x i, ⟨min_le_left _ _, le_max_left _ _⟩, (hy i).symm⟩
        ⟨x j, ⟨min_le_right _ _, le_max_right _ _⟩, (hy j).symm⟩ ht h
  · refine side hm (hruns i) (hside i).2 (hy i) (hmem i) hQ hd (y := x j) (z := x m) ?_ ?_ hre h1 h2
    · show arc χ _ _ ⊆ arc χ _ _
      rw [min_eq_right hj.le, max_eq_left hj.le]
    · show arc χ _ _ ⊆ arc χ _ _
      rw [min_eq_left hm'.le, max_eq_right hm'.le]
  · cases k with
    | zero => exact hini i i
    | succ k =>
      rw [disjoint_left]
      rintro q ⟨s, hsI, hq⟩ ⟨z, hz, hq'⟩
      have hz' : z = x i := le_antisymm (hz.2.trans (max_le le_rfl le_rfl)) ((le_min le_rfl le_rfl).trans hz.1)
      have hqv : q = realPt (y i) := hm.bij.1 (by rw [← hq', hz', hy])
      have hτ := lev_mem (F := exitSet χ (M * r)) (Q := Ar χ x) (k + 1) (targetBranch K w (realPt (y i)) g)
      have h3 := N1_1.part_run (targetBranch K w (realPt (y i)) g) hτ hsI
      have h4 := (hruns i).1.2 _ (unitInterval.mul_mem hτ hsI) (by
        rw [← h3]
        exact hq.trans hqv)
      have h5 : lev (exitSet χ (M * r)) (Ar χ x) (k + 1) (targetBranch K w (realPt (y i)) g) = 1 :=
        le_antisymm hτ.2 (by rw [← h4]; exact mul_le_of_le_one_right hτ.1 hsI.2)
      have h6 := lev_F hF hQ hre
      rw [h5] at h6
      have h7 : (targetBranch K w (realPt (y i)) g).run 1 = realPt (y i) := (hruns i).1.1
      rw [h7] at h6
      exact hmem i h6

end IGBlueprint.Lib.N51_2Fin
