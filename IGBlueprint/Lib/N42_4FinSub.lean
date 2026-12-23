import IGBlueprint.Lib.N42_4FinGtp
import IGBlueprint.Lib.N42_4FinStr

/-!
# Node 42.4: switched paths in a gap stay in the chord

`state_ok`: the states and strands of a program with own tests are good. `gap_sub`: the whole path of a program with strict
angles in the field of a gap lies in the chord of the gap.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N42_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Open42_2)
open IGBlueprint.Lib.N42_1Fin (Reg Geo Good)
open TopologicalSpace (denseSeq denseRange_denseSeq)

variable {K k : ℝ}

/-- The initial state in a gap. -/
abbrev gst (k : ℝ) (g : HField) : SwitchState := SwitchState.start k (gapHeights k) 0 g

/-- The first `m` instructions of a sequence. -/
def seg (ps : ℕ → Switch) (m : ℕ) : List Switch := (List.range m).map ps

theorem seg_succ (ps : ℕ → Switch) (m : ℕ) : seg ps (m + 1) = seg ps m ++ [ps m] := by
  unfold seg; rw [List.range_succ, List.map_append]; rfl

theorem seg_len (ps : ℕ → Switch) (m : ℕ) : (seg ps m).length = m := by simp [seg]

theorem seg_take (ps : ℕ → Switch) {m n : ℕ} (h : m ≤ n) : (seg ps n).take m = seg ps m := by
  unfold seg; rw [← List.map_take, List.take_range, min_eq_left h]

theorem run_seg (ps : ℕ → Switch) (m : ℕ) (c : SwitchState) : c.run k (seg ps (m + 1)) = (c.run k (seg ps m)).step k (ps m) := by
  rw [seg_succ]; exact N40_1Fin.run_snoc _ _ _ _

/-- The states and the next strands are good. -/
def Fair (k : ℝ) (ps : ℕ → Switch) (g : HField) : Prop :=
  ∀ m, ((gst k g).run k (seg ps m)).done = false →
    Geo ((gst k g).run k (seg ps m)).chart ((gst k g).run k (seg ps m)).past ∧
      (((gst k g).run k (seg ps m)).runs k (ps m).1 →
        Good k (((gst k g).run k (seg ps m)).turn k (ps m).1) (((gst k g).run k (seg ps m)).strand k (ps m).1))

theorem state_ok (hk : flowing k) {ps : ℕ → Switch} (hp : ∀ i, OwnTest.valid (ps i).2 ∧ (ps i).1 ∈ strictAngles) :
    ∀ᵐ g ∂(gapHeights k).law, Fair k ps g := by
  refine ae_all_iff.2 fun m => ?_
  have hpl : ∀ i ∈ seg ps (m + 1), OwnTest.valid i.2 ∧ i.1 ∈ strictAngles := fun i hi => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hi; exact hp j
  have hv := (low_strict (l := seg ps (m + 1)) (by rw [seg_succ]; simp) hpl).1
  have hper : (gapHeights k).permits k (plan (seg ps (m + 1))) := gap_permits hk fun i hi => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
    exact (hpl j hj).2
  filter_upwards [N42_1Fin.ae_path hk (N40_4Fin.heights_valid _) hv hper] with g g4 hd
  have hm : m ≤ (seg ps (m + 1)).length := by rw [seg_len]; omega
  have ht : (seg ps (m + 1)).take m = seg ps m := seg_take ps m.le_succ
  obtain ⟨s1, -, s3, -⟩ := sw_run (k := k) (b := gapHeights k) (seg ps (m + 1)) g m hm (by rw [ht]; exact hd)
  rw [ht] at s1
  refine ⟨?_, fun hr => ?_⟩
  · have := ((g4.1 m).live (by rw [s1]; exact hd)).1.geo
    rwa [s1] at this
  · have hidx : (plan (seg ps (m + 1)))[(Outward.atStage k (gapHeights k) (plan (seg ps (m + 1))) g m).index]? = some (tn (ps m)) := by
      rw [s3]; unfold plan
      rw [List.getElem?_map, seg_succ, List.getElem?_append_right (seg_len ps m).le, seg_len]; simp
    have := g4.2 m (tn (ps m)) hidx (by rw [s1]; exact hr)
    rwa [s1] at this

/-- **A closed set which contains the later points of all strands contains the path.** -/
theorem run_cover {ps : ℕ → Switch} {g : HField} (hF : Fair k ps g) {Z : Set Sph} (hZ : IsClosed Z)
    (h : ∀ m, ((gst k g).run k (seg ps m)).done = false → ((gst k g).run k (seg ps m)).runs k (ps m).1 → ∀ n, 0 < denseSeq ℝ≥0 n →
      ((denseSeq ℝ≥0 n : ℝ≥0) : ℝ≥0∞) < (((gst k g).run k (seg ps m)).strand k (ps m).1).life →
      ((gst k g).run k (seg ps m)).chart (pt ((((gst k g).run k (seg ps m)).strand k (ps m).1).η (denseSeq ℝ≥0 n))) ∈ half →
      ((gst k g).run k (seg ps m)).chart (pt ((((gst k g).run k (seg ps m)).strand k (ps m).1).η (denseSeq ℝ≥0 n))) ∈ Z) (m : ℕ) :
    ((gst k g).run k (seg ps m)).past.trace ⊆ insert (pt 0) Z := by
  induction m with
  | zero =>
    have e : ((gst k g).run k (seg ps 0)).past = Curve.const (realPt 0) := rfl
    rw [e]
    rintro _ ⟨t, ht, rfl⟩
    exact Or.inl (N5_2Fin.run_const (q := realPt 0) (F := fun _ => realPt 0) (fun _ => rfl) t ht)
  | succ m ih =>
    rw [run_seg]
    set c := (gst k g).run k (seg ps m) with hc
    by_cases hr : c.runs k (ps m).1
    · obtain ⟨h1, h2⟩ := hF m hr.1
      have h3 := (h2 hr).ok
      obtain ⟨e, he, h4, -⟩ := N40_1Fin.step_past (i := ps m) hr h3.reg h3.pos
      rw [h4, (N40_1Fin.inc_join (Geo.inc h1) he).1]
      refine union_subset ih (((he.image h3.reg h1.cont).trans (closure_minimal ?_ hZ)).trans (subset_insert _ _))
      rintro _ ⟨_, ⟨n, n1, n2, n3, rfl⟩, rfl⟩
      exact h m hr.1 hr n n1 n2 (point_new h1 n3).1
    · have e : (c.step k (ps m)).past = c.past := by
        unfold SwitchState.step; rw [ite_eq_right hr]
      rw [e]; exact ih

/-- **The path of a program with strict angles lies in the chord.** -/
theorem gap_sub (h42 : Open42_2) (hK : 4 < K) {ps : ℕ → Switch} (hp : ∀ i, OwnTest.valid (ps i).2 ∧ (ps i).1 ∈ strictAngles) :
    ∀ᵐ g ∂(gapHeights (dual K)).law, ∀ m,
      ((gst (dual K) g).run (dual K) (seg ps m)).past.trace ⊆ insert (pt 0) (gchord K g).trace := by
  have h1 : ∀ᵐ g ∂(gapHeights (dual K)).law, ∀ m n, _ := ae_all_iff.2 fun m => ae_all_iff.2 fun n =>
    chord_tip h42 hK (l := seg ps m) (fun i hi => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 hi; exact hp j) (hp m).2 (denseSeq ℝ≥0 n)
  filter_upwards [h1, state_ok (N42_3Fin.hK_dual hK) hp] with g g1 g2
  exact run_cover g2 (N9_8.isClosed_trace _) fun m hd hr n n1 n2 n3 => g1 m n hd hr n1 n2 n3

end IGBlueprint.Lib.N42_4Fin
