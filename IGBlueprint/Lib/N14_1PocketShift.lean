import IGBlueprint.Lib.N14_1Field
import IGBlueprint.Lib.N4_5J
import IGBlueprint.Lib.PlaneFieldChart

set_option autoImplicit false
noncomputable section
open scoped Classical
open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N14_1
open IGBlueprint

/-- Adding a real constant commutes with the actual conformal pocket field. -/
theorem inPocket_shift {c : Curve} {p : Pocket} (hp : p.ofChord c) (k d : ℝ) (h : HField) :
    p.inPocket k (shift h d) = shift (p.inPocket k h) d := by
  obtain ⟨hd,hm,hi,_,ha⟩ := N4_5J.pocket_facts hp
  have hb : ContinuousOn (fun z => -chi k*p.arg z) (points hWin) :=
    ha.const_mul _
  have he := PlaneTurn.pullAdd_shift (U := hWin) (V := hWin) hd hi hm hb d 0
    (g' := fun z => -chi k*p.arg z) (fun _ _ => (sub_zero _).symm) h
  simpa only [N4_5J.inPocket_eq,sub_zero] using he

/-- A point on the genuine base in pocket coordinates has the same physical
side as the selected pocket. -/
theorem pocket_atReal_mem_ray {c : Curve} {p : Pocket} (hp : p.ofChord c) {x : ℝ}
    (hx : x ∈ p.side.ray) : p.atReal x ∈ p.side.ray := by
  have hb : p.chart (realPt x) ∈ p.base := ⟨realPt x,⟨x,hx,rfl⟩,rfl⟩
  obtain ⟨t,ht,he⟩ := hp.2.2.2.2.2.1 hb
  have hh : p.atReal x = t := by
    unfold Pocket.atReal
    rw [← he]
    rfl
  rwa [hh]

/-- The two-lambda shift in the right pocket gives the original right wall
data and the bare negative lambda data on the left flank. -/
theorem pocketHeights_right_shift {c : Curve} {p : Pocket} (hp : p.ofChord c)
    (hs : p.side = .right) (k : ℝ) (w : Word) (x : ℝ) :
    p.pocketHeights (w.more 0 2) k x-2*lam k =
      if x ∈ Side.right.ray then w.heights k (p.atReal x) else -lam k := by
  unfold Pocket.pocketHeights
  rw [hs]
  split_ifs with hx
  · have hr := pocket_atReal_mem_ray hp (show x ∈ p.side.ray by rwa [hs])
    rw [hs] at hr
    have hr' : ¬ p.atReal x < 0 := by
      change 0 < 1*p.atReal x at hr
      linarith
    rw [heights_more,if_neg hr']
    ring
  · simp [Side.sign]
    ring

/-- The opposite shift in the left pocket gives the original left wall
data and the bare positive lambda data on the right flank. -/
theorem pocketHeights_left_shift {c : Curve} {p : Pocket} (hp : p.ofChord c)
    (hs : p.side = .left) (k : ℝ) (w : Word) (x : ℝ) :
    p.pocketHeights (w.more 2 0) k x+2*lam k =
      if x ∈ Side.left.ray then w.heights k (p.atReal x) else lam k := by
  unfold Pocket.pocketHeights
  rw [hs]
  split_ifs with hx
  · have hr := pocket_atReal_mem_ray hp (show x ∈ p.side.ray by rwa [hs])
    rw [hs] at hr
    have hr' : p.atReal x < 0 := by
      change 0 < -1*p.atReal x at hr
      linarith
    rw [heights_more,if_pos hr']
    ring
  · simp [Side.sign]
    ring

/-- Prepending the two outside forces at the common root preserves the
registered finite jump set, which already includes zero. -/
theorem marks_more_eq (w : Word) (a b : ℝ) : (w.more a b).marks = w.marks := by
  have hl : range (w.more a b).xL = insert 0 (range w.xL) := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ ⟨j,rfl⟩
    · rintro (rfl | ⟨i,rfl⟩)
      · exact ⟨⟨0,by change 0 < w.left.length+1; omega⟩,rfl⟩
      · exact ⟨i.succ,rfl⟩
  have hr : range (w.more a b).xR = insert 0 (range w.xR) := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ ⟨j,rfl⟩
    · rintro (rfl | ⟨i,rfl⟩)
      · exact ⟨⟨0,by change 0 < w.right.length+1; omega⟩,rfl⟩
      · exact ⟨i.succ,rfl⟩
  unfold Word.marks InteractingSLE.forceJumpSet
  rw [hl,hr]
  ext x
  simp only [mem_insert_iff,mem_union]
  tauto

theorem pocket_changes_more (p : Pocket) (w : Word) (a b : ℝ) :
    p.changes (w.more a b) = p.changes w := by
  unfold Pocket.changes
  rw [marks_more_eq]

end IGBlueprint.Lib.N14_1
