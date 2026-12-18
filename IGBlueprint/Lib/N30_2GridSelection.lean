import IGBlueprint.Lib.N30_2MeshGrid
import Mathlib.Topology.MetricSpace.Thickening

/-! Choose the finitely many dyadic cells meeting each gradient
support. Small enough initial cells stay inside the prescribed
neighborhood of the first support. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped Classical

namespace IGBlueprint.Lib.N30_2GridSelection

open N30_2MeshGrid N30_2PlanarSquare

/-- Every cell of a grid lies in its declared bounding square. -/
theorem cell_subset_grid {a c δ : ℝ} {N : ℕ} (hδ : 0 < δ) (i : Fin N × Fin N) :
    cell a c δ i ⊆ meshSquare a c ((N : ℝ)*δ) := by
  intro z hz
  have h : z.re ∈ Ioc (a+(i.1 : ℕ)*δ) (a+(i.1 : ℕ)*δ+δ) ∧
      z.im ∈ Ioc (c+(i.2 : ℕ)*δ) (c+(i.2 : ℕ)*δ+δ) := hz
  have h1 : ((i.1 : ℕ) : ℝ)+1 ≤ (N : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt i.1.2)
  have h2 : ((i.2 : ℕ) : ℝ)+1 ≤ (N : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt i.2.2)
  have hx : a < z.re ∧ z.re ≤ a+(N : ℝ)*δ := by
    constructor
    · linarith [h.1.1,mul_nonneg (Nat.cast_nonneg (i.1 : ℕ)) hδ.le]
    · nlinarith [h.1.2,mul_le_mul_of_nonneg_right h1 hδ.le]
  have hy : c < z.im ∧ z.im ≤ c+(N : ℝ)*δ := by
    constructor
    · linarith [h.2.1,mul_nonneg (Nat.cast_nonneg (i.2 : ℕ)) hδ.le]
    · nlinarith [h.2.2,mul_le_mul_of_nonneg_right h2 hδ.le]
  exact ⟨hx,hy⟩

/-- The distance between any two points of one mesh square is bounded
by twice its side length. -/
theorem dist_le_two_mesh {a c δ : ℝ} {z w : ℂ} (hz : z ∈ meshSquare a c δ)
    (hw : w ∈ meshSquare a c δ) : dist z w ≤ 2*δ := by
  have hz' : z.re ∈ Ioc a (a+δ) ∧ z.im ∈ Ioc c (c+δ) := hz
  have hw' : w.re ∈ Ioc a (a+δ) ∧ w.im ∈ Ioc c (c+δ) := hw
  have h1 : |(z-w).re| ≤ δ := by
    rw [Complex.sub_re,abs_le]
    exact ⟨by linarith [hz'.1.1,hw'.1.2],by linarith [hz'.1.2,hw'.1.1]⟩
  have h2 : |(z-w).im| ≤ δ := by
    rw [Complex.sub_im,abs_le]
    exact ⟨by linarith [hz'.2.1,hw'.2.2],by linarith [hz'.2.2,hw'.2.1]⟩
  rw [dist_eq_norm]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)

/-- Select exactly the grid cells meeting a given compact support. -/
def cellsMeeting (a c δ : ℝ) (N : ℕ) (K : Set ℂ) : Finset (Fin N × Fin N) :=
  Finset.univ.filter (fun i => (cell a c δ i ∩ K).Nonempty)

/-- These selected cells cover all support points in the bounding
square. -/
theorem support_subset_cellsMeeting {a c δ : ℝ} {N : ℕ} (hδ : 0 < δ) {K : Set ℂ}
    (hK : K ⊆ meshSquare a c ((N : ℝ)*δ)) :
    K ⊆ ⋃ i ∈ cellsMeeting a c δ N K, cell a c δ i := by
  intro z hz
  obtain ⟨i,hi⟩ := mem_iUnion.1 (grid_covers hδ (hK hz))
  exact mem_iUnion₂.2 ⟨i,Finset.mem_filter.2 ⟨Finset.mem_univ _,⟨z,hi,hz⟩⟩,hi⟩

/-- If the initial grid mesh is sufficiently small, every selected
cell of this support is contained in its open clearance neighborhood. -/
theorem cellsMeeting_subset_neighborhood {a c δ : ℝ} {N : ℕ} {K V : Set ℂ} {ε : ℝ}
    (hclear : thickening ε K ⊆ V) (hsmall : 2*δ < ε) :
    (⋃ i ∈ cellsMeeting a c δ N K, cell a c δ i) ⊆ V := by
  intro z hz
  obtain ⟨i,hi,hzi⟩ := mem_iUnion₂.1 hz
  obtain ⟨w,hw,hK⟩ := (Finset.mem_filter.1 hi).2
  apply hclear
  exact mem_thickening_iff.2 ⟨w,hK,(dist_le_two_mesh hzi hw).trans_lt hsmall⟩

/-- Every compact planar set admits a containing half-open square
with positive side length and strict clearance from its outer edges. -/
theorem exists_containing_square {K : Set ℂ} (hK : IsCompact K) :
    ∃ a c l : ℝ, 0 < l ∧ K ⊆ meshSquare a c l := by
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_ball (0 : ℂ)).1 hK.isBounded
  let r := |R|+1
  have hr : 0 < r := by dsimp [r]; positivity
  refine ⟨-r,-r,2*r,by positivity,?_⟩
  intro z hz
  have hzn := mem_ball_zero_iff.1 (hR hz)
  have hre : |z.re| < r := (Complex.abs_re_le_norm z).trans_lt (hzn.trans (by dsimp [r]; linarith [le_abs_self R]))
  have him : |z.im| < r := (Complex.abs_im_le_norm z).trans_lt (hzn.trans (by dsimp [r]; linarith [le_abs_self R]))
  change (-r < z.re ∧ z.re ≤ -r+2*r) ∧ (-r < z.im ∧ z.im ≤ -r+2*r)
  exact ⟨⟨(abs_lt.1 hre).1,by linarith [(abs_lt.1 hre).2]⟩,
    ⟨(abs_lt.1 him).1,by linarith [(abs_lt.1 him).2]⟩⟩

end IGBlueprint.Lib.N30_2GridSelection
