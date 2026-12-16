import IGBlueprint.Lib.N6_1Path
import IGBlueprint.Lib.N6_1Stat
import InteractingSLE.Spec.Sec2.Assembly2Stage
import InteractingSLE.Spec.Supplement.GW2SdgNear

/-!
# Node 6.1: geometric images of a local path, the boxes, the separation of the images

* `path_imgL`, `path_imgR`, `geom_path`: the marks of a local path of a word are the geometric
  images of its driver, so the path is also a local path with the geometric images;
* `isClosed_union`: the union of the boxes is closed in the sphere;
* `imgL_lt_imgR`: at a positive time every left image is strictly below every right image
  (`rightImg g 0 t − limg g 0 t ≥ 4 √t`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N6_1

open IGBlueprint InteractingSLE InteractingSLE.Sec2 MartChar MartChar.RealFlow

/-! ### The marks of a local path are the geometric images -/

section Geom

variable {q : ℝ} {u : Word} {W : ℝ≥0 → ℝ} {VL : Fin u.left.length → ℝ≥0 → ℝ}
  {VR : Fin u.right.length → ℝ≥0 → ℝ} {b : ℝ≥0 → ℝ} {τ : ℝ≥0∞}

theorem path_imgR (hp : IsSLEPathUpTo q u.xL u.xR u.ρL u.ρR W VL VR b τ) (hW : Continuous W)
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < τ) (j : Fin u.right.length) :
    VR j t = imgR u (fun s : ℝ => W s.toNNReal) j t := by
  rw [Theorem14.GW2Sdg.vR_eq_rightImg_upTo hp ht j]
  exact Supp8.GB6.rightImg_congr (hW.comp continuous_real_toNNReal) t.2
    fun r hr => frozenDrive_eq hr

theorem path_imgL (hp : IsSLEPathUpTo q u.xL u.xR u.ρL u.ρR W VL VR b τ) (hW : Continuous W)
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < τ) (i : Fin u.left.length) :
    VL i t = imgL u (fun s : ℝ => W s.toNNReal) i t := by
  rw [Theorem14.GW2Sdg.vL_eq_neg_rightImg_upTo hp ht i]
  show _ = -rightImg _ _ _
  congr 1
  exact Supp8.GB6.rightImg_congr (hW.comp continuous_real_toNNReal).neg t.2
    fun r hr => by simp only [frozenDrive_eq hr]; rfl

/-- **A local path with the geometric images.** -/
theorem geom_path (hp : IsSLEPathUpTo q u.xL u.xR u.ρL u.ρR W VL VR b τ) (hW : Continuous W)
    (hτ : 0 < τ) :
    IsSLEPathUpTo q u.xL u.xR u.ρL u.ρR W (imgL u (fun s : ℝ => W s.toNNReal))
      (imgR u (fun s : ℝ => W s.toNNReal)) b τ := by
  have h0 : ((0 : ℝ≥0) : ℝ≥0∞) < τ := by simpa using hτ
  exact Assembly2.isSLEPathUpTo_congr hp rfl (fun i => (path_imgL hp hW h0 i).symm)
    (fun j => (path_imgR hp hW h0 j).symm) (fun _ _ => rfl)
    (fun t ht i => (path_imgL hp hW ht i).symm) (fun t ht j => (path_imgR hp hW ht j).symm)
    (fun _ _ => rfl)

end Geom

/-! ### The union of the boxes is closed -/

theorem union_eq (L : Boxes) :
    L.union = closure half ∩ ⋃ i, (OnePoint.some '' closedBall (L.x i : ℂ) (L.r i)) := by
  ext p
  constructor
  · rintro ⟨hp, hne, i, hi⟩
    refine ⟨hp, mem_iUnion.2 ⟨i, ?_⟩⟩
    induction p using OnePoint.rec with
    | infty => exact absurd rfl hne
    | coe z =>
      refine ⟨z, ?_, rfl⟩
      rw [mem_closedBall, dist_eq_norm]
      exact hi
  · rintro ⟨hp, hU⟩
    obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hU
    refine ⟨hp, OnePoint.coe_ne_infty z, i, ?_⟩
    rw [mem_closedBall, dist_eq_norm] at hz
    exact hz

theorem isClosed_union (L : Boxes) : IsClosed L.union := by
  rw [union_eq]
  refine isClosed_closure.inter (isClosed_iUnion_of_finite fun i => ?_)
  exact ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed

/-! ### Separation of the images at a positive time -/

theorem imgL_lt_imgR {g : ℝ → ℝ} (hg : Continuous g) {u : Word} (hu : u.ordered) {T : ℝ≥0}
    (hT : 0 < T) (i : Fin u.left.length) (j : Fin u.right.length) :
    imgL u g i T < imgR u g j T := by
  have hT' : (0 : ℝ) < T := hT
  have h4 := rightImg_add_rightImg_neg_ge hg 0 0 T.2
  have hs : 0 < 4 * Real.sqrt T := by positivity
  have hL : rightImg (fun s => -g s) 0 T ≤ rightImg (fun s => -g s) (-u.xL i) T :=
    rightImg_mono_index (w := fun s => -g s) hg.neg T.2 (by have := hu.2.1 i; linarith)
  have hR : rightImg g 0 T ≤ rightImg g (u.xR j) T :=
    rightImg_mono_index hg T.2 (hu.2.2.2 j)
  show -rightImg (fun s => -g s) (-u.xL i) T < rightImg g (u.xR j) T
  have e1 : -rightImg (fun s => -g s) (-u.xL i) T ≤ -rightImg (fun s => -g s) 0 T := neg_le_neg hL
  have e2 : -rightImg (fun s => -g s) 0 T < rightImg g 0 T := by
    have e3 := lt_of_lt_of_le hs h4
    first
      | exact neg_lt_iff_pos_add.2 (by rw [add_comm]; exact e3)
      | exact neg_lt_iff_pos_add'.2 (by rw [add_comm]; exact e3)
      | exact neg_lt_iff_pos_add.2 e3
      | exact neg_lt_iff_pos_add'.2 e3
  exact lt_of_le_of_lt e1 (lt_of_lt_of_le e2 hR)

end IGBlueprint.Lib.N6_1
