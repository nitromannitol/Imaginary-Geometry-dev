import IGBlueprint.Lib.N37_4FinTipStp
import IGBlueprint.Lib.N37_4FinTipKt
import IGBlueprint.Lib.N37_4FinGau

/-!
# Node 37.4: the window off a stopped part

In the face `C`, the complement of the first ray and of the second ray up to a visit `T` of `C` is `C` without the part from the opening up to
`T` (`win_tip`). So the Green forms agree on tests of `C` (`green_tip`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_6Fin IGBlueprint.Lib.N62_7Fin
open IGBlueprint.Lib.N28_2Fin (Fine low_alive isOpen_alive)
open InteractingSLE.GFF (testIncl coe_testIncl)

variable {U C : Window} {a q : Ray}

/-- The part between two cuts contains the positions between them. -/
theorem cut_mem (h : Fine U q) {o : Option ℝ} {v t : ℝ} (hv : v ∈ Alive U q) (ho : ∀ s, o = some s → s < v) (ht : t ∈ Tm o v) :
    pt (posAt U q t) ∈ (Ray.betweenCuts U q o v).trace := by
  cases o with
  | none =>
    rw [cut_none h hv (head_cont h hv), N5_2.trace_ofFun (head_cont h hv)]
    exact ⟨_, exp_mem (mem_Iic.1 ht), head_exp⟩
  | some s =>
    have hs := ho s rfl
    rw [cut_some h hv hs.le, N5_2.trace_ofFun (mid_cont h hv hs.le)]
    have h0 : 0 < v - s := sub_pos.2 hs
    refine ⟨(t - s) / (v - s), ⟨div_nonneg (sub_nonneg.2 ht.1) h0.le, (div_le_one h0).2 (by linarith [ht.2])⟩, ?_⟩
    unfold midF
    congr 2
    field_simp; ring

theorem seen_iff (h : Fine U q) {T : ℝ} (hT : T ∈ Alive U q) {z : ℂ} (hz : z ≠ 0) :
    z ∈ (RayCut.cut T).pointsSeen U 0 q ↔ ∃ t ≤ T, posAt U q t = z := by
  constructor
  · intro hs
    rcases cut_trace (o := none) h hT (by simp) hs with h1 | ⟨t, ht, h1⟩
    · exact absurd (OnePoint.coe_injective h1) hz
    · exact ⟨t, ht, OnePoint.coe_injective h1⟩
  · rintro ⟨t, ht, rfl⟩
    exact cut_mem (o := none) h hT (by simp) ht

/-- **The points of the face on the part up to a visit.** -/
theorem bt_iff (h : Fine U q) {T : ℝ} (hT : T ∈ Ray.inFace U q C) {z : ℂ} (hz : z ≠ 0) (hzC : z ∈ points C) :
    z ∈ (Bt U C q T).finiteTrace ↔ ∃ t ≤ T, posAt U q t = z := by
  constructor
  · intro hs
    rcases cut_trace h hT.1 (fun s hs => (entry_lt h hT s hs).le) hs with h1 | ⟨t, ht, h1⟩
    · exact absurd (OnePoint.coe_injective h1) hz
    · exact ⟨t, ht, OnePoint.coe_injective h1⟩
  · rintro ⟨t, ht, rfl⟩
    exact cut_mem h hT.1 (entry_lt h hT) (visit_Tm (mem_inFace.2 ⟨low_alive hT.1 ht, hzC⟩) ht)

/-- The window off a stopped part. -/
abbrev Rm (C : Window) (c : Curve) : Window := win (points C \ c.finiteTrace)

theorem points_rm (C : Window) (c : Curve) : points (Rm C c) = points C \ c.finiteTrace :=
  (C.isOpen.sdiff (N14_1.isClosed_finiteTrace c)).interior_eq

theorem rm_le (C : Window) (c : Curve) : Rm C c ≤ C := fun _ hz => (interior_subset hz).1

/-- **The window off both rays, in the face.** -/
theorem win_tip (h : Fine U q) (h0 : (0 : ℂ) ∈ Ray.rangeAt U 0 a) (hC : Face U a C) {T : ℝ} (hT : T ∈ Ray.inFace U q C)
    (hW : points (Wn U a q T) = points U \ (Ray.rangeAt U 0 a ∪ (RayCut.cut T).pointsSeen U 0 q)) :
    points (Wn U a q T) ∩ points C = points (Rm C (Bt U C q T)) := by
  have hCsub : points C ⊆ points U \ Ray.rangeAt U 0 a := SphereTopology.isComp_subset hC
  rw [points_rm, hW]
  ext z
  constructor
  · rintro ⟨⟨-, h1⟩, h2⟩
    have hz : z ≠ 0 := fun h3 => (hCsub h2).2 (by rw [h3]; exact h0)
    exact ⟨h2, fun h3 => h1 (Or.inr ((seen_iff h hT.1 hz).2 ((bt_iff h hT hz h2).1 h3)))⟩
  · rintro ⟨h2, h1⟩
    have hz : z ≠ 0 := fun h3 => (hCsub h2).2 (by rw [h3]; exact h0)
    refine ⟨⟨(hCsub h2).1, fun h3 => h3.elim (hCsub h2).2 fun h4 => h1 ?_⟩, h2⟩
    exact (bt_iff h hT hz h2).2 ((seen_iff h hT.1 hz).1 h4)

/-- **The Green form on tests of the face.** -/
theorem green_tip (h : Fine U q) (h0 : (0 : ℂ) ∈ Ray.rangeAt U 0 a) (ho : IsOpen (points U \ Ray.rangeAt U 0 a)) (hC : Face U a C)
    {T : ℝ} (hT : T ∈ Ray.inFace U q C)
    (hW : points (Wn U a q T) = points U \ (Ray.rangeAt U 0 a ∪ (RayCut.cut T).pointsSeen U 0 q)) (φ : Test C) :
    greenCov (points (Wn U a q T)) (testIncl C U φ) (testIncl C U φ) = greenCov (points (Rm C (Bt U C q T))) φ φ := by
  have hCU : C ≤ U := hC.le
  have h1 := win_tip h h0 hC hT hW
  have h2 : points (Rm C (Bt U C q T)) ⊆ points (Wn U a q T) := h1 ▸ inter_subset_left
  have h3 : points (Wn U a q T) \ points (Rm C (Bt U C q T)) = points (Wn U a q T) ∩ ((points U \ Ray.rangeAt U 0 a) \ points C) := by
    rw [← h1]
    ext z
    constructor
    · rintro ⟨h4, h5⟩
      refine ⟨h4, ?_, fun h6 => h5 ⟨h4, h6⟩⟩
      rw [hW] at h4
      exact ⟨h4.1, fun h6 => h4.2 (Or.inl h6)⟩
    · rintro ⟨h4, -, h5⟩; exact ⟨h4, fun h6 => h5 h6.2⟩
  have h4 : ∀ x ∈ points (Wn U a q T) \ points (Rm C (Bt U C q T)), (testIncl C U φ : ℂ → ℝ) x = 0 := fun x hx =>
    part_zero hCU φ (by rw [h3] at hx; exact hx.2.2)
  have h5 : greenCov (points (Wn U a q T)) (testIncl C U φ) (testIncl C U φ) =
      greenCov (points (Rm C (Bt U C q T))) (testIncl C U φ) (testIncl C U φ) :=
    LQGMetric.GM.zeroGFFTestCov_union_eq_left (union_sdiff_cancel h2).symm (Rm C _).isOpen
      (by rw [h3]; exact (Wn U a q T).isOpen.inter (N4_5J.isOpen_diff_comp ho hC)) disjoint_sdiff_right h4 h4
  rw [h5, coe_testIncl hCU]

end IGBlueprint.Lib.N37_4Fin
