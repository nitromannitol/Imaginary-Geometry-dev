import IGBlueprint.Lib.N62_4GraphUniform
import IGBlueprint.Lib.N4_6WordInterval
import IGBlueprint.Lib.N4_1WallLimits
import IGBlueprint.Lib.N6_3
import IGBlueprint.Lib.N3_2Orders
import IGBlueprint.Lib.N15_1Early
import IGBlueprint.Lib.N42_1WordReads

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
namespace IGBlueprint.Lib.N62_4
open N4_1

/-- The reference word at a launch records precisely its two opening weights. -/
def openingWord (w : Word) : Word := Word.adjacent (w.cum .left 0) (w.cum .right 0)

theorem measurable_openingWord : Measurable openingWord := by
  have hL : Measurable fun w : Word=>w.cum .left 0 :=
    (N42_1WordReads.measurable_cum .left).comp (measurable_const.prodMk measurable_id)
  have hR : Measurable fun w : Word=>w.cum .right 0 :=
    (N42_1WordReads.measurable_cum .right).comp (measurable_const.prodMk measurable_id)
  apply StageLaw.measurable_of_comap (F := fun w : Word=>(w.left,w.right))
  exact (N4_6.measurable_ofFn (n:=1) fun _=>measurable_const.prodMk hL).prodMk
    (N4_6.measurable_ofFn (n:=1) fun _=>measurable_const.prodMk hR)

theorem openingWord_ready {w : Word} (hw : w.ready) : (openingWord w).ready := by
  have hn := hw.2
  rw [N15_1.threshold_iff_cum] at hn
  refine ⟨N6_3.ordered_adjacent _ _,?_⟩
  rw [N15_1.threshold_iff_cum]
  unfold openingWord
  rw [N3_2.cum_adjacent_side _ _ _ (le_refl (0:ℝ)),
    N3_2.cum_adjacent_side _ _ _ (le_refl (0:ℝ))]
  simpa [Side.select] using hn

/-- A valid launch whose image real diameter contains no separated mark,
and whose derivative branch is real-grounded there, matches the adjacent
opening reference word. -/
theorem matches_opening_reference {N : Nest} (hN : N.valid) (k : ℝ) {B : Launch}
    (hB : B.valid N)
    (hclear : ∀ s,∀ x∈B.word.sites s,x∈Icc (B.wall N.outer.l) (B.wall N.outer.r) → x=0)
    (harg : ∀ x∈Ioo N.outer.l N.outer.r,
      Tendsto B.arg (𝓝[points N.outer.inside] (x:ℂ)) (𝓝 0)) :
    (identityLaunch (openingWord B.word)).matchesOn N k B := by
  intro x hx
  have hmono := hB.2.2.2.2.2.2.2.2.1
  have hl : N.outer.l∈N.outer.flat := ⟨le_rfl,hN.2.2.1.1.le.trans hN.2.2.1.2.1.le⟩
  have hr : N.outer.r∈N.outer.flat := ⟨hl.2,le_rfl⟩
  have h0 : (0:ℝ)∈N.outer.flat := ⟨hN.2.2.1.1.le,hN.2.2.1.2.1.le⟩
  have hxf : x∈N.outer.flat := ⟨hx.1.le,hx.2.le⟩
  have hwl : B.wall N.outer.l<0 := (hmono hl h0 hN.2.2.1.1).trans_eq (wall_origin hB)
  have hwr : 0<B.wall N.outer.r := (wall_origin hB).symm.trans_lt (hmono h0 hr hN.2.2.1.2.1)
  have hwi : B.wall x∈Ioo (B.wall N.outer.l) (B.wall N.outer.r) :=
    ⟨hmono hl hxf hx.1,hmono hxf hr hx.2⟩
  have hx0 : B.wall x=0 ↔ x=0 := by
    simpa only [wall_origin hB] using hmono.injOn.eq_iff hxf h0
  have hsign : B.wall x<0 ↔ x<0 := by
    simpa only [wall_origin hB] using hmono.lt_iff_lt hxf h0
  have hOready := openingWord_ready hB.1
  have hOclear (s : Side) (y : ℝ) (hy : y∈(openingWord B.word).sites s) : y=0 := by
    obtain ⟨b,hb⟩ := hy
    cases s <;> simp [openingWord,Word.adjacent,Word.atSide,Side.select] at hb <;> exact hb.1
  have hOL : (openingWord B.word).cum .left 0=B.word.cum .left 0 := by
    unfold openingWord
    simp [N3_2.cum_adjacent_side _ _ _ (le_refl (0:ℝ)),Side.select]
  have hOR : (openingWord B.word).cum .right 0=B.word.cum .right 0 := by
    unfold openingWord
    simp [N3_2.cum_adjacent_side _ _ _ (le_refl (0:ℝ)),Side.select]
  refine ⟨?_,⟨0,tendsto_const_nhds,harg x hx⟩,fun _=>?_⟩
  · change x∈(openingWord B.word).marks ↔ B.wall x∈B.word.marks
    rw [N4_6.mem_marks_iff_interval hOready.1 (fun s y hy (_ : y∈N.outer.flat)=>hOclear s y hy) hxf,
      N4_6.mem_marks_iff_interval hB.1.1 hclear (Ioo_subset_Icc_self hwi),hx0]
  · change (openingWord B.word).heights k x=B.word.heights k (B.wall x)
    rw [N4_6.heights_eq_interval hOready.1 hN.2.2.1.1.le hN.2.2.1.2.1.le
      (fun s y hy (_ : y∈N.outer.flat)=>hOclear s y hy) k hx,hOL,hOR,
      N4_6.heights_eq_interval hB.1.1 hwl.le hwr.le hclear k hwi]
    simp only [hsign]

end IGBlueprint.Lib.N62_4
