import IGBlueprint.Lib.N8_4FarPass
import IGBlueprint.Lib.N8_1_PassWallMoving
import IGBlueprint.Lib.N8_1_StartTravel
import IGBlueprint.Lib.N8_2Couple

/-!
# Node 8.4: the pass with a far extra mark, and the down limit
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N8_4

open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open IGBlueprint.Lib.N8_1StageAlign N8_2Arc

attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

/-- The right side of a pass word down the right. -/
theorem atSide_passWord_right (k : ℝ) {u : Wall} (hu : u.valid) :
    (passWord k .right u).atSide .right = (0, -2 + u.bottom) :: u.steps := by
  show (0, -2 + u.bottom) :: (u.change fun x => -2 + x).steps.map
    (fun x => (Side.right.sign * x.1, x.2)) = _
  rw [change_add_steps hu]
  congr 1
  conv_rhs => rw [← List.map_id u.steps]
  refine List.map_congr_left fun x _ => ?_
  simp [Side.sign]

theorem atSide_passWord_left (k : ℝ) (u : Wall) :
    (passWord k .right u).atSide .left = [(0, avoid k)] := rfl

theorem passWord_right_eq (k : ℝ) {u : Wall} (hu : u.valid) :
    passWord k .right u = ⟨[(0, avoid k)], (0, -2 + u.bottom) :: u.steps⟩ := by
  have h1 := atSide_passWord_left k u
  have h2 := atSide_passWord_right k hu
  rw [N8_2Up.atSide_left'] at h1
  rw [N8_2Up.atSide_right'] at h2
  cases h : passWord k .right u
  rw [h] at h1 h2
  simp only at h1 h2
  rw [h1, h2]

theorem flip_length_eq {u : Wall} (hu : u.valid) : u.flip.steps.length = u.steps.length := by
  rw [N7_2Algebra.Wall.flip_steps_eq hu]
  simp

/-- The total weight of the pass word down the flipped wall. -/
theorem total_passWord_flip (k : ℝ) {u : Wall} (hu : u.valid) :
    (passWord k .right u.flip).total .right = -2 - u.bottom := by
  have hf := N7_2Algebra.Wall.valid_flip hu
  rw [N8_2Totals.total_eq', atSide_passWord_right k hf, List.map_cons, List.sum_cons]
  have h1 := N7_2Algebra.Wall.top_flip_eq hu
  rw [N8_2Wall.top_eq] at h1
  linarith

/-- The near step of the wall becomes one far mark of the pass word. -/
theorem passWord_flip_near (k : ℝ) {u : Wall} (hu : u.valid) {e : ℝ} (he : 0 < e)
    (hpos : ∀ i, e < u.pos i) :
    passWord k .right (nearWall u e).flip =
      farRight (passWord k .right u.flip) e⁻¹ u.bottom := by
  have hn := valid_nearWall hu he hpos
  have hf := N7_2Algebra.Wall.valid_flip hu
  have hfn := N7_2Algebra.Wall.valid_flip hn
  have hb : (nearWall u e).flip.bottom = u.flip.bottom := by
    rw [N7_2Algebra.Wall.bottom_flip_eq, N7_2Algebra.Wall.bottom_flip_eq, N8_2Wall.top_eq, N8_2Wall.top_eq]
    simp [nearWall]
  have hs : (nearWall u e).flip.steps = u.flip.steps ++ [(e⁻¹, u.bottom)] := by
    rw [N7_2Algebra.Wall.flip_steps_eq hn, N7_2Algebra.Wall.flip_steps_eq hu]
    simp [nearWall]
  rw [passWord_right_eq k hfn, passWord_right_eq k hf, hb, hs]
  rfl

theorem wallMoving_flip {u : Wall} {v : ℕ → Wall} (h : u.moving v) :
    WallMoving u.flip (fun n => (v n).flip) := by
  have hu := h.1
  have hv : ∀ n, (v n).valid := fun n => (h.2.1 n).1
  have hlen : ∀ n, (v n).steps.length = u.steps.length := fun n => by
    simpa using congrArg List.length (h.2.1 n).2.2
  refine ⟨N7_2Algebra.Wall.valid_flip hu, fun n => ⟨N7_2Algebra.Wall.valid_flip (hv n), ?_, ?_⟩,
    fun i => ?_⟩
  · rw [N7_2Algebra.Wall.bottom_flip_eq, N7_2Algebra.Wall.bottom_flip_eq, N8_2Wall.top_eq,
      N8_2Wall.top_eq, (h.2.1 n).2.1, (h.2.1 n).2.2]
  · rw [N7_2Algebra.Wall.flip_steps_eq (hv n), N7_2Algebra.Wall.flip_steps_eq hu, List.map_map,
      List.map_map]
    show (v n).steps.reverse.map Prod.snd = u.steps.reverse.map Prod.snd
    rw [List.map_reverse, List.map_reverse, (h.2.1 n).2.2]
  · have hfl : ∀ w : Wall, w.valid → w.steps.length = u.steps.length → i < u.steps.length →
        (w.flip.steps.getD i (0, 0)).1 = ((w.steps.getD (u.steps.length - 1 - i) (0, 0)).1)⁻¹ := by
      intro w hw hl hi
      have h1 : i < (w.steps.reverse.map fun x => (x.1⁻¹, x.2)).length := by simpa [hl] using hi
      have h2 : u.steps.length - 1 - i < w.steps.length := by omega
      rw [N7_2Algebra.Wall.flip_steps_eq hw, List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2,
        List.getElem_map, List.getElem_reverse]
      simp only [hl]
    by_cases hi : i < u.steps.length
    · have h2 : u.steps.length - 1 - i < u.steps.length := by omega
      have hp : 0 < (u.steps.getD (u.steps.length - 1 - i) (0, 0)).1 := by
        rw [List.getD_eq_getElem _ _ h2]
        exact hu.2 ⟨_, h2⟩
      rw [hfl u hu rfl hi]
      refine ((h.2.2 (u.steps.length - 1 - i)).inv₀ hp.ne').congr fun n => ?_
      exact (hfl (v n) (hv n) (hlen n) hi).symm
    · have h0 : ∀ w : Wall, w.valid → w.steps.length = u.steps.length →
          (w.flip.steps.getD i (0, 0)).1 = 0 := by
        intro w hw hl
        rw [List.getD_eq_default _ _ (by rw [flip_length_eq hw, hl]; exact not_lt.1 hi)]
      rw [h0 u hu rfl]
      exact tendsto_const_nhds.congr fun n => (h0 (v n) (hv n) (hlen n)).symm

/-- A pass law as the value of the pass from its starting cursor. -/
theorem integral_passLaw (k : ℝ) (s : Side) (u : Wall) {f : Curve → ℝ} (hf : Continuous f) :
    ∫ x, f x ∂passLaw k s u =
      passValue k s (u.steps.length + 1) (arcTest f) (start8 (passWord k s u)) := by
  unfold passLaw
  rw [integral_map (measurable_codedArc _ _ _ _).aemeasurable hf.aestronglyMeasurable]
  rfl

theorem farPass {k : ℝ} (hk : ordinary k) : FarPass k := by
  intro u a w hu hb _ _ hmov ha hpos f hf hC
  have hcont : Continuous f := N8_2Couple.continuous_of_pointwise hf
  obtain ⟨C, hC⟩ := hC
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (Curve.const (pt 0)))
  have hv : ∀ n, (w n).valid := fun n => (hmov.2.1 n).1
  have hbot : ∀ n, (w n).bottom = u.bottom := fun n => (hmov.2.1 n).2.1
  have hlen : ∀ n, (w n).steps.length = u.steps.length := fun n => by
    simpa using congrArg List.length (hmov.2.1 n).2.2
  have hW : ∀ n, (⟨u.bottom, (w n).steps⟩ : Wall) = w n := fun n => by
    rw [← hbot n]
  have huf := N7_2Algebra.Wall.valid_flip hu
  have hwf : ∀ n, (w n).flip.valid := fun n => N7_2Algebra.Wall.valid_flip (hv n)
  set P := passWord k .right u.flip with hPdef
  have hT : Travels k .right (start8 P) (fun n => start8 (passWord k .right (w n).flip)) :=
    StartTravel (N7_3Base.passWord_ok hk .right huf)
      (fun n => N7_3Base.passWord_ok hk .right (hwf n))
      (PassWallMoving k .right (wallMoving_flip hmov))
  have htot : -2 < P.total .right := by
    rw [hPdef, total_passWord_flip k hu]
    linarith
  have hsep : sepSiteCount .right P < u.steps.length + 1 := by
    have h1 := sepSiteCount_passWord_le k .right u.flip
    rw [flip_length_eq hu] at h1
    exact Nat.lt_succ_of_le h1
  have hinv : Tendsto (fun n => (a n)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.2 ⟨ha, Eventually.of_forall fun n => (hpos n).1⟩)
  have hlim := farAt hk hcont hC0 hC (u.steps.length + 1) (start8 P)
    (fun n => start8 (passWord k .right (w n).flip)) (fun n => (a n)⁻¹) hT htot hinv hsep
  have h0 : ∫ x, f x ∂passLaw k .right u.flip =
      passValue k .right (u.steps.length + 1) (arcTest f) (start8 P) := by
    rw [integral_passLaw k .right u.flip hcont, flip_length_eq hu]
  rw [h0]
  refine hlim.congr fun n => ?_
  have hword : passWord k .right (nearWall ⟨u.bottom, (w n).steps⟩ (a n)).flip =
      farRight (passWord k .right (w n).flip) (a n)⁻¹ u.bottom := by
    rw [hW n, passWord_flip_near k (hv n) (hpos n).1 (hpos n).2, hbot n]
  have hfw : farWeight (passWord k .right (w n).flip) = u.bottom := by
    unfold farWeight
    rw [total_passWord_flip k (hv n), hbot n]
    ring
  have hfl : (nearWall ⟨u.bottom, (w n).steps⟩ (a n)).flip.steps.length + 1 =
      u.steps.length + 1 + 1 := by
    have h1 : (nearWall ⟨u.bottom, (w n).steps⟩ (a n)).valid := by
      rw [hW n]
      exact valid_nearWall (hv n) (hpos n).1 (hpos n).2
    rw [flip_length_eq h1]
    simp [nearWall, hlen n]
  rw [integral_passLaw k .right _ hcont, hword, hfl]
  unfold farCur start8
  simp only
  rw [hfw]

/-- The down limit of node 8.4. -/
theorem downLimit {k : ℝ} (hk : ordinary k) : DownLimit k :=
  downLimit_of_farPass hk (farPass hk)

end IGBlueprint.Lib.N8_4
