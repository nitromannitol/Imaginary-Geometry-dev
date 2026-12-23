import IGBlueprint.Lib.N62_3FinDefs
import IGBlueprint.Lib.N63_4FinWst
import IGBlueprint.Lib.N62_7FinFac
import IGBlueprint.Lib.N42_1FinOrder
import IGBlueprint.Lib.N6_4FinFollow
import IGBlueprint.Lib.N19_2

/-!
# Node 62.3: the attempt at a corner with weight `-2`

`result_curve`: an illegal launch without a mark ahead is the walk along the whole positive ray. `walkStep : WalkStep`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N62_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N62_7Fin (Slit entry_real)
open IGBlueprint.Lib.N63_4Fin (turn_cum turn_sites result_walk)
open IGBlueprint.Lib.N59_2Fin (hf)

/-- The curve of the walk (the trace is `N63_4Fin.result_walk`). -/
theorem result_start {k : ℝ} {b : Steps} {h : HField} (h1 : (b.word k 0 0).cum .right 0 ≤ -2)
    (h2 : (b.word k 0 0).sites .right ∩ Side.right.ray = ∅) :
    (Outward.result k b [foreverTurn 0 .right] h).state.past.start = pt 0 := by
  set u : BoundaryPlan := [foreverTurn 0 .right] with hu
  set c := Outward.initial k b h with hc
  set i := foreverTurn 0 .right with hi
  have ht : c.state.turn k i.θ = turnW k (b.word k 0 0) 0 := by
    rw [turn_eq]; show turnW k _ ((0:ℝ) - 0) = _; rw [sub_zero]; rfl
  have hne : ¬ c.ended u := by
    rintro (h3 | h3)
    · exact Bool.noConfusion (show false = true from h3)
    · exact absurd (show 1 ≤ 0 from h3) (by norm_num)
  have hcum : (turnW k (b.word k 0 0) 0).cum .right 0 ≤ -2 := by rw [turn_cum]; exact h1
  have hr : ¬ c.state.runs k i.θ := fun h3 => by
    have h4 := (ready_iff.1 h3.2).2 .right
    rw [ht] at h4; linarith
  have hs : wside c k i = .right := by
    unfold wside Outward.forward
    rw [ht]; exact ite_eq_left hcum
  have hw : wtime c k i = ⊤ := by
    unfold wtime
    rw [hs, ht]
    unfold Outward.lengthToVertex
    rw [turn_sites h2, image_empty, sInf_empty]
    exact min_self _
  have h0 : ∀ h, Outward.atStage k b u h 0 = Outward.initial k b h := fun _ => rfl
  have hone : Outward.atStage k b u h 1 = c.goAlong k i := by
    rw [show (1:ℕ) = 0 + 1 from rfl, atStage_succ, h0]
    exact step_walk hne rfl hr
  rw [walk_top hw, hs] at hone
  have hend : (Outward.atStage k b u h 1).ended u := .inl (by rw [hone])
  have hcount : Outward.count k b u h = 1 := by
    refine le_antisymm (Nat.sInf_le hend) (Nat.one_le_iff_ne_zero.2 fun h3 => ?_)
    have h4 := Nat.sInf_mem (s := {n | (Outward.atStage k b u h n).ended u}) ⟨1, hend⟩
    rw [show sInf {n | (Outward.atStage k b u h n).ended u} = 0 from h3] at h4
    exact hne h4
  unfold Outward.result
  rw [hcount, hone]
  show ((Curve.const (realPt 0)).join ((alongRay .right).map (translate ((0:ℝ) : ℂ)))).start = _
  have htr : translate ((0:ℝ):ℂ) = id := by
    funext q
    induction q using OnePoint.rec with
    | infty => rfl
    | coe z => show pt (z + ((0:ℝ):ℂ)) = pt z; rw [Complex.ofReal_zero, add_zero]
  rw [htr, N1_1.map_id, N42_1Fin.start_join (by rw [N42_1Fin.finish_const, N14_1.alongRay_start]; rfl), N42_1Fin.start_const]
  show pt ((0:ℝ):ℂ) = pt 0
  rw [Complex.ofReal_zero]

/-- The data of the attempt on the positive ray. -/
theorem single_pos {a : Arrival} {s : Side} {c : ℝ} (hb : a.b = StepConstant c) (hk : 0 < a.k)
    (S : Slit a.stem a.z a.x a.port a.seam) (hw : a.forwardWeight s = -2) {y : ℝ} (hy : 0 < y) : (a.singleData s).value y = -lam a.k := by
  have hl := N4_3.lam_pos hk
  have hpp : a.port .left < a.port .right := S.mid.1.trans S.mid.2
  have h1 : a.slitData.value (a.port s + s.sign * y) = a.c := by
    show (if a.port s + s.sign * y < a.corners.1 ∨ a.corners.2 < a.port s + s.sign * y then a.angleData.value _ else _) = _
    rw [ite_eq_left]
    · show a.b.value _ + _ = a.b.value _ + _
      rw [hb]; rfl
    · cases s
      · left; show a.port .left + (-1) * y < a.port .left; linarith
      · right; show a.port .right < a.port .right + 1 * y; linarith
  show s.sign * a.slitData.value (a.port s + s.sign * y) + s.sign * a.cornerShift s = _
  rw [h1]
  have h2 : s.sign * (a.c + a.cornerShift s) / lam a.k - 1 = -2 := hw
  have h3 : s.sign * (a.c + a.cornerShift s) / lam a.k = -1 := by linarith
  rw [div_eq_iff hl.ne'] at h3
  linarith

/-- The word of the attempt. -/
theorem single_word {a : Arrival} {s : Side} {c : ℝ} (hb : a.b = StepConstant c) (hk : 0 < a.k)
    (S : Slit a.stem a.z a.x a.port a.seam) (hw : a.forwardWeight s = -2) :
    (a.singleWord s).cum .right 0 = -2 ∧ (a.singleWord s).sites .right ∩ Side.right.ray = ∅ := by
  have hl := N4_3.lam_pos hk
  have hval : a.b.valid := by rw [hb]; exact fun _ _ => Eventually.of_forall fun _ => rfl
  have hbv : (a.singleData s).valid := N62_7Fin.viewed_valid (N62_7Fin.slit_valid S hval) s _
  constructor
  · have h1 := N5_2Fin.cum_right_lim (k := a.k) hk hbv 0 0 le_rfl
    rw [zero_mul, add_zero, add_zero] at h1
    obtain ⟨z, ⟨h2, h3⟩, h4⟩ := ((N5_2Fin.eventually_limR hbv 0).and self_mem_nhdsWithin).exists
    rw [← h3, single_pos hb hk S hw h4] at h1
    have h5 : lam a.k * (2 + (a.singleWord s).cum .right 0) = 0 := by
      have : (a.singleWord s).cum .right 0 = ((a.singleData s).word a.k 0 0).cum .right 0 := rfl
      rw [this]; linarith
    have := (mul_eq_zero.1 h5).resolve_left hl.ne'
    linarith
  · refine eq_empty_of_forall_notMem ?_
    rintro y ⟨h1, h2⟩
    have h2 : 0 < (1:ℝ) * y := h2
    rw [one_mul] at h2
    rcases (N5_2Fin.mem_sites_word (b := a.singleData s) (k := a.k) (x := 0) (θ := 0)).1 h1 with h3 | ⟨-, h3, -⟩
    · exact h2.ne' h3
    rw [add_zero] at h3
    obtain ⟨z, ⟨h4, h5⟩, h6⟩ := ((N5_2Fin.eventually_limL hbv y).and (Ioo_mem_nhdsLT h2)).exists
    obtain ⟨z', ⟨h7, h8⟩, h9⟩ := ((N5_2Fin.eventually_limR hbv y).and self_mem_nhdsWithin).exists
    exact h3 (by rw [← h5, ← h8, single_pos hb hk S hw h6.1, single_pos hb hk S hw (h2.trans h9)])

/-- **The attempt at a corner with weight `-2`.** -/
theorem walkStep : WalkStep := fun a s c f hb hk S hw => by
  obtain ⟨w1, w2⟩ := single_word hb hk.1 S hw
  refine ⟨fun h => absurd (h.2 .right 0 le_rfl) (by rw [w1]; exact lt_irrefl _), ?_⟩
  set d := (Outward.result a.k (a.singleData s) [foreverTurn 0 .right] f).state.past with hd
  have htr : d.trace = insert pole (realPt '' Ici 0) := result_walk w1.le w2
  have hst : d.start = pt 0 := result_start w1.le w2
  have hsub : d.trace ⊆ closure half := by
    rw [htr]
    rintro _ (rfl | ⟨x, -, rfl⟩)
    · exact N1_1.pole_mem_closure_half
    · exact N59_2Fin.pt_mem_closure (z := (x : ℂ)) (Complex.ofReal_im x).ge
  obtain ⟨hcont, h0, -, -⟩ := N62_7Fin.place_facts S s
  have hpl : ∀ t : ℝ, a.place s (realPt t) = pt (hf a.stem ((a.port s + s.sign * t : ℝ) : ℂ)) := fun t => by
    show a.stem.hydroChart (a.entry s (realPt t)) = _
    rw [entry_real, S.f_real]
  have hpp : a.port .left < a.port .right := S.mid.1.trans S.mid.2
  have hout : ∀ t : ℝ, 0 < t → a.place s (realPt t) = realPt (hf a.stem ((a.port s + s.sign * t : ℝ) : ℂ)).re ∧
      0 < s.sign * ((hf a.stem ((a.port s + s.sign * t : ℝ) : ℂ)).re - a.x) := fun t ht => by
    have h1 : a.port s + s.sign * t ∉ Icc (a.port .left) (a.port .right) := by
      cases s
      · exact fun h => absurd h.1 (not_le.2 (show a.port .left + (-1) * t < a.port .left by linarith))
      · exact fun h => absurd h.2 (not_le.2 (show a.port .right < a.port .right + 1 * t by linarith))
    refine ⟨by rw [hpl]; exact congrArg pt (S.out_real h1).2, ?_⟩
    cases s
    · have := S.re_out.1 (show a.port .left + (-1) * t < a.port .left by linarith)
      show 0 < (-1:ℝ) * (_ - a.x)
      have h2 : (hf a.stem ((a.port .left + Side.left.sign * t : ℝ) : ℂ)).re < a.x := this
      linarith
    · have := S.re_out.2 (show a.port .right < a.port .right + 1 * t by linarith)
      show 0 < (1:ℝ) * (_ - a.x)
      have h2 : a.x < (hf a.stem ((a.port .right + Side.right.sign * t : ℝ) : ℂ)).re := this
      linarith
  have hr0 : realPt 0 = pt 0 := by unfold realPt; rw [Complex.ofReal_zero]
  refine ⟨?_, fun y => ?_⟩
  · rw [N6_4Fin.start_map_on hsub hcont, hst, h0]
  · rw [N19_2.trace_map_eq hsub hcont, htr]
    constructor
    · rintro ⟨_, rfl | ⟨t, ht, rfl⟩, h1⟩
      · rw [show a.place s pole = a.stem.hydroChart pole by
          show a.stem.hydroChart (a.entry s pole) = _; congr 1; cases s <;> rfl, S.f_pole] at h1
        exact absurd h1.symm (OnePoint.coe_ne_infty _)
      · rcases (show (0:ℝ) ≤ t from ht).eq_or_lt with h2 | h2
        · rw [← h2, hr0, h0] at h1
          have h3 : a.x = y := Complex.ofReal_injective (OnePoint.coe_injective h1)
          rw [h3, sub_self, mul_zero]
        · obtain ⟨e1, e2⟩ := hout t h2
          rw [e1] at h1
          rw [show y = _ from (Complex.ofReal_injective (OnePoint.coe_injective h1)).symm]
          exact e2.le
    · intro h1
      rcases h1.eq_or_lt with h2 | h2
      · refine ⟨realPt 0, .inr ⟨0, mem_Ici.2 le_rfl, rfl⟩, ?_⟩
        rw [hr0, h0]
        congr 1
        cases s
        · have : 0 = (-1:ℝ) * (y - a.x) := h2; linarith
        · have : 0 = (1:ℝ) * (y - a.x) := h2; linarith
      · have h3 : ∃ t : ℝ, 0 < t ∧ (hf a.stem ((a.port s + s.sign * t : ℝ) : ℂ)).re = y := by
          cases s
          · have : 0 < (-1:ℝ) * (y - a.x) := h2
            obtain ⟨v, hv, he⟩ := S.outL.surjOn (show y ∈ Iio a.x by show y < a.x; linarith)
            have he : (value (a.stem.hydroChart (realPt v))).re = y := he
            rw [S.f_real] at he
            refine ⟨a.port .left - v, sub_pos.2 hv, ?_⟩
            rw [show a.port .left + Side.left.sign * (a.port .left - v) = v by show _ + (-1:ℝ) * _ = _; ring]
            exact he
          · have : 0 < (1:ℝ) * (y - a.x) := h2
            obtain ⟨v, hv, he⟩ := S.outR.surjOn (show y ∈ Ioi a.x by show a.x < y; linarith)
            have he : (value (a.stem.hydroChart (realPt v))).re = y := he
            rw [S.f_real] at he
            refine ⟨v - a.port .right, sub_pos.2 hv, ?_⟩
            rw [show a.port .right + Side.right.sign * (v - a.port .right) = v by show _ + (1:ℝ) * _ = _; ring]
            exact he
        obtain ⟨t, ht, he⟩ := h3
        exact ⟨realPt t, .inr ⟨t, mem_Ici.2 ht.le, rfl⟩, by rw [(hout t ht).1, he]⟩

end IGBlueprint.Lib.N62_3Fin
