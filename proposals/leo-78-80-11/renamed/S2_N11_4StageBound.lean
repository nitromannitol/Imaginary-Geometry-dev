import IGBlueprint.Lib.S2_N11_4Frames
import IGBlueprint.Lib.N7_3FinTwo
import IGBlueprint.Lib.N7_3FinArc
import IGBlueprint.Lib.N7_3FinNext
import IGBlueprint.Lib.N7_3FinRec
import IGBlueprint.Lib.N9_3FinMarks

/-!
# 11.4: the words of the stroke chords are bounded

The chords of the three strokes of a walk are the chords of its stages.  Their words have at most
a number of marks, and weights bounded by a number, which depend on the wall of the walk alone:
not on the stage, the field or the middle beside which the walk is drawn.
-/

open Set Filter MeasureTheory
open scoped Topology

namespace IGBlueprint.Lib.N11_4

open IGBlueprint IGBlueprint.Lib.N7_3Fin

/-- The turned wall of a middle is bounded by the wall alone. -/
theorem abs_val_inSide_le {u : Wall} (p : Pocket) (r : ℝ) :
    |(u.inSide p).val r| ≤ |u.bottom| + ∑ i, |u.diff i| := by
  set v := u.inSide p with hv
  have e : ∀ w : Wall, (∑ i, |w.diff i|) = (w.steps.map fun m => |m.2|).sum := fun w => by
    rw [← Fin.sum_univ_fun_getElem w.steps fun m => |m.2|]
    rfl
  have hsum : (∑ i, |v.diff i|) = ∑ i, |u.diff i| := by
    rw [e, e, hv]
    simp [Wall.inSide, Function.comp_def]
  rw [← hsum]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => ?_)))
  split_ifs
  · exact le_rfl
  · simp

/-- At a running stage the weights of the word are bounded by the values of the wall. -/
theorem st_cum {k : ℝ} (hk : ordinary k) {s : Side} {u : Wall} {h : HField} {c : Cursor}
    (hc : St k s u h c) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ r, 0 ≤ r → |u.val r| ≤ B) (t : Side)
    {r : ℝ} (hr : 0 ≤ r) : |c.w.cum t r| ≤ |avoid k| + B + 2 := by
  obtain ⟨S, hS, hb⟩ := hc.hgt
  have hlam : 0 < lam k := lam_pos hk.1
  have ht1 : |t.sign| = 1 := by cases t <;> simp [Side.sign]
  have hs1 : |s.sign| = 1 := by cases s <;> simp [Side.sign]
  have htt : t.sign * t.sign = 1 := by cases t <;> simp [Side.sign]
  -- away from the marks and the finite set of the heights
  have key : ∀ z, 0 < z → t.sign * z ∉ S → t.sign * z ∉ spots c.w t →
      |c.w.cum t z| ≤ |avoid k| + B + 2 := by
    intro z hz hzS hzm
    have hx : 0 < t.sign * (t.sign * z) := by rw [← mul_assoc, htt, one_mul]; exact hz
    have h1 := heights_cum (k := k) hc.ord t hx (not_spot hzm)
    rw [← mul_assoc, htt, one_mul] at h1
    have h2 := hb _ hzS
    have habs : |c.w.heights k (t.sign * z)| = lam k * |1 + c.w.cum t z| := by
      rw [h1, abs_mul, abs_mul, ht1, one_mul, abs_of_pos hlam]
    have h3 : |1 + c.w.cum t z| ≤ |avoid k| + B + 1 := by
      by_cases hm : c.chart (realPt (t.sign * z)) ∈ s.opp.physicalRay
      · have e := h2.1 hm
        rw [e, abs_neg, abs_mul, abs_mul, hs1, one_mul, abs_of_pos hlam] at habs
        rw [← mul_left_cancel₀ hlam.ne' habs]
        have := abs_add_le (1 : ℝ) (avoid k)
        rw [abs_one] at this
        linarith
      · have e := h2.2.1 hm
        rw [e, abs_mul, abs_mul, hs1, one_mul, abs_of_pos hlam] at habs
        rw [← mul_left_cancel₀ hlam.ne' habs]
        have hseen : |seen s u c.chart (t.sign * z)| ≤ B := by
          unfold seen
          split_ifs
          · exact hB _ (abs_nonneg _)
          · simpa using hB0
        have := abs_sub (seen s u c.chart (t.sign * z)) 1
        rw [abs_one] at this
        have := abs_nonneg (avoid k)
        linarith
    have h4 := abs_sub (1 + c.w.cum t z) 1
    rw [add_sub_cancel_left, abs_one] at h4
    linarith
  have hfin : (((t.sign * ·) ⁻¹' (S ∪ ↑(spots c.w t)))).Finite :=
    (hS.union (spots c.w t).finite_toSet).preimage
      (mul_right_injective₀ (by cases t <;> simp [Side.sign])).injOn
  have h5 : ∀ᶠ z in 𝓝[>] r, z ∉ (t.sign * ·) ⁻¹' (S ∪ ↑(spots c.w t)) := by
    have h6 : ∀ᶠ z in 𝓝[≠] r, z ∉ (t.sign * ·) ⁻¹' (S ∪ ↑(spots c.w t)) := by
      have h7 : ((t.sign * ·) ⁻¹' (S ∪ ↑(spots c.w t)) \ {r})ᶜ ∈ 𝓝 r :=
        (hfin.subset diff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
      filter_upwards [nhdsWithin_le_nhds h7, self_mem_nhdsWithin] with z hz hne hmem
      exact hz ⟨hmem, hne⟩
    exact h6.filter_mono (nhdsWithin_mono _ fun z (hz : r < z) => hz.ne')
  obtain ⟨z, ⟨hz1, hz2⟩, hz3⟩ :=
    (((cum_right_cont hc.ord t r).and h5).and self_mem_nhdsWithin).exists
  rw [← hz1]
  rw [mem_preimage, mem_union, not_or] at hz2
  exact key z (hr.trans_lt hz3) hz2.1 (by simpa using hz2.2)

/-- The chords of the stages of a walk beside a middle have words bounded by the wall of the walk
alone. -/
theorem stage_bounded {k : ℝ} (hk : ordinary k) (s : Side) {u : Wall} (hu : u.valid) :
    ∃ (N₀ : ℕ) (B₀ : ℝ), ∀ M : Curve, Middle M → ∀ h : HField,
      let p := upPass k s (u.inSide (incident M s.sign)) h
      Regular p → ∀ n, (p.cursor n).done = false → ∀ φ : SphereMap,
        (strokeData φ (p.cursor n)).bounded N₀ B₀ := by
  refine ⟨4 * (u.steps.length + 2),
    |avoid k| + (|u.bottom| + ∑ i, |u.diff i|) + 2, fun M hM h => ?_⟩
  intro p hR n hn φ t
  have hv : (u.inSide (incident M s.sign)).valid := Lib.N7_3.valid_inSide_of_middle hu hM
  have hsize : Lib.N9_3Fin.size (p.cursor 0).w = u.steps.length + 2 := by
    refine (Lib.N9_3Fin.size_begin k s hv).trans ?_
    simp [Wall.inSide]
  obtain ⟨hst, hcount⟩ := st_all (p := p) hk hv hR n hn
  have hahead : (ahead (p.cursor 0).w p.side).card ≤ u.steps.length + 2 := by
    refine (Finset.card_filter_le _ _).trans ((List.toFinset_card_le _).trans ?_)
    rw [List.length_map, ← hsize]
    unfold Lib.N9_3Fin.size
    cases p.side
    · exact Nat.le_add_right _ _
    · exact Nat.le_add_left _ _
  have hn' : n ≤ u.steps.length + 2 := (Nat.le_add_right _ _).trans (hcount.trans hahead)
  have hlen := Lib.N9_3Fin.size_cursor (p := p) hv hR n hn
  have hdata : p.data.steps.length = u.steps.length := by
    show (u.inSide (incident M s.sign)).steps.length = _
    simp [Wall.inSide]
  refine ⟨?_, fun r hr => ?_⟩
  · show ((p.cursor n).w.atSide t).length ≤ _
    have h1 : ((p.cursor n).w.atSide t).length ≤ Lib.N9_3Fin.size (p.cursor n).w := by
      unfold Lib.N9_3Fin.size
      cases t
      · exact Nat.le_add_right _ _
      · exact Nat.le_add_left _ _
    omega
  · exact st_cum hk hst (add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
      (fun r _ => abs_val_inSide_le _ r) t hr

/-- The stages of a walk are almost surely regular. -/
theorem ae_regular_upPass {k : ℝ} (hk : ordinary k) (s : Side) {u : Wall} (hu : u.valid) :
    ∀ᵐ h ∂(passWord k s u).field k, Regular (upPass k s u h) := by
  have hP : IsProbabilityMeasure ((passWord k s u).field k) := Lib.N7_1F.isProb_word k _
  exact ae_regular' hk (Eventually.of_forall fun _ => hu) (first (s := s) hk hu)

end IGBlueprint.Lib.N11_4
