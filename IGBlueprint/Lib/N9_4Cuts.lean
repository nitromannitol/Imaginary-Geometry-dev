import IGBlueprint.Lib.N9_4RemoveOne
import IGBlueprint.Lib.N9_4MirrorShield
import IGBlueprint.Lib.N9_4Clipped
import IGBlueprint.Lib.N9_4TwoEnds
import IGBlueprint.Lib.N9_4Base
import IGBlueprint.Lib.N9_4Redraw
import IGBlueprint.Lib.N8_4SmallFirst
import IGBlueprint.Lib.N8_4UpMatch
import IGBlueprint.Lib.N8_4FarLimit
import IGBlueprint.Lib.N8_2ArcEnd
import IGBlueprint.Lib.N8_2Shield

/-! Node 9.4: the two cut limits on both sides, and the removal of one negative end. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N9_4
open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N9_4Mirror (FreeOn shieldLaw_mirror)
open IGBlueprint.Lib.N7_4 (N7_3At)

/-- A middle curve is free of both real rays. -/
theorem freeOn_of_middle {M : Curve} (hm : Middle M) (s : Side) : FreeOn s M := by
  refine ⟨hm.2.1, hm.1, Set.disjoint_left.2 fun x hx hxr => ?_⟩
  have hx' : realPt x ∈ M.trace := hx
  have hx0 : x ≠ 0 := by
    intro h
    have h' : (0 : ℝ) < s.sign * x := hxr
    rw [h] at h'
    simp at h'
  rcases N6_3.trace_sub M hx' with ho | he
  · obtain ⟨z, hz, he⟩ := hm.2.2 ho
    have h : z = (x : ℂ) := OnePoint.coe_injective he
    have h' : 0 < z.im := hz
    rw [h] at h'
    simp at h'
  · rcases he with he | he
    · have : realPt x = pt 0 := by rw [he]; exact hm.1.1
      exact hx0 (Complex.ofReal_injective (OnePoint.coe_injective this))
    · have : realPt x = pole := by rw [he]; exact hm.1.2.1
      exact OnePoint.coe_ne_infty _ this

/-- The mirror of a middle curve is a middle curve. -/
theorem middle_mirror {M : Curve} (hm : Middle M) : Middle (M.map mirror) := by
  have h1 := N15_5.mirror_halfChord hm.1
  have h2 := N15_5.mirror_simple hm.2.1
  refine ⟨h1, h2, fun x hx => ?_⟩
  obtain ⟨t, ht, rfl⟩ := hx
  have htI : t ∈ unitInterval := Ioo_subset_Icc_self ht
  have hmem : (M.map mirror).run t ∈ mirror '' M.trace := by
    rw [← N15_5.trace_mirror]
    exact ⟨t, htI, rfl⟩
  obtain ⟨y, hy, he⟩ := hmem
  rcases N6_3.trace_sub M hy with ho | hs
  · rw [← he]
    exact N15_5.mirror_half (hm.2.2 ho)
  · exfalso
    rcases hs with hs | hs
    · have h0 : (M.map mirror).run t = (M.map mirror).run 0 := by
        rw [← he, hs, hm.1.1, N15_5.mirror_zero]
        exact h1.1.symm
      exact ht.1.ne' (h2 htI ⟨le_rfl, zero_le_one⟩ h0)
    · have h0 : (M.map mirror).run t = (M.map mirror).run 1 := by
        rw [← he, hs, hm.1.2.1, N1_1.mirror_pole]
        exact h1.2.1.symm
      exact ht.2.ne (h2 htI ⟨zero_le_one, le_rfl⟩ h0)

/-- A left-side limit of shield laws at the mirrored middle curve gives the right-side one. -/
theorem shieldLimit_right {k : ℝ} (hk : ordinary k) {u : Wall} {v : ℕ → Wall}
    (hu : u.valid) (hv : ∀ n, (v n).valid) {M : Curve} (hm : Middle M)
    (h : u.shieldLimit v k .left (M.map mirror)) : u.shieldLimit v k .right M := by
  have h73 : N7_3At k := fun s u hu => N7_3.n7_3_strict k s u hk hu
  have hF := freeOn_of_middle (middle_mirror hm) .left
  have key : ∀ w : Wall, w.valid → shieldLaw k .right w M =
      (shieldLaw k .left w (M.map mirror)).map (fun c => c.map mirror) := by
    intro w hw
    have e := shieldLaw_mirror hk h73 (s := .left) hw hF
    rwa [N6_5.map_mirror_mirror] at e
  unfold Wall.shieldLimit at h ⊢
  rw [key u hu, funext fun n => key (v n) (hv n)]
  refine N8_2Shield.weakFor_map (F := fun c => c.map mirror) ?_ h
  rw [N1_1.map_eq_cmap' N1_1.iso_mirror]
  exact N1_1.continuous_cmap N1_1.iso_mirror

/-- Cutting the bottom end, on either side. -/
theorem bottomCut {k : ℝ} (hk : ordinary k) : BottomCut k := by
  intro s u hu h M hm a hc ha
  have left : ∀ M : Curve, Middle M →
      u.shieldLimit (fun n => u.changeBottom (a n)) k .left M := fun M hm =>
    N8_4.integrateAndMap hk (N8_4.upMatch hk (N8_4.smallFirst hk)) (N8_4.downLimit hk)
      M hm u hu h a hc ha
  cases s
  · exact left M hm
  · exact shieldLimit_right hk hu
      (fun n => N8_4.changeBottom_valid hu (hc n).1 (hc n).2) hm (left _ (middle_mirror hm))

/-- Cutting the top end, on either side. -/
theorem topCut {k : ℝ} (hk : ordinary k) : TopCut k := by
  intro s u hu h M hm b hc hb
  have left : ∀ M : Curve, Middle M →
      u.shieldLimit (fun n => u.changeTop (b n)) k .left M := fun M hm =>
    N8_2Arc.n8_2_strict k hk M hm u hu h b hc hb
  cases s
  · exact left M hm
  · exact shieldLimit_right hk hu
      (fun n => N8_2Wall.changeTop_valid hu (hc n).1 (hc n).2) hm (left _ (middle_mirror hm))

/-- Node 9.4, removal of one negative end. -/
theorem removeOne {k : ℝ} (hk : ordinary k) (hb : Base k) (hc : CutLimit k) : AllGood k :=
  removeOne_of hk hb hc (bottomCut hk) (topCut hk) (redrawCont hk)

end IGBlueprint.Lib.N9_4
