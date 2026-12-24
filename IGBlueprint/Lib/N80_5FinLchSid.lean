import IGBlueprint.Lib.N80_3FinLocMrk
import IGBlueprint.Lib.N22_1FinPath
import IGBlueprint.Lib.N21_3OldContract
import IGBlueprint.Lib.N80_3FinGrwFrc

/-!
# Node 80.5, `LiftChoice`: the side of a boundary point at a passive separator

A real point `y` at the time `T` of the path of a ray after the time `S` is followed backward (`follow`). Either it lives back to the time `S`
(`old_of`), or it meets the driver at a time `a`. `side_low`, `side_high`: when the separator of the ray is passive, a point before the separator
meets the driver from above, a point beyond the separator meets it from one turn below. The proof uses only the rule `passiveTo`; the separator
equation is not needed (it can fail for a general driver).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal Real

namespace IGBlueprint.Lib.N80_5FinLch

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverTip radialCoverInv_spec)
open IGBlueprint.Lib.N23_1Fin (AllGen coverStep coverStep_deck coverInv_step continuousOn_backre continuousOn_backcot back_integral)
open IGBlueprint.Lib.N64_7Fin (continuousOn_backim real_ext step_self value_at value_zero)

/-- The height of the point `y` over the driver at the time `u`, followed backward from `T`. -/
def hgt (W : Angle) (T : ℝ≥0) (y u : ℝ) : ℝ := (coverStep W u.toNNReal T y).re - W u.toNNReal

/-- The point is a boundary point off the driver at the time `u`. -/
def Live (W : Angle) (T : ℝ≥0) (y u : ℝ) : Prop := (coverStep W u.toNNReal T y).im = 0 ∧ hgt W T y u ∈ Ioo 0 (2 * π)

variable {W : Angle}

theorem hgt_top (hA : AllGen W) (T : ℝ≥0) (y : ℝ) : hgt W T y T = y - W T := by
  unfold hgt; rw [Real.toNNReal_coe, step_self hA, Complex.ofReal_re]

theorem hgt_cont (hA : AllGen W) (T : ℝ≥0) (y : ℝ) : ContinuousOn (hgt W T y) (Icc 0 T) :=
  (continuousOn_backre hA T y le_rfl).sub (hA.cont.comp continuous_real_toNNReal).continuousOn

/-- **A boundary point followed backward.** -/
theorem follow (hA : AllGen W) (T : ℝ≥0) {y : ℝ} (hy : y - W T ∈ Ioo 0 (2 * π)) : ∃ a ∈ Icc (0 : ℝ) T, (∀ u ∈ Ioc a T, Live W T y u) ∧
    (coverStep W a.toNNReal T y).im = 0 ∧ (hgt W T y a = 0 ∨ hgt W T y a = 2 * π ∨ a = 0 ∧ hgt W T y a ∈ Ioo 0 (2 * π)) := by
  let S : Set ℝ := {a ∈ Icc (0 : ℝ) T | ∀ u ∈ Icc a (T : ℝ), Live W T y u}
  have htS : (T : ℝ) ∈ S := ⟨⟨T.2, le_rfl⟩, fun u hu => by
    rw [le_antisymm hu.2 hu.1]
    exact ⟨by rw [Real.toNNReal_coe, step_self hA, Complex.ofReal_im], by rw [hgt_top hA]; exact hy⟩⟩
  have hb : BddBelow S := ⟨0, fun a ha => ha.1.1⟩
  set c := sInf S with hc
  have hct : c ≤ T := csInf_le hb htS
  have hc0 : 0 ≤ c := le_csInf ⟨_, htS⟩ fun a ha => ha.1.1
  have hcI : c ∈ Icc (0 : ℝ) T := ⟨hc0, hct⟩
  have hIoc : ∀ u ∈ Ioc c (T : ℝ), u ∈ S := fun u hu => by
    obtain ⟨a, ha, hau⟩ := exists_lt_of_csInf_lt ⟨_, htS⟩ hu.1
    exact ⟨⟨hc0.trans hu.1.le, hu.2⟩, fun v hv => ha.2 v ⟨hau.le.trans hv.1, hv.2⟩⟩
  have hL : ∀ u ∈ Ioc c (T : ℝ), Live W T y u := fun u hu => (hIoc u hu).2 u ⟨le_rfl, hu.2⟩
  have hJ := continuousOn_backim hA T y (a := 0) (b := T) le_rfl
  have hN := hgt_cont hA T y
  have hlim : (coverStep W c.toNNReal T y).im = 0 ∧ hgt W T y c ∈ Icc 0 (2 * π) := by
    rcases hct.eq_or_lt with h | h
    · have := htS.2 T ⟨le_rfl, le_rfl⟩
      rw [h]; exact ⟨this.1, Ioo_subset_Icc_self this.2⟩
    have hne : (𝓝[Ioc c T] c).NeBot := by rw [nhdsWithin_Ioc_eq_nhdsGT h]; infer_instance
    have hs : Ioc c (T : ℝ) ⊆ Icc 0 T := fun u hu => ⟨hc0.trans hu.1.le, hu.2⟩
    refine ⟨tendsto_nhds_unique ((hJ c hcI).mono_left (nhdsWithin_mono _ hs)) (tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with u hu using ((hL u hu).1).symm)), ?_⟩
    exact isClosed_Icc.mem_of_tendsto ((hN c hcI).mono_left (nhdsWithin_mono _ hs)) (by
        filter_upwards [self_mem_nhdsWithin] with u hu using Ioo_subset_Icc_self (hL u hu).2)
  refine ⟨c, hcI, hL, hlim.1, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨n0, n1, n2⟩ := hcon
  have hin : hgt W T y c ∈ Ioo 0 (2 * π) := ⟨lt_of_le_of_ne hlim.2.1 (Ne.symm n0), lt_of_le_of_ne hlim.2.2 n1⟩
  have h0 : 0 < c := lt_of_le_of_ne hc0 fun h => n2 h.symm hin
  have hev : ∀ᶠ u in 𝓝[Icc 0 c] c, Live W T y u := by
    filter_upwards [(nhdsWithin_mono _ fun u hu => hu.2 : 𝓝[Icc 0 c] c ≤ 𝓝[Iic c] c) (real_ext hA T y ⟨h0, hct⟩ hlim.1 hin),
      ((hN c hcI).mono (Icc_subset_Icc_right hct)).eventually (Ioo_mem_nhds hin.1 hin.2)] with u a1 a2 using ⟨a1, a2⟩
  rw [nhdsWithin_Icc_eq_nhdsLE h0] at hev
  obtain ⟨l, hl, hlP⟩ := (mem_nhdsLE_iff_exists_Ioc_subset' h0).1 hev
  obtain ⟨m, hm1, hm2⟩ := exists_between (max_lt hl h0)
  have hmS : m ∈ S := by
    refine ⟨⟨(le_max_right _ _).trans hm1.le, hm2.le.trans hct⟩, fun u hu => ?_⟩
    rcases le_or_gt u c with h4 | h4
    · exact hlP ⟨(le_max_left _ _).trans_lt (hm1.trans_le hu.1), h4⟩
    · exact hL u ⟨h4, hu.2⟩
  exact absurd (csInf_le hb hmS) (not_le.2 hm2)

variable {e : PlaneRay} {S : ℝ}

/-- The path of `oldPoint` for a point which lives on `[a, T]`. -/
def pth (e : PlaneRay) (S : ℝ) (T : ℝ≥0) (y v : ℝ) : ℝ := hgt (e.inward S).W T y (v - S) - e.U v

theorem pth_add (T : ℝ≥0) (y v : ℝ) : pth e S T y v + e.U v = hgt (e.inward S).W T y (v - S) := by unfold pth; ring

theorem path_of (he : e.generated) (T : ℝ≥0) (y : ℝ) {a : ℝ} (ha : 0 ≤ a) (hL : ∀ u ∈ Icc a (T : ℝ), Live (e.inward S).W T y u) :
    ∀ v ∈ Icc (S + a) (S + T), pth e S T y v + e.U v ∈ Ioo 0 fullTurn ∧
      HasDerivWithinAt (pth e S T y) (Real.cot ((pth e S T y v + e.U v) / 2)) (Icc (S + a) (S + T)) v := by
  have hA := N28_1Fin.inward_allGen he S
  set W := (e.inward S).W with hW
  intro v hv
  have hu : v - S ∈ Icc a (T : ℝ) := ⟨by linarith [hv.1], by linarith [hv.2]⟩
  rw [pth_add]
  refine ⟨(hL _ hu).2, ?_⟩
  set q : ℝ → ℝ := fun u => Real.cot (((coverStep W u.toNNReal T y).re - W u.toNNReal) / 2) with hq
  have hqc : ContinuousOn q (Icc a T) := continuousOn_backcot hA T y le_rfl fun u hu => (hL u hu).2
  have h1 : HasDerivWithinAt (fun u => (coverStep W a.toNNReal T y).re + ∫ r in a..u, q r) (q (v - S)) (Icc a T) (v - S) := by
    have : Fact (v - S ∈ Icc a (T : ℝ)) := ⟨hu⟩
    refine HasDerivWithinAt.const_add _ ?_
    exact intervalIntegral.integral_hasDerivWithinAt_right
      ((hqc.mono (Icc_subset_Icc le_rfl hu.2)).intervalIntegrable_of_Icc hu.1)
      (hqc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc _) (hqc _ hu)
  have h2 : ∀ u ∈ Icc a (T : ℝ), (coverStep W a.toNNReal T y).re + ∫ r in a..u, q r = (coverStep W u.toNNReal T y).re := fun u hu => by
    rw [back_integral hA T y ha hu.1 hu.2 (fun r hr => (hL r ⟨hr.1, hr.2.trans hu.2⟩).1) fun r hr => (hL r ⟨hr.1, hr.2.trans hu.2⟩).2]
    ring
  have h3 := (h1.congr (fun u hu => (h2 u hu).symm) (h2 _ hu).symm)
  have h4 : HasDerivWithinAt (fun v : ℝ => v - S) 1 (Icc (S + a) (S + T)) v := ((hasDerivAt_id v).sub_const S).hasDerivWithinAt
  have h6 : MapsTo (fun v : ℝ => v - S) (Icc (S + a) (S + T)) (Icc a T) := fun r hr =>
    ⟨by show a ≤ r - S; linarith [hr.1], by show r - S ≤ T; linarith [hr.2]⟩
  have h5 := (HasDerivWithinAt.comp v h3 h4 h6).sub_const (e.w S + e.U S)
  rw [mul_one] at h5
  refine h5.congr_of_mem (fun r hr => ?_) hv
  have hr0 : 0 ≤ r - S := by linarith [hr.1]
  show hgt W T y (r - S) - e.U r = (coverStep W (r - S).toNNReal T y).re - _
  unfold hgt
  show _ - (e.w S - (e.U (S + (r - S).toNNReal) - e.U S)) - _ = _
  rw [Real.coe_toNNReal _ hr0, add_sub_cancel]; ring

/-- A point which lives back to the time `a` is an old point. -/
theorem old_of (he : e.generated) (T : ℝ≥0) (y : ℝ) {a : ℝ} (ha : 0 ≤ a) (hL : ∀ u ∈ Icc a (T : ℝ), Live (e.inward S).W T y u) :
    e.oldPoint (S + a) (S + T) (hgt (e.inward S).W T y a) (y - (e.inward S).W T) :=
  ⟨pth e S T y, by rw [pth_add, add_sub_cancel_left], by rw [pth_add, add_sub_cancel_left, hgt_top (N28_1Fin.inward_allGen he S)],
    path_of he T y ha hL⟩

/-- Two living points keep their order. -/
theorem hgt_le (he : e.generated) (T : ℝ≥0) {y y' : ℝ} (hy : y ≤ y') {a : ℝ} (ha : 0 ≤ a) (haT : a ≤ T)
    (hL : ∀ u ∈ Icc a (T : ℝ), Live (e.inward S).W T y u) (hL' : ∀ u ∈ Icc a (T : ℝ), Live (e.inward S).W T y' u) :
    hgt (e.inward S).W T y a ≤ hgt (e.inward S).W T y' a := by
  rcases hy.eq_or_lt with rfl | hy
  · exact le_rfl
  have hA := N28_1Fin.inward_allGen he S
  have h := N21_3.old_path_order (e := e) (by linarith : S + a ≤ S + T) (path_of he T y ha hL) (path_of he T y' ha hL')
    (by unfold pth; rw [add_sub_cancel_left, hgt_top hA, hgt_top hA]; linarith)
  unfold pth at h
  rw [add_sub_cancel_left] at h
  linarith

/-- The heights of two points at a time down to which both live, by continuity. -/
theorem hgt_le' (he : e.generated) (T : ℝ≥0) {y y' : ℝ} (hy : y ≤ y') {a : ℝ} (ha : 0 ≤ a) (haT : a < T)
    (hL : ∀ u ∈ Ioc a (T : ℝ), Live (e.inward S).W T y u) (hL' : ∀ u ∈ Ioc a (T : ℝ), Live (e.inward S).W T y' u) :
    hgt (e.inward S).W T y a ≤ hgt (e.inward S).W T y' a := by
  have hA := N28_1Fin.inward_allGen he S
  have hne : (𝓝[Ioc a T] a).NeBot := by rw [nhdsWithin_Ioc_eq_nhdsGT haT]; infer_instance
  have hs : Ioc a (T : ℝ) ⊆ Icc 0 T := fun u hu => ⟨ha.trans hu.1.le, hu.2⟩
  refine le_of_tendsto_of_tendsto ((hgt_cont hA T y a ⟨ha, haT.le⟩).mono_left (nhdsWithin_mono _ hs))
    ((hgt_cont hA T y' a ⟨ha, haT.le⟩).mono_left (nhdsWithin_mono _ hs)) ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact hgt_le he T hy (ha.trans hu.1.le) hu.2 (fun v hv => hL v ⟨hu.1.trans_le hv.1, hv.2⟩) fun v hv => hL' v ⟨hu.1.trans_le hv.1, hv.2⟩

/-- An interval of points does not meet the driver at one time at one height. -/
theorem no_common (he : e.generated) (T : ℝ≥0) {c c' : ℝ} (hc : c < c') {a : ℝ} (haT : a ≤ T) (b : ℝ)
    (h : ∀ y ∈ Icc c c', (coverStep (e.inward S).W a.toNNReal T y).im = 0 ∧ hgt (e.inward S).W T y a = b) : False := by
  have hA := N28_1Fin.inward_allGen he S
  refine N80_3Fin.Grw.cover_not_const he (s := S) T hc (radialCoverInv (e.inward S).W a.toNNReal ((b + (e.inward S).W a.toNNReal : ℝ) : ℂ)) fun y hy => ?_
  obtain ⟨h1, h2⟩ := h y hy
  rw [value_at hA haT h1]
  congr 2
  unfold hgt at h2; linarith

end IGBlueprint.Lib.N80_5FinLch
