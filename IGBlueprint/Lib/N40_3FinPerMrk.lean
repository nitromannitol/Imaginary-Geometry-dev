import IGBlueprint.Lib.N47_2FinSpn
import IGBlueprint.Lib.N28_2P10Hit
import IGBlueprint.Lib.N28_2P4Dir
import IGBlueprint.Lib.N27_3FinSeat

/-!
# Node 40.3: marks away from the tip keep their places

The gaps `P` (of the source) and `Z` (of another mark) follow the equation of the forces for the driver of the ray after the
time `a`. `unmerged`: if at a collision of the source the mark `Z` is away from the tip, it was so since the time `a`.
`loc_const`: on such an interval the point of the past at the mark does not change.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N40_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1 RadSew IGBlueprint.Lib.N23_1Fin
open IGBlueprint.Lib.N28_1Fin
open IGBlueprint.Lib.N47_2Fin (IsChar)

variable {W W' P Q Z : Angle}

theorem forceEq_const (h : ForceEq W P) {c : ℝ} (hW : ∀ t, W' t = W t + c) : ForceEq W' P :=
  ⟨h.cont, h.mem, h.coll, fun t => by rw [hW, hW]; linarith [h.eqn t]⟩

/-- Two ordered gaps come closer. -/
theorem gap_anti (hP : ForceEq W P) (hQ : ForceEq W Q) (hle : ∀ t, P t ≤ Q t) {s t : ℝ≥0} (hst : s ≤ t) :
    Q t - P t ≤ Q s - P s := by
  have h1 := intervalIntegral.integral_mono_ae_restrict (NNReal.coe_le_coe.2 hst)
    (hQ.integrable s.2 t.2) (hP.integrable s.2 t.2) (by
      filter_upwards [hP.ae_mem s.2 t.2, hQ.ae_mem s.2 t.2] with u h1 h2
      exact cot_half_le h1 h2 (hle _))
  have h2 := hP.integral s.coe_nonneg t.coe_nonneg
  have h3 := hQ.integral s.coe_nonneg t.coe_nonneg
  rw [Real.toNNReal_coe, Real.toNNReal_coe] at h2 h3
  linarith

theorem gap_sync (hP : ForceEq W P) (hQ : ForceEq W Q) (hle : ∀ t, P t ≤ Q t) {s t : ℝ≥0} (hst : s ≤ t) (h : P s = Q s) :
    P t = Q t := le_antisymm (hle t) (by linarith [gap_anti hP hQ hle hst])

theorem not_both (hP : ForceEq W P) (hQ : ForceEq W Q) (hle : ∀ t, P t ≤ Q t) {s : ℝ≥0} (hs : 0 < s) :
    ¬ (P s = 0 ∧ Q s = 2 * π) := by
  rintro ⟨h0, h1⟩
  have hs' : (0 : ℝ) < s := hs
  have : NeZero (volume.restrict (Icc (0 : ℝ) s)) := ⟨by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Icc, ENNReal.ofReal_eq_zero, not_le]; linarith⟩
  obtain ⟨u, hu, hu'⟩ := ((hP.ae_mem le_rfl hs'.le).and (ae_restrict_mem measurableSet_Icc)).exists
  have h2 := gap_anti hP hQ hle (show u.toNNReal ≤ s from Real.toNNReal_le_iff_le_coe.2 hu'.2)
  rw [h0, h1] at h2
  linarith [hu.1, (hQ.mem u.toNNReal).2]

/-- At a time with both gaps at the tip they are equal from then on. -/
theorem sync_tip (hP : ForceEq W P) (hZ : ForceEq W Z) (ho : (∀ t, P t ≤ Z t) ∨ ∀ t, Z t ≤ P t) {s t : ℝ≥0} (hs : 0 < s)
    (hst : s ≤ t) (h1 : P s = 0 ∨ P s = 2 * π) (h2 : Z s = 0 ∨ Z s = 2 * π) : P t = Z t := by
  have hπ := Real.pi_pos
  have h3 : P s = Z s := by
    rcases ho with ho | ho
    · have := not_both hP hZ ho hs
      have h4 := ho s
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] at h4 ⊢
      · exact absurd ⟨h1, h2⟩ this
      · linarith
    · have := not_both hZ hP ho hs
      have h4 := ho s
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] at h4 ⊢
      · linarith
      · exact absurd ⟨h2, h1⟩ this
  rcases ho with ho | ho
  · exact gap_sync hP hZ ho hst h3
  · exact (gap_sync hZ hP ho hst h3.symm).symm

variable {e : PlaneRay} {a : ℝ}

theorem mem_ends (h : ForceEq W Z) {r : ℝ≥0} (hr : Z r ∉ Ioo 0 (2 * π)) : Z r = 0 ∨ Z r = 2 * π := by
  have h1 := h.mem r
  by_contra! h2
  exact hr ⟨lt_of_le_of_ne h1.1 h2.1.symm, lt_of_le_of_ne h1.2 h2.2⟩

/-- **A mark which is away from the tip at a collision of the source was away from the tip before.** -/
theorem unmerged (h : GoodPlane e) (hZ : ForceEq (e.inward a).W Z)
    (ho : (∀ t, gapOf e a t ≤ Z t) ∨ ∀ t, Z t ≤ gapOf e a t) {t : ℝ≥0} (ht : e.X (a + t) = 0 ∨ e.X (a + t) = 2 * π)
    (hZt : Z t ∈ Ioo 0 (2 * π)) : ∀ r ∈ Ioc 0 t, Z r ∈ Ioo 0 (2 * π) := by
  intro r hr
  by_contra hcon
  have hP := inward_forceEq (h.passive a)
  have hz := mem_ends hZ hcon
  have hPt : gapOf e a t = 0 ∨ gapOf e a t = 2 * π := by
    unfold gapOf
    rcases ht with h1 | h1 <;> rw [h1]
    · exact Or.inr (sub_zero _)
    · exact Or.inl (sub_self _)
  suffices h1 : gapOf e a r = 0 ∨ gapOf e a r = 2 * π by
    rw [← sync_tip hP hZ ho hr.1 hr.2 h1 hz] at hZt
    rcases hPt with h2 | h2 <;> rw [h2] at hZt
    · exact hZt.1.ne rfl
    · exact hZt.2.ne rfl
  by_contra hPr
  have hPr' : gapOf e a r ∈ Ioo 0 (2 * π) := by
    by_contra h1; exact hPr (mem_ends hP h1)
  have hr0 : (0 : ℝ) < r := hr.1
  have hc : Continuous fun u : ℝ => gapOf e a u.toNNReal := hP.cont.comp continuous_real_toNNReal
  obtain ⟨δ, hδ, hn⟩ := Metric.eventually_nhds_iff.1 (hc.continuousAt.eventually_mem (x := (r : ℝ))
    (by rw [Real.toNNReal_coe]; exact isOpen_Ioo.mem_nhds hPr'))
  set m := max 0 ((r : ℝ) - δ) with hm
  have hmr : m < r := max_lt hr0 (by linarith)
  have : NeZero (volume.restrict (Ioo m (r : ℝ))) := ⟨by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero, not_le]; linarith⟩
  obtain ⟨u, hu, hu'⟩ := ((ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
    (hZ.ae_mem (le_max_left 0 ((r : ℝ) - δ)) hr0.le)).and (ae_restrict_mem measurableSet_Ioo)).exists
  have hu0 : 0 ≤ u := (le_max_left _ _).trans hu'.1.le
  obtain ⟨v, rfl⟩ : ∃ v : ℝ≥0, u = v := ⟨⟨u, hu0⟩, rfl⟩
  rw [Real.toNNReal_coe] at hu
  have hvr : v < r := NNReal.coe_lt_coe.1 hu'.2
  -- no collision near `r`
  have hnc : ∀ w ∈ Icc (a + v) (a + r), ¬ (e.X w = 0 ∨ e.X w = 2 * π) := fun w hw h1 => by
    have h2 := hn (y := w - a) (by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hw.1, hw.2, hu'.1, le_max_right 0 ((r : ℝ) - δ)])
    have h3 : gapOf e a (w - a).toNNReal = 2 * π - e.X w := by
      unfold gapOf; rw [Real.coe_toNNReal _ (by linarith [hw.1])]; congr 2; ring
    rw [h3] at h2
    rcases h1 with h1 | h1 <;> rw [h1] at h2
    · linarith [h2.2]
    · linarith [h2.1]
  have hinj : InjOn e.η (Icc (a + v) (a + r)) := by
    have key : ∀ x ∈ Icc (a + v) (a + r), ∀ y ∈ Icc (a + v) (a + r), x < y → e.η x ≠ e.η y := fun x _ y hy hxy he =>
      hnc y hy (collision_of_repeat h hxy he)
    intro x hx y hy he
    rcases lt_trichotomy x y with h1 | h1 | h1
    · exact (key x hx y hy h1 he).elim
    · exact h1
    · exact (key y hy x hx h1 he.symm).elim
  obtain ⟨k, hk⟩ := shift_inward e a v
  have hF : ForceEq (e.inward (a + v)).W (shiftW Z v) :=
    forceEq_const (N28_2P4.forceEq_shift hZ v) (c := -(2 * π * k)) fun s => by rw [hk]; ring
  have hd : (a + r - (a + v)).toNNReal = r - v := by
    rw [add_sub_add_left_eq_sub, ← NNReal.coe_sub hvr.le, Real.toNNReal_coe]
  have hlt : a + (v : ℝ) < a + r := by linarith [hu'.2]
  obtain ⟨s, hs, hsc⟩ := N28_2P10.contact_of_collision (inward_allGen h.gen (a + v)) hF (d := r - v)
    (tsub_pos_of_lt hvr) (hd ▸ inward_tip_injOn h.gen hlt hinj) (by simpa [shiftW] using hu)
    (by simp only [shiftW, add_tsub_cancel_of_le hvr.le]; exact hz)
  have h1 := trace_of_tip_circle h.gen hsc
  have hs0 := NNReal.coe_pos.2 hs.1
  have hs1 := NNReal.coe_le_coe.2 hs.2
  rw [NNReal.coe_sub hvr.le] at hs1
  exact hnc _ ⟨by linarith, by linarith⟩ (collision_of_trace h (by linarith) h1)

/-- A force away from the tip is a characteristic. -/
theorem isChar_force (hW : Continuous W) (hZ : ForceEq W Z) {T : ℝ≥0} (hin : ∀ r ≤ T, Z r ∈ Ioo 0 (2 * π)) :
    IsChar W 0 T fun u => W u.toNNReal + Z u.toNNReal := by
  intro u hu
  have hle : ∀ v ∈ Icc (0 : ℝ) T, v.toNNReal ≤ T := fun v hv => Real.toNNReal_le_iff_le_coe.2 hv.2
  have hm := hin _ (hle u hu)
  simp only [add_sub_cancel_left]
  refine ⟨?_, hm⟩
  have hc : ContinuousOn (fun v : ℝ => Real.cot (Z v.toNNReal / 2)) (Icc 0 T) := by
    intro v hv
    have h1 := hin _ (hle v hv)
    have hs : Real.sin (Z v.toNNReal / 2) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [h1.1]) (by linarith [h1.2])).ne'
    simp only [Real.cot_eq_cos_div_sin]
    have hz : Continuous fun v : ℝ => Z v.toNNReal / 2 := (hZ.cont.comp continuous_real_toNNReal).div_const 2
    exact ((Real.continuous_cos.comp hz).continuousAt.div (Real.continuous_sin.comp hz).continuousAt hs).continuousWithinAt
  have : Fact (u ∈ Icc (0 : ℝ) T) := ⟨hu⟩
  have h1 := intervalIntegral.integral_hasDerivWithinAt_right (a := 0) (b := u) (s := Icc 0 (T : ℝ)) (t := Icc 0 (T : ℝ))
    (f := fun v : ℝ => Real.cot (Z v.toNNReal / 2)) (hZ.integrable le_rfl hu.1)
    (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc u) (hc u hu)
  refine (h1.const_add (W 0 + Z 0)).congr (fun v hv => ?_) ?_
  · have h2 := hZ.integral le_rfl hv.1
    rw [Real.toNNReal_zero] at h2
    rw [h2]; ring
  · have h2 := hZ.integral le_rfl hu.1
    rw [Real.toNNReal_zero] at h2
    rw [h2]; ring

/-- **The point of the past at a mark away from the tip does not change.** -/
theorem loc_const (h : e.generated) (hZ : ForceEq (e.inward a).W Z) {r t : ℝ≥0} (hrt : r ≤ t)
    (hin : ∀ u ∈ Icc r t, Z u ∈ Ioo 0 (2 * π)) :
    e.inv (a + t) (pt (cis ((e.inward a).W t + Z t))) = e.inv (a + r) (pt (cis ((e.inward a).W r + Z r))) := by
  obtain ⟨k, hk⟩ := shift_inward e a r
  have hA := inward_allGen h (a + r)
  have hF : ForceEq (e.inward (a + r)).W (shiftW Z r) :=
    forceEq_const (N28_2P4.forceEq_shift hZ r) (c := -(2 * π * k)) fun s => by rw [hk]; ring
  have h1 := (isChar_force (T := t - r) hA.cont hF fun u hu => hin _ ⟨le_self_add, by
    calc r + u ≤ r + (t - r) := add_le_add_right hu r
      _ = t := add_tsub_cancel_of_le hrt⟩).inv_eq hA.cont (hA.gen0 _)
  simp only [Real.toNNReal_coe, Real.toNNReal_zero, shiftW, add_tsub_cancel_of_le hrt, add_zero] at h1
  have e1 : ∀ u : ℝ≥0, cis ((e.inward (a + r)).W u + Z (r + u)) = cis ((e.inward a).W (r + u) + Z (r + u)) := fun u => by
    have h2 := hk u
    simp only [shiftW] at h2
    rw [h2, show (e.inward (a + r)).W u + 2 * π * k + Z (r + u) = (e.inward (a + r)).W u + Z (r + u) + 2 * π * k by ring,
      cis_add_turn]
  have e2 := e1 (t - r)
  have e3 := e1 0
  rw [add_tsub_cancel_of_le hrt] at e2
  rw [add_zero] at e3
  rw [e2, e3] at h1
  have h3 := (step_at h (a + r) (t - r)).2.2 (cis ((e.inward a).W t + Z t))
    (sphere_subset_closedBall.trans (closure_ball (0 : ℂ) one_ne_zero).ge (cis_mem_circle _))
  rw [show a + (r : ℝ) + ((t - r : ℝ≥0) : ℝ) = a + t by rw [NNReal.coe_sub hrt]; ring] at h3
  rw [h3]
  exact congrArg (fun z => e.inv (a + r) (pt z)) h1

end IGBlueprint.Lib.N40_3Fin
