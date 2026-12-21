import IGBlueprint.Lib.N8_2Up
import IGBlueprint.Lib.N8_2Cap
import IGBlueprint.Lib.N42_1ConnectorRead
import IGBlueprint.Lib.N7_1Heights

/-!
# Node 8.2, C2: the word launched at the far mark is protected (C1 board draft, not compiled)

IG.tex 3285-3291. At the last connector the original walk completes along the left ray, while the
changed walk (cursor word `farLeft w xf c`, N8_2Up) crosses to the far mark `xf` and launches there
with the word `v = (farLeft w xf c).atNewRoot k xf`. Its cumulatives can be read from the heights
(`N42_1ConnectorRead.atNewRoot_heights`, `heights_side`):

* `cum_right_far_old`: over the old region, `0 < z < |xf|`:
  `v.cum .right z = -2 - w.cum .left |z+xf|`;
* `cum_right_far_mid`: beyond the old root, `z > |xf|`: `v.cum .right z = w.cum .right (z+xf)`;
* `cum_left_far`: on the left, `v.cum .left z = (farLeft w xf c).cum .left (z - xf)` (all marks);
* `cum_eventually_eq`: cumulatives are right-continuous step functions, so every bound at
  unmarked points extends to all radii;
* `ready_of_cum`: an ordered word with both cumulatives at `0` above `-2` is ready;
* `protected_far`: if the original word has left cumulatives at most `-2 - avoid k` inside `|xf|`
  ("final total `-2-w`", 2.6 forcing the threshold), right cumulatives at least `avoid k`
  ("`t` along the middle", 7.3), and the far total lies in `(-2, B]` ("left weight `-2+w`"),
  then `v` is `N8_2Cap.Protected k B`, so 9.2 applies (`N8_2Cap.tendsto_meet_ball`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2FarCum

open IGBlueprint IGBlueprint.Lib InteractingSLE N8_2Up

theorem ordered_farLeft {w : Word} (hw : w.ordered) {x c : ℝ} (hx : ∀ p ∈ w.left, x ≤ p.1)
    (hx0 : x < 0) : (farLeft w x c).ordered := by
  obtain ⟨h1, h2, h3, h4⟩ := hw
  exact ⟨antitone_append (l := w.left) (a := (x, c)) h1 hx,
    nonpos_append (l := w.left) (a := (x, c)) h2 hx0.le, h3, h4⟩

theorem ordered_newRoot (u : Word) (k x : ℝ) : (u.atNewRoot k x).ordered := by
  unfold Word.atNewRoot
  exact N5_2.word_ordered _ _ _ _

theorem cum_right_farLeft (w : Word) (x c r : ℝ) :
    (farLeft w x c).cum .right r = w.cum .right r := by
  rw [cum_eq', cum_eq', atSide_right', atSide_right']
  rfl

theorem lam_ne_zero {k : ℝ} (hk : 0 < k) : lam k ≠ 0 :=
  (div_pos Real.pi_pos (Real.sqrt_pos.2 hk)).ne'

/-- **Over the old region** the far word reads `-2` minus the original left cumulative. -/
theorem cum_right_far_old {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) {xf c z : ℝ}
    (hxf : xf < 0) (hL : ∀ p ∈ w.left, xf ≤ p.1) (hz : 0 < z) (hzq : z + xf < 0)
    (hmv : z ∉ ((farLeft w xf c).atNewRoot k xf).marks) (hmw : z + xf ∉ (farLeft w xf c).marks) :
    ((farLeft w xf c).atNewRoot k xf).cum .right z = -2 - w.cum .left |z + xf| := by
  have hu : (farLeft w xf c).ordered := ordered_farLeft hw hL hxf
  have hv := ordered_newRoot (farLeft w xf c) k xf
  have e := N42_1ConnectorRead.atNewRoot_heights hk (farLeft w xf c) z xf hz.ne' hmw
  have hzr : z ∈ Side.right.ray := by
    show 0 < Side.sign .right * z
    simp only [Side.sign, one_mul]
    exact hz
  have hql : z + xf ∈ Side.left.ray := by
    show 0 < Side.sign .left * (z + xf)
    simp only [Side.sign]
    linarith
  rw [N42_1ConnectorRead.heights_side hv k hzr hmv,
    N42_1ConnectorRead.heights_side hu k hql hmw] at e
  have hr : |z + xf| < |xf| := by
    rw [abs_of_neg hzq, abs_of_neg hxf]
    linarith
  rw [cum_farLeft w xf c .left hr, abs_of_pos hz] at e
  simp only [Side.sign] at e
  have h0 : lam k * (((farLeft w xf c).atNewRoot k xf).cum .right z +
      w.cum .left |z + xf| + 2) = 0 := by
    linear_combination e
  have hn := (mul_eq_zero.1 h0).resolve_left (lam_ne_zero hk)
  linarith

/-- **Beyond the old root** the far word reads the original right cumulative. -/
theorem cum_right_far_mid {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) {xf c z : ℝ}
    (hxf : xf < 0) (hL : ∀ p ∈ w.left, xf ≤ p.1) (hzq : 0 < z + xf)
    (hmv : z ∉ ((farLeft w xf c).atNewRoot k xf).marks) (hmw : z + xf ∉ (farLeft w xf c).marks) :
    ((farLeft w xf c).atNewRoot k xf).cum .right z = w.cum .right (z + xf) := by
  have hz : 0 < z := by linarith
  have hu : (farLeft w xf c).ordered := ordered_farLeft hw hL hxf
  have hv := ordered_newRoot (farLeft w xf c) k xf
  have e := N42_1ConnectorRead.atNewRoot_heights hk (farLeft w xf c) z xf hz.ne' hmw
  have hzr : z ∈ Side.right.ray := by
    show 0 < Side.sign .right * z
    simp only [Side.sign, one_mul]
    exact hz
  have hqr : z + xf ∈ Side.right.ray := by
    show 0 < Side.sign .right * (z + xf)
    simp only [Side.sign, one_mul]
    exact hzq
  rw [N42_1ConnectorRead.heights_side hv k hzr hmv,
    N42_1ConnectorRead.heights_side hu k hqr hmw] at e
  rw [cum_right_farLeft, abs_of_pos hz, abs_of_pos hzq] at e
  simp only [Side.sign, one_mul] at e
  have h0 : lam k * (((farLeft w xf c).atNewRoot k xf).cum .right z - w.cum .right (z + xf)) =
      0 := by
    linear_combination e
  have hn := (mul_eq_zero.1 h0).resolve_left (lam_ne_zero hk)
  linarith

/-- **On the left** the far word reads the changed left cumulative beyond the far mark. -/
theorem cum_left_far {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) {xf c z : ℝ}
    (hxf : xf < 0) (hL : ∀ p ∈ w.left, xf ≤ p.1) (hz : 0 < z)
    (hmv : -z ∉ ((farLeft w xf c).atNewRoot k xf).marks) (hmw : -z + xf ∉ (farLeft w xf c).marks) :
    ((farLeft w xf c).atNewRoot k xf).cum .left z = (farLeft w xf c).cum .left (z - xf) := by
  have hu : (farLeft w xf c).ordered := ordered_farLeft hw hL hxf
  have hv := ordered_newRoot (farLeft w xf c) k xf
  have e := N42_1ConnectorRead.atNewRoot_heights hk (farLeft w xf c) (-z) xf
    (neg_ne_zero.2 hz.ne') hmw
  have hzl : -z ∈ Side.left.ray := by
    show 0 < Side.sign .left * (-z)
    simp only [Side.sign]
    linarith
  have hql : -z + xf ∈ Side.left.ray := by
    show 0 < Side.sign .left * (-z + xf)
    simp only [Side.sign]
    linarith
  rw [N42_1ConnectorRead.heights_side hv k hzl hmv,
    N42_1ConnectorRead.heights_side hu k hql hmw] at e
  have h1 : |-z| = z := by rw [abs_neg, abs_of_pos hz]
  have h2 : |-z + xf| = z - xf := by
    rw [abs_of_neg (by linarith : -z + xf < 0)]
    ring
  rw [h1, h2] at e
  simp only [Side.sign] at e
  have h0 : lam k * (((farLeft w xf c).atNewRoot k xf).cum .left z -
      (farLeft w xf c).cum .left (z - xf)) = 0 := by
    linear_combination -e
  have hn := (mul_eq_zero.1 h0).resolve_left (lam_ne_zero hk)
  linarith

/-- **Cumulatives are right-continuous step functions.** -/
theorem cum_eventually_eq (w : Word) (s : Side) (z : ℝ) :
    ∀ᶠ z' in 𝓝[>] z, w.cum s z' = w.cum s z := by
  have h : ∀ i : Fin (w.atSide s).length, ∀ᶠ z' in 𝓝[>] z,
      (if |((w.atSide s).get i).1| ≤ z' then ((w.atSide s).get i).2 else 0) =
        (if |((w.atSide s).get i).1| ≤ z then ((w.atSide s).get i).2 else 0) := by
    intro i
    by_cases hi : |((w.atSide s).get i).1| ≤ z
    · filter_upwards [self_mem_nhdsWithin] with z' hz'
      have hz'' : z < z' := hz'
      rw [if_pos hi, if_pos (hi.trans hz''.le)]
    · have hlt : z < |((w.atSide s).get i).1| := not_le.1 hi
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with z' hz'
      have hz'' : z' < |((w.atSide s).get i).1| := hz'
      rw [if_neg hi, if_neg (not_le.2 hz'')]
  filter_upwards [Filter.eventually_all.2 h] with z' hz'
  simp only [Word.cum]
  exact Finset.sum_congr rfl fun i _ => hz' i

/-- Points to the right of `z` eventually avoid a finite set. -/
theorem eventually_not_mem {S : Set ℝ} (hS : S.Finite) (z : ℝ) : ∀ᶠ z' in 𝓝[>] z, z' ∉ S := by
  have hfin : (S \ {z}).Finite := hS.subset Set.diff_subset
  have hc : (S \ {z})ᶜ ∈ 𝓝 z :=
    hfin.isClosed.compl_mem_nhds (fun h => h.2 (Set.mem_singleton z))
  filter_upwards [nhdsWithin_le_nhds hc, self_mem_nhdsWithin] with z' h1 h2
  intro hS'
  have hz : z < z' := h2
  exact h1 ⟨hS', hz.ne'⟩

/-- **Readiness from the cumulatives at the root.** -/
theorem ready_of_cum {w : Word} (hw : w.ordered) (hl : -2 < w.cum .left 0)
    (hr : -2 < w.cum .right 0) : w.ready := by
  refine ⟨hw, ?_⟩
  have key : ∀ l : Marks, (∑ i ∈ Finset.univ.filter (fun i : Fin l.length => (l.get i).1 = 0),
      (l.get i).2) = (l.map fun p => if |p.1| ≤ 0 then p.2 else 0).sum := by
    intro l
    rw [Finset.sum_filter]
    have e := N8_2Wall.sum_get l (fun p => if |p.1| ≤ 0 then p.2 else 0)
    rw [← e]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [abs_nonpos_iff]
  rintro (h | h)
  · have h' : (w.left.map fun p => if |p.1| ≤ 0 then p.2 else 0).sum ≤ -2 :=
      (key w.left).symm.trans_le h
    rw [cum_eq', atSide_left'] at hl
    linarith
  · have h' : (w.right.map fun p => if |p.1| ≤ 0 then p.2 else 0).sum ≤ -2 :=
      (key w.right).symm.trans_le h
    rw [cum_eq', atSide_right'] at hr
    linarith

/-- **The word launched at the far mark is protected (C2 input of 9.2).** Hypotheses on the
original cursor word `w` at the last connector: left cumulatives at most `-2 - avoid k` inside the
far mark, right cumulatives at least `avoid k`, and the changed left total in `(-2, B]`. -/
theorem protected_far {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) {xf c B : ℝ}
    (hxf : xf < 0) (hL : ∀ p ∈ w.left, xf ≤ p.1)
    (hold : ∀ r, 0 ≤ r → r < |xf| → w.cum .left r ≤ -2 - avoid k)
    (hmid : ∀ q, 0 ≤ q → avoid k ≤ w.cum .right q)
    (hfar : ∀ r, |xf| < r → -2 < (farLeft w xf c).cum .left r ∧ (farLeft w xf c).cum .left r ≤ B) :
    N8_2Cap.Protected k B ((farLeft w xf c).atNewRoot k xf) := by
  have hv : ((farLeft w xf c).atNewRoot k xf).ordered := ordered_newRoot (farLeft w xf c) k xf
  have hav : -2 < avoid k := by
    show -2 < k / 2 - 2
    linarith
  have hfv := N7_1H.finite_marks ((farLeft w xf c).atNewRoot k xf)
  have hfu := N7_1H.finite_marks (farLeft w xf c)
  have hfu' : ((fun y => y + xf) ⁻¹' (farLeft w xf c).marks).Finite :=
    hfu.preimage (add_left_injective xf).injOn
  have hfv' : ((fun y : ℝ => -y) ⁻¹' ((farLeft w xf c).atNewRoot k xf).marks).Finite :=
    hfv.preimage neg_injective.injOn
  have hfu'' : ((fun y => -y + xf) ⁻¹' (farLeft w xf c).marks).Finite :=
    hfu.preimage ((add_left_injective xf).comp neg_injective).injOn
  have hright : ∀ z, 0 ≤ z → avoid k ≤ ((farLeft w xf c).atNewRoot k xf).cum .right z := by
    intro z hz
    obtain ⟨z', h1, h2, h3, h4, h5⟩ :=
      ((cum_eventually_eq ((farLeft w xf c).atNewRoot k xf) .right z).and
      ((eventually_not_mem hfv z).and ((eventually_not_mem hfu' z).and
      ((eventually_not_mem (Set.finite_singleton (-xf)) z).and
      (eventually_mem_nhdsWithin : ∀ᶠ y in 𝓝[>] z, y ∈ Ioi z))))).exists
    have hz' : 0 < z' := lt_of_le_of_lt hz h5
    have hne : z' + xf ≠ 0 := fun h => h4 (Set.mem_singleton_iff.2 (by linarith))
    rw [← h1]
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · rw [cum_right_far_old hk hw hxf hL hz' hneg h2 h3]
      have hr : |z' + xf| < |xf| := by
        rw [abs_of_neg hneg, abs_of_neg hxf]
        linarith
      have := hold |z' + xf| (abs_nonneg _) hr
      linarith
    · rw [cum_right_far_mid hk hw hxf hL hpos h2 h3]
      exact hmid _ hpos.le
  have hleft : ∀ z, 0 ≤ z → -2 < ((farLeft w xf c).atNewRoot k xf).cum .left z ∧
      ((farLeft w xf c).atNewRoot k xf).cum .left z ≤ B := by
    intro z hz
    obtain ⟨z', h1, h2, h3, h5⟩ :=
      ((cum_eventually_eq ((farLeft w xf c).atNewRoot k xf) .left z).and
      ((eventually_not_mem hfv' z).and ((eventually_not_mem hfu'' z).and
      (eventually_mem_nhdsWithin : ∀ᶠ y in 𝓝[>] z, y ∈ Ioi z)))).exists
    have hz' : 0 < z' := lt_of_le_of_lt hz h5
    rw [← h1, cum_left_far hk hw hxf hL hz' h2 h3]
    have hr : |xf| < z' - xf := by
      rw [abs_of_neg hxf]
      linarith
    exact hfar _ hr
  exact ⟨ready_of_cum hv (hleft 0 le_rfl).1 (lt_of_lt_of_le hav (hright 0 le_rfl)),
    fun z hz => (hleft z hz).2, hright⟩

/-- With no left site on the open ray, an ordered word carries all its left weight at the root. -/
theorem cum_left_const {w : Word} (hw : w.ordered) (hE : w.sites .left ∩ Side.left.ray = ∅)
    {r : ℝ} (hr : 0 ≤ r) : w.cum .left r = w.cum .left 0 := by
  have h0 : ∀ p ∈ w.left, p.1 = 0 := by
    intro p hp
    obtain ⟨i, rfl⟩ := List.get_of_mem hp
    have hw' := hw
    obtain ⟨-, hnp, -, -⟩ := hw'
    have hle : (w.left.get i).1 ≤ 0 := hnp i
    by_contra hne
    have hlt : (w.left.get i).1 < 0 := lt_of_le_of_ne hle hne
    have hmem : (w.left.get i).1 ∈ w.sites .left ∩ Side.left.ray := by
      refine ⟨⟨(w.left.get i).2, ?_⟩, ?_⟩
      · rw [atSide_left']
        exact List.get_mem w.left i
      · show 0 < Side.left.sign * (w.left.get i).1
        simp only [Side.sign]
        linarith
    rw [hE] at hmem
    exact hmem
  rw [cum_eq', cum_eq', atSide_left']
  congr 1
  refine List.map_congr_left fun p hp => ?_
  rw [h0 p hp, abs_zero, if_pos hr, if_pos le_rfl]

/-- Beyond the far mark the changed left cumulative adds its weight. -/
theorem cum_farLeft_beyond (w : Word) {xf c r : ℝ} (hr : |xf| ≤ r) :
    (farLeft w xf c).cum .left r = w.cum .left r + c := by
  rw [cum_eq', cum_eq', atSide_left', atSide_left']
  show ((w.left ++ [(xf, c)]).map fun p => if |p.1| ≤ r then p.2 else 0).sum = _
  rw [List.map_append, List.sum_append]
  simp [hr]

/-- **The word launched at the far mark at the last connector is protected.** At the last
connector the original word has no left site on the open ray (it completes along the ray), so its
left weight sits at the root. If that weight is at most `-2 - avoid k` ("final total `-2-w`"), the
right cumulatives are at least `avoid k` ("`t` along the middle", 7.3) and the weight plus the far
weight lies in `(-2, B]` ("left weight `-2+w`"), the far word is `N8_2Cap.Protected k B`. -/
theorem protected_far_last {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) {xf c B : ℝ}
    (hxf : xf < 0) (hE : w.sites .left ∩ Side.left.ray = ∅)
    (hl0 : w.cum .left 0 ≤ -2 - avoid k) (hmid : ∀ q, 0 ≤ q → avoid k ≤ w.cum .right q)
    (hfar : -2 < w.cum .left 0 + c ∧ w.cum .left 0 + c ≤ B) :
    N8_2Cap.Protected k B ((farLeft w xf c).atNewRoot k xf) := by
  have hL : ∀ p ∈ w.left, xf ≤ p.1 := by
    intro p hp
    obtain ⟨i, rfl⟩ := List.get_of_mem hp
    by_contra hlt
    push_neg at hlt
    have hmem : (w.left.get i).1 ∈ w.sites .left ∩ Side.left.ray := by
      refine ⟨⟨(w.left.get i).2, ?_⟩, ?_⟩
      · rw [atSide_left']
        exact List.get_mem w.left i
      · show 0 < Side.left.sign * (w.left.get i).1
        simp only [Side.sign]
        linarith
    rw [hE] at hmem
    exact hmem
  refine protected_far hk hw hxf hL (fun r hr _ => ?_) hmid (fun r hr => ?_)
  · rw [cum_left_const hw hE hr]
    exact hl0
  · have hr0 : 0 ≤ r := le_trans (abs_nonneg xf) hr.le
    rw [cum_farLeft_beyond w hr.le, cum_left_const hw hE hr0]
    exact hfar

end IGBlueprint.Lib.N8_2FarCum
