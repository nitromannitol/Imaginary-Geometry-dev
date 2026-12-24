import IGBlueprint.Lib.N79_1RulPstValGro
import IGBlueprint.Lib.N79_1RulLevAna
import IGBlueprint.Lib.N29_8FinValue
import IGBlueprint.Lib.N29_8FinSamp
import IGBlueprint.Lib.N8_2Heights
import IGBlueprint.Lib.N7_1Field

/-!
# `ValueStep`: the mean of the chord in the half-plane, and uniqueness

`chord X q w t W y` is `forceMean` at the point `Fi X t y`. `chord_mid`, `chord_out`: its limits at the real line. `chord_unique`: a harmonic function
with slow growth and these limits is this mean.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N79_1RulPstVal

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin IGBlueprint.Lib.N29_8Fin
open IGBlueprint.Lib.N79_1Rul.Gro (Slow slow_bdd slow_turn slow_congr)

variable {X : HalfPath} {t : ℝ≥0} {q W : ℝ} {w : Word}

theorem sgn_sq (e : Side) (x : ℝ) : e.sign * (e.sign * x) = x := N29_3M.sign_mul_sign_mul (sign_or e) x

/-- The boundary map keeps the order beyond the extent. -/
theorem Bv_lt (ha : X.valid) {e : Side} {x y : ℝ} (hx : X.extent e t < e.sign * x) (hy : X.extent e t < e.sign * y)
    (h : e.sign * x < e.sign * y) : e.sign * Bv X t x < e.sign * Bv X t y := by
  have hm := (N29_3M.tendsto_edge (hull ha t) (mapOut ha t) (sign_or e) (fun y hy => N29_4Fin.free ha (s := e) (t := t) hy)).1
  have h1 := hm hx hy h.le
  have hF : ∀ r, N29_3M.F (Gf X t) e.sign (e.sign * r) = e.sign * Bv X t r := fun r => by
    unfold N29_3M.F Bv; rw [sgn_sq]
  rw [hF, hF] at h1
  refine lt_of_le_of_ne h1 fun h2 => ?_
  have h3 : Bv X t x = Bv X t y := by have := congrArg (e.sign * ·) h2; simpa only [sgn_sq] using this
  have h4 := (Fi_Bv ha hx).symm.trans ((congrArg (fun v : ℝ => Fi X t v) h3).trans (Fi_Bv ha hy))
  rw [Complex.ofReal_injective h4] at h
  exact lt_irrefl _ h

theorem edge_le_Bv (ha : X.valid) {e : Side} {x : ℝ} (hx : X.extent e t < e.sign * x) : e.sign * X.edge e t ≤ e.sign * Bv X t x := by
  have h1 : Tendsto (fun r => e.sign * Bv X t (e.sign * r)) (𝓝[>] (X.extent e t)) (𝓝 (e.sign * X.edge e t)) := (tendsto_edge ha).const_mul _
  refine le_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsGT hx] with r hr
  exact (Bv_lt ha (x := e.sign * r) (by rw [sgn_sq]; exact hr.1) hx (by rw [sgn_sq]; exact hr.2)).le

theorem abs_side {e : Side} {c : ℝ} (hc : 0 ≤ e.sign * c) : |c| = e.sign * c := by
  rw [← abs_of_nonneg hc, abs_mul, abs_sign, one_mul]

theorem mark_eq (ha : X.valid) {e : Side} {c : ℝ} (hc : 0 ≤ e.sign * c) (h : X.extent e t < e.sign * c) : X.mark e c t = Bv X t c := by
  unfold HalfPath.mark
  rw [ite_eq_right (by rw [abs_side hc]; exact not_le.2 h), surv_eq ha h]

theorem edge_le_mark (ha : X.valid) {e : Side} {c : ℝ} (hc : 0 ≤ e.sign * c) : e.sign * X.edge e t ≤ e.sign * X.mark e c t := by
  by_cases h : X.extent e t < e.sign * c
  · rw [mark_eq ha hc h]; exact edge_le_Bv ha h
  · unfold HalfPath.mark
    rw [ite_eq_left (by rw [abs_side hc]; exact not_lt.1 h)]

/-- The marks and the point keep their order. -/
theorem mark_lt (ha : X.valid) {e : Side} {c x' : ℝ} (hc : 0 ≤ e.sign * c) (hx : X.extent e t < e.sign * x') (hne : c ≠ x') :
    e.sign * Bv X t x' < e.sign * X.mark e c t ↔ e.sign * x' < e.sign * c := by
  by_cases h : X.extent e t < e.sign * c
  · rw [mark_eq ha hc h]
    refine ⟨fun h1 => ?_, Bv_lt ha hx h⟩
    by_contra h2
    rcases lt_or_eq_of_le (not_lt.1 h2) with h3 | h3
    · exact lt_asymm h1 (Bv_lt ha h hx h3)
    · exact hne (by have := congrArg (e.sign * ·) h3; simpa only [sgn_sq] using this)
  · have h1 : X.mark e c t = X.edge e t := by
      unfold HalfPath.mark
      rw [ite_eq_left (by rw [abs_side hc]; exact not_lt.1 h)]
    rw [h1]
    exact iff_of_false (not_lt.2 (edge_le_Bv ha hx)) (not_lt.2 ((not_lt.1 h).trans hx.le))

/-- The mean of the chord in the chart. -/
def chord (X : HalfPath) (q : ℝ) (w : Word) (t : ℝ≥0) (W : ℝ) (y : ℂ) : ℝ := X.forceMean q w (bR q w) t W 0 (Fi X t y)

/-- The part of the mean of the chord without the turn. -/
def stepsW (X : HalfPath) (q : ℝ) (w : Word) (t : ℝ≥0) (W : ℝ) (y : ℂ) : ℝ :=
  bR q w - (Real.sqrt q)⁻¹ * (2 * (y - W).arg + (X.weightedArgs w .left t y + X.weightedArgs w .right t y))

theorem chord_eq (ha : X.valid) {y : ℂ} (hy : y ∈ H) : chord X q w t W y = stepsW X q w t W y - chi q * N29_8Fin.al X t y := by
  have hF := (Fi_conf ha t).2.mapsTo hy
  have hFe : Fi X t y ∈ X.exterior t := by rw [ext_eq ha]; exact hF
  unfold chord HalfPath.forceMean stepsW
  simp only [g_eq ha t hFe, Gf_Fi ha hy, argDeriv_eq ha t hFe]
  unfold N29_8Fin.al alc
  ring

/-- The marks at the time `t`. -/
def markSet (X : HalfPath) (w : Word) (t : ℝ≥0) : Set ℝ :=
  (range fun i : Fin w.left.length => X.mark .left (w.xL i) t) ∪ range fun i : Fin w.right.length => X.mark .right (w.xR i) t

theorem markSet_fin (X : HalfPath) (w : Word) (t : ℝ≥0) : (markSet X w t).Finite := (finite_range _).union (finite_range _)

/-- The height at a real point off the marks. -/
def bankW (X : HalfPath) (q : ℝ) (w : Word) (t : ℝ≥0) (W x : ℝ) : ℝ :=
  bR q w - (Real.sqrt q)⁻¹ * (2 * (if x < W then π else 0) + ((∑ i, w.ρL i * if x < X.mark .left (w.xL i) t then π else 0) +
    ∑ i, w.ρR i * if x < X.mark .right (w.xR i) t then π else 0))

theorem steps_lim {x : ℝ} (h1 : x ≠ W) (h2 : x ∉ markSet X w t) : Tendsto (stepsW X q w t W) (𝓝[H] (x : ℂ)) (𝓝 (bankW X q w t W x)) := by
  refine (((arg_lim h1).const_mul 2).add (Tendsto.add ?_ ?_)).const_mul _ |>.const_sub _
  · exact tendsto_finsetSum _ fun i _ => (arg_lim fun h => h2 (Or.inl ⟨i, h.symm⟩)).const_mul _
  · exact tendsto_finsetSum _ fun i _ => (arg_lim fun h => h2 (Or.inr ⟨i, h.symm⟩)).const_mul _

theorem bR_eq (q : ℝ) (w : Word) : bR q w = (Real.sqrt q)⁻¹ * π * (1 + ∑ i, w.ρR i) := by unfold bR; ring

/-- **The heights between the edges.** -/
theorem bank_mid (ha : X.valid) (hw : w.ordered) {x : ℝ} (hx : x ∈ Ioo (X.edge .left t) (X.edge .right t)) :
    bankW X q w t W x = if x < W then -lam q else lam q := by
  have hL : ∀ i, ¬ x < X.mark .left (w.xL i) t := fun i => by
    have h1 := edge_le_mark (t := t) ha (e := .left) (c := w.xL i) (by simp only [Side.sign]; linarith [hw.2.1 i])
    simp only [Side.sign] at h1
    exact not_lt.2 (by linarith [hx.1])
  have hR : ∀ i, x < X.mark .right (w.xR i) t := fun i => by
    have h1 := edge_le_mark (t := t) ha (e := .right) (c := w.xR i) (by simp only [Side.sign]; linarith [hw.2.2.2 i])
    simp only [Side.sign] at h1
    linarith [hx.2]
  unfold bankW
  simp only [hL, hR, ite_true, ite_false, mul_zero, Finset.sum_const_zero, zero_add]
  rw [← Finset.sum_mul, bR_eq, ← lam_eq]
  split_ifs <;> ring

/-- A mark meets the image of a point only at the mark. -/
theorem mark_ne (ha : X.valid) {e : Side} {c x' : ℝ} (hc : 0 ≤ e.sign * c) (hx : X.extent e t < e.sign * x') (hne : c ≠ x')
    (hxe : e.sign * X.edge e t < e.sign * Bv X t x') : X.mark e c t ≠ Bv X t x' := fun h => by
  by_cases h1 : X.extent e t < e.sign * c
  · rw [mark_eq ha hc h1] at h
    have h4 := (Fi_Bv ha h1).symm.trans ((congrArg (fun v : ℝ => Fi X t v) h).trans (Fi_Bv ha hx))
    exact hne (Complex.ofReal_injective h4)
  · have h2 : X.mark e c t = X.edge e t := by
      unfold HalfPath.mark
      rw [ite_eq_left (by rw [abs_side hc]; exact not_lt.1 h1)]
    rw [← h, h2] at hxe
    exact lt_irrefl _ hxe

/-- **The heights outside the edges** are the heights of the word at the image point. -/
theorem bank_out (ha : X.valid) (hw : w.ordered) (hWm : W ∈ Icc (X.edge .left t) (X.edge .right t)) {e : Side} {x x' : ℝ}
    (hx : X.extent e t < e.sign * x') (hxe : e.sign * X.edge e t < e.sign * x) (hB : Bv X t x' = x) (hm : x' ∉ w.marks) :
    bankW X q w t W x = w.heights q x' := by
  have h0 : 0 < e.sign * x' := (extent_nonneg ha e t).trans_lt hx
  have hL : ∀ i, 0 ≤ Side.left.sign * w.xL i := fun i => by simp only [Side.sign]; linarith [hw.2.1 i]
  have hR : ∀ i, 0 ≤ Side.right.sign * w.xR i := fun i => by simp only [Side.sign]; linarith [hw.2.2.2 i]
  have nL : ∀ i, w.xL i ≠ x' := fun i h => hm (h ▸ N14_1.mem_marks_left w i)
  have nR : ∀ i, w.xR i ≠ x' := fun i h => hm (h ▸ N14_1.mem_marks_right w i)
  have hlam := lam_eq q
  rw [N8_2Heights.heights_of_unmarked_cum hw q hm]
  unfold bankW
  cases e
  · simp only [Side.sign] at h0 hxe
    have hx0 : x' < 0 := by linarith
    have a1 : x < W := by linarith [hWm.1]
    have aR : ∀ i, x < X.mark .right (w.xR i) t := fun i => by
      have h1 := edge_le_mark (t := t) ha (hR i)
      simp only [Side.sign] at h1
      linarith [hWm.1, hWm.2]
    have aL : ∀ i, (x < X.mark .left (w.xL i) t ↔ |w.xL i| ≤ |x'|) := fun i => by
      have h1 := mark_lt ha (hL i) hx (nL i)
      have h2 := mark_ne ha (hL i) hx (nL i) (by rw [hB]; simp only [Side.sign]; linarith)
      rw [hB] at h1 h2
      simp only [Side.sign] at h1
      rw [abs_of_neg hx0, abs_of_nonpos (hw.2.1 i)]
      constructor
      · intro h
        by_contra h3
        linarith [h1.2 (by linarith)]
      · intro h
        by_contra h3
        have h4 : X.mark .left (w.xL i) t < x := lt_of_le_of_ne (not_lt.1 h3) h2
        linarith [h1.1 (by linarith)]
    have e1 : ∑ i, w.ρL i * (if x < X.mark .left (w.xL i) t then π else 0) = π * w.cum .left |x'| := by
      unfold Word.cum
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [if_congr (aL i) rfl rfl]
      show _ = π * if |w.xL i| ≤ |x'| then w.ρL i else 0
      split_ifs <;> ring
    rw [e1, ite_eq_left a1, ite_eq_left hx0, bR_eq, ← hlam]
    simp only [aR, ite_true]
    rw [← Finset.sum_mul]
    ring
  · simp only [Side.sign] at h0 hxe
    have hx0 : ¬ x' < 0 := by linarith
    have a1 : ¬ x < W := by linarith [hWm.2]
    have aL : ∀ i, ¬ x < X.mark .left (w.xL i) t := fun i => by
      have h1 := edge_le_mark (t := t) ha (hL i)
      simp only [Side.sign] at h1
      linarith [hWm.1, hWm.2]
    have aR : ∀ i, (x < X.mark .right (w.xR i) t ↔ ¬ |w.xR i| ≤ |x'|) := fun i => by
      have h1 := mark_lt ha (hR i) hx (nR i)
      rw [hB] at h1
      simp only [Side.sign] at h1
      rw [abs_of_nonneg (not_lt.1 hx0), abs_of_nonneg (hw.2.2.2 i), not_le]
      constructor
      · intro h
        linarith [h1.1 (by linarith)]
      · intro h
        linarith [h1.2 (by linarith)]
    have e1 : ∑ i, w.ρR i * (if x < X.mark .right (w.xR i) t then π else 0) = π * (∑ i, w.ρR i) - π * w.cum .right |x'| := by
      rw [show w.cum .right |x'| = ∑ i, if |w.xR i| ≤ |x'| then w.ρR i else 0 from rfl, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [if_congr (aR i) rfl rfl]
      split_ifs <;> ring
    rw [e1, ite_eq_right a1, ite_eq_right hx0, bR_eq, ← hlam]
    simp only [aL, ite_false, mul_zero, Finset.sum_const_zero]
    ring

/-! ### Uniqueness -/

/-- The turn of the hydrodynamic inverse is a slow function. -/
theorem al_slow (ha : X.valid) (t : ℝ≥0) : Slow (N29_8Fin.al X t) := by
  have h1 : Lift H (Fi X t) fun y => -N29_8Fin.al X t y := by
    refine ⟨((Complex.continuous_im.comp_continuousOn (alc_diff ha t).continuousOn)).neg, fun y hy => ?_⟩
    rw [← exp_alc ha hy]
    have h2 := N49_1Fin.argOf_exp (-alc X t y)
    rw [Complex.neg_im] at h2
    exact h2
  refine slow_congr ((slow_turn (Fi_conf ha t).1 (Fi_conf ha t).2.injOn h1).smul (-1)) fun y _ => ?_
  show N29_8Fin.al X t y = -1 * -N29_8Fin.al X t y
  ring

theorem steps_bdd (X : HalfPath) (q : ℝ) (w : Word) (t : ℝ≥0) (W : ℝ) : ∃ C : ℝ, ∀ y ∈ H, |stepsW X q w t W y| ≤ C := by
  have hs : ∀ e : Side, ∃ C : ℝ, ∀ y : ℂ, |X.weightedArgs w e t y| ≤ C := fun e => by
    refine ⟨∑ i : Fin (w.atSide e).length, |((w.atSide e).get i).2| * π, fun y => ?_⟩
    unfold HalfPath.weightedArgs
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi _) (abs_nonneg _)
  obtain ⟨A, hA⟩ := hs .left
  obtain ⟨B, hB⟩ := hs .right
  refine ⟨|bR q w| + |(Real.sqrt q)⁻¹| * (2 * π + (A + B)), fun y _ => ?_⟩
  unfold stepsW
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have h1 : |2 * (y - W).arg + (X.weightedArgs w .left t y + X.weightedArgs w .right t y)| ≤ 2 * π + (A + B) := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ((abs_add_le _ _).trans (add_le_add (hA y) (hB y))))
    rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi _) two_pos.le
  have := mul_le_mul_of_nonneg_left h1 (abs_nonneg (Real.sqrt q)⁻¹)
  linarith

theorem chord_harm (ha : X.valid) (q : ℝ) (w : Word) (t : ℝ≥0) (W : ℝ) : Harmonic H (chord X q w t W) := fun y hy => by
  refine N4_1.harmonicAt_comp (harmonic_mean ha _ _ _ _ _ _ ?_) ((Fi_conf ha t).1.analyticAt (QuantumZipper.isOpen_H.mem_nhds hy))
  rw [ext_eq ha]; exact (Fi_conf ha t).2.mapsTo hy

theorem chord_slow (ha : X.valid) (q : ℝ) (w : Word) (t : ℝ≥0) (W : ℝ) : Slow (chord X q w t W) := by
  obtain ⟨C, hC⟩ := steps_bdd X q w t W
  refine slow_congr ((slow_bdd hC).add ((al_slow ha t).smul (-chi q))) fun y hy => ?_
  show chord X q w t W y = stepsW X q w t W y + -chi q * N29_8Fin.al X t y
  rw [chord_eq ha hy]; ring

/-- **Uniqueness.** `u` is the mean of the chord if it is harmonic, grows slowly, has the heights of the path between the edges, and has the limits of the
mean of the word outside, up to finitely many points. -/
theorem chord_unique (ha : X.valid) (hw : w.ordered) (hWm : W ∈ Icc (X.edge .left t) (X.edge .right t)) {u : ℂ → ℝ} (hu : Harmonic H u)
    (hs : Slow u) (F : Finset ℝ)
    (hmid : ∀ x ∈ Ioo (X.edge .left t) (X.edge .right t), x ≠ W →
      Tendsto (fun y => u y + chi q * N29_8Fin.al X t y) (𝓝[H] (x : ℂ)) (𝓝 (if x < W then -lam q else lam q)))
    (hout : ∀ (e : Side) (x x' : ℝ), e.sign * X.edge e t < e.sign * x → Fi X t x = x' → x' ∉ F →
      Tendsto (fun y => u y - w.mean q (Fi X t y)) (𝓝[H] (x : ℂ)) (𝓝 0)) : EqOn u (chord X q w t W) H := by
  have hv : Harmonic H fun y => u y + -1 * chord X q w t W y := hu.add (InteractingSLE.Impl.harmonicOnNhd_const_mul _ (chord_harm ha q w t W))
  have hsv := hs.add ((chord_slow ha q w t W).smul (-1))
  set S : Set ℝ := {X.edge .left t, X.edge .right t, W} ∪ markSet X w t ∪ (fun x => Bv X t x) '' ((F : Set ℝ) ∪ w.marks) with hS
  have hSf : S.Finite := ((by simp : ({X.edge .left t, X.edge .right t, W} : Set ℝ).Finite).union (markSet_fin X w t)).union
    ((F.finite_toSet.union (N7_1H.finite_marks w)).image _)
  have h0 := N79_1Rul.zero_of_growth hv (fun r => (hsv r).1) (fun r => (hsv r).2) hSf fun x hx => ?_
  · intro y hy
    have h1 : u y + -1 * chord X q w t W y = 0 := h0 hy
    linarith
  simp only [hS, mem_union, mem_insert_iff, mem_singleton_iff, not_or] at hx
  obtain ⟨⟨⟨x1, x2, x3⟩, x4⟩, x5⟩ := hx
  have hst := steps_lim (q := q) (w := w) x3 x4
  have hch : ∀ᶠ y in 𝓝[H] (x : ℂ), chord X q w t W y = stepsW X q w t W y - chi q * N29_8Fin.al X t y := by
    filter_upwards [self_mem_nhdsWithin] with y hy using chord_eq ha hy
  by_cases hm : x ∈ Ioo (X.edge .left t) (X.edge .right t)
  · rw [bank_mid ha hw hm] at hst
    have h1 := (hmid x hm x3).sub hst
    rw [sub_self] at h1
    refine h1.congr' ?_
    filter_upwards [hch] with y hy
    rw [hy]; ring
  · obtain ⟨e, he⟩ : ∃ e : Side, e.sign * X.edge e t < e.sign * x := by
      rcases lt_or_gt_of_ne x1 with h | h
      · exact ⟨.left, by simp only [Side.sign]; linarith⟩
      · refine ⟨.right, ?_⟩
        have h2 : X.edge .right t < x := lt_of_le_of_ne (not_lt.1 fun h3 => hm ⟨h, h3⟩) (Ne.symm x2)
        simp only [Side.sign]; linarith
    obtain ⟨x', hx', hB⟩ := exists_Bv ha he
    have hF : Fi X t x = x' := by rw [← hB]; exact Fi_Bv ha hx'
    have k1 : x' ∉ F := fun h => x5 ⟨x', Or.inl h, hB⟩
    have k2 : x' ∉ w.marks := fun h => x5 ⟨x', Or.inr h, hB⟩
    rw [bank_out ha hw hWm hx' he hB k2] at hst
    have h1 := hout e x x' he hF k1
    have h2 : Tendsto (fun y => w.mean q (Fi X t y)) (𝓝[H] (x : ℂ)) (𝓝 (w.heights q x')) := by
      refine ((N7_1F.mean_spec q w).2.2 x' k2).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · rw [← hF]; exact Fi_lim ha t x
      · filter_upwards [self_mem_nhdsWithin] with y hy using ((Fi_conf ha t).2.mapsTo hy).1
    have h3 := ((h1.add h2).sub hst).add ((al_free ha he).const_mul (chi q))
    rw [zero_add, sub_self, mul_zero, add_zero] at h3
    refine h3.congr' ?_
    filter_upwards [hch] with y hy
    rw [hy]; ring

end IGBlueprint.Lib.N79_1RulPstVal
