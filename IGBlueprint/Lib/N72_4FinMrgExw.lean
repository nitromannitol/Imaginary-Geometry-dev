import IGBlueprint.Lib.N72_4FinMrgExt

/-!
# Node 72.4, the merging: the data of the chord world and of its pockets

* `cb k m h`: the height `-lam*(1+h)` beyond `-m`, then `-lam` up to the root, `lam` on the right.
* `pw_cum`: the word of the field of a left pocket, read from the base point `-(1+η)`, when the mark `-m` is seen at `-η`, has the cumulative weights of the fixed word
  `wor .left k c₀`; it does not depend on the pocket nor on `η`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N72_4Fin.Mg

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_2Fin
open IGBlueprint.Lib.N62_6Fin.Qk (fla wor atReal_ne)

/-- The constant height of the flat part. -/
def fh (k h : ℝ) : ℝ := -(lam k * (1 + h))

theorem fh_lt {k h : ℝ} (hk : 0 < k) (h1 : -2 < h) (h2 : h < 0) : |fh k h| < lam k := by
  have := N9_5Fin.lam_pos hk
  rw [abs_lt]; unfold fh; constructor <;> nlinarith

/-- The data of the chord world. -/
def cb (k m h : ℝ) : Steps := ⟨fun x => if x < -m then fh k h else if x < 0 then -lam k else lam k, {-m, 0}⟩

variable {k m h : ℝ}

theorem cb_far {y : ℝ} (hy : y < -m) : (cb k m h).value y = fh k h := ite_eq_left hy
theorem cb_mid {y : ℝ} (hy : -m ≤ y) (h0 : y < 0) : (cb k m h).value y = -lam k := (ite_eq_right (not_lt.2 hy)).trans (ite_eq_left h0)
theorem cb_pos {y : ℝ} (hy : -m ≤ y) (h0 : 0 ≤ y) : (cb k m h).value y = lam k := (ite_eq_right (not_lt.2 hy)).trans (ite_eq_right (not_lt.2 h0))

theorem cb_valid (hm : 0 ≤ m) : (cb k m h).valid := by
  intro y hy
  have hy' : y ≠ -m ∧ y ≠ 0 := by simpa [cb] using hy
  rcases hy'.1.lt_or_gt with h1 | h1
  · filter_upwards [Iio_mem_nhds h1] with z hz
    show (cb k m h).value z = (cb k m h).value y
    rw [cb_far hz, cb_far h1]
  · rcases hy'.2.lt_or_gt with h2 | h2
    · filter_upwards [Ioi_mem_nhds h1, Iio_mem_nhds h2] with z hz hz'
      show (cb k m h).value z = (cb k m h).value y
      rw [cb_mid (le_of_lt hz) hz', cb_mid h1.le h2]
    · filter_upwards [Ioi_mem_nhds h1, Ioi_mem_nhds h2] with z hz hz'
      show (cb k m h).value z = (cb k m h).value y
      rw [cb_pos (le_of_lt hz) (le_of_lt hz'), cb_pos h1.le h2.le]

theorem outL_l {f : ℝ → ℝ} {y a : ℝ} (h : ∀ᶠ z in 𝓝[<] y, f z = a) : outL f .left y = a := limL_eq h
theorem outL_r {f : ℝ → ℝ} {y a : ℝ} (h : ∀ᶠ z in 𝓝[>] y, f z = a) : outL f .right y = a := limR_eq h
theorem outL_near {f : ℝ → ℝ} {y a : ℝ} (s : Side) (h : ∀ᶠ z in 𝓝 y, f z = a) : outL f s y = a := by
  cases s
  · exact outL_l (nhdsWithin_le_nhds h)
  · exact outL_r (nhdsWithin_le_nhds h)

/-- The word of the chord world read from a root of the flat part is ready. -/
theorem cb_cum0 (hk : 0 < k) (hm : 0 ≤ m) {x : ℝ} (hx : x < -m) (s : Side) : s.sign * lam k * (1 + ((cb k m h).word k x 0).cum s 0) = fh k h := by
  rw [cum_out hk (cb_valid hm) x 0 s le_rfl, zero_mul, add_zero, mul_zero, zero_add]
  exact outL_near s (eventually_of_mem (Iio_mem_nhds hx) fun z hz => cb_far hz)

theorem cb_ready (hk : 0 < k) (hm : 0 ≤ m) (h1 : -2 < h) (h2 : h < 0) {x : ℝ} (hx : x < -m) : ((cb k m h).word k x 0).ready := by
  have hl := N9_5Fin.lam_pos hk
  refine ready_of_cum (N5_2.word_ordered _ _ _ _) fun s => ?_
  have h3 := cb_cum0 (h := h) hk hm hx s
  obtain ⟨h4, h5⟩ := abs_lt.1 (fh_lt hk h1 h2)
  cases s
  · have h3 : -1 * lam k * (1 + ((cb k m h).word k x 0).cum .left 0) = fh k h := h3
    by_contra h6; nlinarith [not_lt.1 h6]
  · have h3 : 1 * lam k * (1 + ((cb k m h).word k x 0).cum .right 0) = fh k h := h3
    by_contra h6; nlinarith [not_lt.1 h6]

/-! ### The data of a left pocket -/

variable {q : Pocket} {c : Curve}

theorem atReal_neg (hq : q.ofChord c) (hs : q.side = .left) {x : ℝ} (hx : x < 0) : q.atReal x < 0 := by
  have hx' : x ∈ q.side.ray := by rw [hs]; show 0 < (-1:ℝ) * x; linarith
  obtain ⟨y, hy, he⟩ := hq.2.2.2.2.2.1 (base_atReal hq hx')
  have h1 : y = q.atReal x := by exact_mod_cast OnePoint.coe_injective he
  rw [hs, h1] at hy
  have h2 : 0 < (-1:ℝ) * q.atReal x := hy
  linarith

theorem pv_neg (hk : 0 < k) (hm : 0 ≤ m) (hq : q.ofChord c) (hs : q.side = .left) {x : ℝ} (hx : x < 0) (hne : q.atReal x ≠ -m) :
    (pst hq ((cb k m h).word k 0 0) k).value x = (cb k m h).value (q.atReal x) := by
  have hx' : x ∈ q.side.ray := by rw [hs]; show 0 < (-1:ℝ) * x; linarith
  have h0 := (atReal_neg hq hs hx).ne
  refine (ite_eq_left hx').trans ?_
  rw [heights_value hk (cb_valid hm) 0 0 h0 (by simp [cb, hne, h0]), zero_mul, add_zero, add_zero]

theorem pv_pos (hq : q.ofChord c) (hs : q.side = .left) {w : Word} {x : ℝ} (hx : 0 ≤ x) : (pst hq w k).value x = -lam k := by
  have hx' : x ∉ q.side.ray := by rw [hs]; intro h; have h : 0 < (-1:ℝ) * x := h; linarith
  refine (ite_eq_right hx').trans ?_
  rw [hs]; show (-1:ℝ) * lam k = _; ring

theorem fla_neg {C x : ℝ} (hx : x < 0) : (fla .left C (lam k)).value x = C := ite_eq_left (show 0 < (-1:ℝ) * x by linarith)
theorem fla_pos {C x : ℝ} (hx : 0 ≤ x) : (fla .left C (lam k)).value x = -lam k :=
  (ite_eq_right (show ¬ 0 < (-1:ℝ) * x by linarith)).trans (show (-1:ℝ) * lam k = _ by ring)

theorem fla_valid (C : ℝ) : (fla .left C (lam k)).valid := by
  intro y hy
  have h0 : y ≠ 0 := by simpa [fla] using hy
  rcases h0.lt_or_gt with h1 | h1
  · filter_upwards [Iio_mem_nhds h1] with z hz
    show (fla .left C (lam k)).value z = (fla .left C (lam k)).value y
    rw [fla_neg hz, fla_neg h1]
  · filter_upwards [Ioi_mem_nhds h1] with z hz
    show (fla .left C (lam k)).value z = (fla .left C (lam k)).value y
    rw [fla_pos (le_of_lt hz), fla_pos h1.le]

/-- **The word of a left pocket, read near the exit, is the fixed word.** -/
theorem pw_cum (hk : 0 < k) (hm : 0 ≤ m) (hq : q.ofChord c) (hs : q.side = .left) {η : ℝ} (hη : 0 ≤ η) (h1 : ∀ x < -η, q.atReal x < -m)
    (h2 : ∀ x, -η < x → x < 0 → -m < q.atReal x) (s : Side) {r : ℝ} (hr : 0 ≤ r) :
    (pword hq ((cb k m h).word k 0 0) k (1 + η)).cum s r = (wor .left k (fh k h)).cum s r := by
  have hl := N9_5Fin.lam_pos hk
  have e1 := cum_out hk (pst_valid hq ((cb k m h).word k 0 0) k) (q.side.sign * (1 + η)) 0 s hr
  have e2 := cum_out hk (fla_valid (k := k) (fh k h)) (Side.left.sign * 1) 0 s hr
  have far : ∀ x < -η, (pst hq ((cb k m h).word k 0 0) k).value x = fh k h := fun x hx => by
    rw [pv_neg hk hm hq hs (by linarith) (h1 x hx).ne, cb_far (h1 x hx)]
  have mid : ∀ x > -η, (pst hq ((cb k m h).word k 0 0) k).value x = -lam k := fun x hx => by
    rcases lt_or_ge x 0 with h0 | h0
    · rw [pv_neg hk hm hq hs h0 (h2 x hx h0).ne', cb_mid (h2 x hx h0).le (atReal_neg hq hs h0)]
    · exact pv_pos hq hs h0
  have key : outL (pst hq ((cb k m h).word k 0 0) k).value s (s.sign * r + q.side.sign * (1 + η)) =
      outL (fla .left (fh k h) (lam k)).value s (s.sign * r + Side.left.sign * 1) := by
    rw [hs]
    show outL _ s (s.sign * r + (-1) * (1 + η)) = outL _ s (s.sign * r + (-1) * 1)
    set x := s.sign * r + (-1) * 1 with hx
    have hxe : s.sign * r + (-1) * (1 + η) = x - η := by rw [hx]; ring
    rw [hxe]
    rcases lt_trichotomy x 0 with h | h | h
    · rw [outL_near s (eventually_of_mem (Iio_mem_nhds (show x - η < -η by linarith)) fun z hz => far z hz),
        outL_near s (eventually_of_mem (Iio_mem_nhds h) fun z hz => fla_neg hz)]
    · rw [h, zero_sub]
      cases s
      · rw [outL_l (eventually_of_mem self_mem_nhdsWithin fun z hz => far z hz), outL_l (eventually_of_mem self_mem_nhdsWithin fun z hz => fla_neg hz)]
      · rw [outL_r (eventually_of_mem self_mem_nhdsWithin fun z hz => mid z hz), outL_r (eventually_of_mem self_mem_nhdsWithin fun z hz => fla_pos (le_of_lt hz))]
    · rw [outL_near s (eventually_of_mem (Ioi_mem_nhds (show -η < x - η by linarith)) fun z hz => mid z hz),
        outL_near s (eventually_of_mem (Ioi_mem_nhds h) fun z hz => fla_pos (le_of_lt hz))]
  have h3 : s.sign * lam k ≠ 0 := mul_ne_zero (by cases s <;> simp [Side.sign]) hl.ne'
  have h4 := mul_left_cancel₀ h3 (e1.trans ((congrArg (· + 0 * chi k) key).trans e2.symm))
  exact add_left_cancel h4

end IGBlueprint.Lib.N72_4Fin.Mg
