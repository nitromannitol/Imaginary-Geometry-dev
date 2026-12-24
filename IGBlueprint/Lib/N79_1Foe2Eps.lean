import IGBlueprint.Lib.N79_1Fol

/-!
# Node 79.1, `EdgeStep`: the boundary flow with a clamped gap

`fld w ε r y`: the boundary field at the point `y`, with the gap `y - w r` clamped to `[ε, 2π - ε]`. `Sol w ε T x y`: `y` solves its equation from `x` on `[0, T]`.
Two solutions keep their order (`sol_le`), their distance decreases in time (`sol_contr`), and below a line `q` which keeps the distance `α` from the driver
the solutions increase when `ε` decreases (`sol_eps`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal Real

namespace IGBlueprint.Lib.N79_1Foe2

open IGBlueprint IGBlueprint.Lib.GapPath IGBlueprint.Lib.N79_1Fol

variable {w q y y' : ℝ → ℝ} {T x x' z ε ε' α : ℝ}

/-- The field with the gap clamped to `[ε, 2π - ε]`. -/
def fld (w : ℝ → ℝ) (ε r y : ℝ) : ℝ := Real.cot (clampE ε (y - w r) / 2)

theorem fld_eq_epsF (h0 : 0 < ε) (h1 : ε < π) (r y : ℝ) : epsF w w (fun r => w r + 2 * π) ε r y = fld w ε r y := by
  rw [epsF_def, fld]
  congr 2
  unfold clampE cl
  have hp := Real.pi_pos
  rcases le_total y (w r + 2 * π) with h2 | h2
  · rw [min_eq_left h2]
    rcases le_total (w r) y with h3 | h3
    · rw [max_eq_right h3]
    · rw [max_eq_left h3, sub_self, min_eq_left (by linarith), min_eq_left (by linarith), max_eq_left h0.le, max_eq_left (by linarith)]
  · rw [min_eq_right h2, max_eq_right (show w r ≤ w r + 2 * π by linarith), min_eq_right (show 2 * π - ε ≤ w r + 2 * π - w r by linarith),
      min_eq_right (show 2 * π - ε ≤ y - w r by linarith)]

theorem clamp_mem (h0 : 0 < ε) (h1 : ε < π) (g : ℝ) : clampE ε g ∈ Ioo 0 (2 * π) :=
  ⟨h0.trans_le (clampE_mem h1.le g).1, by linarith [(clampE_mem h1.le g).2]⟩

theorem fld_anti (h0 : 0 < ε) (h1 : ε < π) (r : ℝ) : Antitone (fld w ε r) := fun _ _ h =>
  antitoneOn_cot_half' (clamp_mem h0 h1 _) (clamp_mem h0 h1 _) (monotone_clampE ε (sub_le_sub_right h _))

theorem fld_cont (hw : Continuous w) (h0 : 0 < ε) (h1 : ε < π) (hy : Continuous y) : Continuous fun r => fld w ε r (y r) := by
  have h := (continuous_gDrift (a := 1) (m := 0) zero_le_one h0 h1).comp (hy.sub hw)
  refine h.congr fun r => ?_
  show gDrift 1 0 ε (y r - w r) = _
  unfold gDrift fld; ring

/-- In the band the field is the boundary field. -/
theorem fld_eq {r a : ℝ} (h : a - w r ∈ Icc ε (2 * π - ε)) : fld w ε r a = Real.cot ((a - w r) / 2) := by
  unfold fld; rw [clampE_of_mem h]

/-- The field increases when the clamp is relaxed, below the upper end. -/
theorem fld_eps (h0 : 0 < ε') (h1 : ε < π) (h : ε' ≤ ε) {r a : ℝ} (ha : a - w r ≤ 2 * π - ε) : fld w ε r a ≤ fld w ε' r a := by
  refine antitoneOn_cot_half' (clamp_mem h0 (h.trans_lt h1) _) (clamp_mem (h0.trans_le h) h1 _) ?_
  unfold clampE
  rw [min_eq_left ha, min_eq_left (by linarith)]
  exact max_le_max h le_rfl

/-- A solution of the clamped equation. -/
structure Sol (w : ℝ → ℝ) (ε T x : ℝ) (y : ℝ → ℝ) : Prop where
  cont : Continuous y
  eq : ∀ t ∈ Icc 0 T, y t = x + ∫ r in (0:ℝ)..t, fld w ε r (y r)

theorem exists_sol (hw : Continuous w) (hT : 0 ≤ T) (x : ℝ) (h0 : 0 < ε) (h1 : ε < π) : ∃ y, Sol w ε T x y := by
  obtain ⟨y, hc, he⟩ := exists_eps (p := w) (q := fun r => w r + 2 * π) hw hw (hw.add continuous_const) hT x h0 h1
  refine ⟨IccExtend hT (fun r : Icc 0 T => y r), (continuousOn_iff_continuous_domRestrict.1 hc).Icc_extend', fun t ht => ?_⟩
  have e : ∀ r ∈ Icc 0 T, IccExtend hT (fun r : Icc 0 T => y r) r = y r := fun r hr => IccExtend_of_mem hT _ hr
  rw [e t ht, he t ht]
  congr 1
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [uIcc_of_le ht.1] at hr
  show epsF _ _ _ ε r (y r) = fld w ε r _
  rw [e r ⟨hr.1, hr.2.trans ht.2⟩, fld_eq_epsF h0 h1]

namespace Sol

theorem int (hw : Continuous w) (h0 : 0 < ε) (h1 : ε < π) (h : Sol w ε T x y) (a b : ℝ) : IntervalIntegrable (fun r => fld w ε r (y r)) volume a b :=
  (fld_cont hw h0 h1 h.cont).intervalIntegrable a b

theorem zero (hT : 0 ≤ T) (h : Sol w ε T x y) : y 0 = x := by rw [h.eq 0 ⟨le_rfl, hT⟩]; simp

/-- The increment. -/
theorem incr (hw : Continuous w) (h0 : 0 < ε) (h1 : ε < π) (h : Sol w ε T x y) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    y t - y s = ∫ r in s..t, fld w ε r (y r) := by
  rw [h.eq t ⟨hs.trans hst, ht⟩, h.eq s ⟨hs, hst.trans ht⟩, ← intervalIntegral.integral_add_adjacent_intervals (h.int hw h0 h1 0 s) (h.int hw h0 h1 s t)]
  ring

end Sol

/-- Two solutions keep their order. -/
theorem sol_le (hw : Continuous w) (hT : 0 ≤ T) (h0 : 0 < ε) (h1 : ε < π) (h : Sol w ε T x y) (h' : Sol w ε T x' y') (hx : x ≤ x') :
    ∀ t ∈ Icc 0 T, y t ≤ y' t :=
  compare hT (h.int hw h0 h1 0 T) (h'.int hw h0 h1 0 T) h.eq h'.eq hx (Eventually.of_forall fun r _ hlt => fld_anti h0 h1 r hlt.le)

/-- Their distance does not increase. -/
theorem sol_contr (hw : Continuous w) (h0 : 0 < ε) (h1 : ε < π) (h : Sol w ε T x y) (h' : Sol w ε T x' y') (hx : x ≤ x')
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) : y' t - y t ≤ y' s - y s := by
  have e1 := h.incr hw h0 h1 hs hst ht
  have e2 := h'.incr hw h0 h1 hs hst ht
  have hle := sol_le hw (hs.trans (hst.trans ht)) h0 h1 h h' hx
  have h3 : ∫ r in s..t, fld w ε r (y' r) ≤ ∫ r in s..t, fld w ε r (y r) :=
    intervalIntegral.integral_mono_on hst (h'.int hw h0 h1 s t) (h.int hw h0 h1 s t) fun r hr => fld_anti h0 h1 r (hle r ⟨hs.trans hr.1, hr.2.trans ht⟩)
  linarith

/-- A line of the boundary flow from `z` which keeps the distance `α` from the driver. -/
structure Top (w q : ℝ → ℝ) (z T α : ℝ) : Prop where
  cw : Continuous w
  cq : Continuous q
  hT : 0 ≤ T
  pos : 0 < α
  lt : α < π
  band : ∀ t ∈ Icc 0 T, q t - w t ∈ Icc α (2 * π - α)
  eq : ∀ t ∈ Icc 0 T, q t = z + ∫ r in (0:ℝ)..t, Real.cot ((q r - w r) / 2)

/-- It solves every clamped equation with a small clamp. -/
theorem Top.sol (h : Top w q z T α) (h' : ε ≤ α) : Sol w ε T z q := by
  refine ⟨h.cq, fun t ht => ?_⟩
  rw [h.eq t ht]
  congr 1
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [uIcc_of_le ht.1] at hr
  have hb := h.band r ⟨hr.1, hr.2.trans ht.2⟩
  exact (fld_eq ⟨h'.trans hb.1, by linarith [hb.2]⟩).symm

theorem Top.le (h : Top w q z T α) (h0 : 0 < ε) (h' : ε ≤ α) (hy : Sol w ε T x y) (hx : x ≤ z) : ∀ t ∈ Icc 0 T, y t ≤ q t :=
  sol_le h.cw h.hT h0 (h'.trans_lt h.lt) hy (h.sol h') hx

/-- The solutions increase when the clamp is relaxed. -/
theorem sol_eps (h : Top w q z T α) (h0 : 0 < ε') (h1 : ε' ≤ ε) (h2 : ε ≤ α) (hy : Sol w ε T x y) (hy' : Sol w ε' T x y') (hx : x ≤ z) :
    ∀ t ∈ Icc 0 T, y t ≤ y' t := by
  have h3 := h2.trans_lt h.lt
  refine compare h.hT (hy.int h.cw (h0.trans_le h1) h3 0 T) (hy'.int h.cw h0 (h1.trans_lt h3) 0 T) hy.eq hy'.eq le_rfl (Eventually.of_forall fun r hr hlt => ?_)
  refine (fld_anti (h0.trans_le h1) h3 r hlt.le).trans (fld_eps h0 h3 h1 ?_)
  have := h.le h0 (h1.trans h2) hy' hx r hr
  linarith [(h.band r hr).2]

/-- The field is bounded below along the solutions. -/
theorem Top.low (h : Top w q z T α) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε, 0 < ε → ε ≤ α → ∀ r ∈ Icc 0 T, ∀ a ≤ q r, -C ≤ fld w ε r a := by
  refine ⟨|Real.cot ((2 * π - α) / 2)|, abs_nonneg _, fun ε h0 h' r hr a ha => ?_⟩
  have h3 := fld_anti (w := w) h0 (h'.trans_lt h.lt) r ha
  have hb := h.band r hr
  rw [fld_eq ⟨h'.trans hb.1, by linarith [hb.2]⟩] at h3
  have h4 := antitoneOn_cot_half' (show q r - w r ∈ Ioo 0 (2 * π) from ⟨by linarith [h.pos, hb.1], by linarith [h.pos, hb.2]⟩)
    (show 2 * π - α ∈ Ioo 0 (2 * π) from ⟨by linarith [h.lt, Real.pi_pos], by linarith [h.pos]⟩) hb.2
  dsimp only at h4
  linarith [neg_abs_le (Real.cot ((2 * π - α) / 2))]

end IGBlueprint.Lib.N79_1Foe2
