import IGBlueprint.Lib.N14_1FinTrcTrbMap
import IGBlueprint.Lib.N14_1FinTrcBweDefs

/-!
# Node 14.1, the parts `TurnTopS` and `TurnBotS`: the words

`x` bounds the region of the side `s` (a left curve for `s = .right`, a right curve for `s = .left`). The word `W s w x` of the curve
on the side `s` has the marks of `w` on the side `s`, read in the chart `chr s x`. Its length, total force and bounds are those of
`w` (`W_len`, `W_total`, `W_cum_le`), its marks have the images `realPt p` for the marks `p` of `w` (`W_marks`), and its reading at
a point depends only on the image of the point (`W_same`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N14_1FinTrcTrb
open IGBlueprint IGBlueprint.Lib.N14_1FinTst IGBlueprint.Lib.N14_1FinTrc IGBlueprint.Lib.N14_1

attribute [-instance] curveTopology

variable {s : Side} {w : Word} {x z : Curve}

theorem opp_opp (s : Side) : s.opp.opp = s := by cases s <;> rfl

/-- The chart of the region between `x` and the ray of the side `s`. -/
def chr (s : Side) (x : Curve) : SphereMap := match s with
  | .right => betweenChart x (alongRay .right)
  | .left => betweenChart (alongRay .left) x

theorem cfg (hx : Cur s x) : Cfg s x (chr s x) := by
  cases s
  · exact cfg_left hx
  · exact cfg_right hx

/-- The word of the curve on the side `s` given `x`. -/
def W (s : Side) (w : Word) (x : Curve) : Word := sw s w (chr s x)

/-- The place of a mark in a chart. -/
def pS (s : Side) (f : SphereMap) (y : ℝ) : ℝ := if y = 0 then 0 else preMark f s (realPt y)

theorem W_side (s : Side) (w : Word) (x : Curve) : (W s w x).atSide s = (w.atSide s).map fun m => (pS s (chr s x) m.1, m.2) := by
  cases s <;> rfl

theorem W_opp (s : Side) (w : Word) (x : Curve) : (W s w x).atSide s.opp = [] := by cases s <;> rfl

theorem side_cases (s t : Side) : t = s ∨ t = s.opp := by cases s <;> cases t <;> simp [Side.opp]

theorem cum_abs_le (v : Word) (s : Side) (r : ℝ) : |v.cum s r| ≤ ((v.atSide s).map fun m => |m.2|).sum := by
  rw [cum_list']
  induction v.atSide s with
  | nil => simp
  | cons m l ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    split_ifs
    · exact le_rfl
    · simp

theorem total_eq (v : Word) (s : Side) : v.total s = ((v.atSide s).map Prod.snd).sum := by
  show ∑ i : Fin (v.atSide s).length, ((v.atSide s).get i).2 = _
  rw [← List.sum_ofFn]
  congr 1
  refine List.ext_getElem (by simp) fun n h1 h2 => by simp

/-- The bound of the words. -/
def bd (s : Side) (w : Word) : ℝ := ((w.atSide s).map fun m => |m.2|).sum + 1

theorem bd_pos (s : Side) (w : Word) : 0 < bd s w := by
  have : 0 ≤ ((w.atSide s).map fun m => |m.2|).sum :=
    List.sum_nonneg (by simp only [List.mem_map]; rintro _ ⟨m, -, rfl⟩; exact abs_nonneg _)
  unfold bd; linarith

theorem W_cum_le (s : Side) (w : Word) (x : Curve) (t : Side) (r : ℝ) : |(W s w x).cum t r| ≤ bd s w := by
  rcases side_cases s t with rfl | rfl
  · refine (cum_abs_le _ _ _).trans ?_
    rw [W_side, List.map_map]
    exact (le_add_of_nonneg_right zero_le_one)
  · rw [show (W s w x).cum s.opp r = 0 from sw_opp s w _ r, abs_zero]; exact (bd_pos s w).le

theorem W_len (s : Side) (w : Word) (x : Curve) (t : Side) : ((W s w x).atSide t).length ≤ (w.atSide s).length + 1 := by
  rcases side_cases s t with rfl | rfl
  · rw [W_side, List.length_map]; exact Nat.le_succ _
  · rw [W_opp]; exact Nat.zero_le _

theorem W_total (s : Side) (w : Word) (x : Curve) : (W s w x).total s = w.total s := by
  rw [total_eq, total_eq, W_side, List.map_map]; rfl

theorem total_gt (hw : w.legal) (s : Side) : -2 < w.total s := by rw [total_eq]; exact sum_side hw s

theorem W_legal (hw : w.legal) (hx : Cur s x) : (W s w x).legal ∧ (W s w x).cum s 0 = w.cum s 0 := by
  have hc := cfg hx
  obtain ⟨V, hV⟩ := hc.strip
  exact sw_spec hV hc.wall hw

theorem mark_sign (hw : w.legal) {p : ℝ × ℝ} (hp : p ∈ w.atSide s) (h0 : p.1 ≠ 0) : 0 < s.sign * p.1 := by
  cases s
  · have := lt_of_le_of_ne (left_nonpos hw.1 hp) h0
    show 0 < (-1 : ℝ) * p.1; linarith
  · have := lt_of_le_of_ne (right_nonneg hw.1 hp) (Ne.symm h0)
    show 0 < (1 : ℝ) * p.1; linarith

theorem W_marks (hw : w.legal) (hx : Cur s x) {m : ℝ × ℝ} (hm : m ∈ (W s w x).atSide s) :
    m.1 = 0 ∨ ∃ p ∈ w.atSide s, p.1 ≠ 0 ∧ chr s x (realPt m.1) = realPt p.1 := by
  have hc := cfg hx
  rw [W_side] at hm
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
  by_cases h0 : p.1 = 0
  · left; show pS s _ p.1 = 0; unfold pS; rw [ite_eq_left h0]
  · right
    refine ⟨p, hp, h0, ?_⟩
    have hm : realPt p.1 ∈ bank (chr s x) s := by
      rw [hc.wall]; exact ⟨p.1, mark_sign hw hp h0, rfl⟩
    obtain ⟨_, ⟨y, hy, rfl⟩, e⟩ := hm
    show chr s x (realPt (pS s (chr s x) p.1)) = _
    unfold pS
    rw [ite_eq_right h0]
    exact (Classical.epsilon_spec (p := fun y => y ∈ s.ray ∧ chr s x (realPt y) = realPt p.1) ⟨y, hy, e⟩).2

theorem W_read (hw : w.legal) (hx : Cur s x) {t : ℝ} (ht : t ∈ s.ray) : (W s w x).cum s |t| = w.cum s |phiL (chr s x) t| := by
  have hc := cfg hx
  obtain ⟨V, hV⟩ := hc.strip
  cases s
  · have h0 : 0 < -t := by have : 0 < (-1 : ℝ) * t := ht; linarith
    have := cum_rechart_left hV hc.wall hw.1 h0
    rw [neg_neg] at this
    rw [abs_of_neg (neg_pos.1 h0)]; exact this
  · have h0 : 0 < t := by have : 0 < (1 : ℝ) * t := ht; linarith
    rw [abs_of_pos h0]; exact cum_rechart_right hV hc.wall hw.1 h0

theorem W_same (hw : w.legal) (hx : Cur s x) (hz : Cur s z) {t t' : ℝ} (ht : t ∈ s.ray) (ht' : t' ∈ s.ray)
    (h : chr s x (realPt t) = chr s z (realPt t')) : (W s w x).cum s |t| = (W s w z).cum s |t'| := by
  rw [W_read hw hx ht, W_read hw hz ht']
  have : phiL (chr s x) t = phiL (chr s z) t' := congrArg (fun p => (value p).re) h
  rw [this]

/-- The levels of the marks are bounded. -/
theorem marks_level (l : Marks) : ∃ Λ : ℝ, ∀ p ∈ l, |Real.log p.1| ≤ Λ := by
  induction l with
  | nil => exact ⟨0, fun p hp => by simp at hp⟩
  | cons m l ih =>
    obtain ⟨Λ, h⟩ := ih
    refine ⟨max |Real.log m.1| Λ, fun p hp => ?_⟩
    rcases List.mem_cons.1 hp with rfl | hp
    · exact le_max_left _ _
    · exact (h p hp).trans (le_max_right _ _)

theorem level_real {p : ℝ} (hp : p ≠ 0) : realPt p ≠ pt 0 ∧ realPt p ≠ pole ∧ level (realPt p) = Real.log p := by
  refine ⟨fun h => hp ?_, OnePoint.coe_ne_infty _, ?_⟩
  · have h1 : (p : ℂ) = 0 := OnePoint.coe_injective h
    exact_mod_cast h1
  · show Real.log ‖(p : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_eq_abs, Real.log_abs]

end IGBlueprint.Lib.N14_1FinTrcTrb
