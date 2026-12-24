import IGBlueprint.Lib.N72_7FinCcbLin
import InteractingSLE.Spec.AuditFix.FrontierTopology
import InteractingSLE.Spec.Supplement.S9BOrder

/-!
# Node 72.7, `CcpBank`: near its start the left side goes to the wall

`Near`: a proper simple curve `γ` from `0`, a closed set `K` which contains it and does not meet its left side, and a map `G` of a half disc at `0`. `G` takes the negative line
between `0` and `c`, the points of `K` not below the line of the wall `A`, and the points off `K` not to the wall. Then `G` takes the left side of `γ` near `0` below the line
(`side_down`), so it takes `γ` near `0` to the wall (`on_wall`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal

namespace IGBlueprint.Lib.N72_7Fin.Ccb

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1
open InteractingSLE (leftSideOf)
open InteractingSLE.Supp9B

/-- The data near the start. -/
structure Near (γ : ℝ≥0 → ℂ) (K : Set ℂ) (G : ℂ → ℂ) (A : ℝ → ℂ) (c δ : ℝ) : Prop where
  wall : Lw A c
  proper : IsProperCurve γ
  start : γ 0 = 0
  sub : range γ ⊆ K
  im : ∀ z ∈ K, 0 ≤ z.im
  off : K ∩ leftSideOf (range γ) = ∅
  lim : ∀ x : ℝ, x < 0 → (x : ℂ) ∈ K → (x : ℂ) ∈ closure (K ∩ QuantumZipper.H)
  pos : ∀ S ⊆ range γ ∩ ((↑) : ℝ → ℂ) '' Ioi 0, IsPreconnected S → S.Subsingleton
  δ_pos : 0 < δ
  cont : ContinuousOn G (Metric.ball 0 δ ∩ {z | 0 ≤ z.im})
  zero : G 0 = c
  neg : ∀ x ∈ Ioo (-δ) 0, ∃ b ∈ Ioo 0 c, G (x : ℂ) = ((b : ℝ) : ℂ)
  inn : ∀ w ∈ Metric.ball (0 : ℂ) δ, 0 ≤ w.im → w ∈ K → G w ∉ downSet (lwl A c)
  out : ∀ w ∈ Metric.ball (0 : ℂ) δ, w ∉ K → (0 < w.im ∨ (w.im = 0 ∧ w.re < 0)) → G w ∉ range (lwl A c)

variable {γ : ℝ≥0 → ℂ} {K : Set ℂ} {G : ℂ → ℂ} {A : ℝ → ℂ} {c δ : ℝ} (h : Near γ K G A c δ)
include h

theorem Near.h0 : (γ 0).im = 0 := by rw [h.start]; rfl

/-- A point of the left side on the real line is negative. -/
theorem Near.left_neg {w : ℂ} (hw : w ∈ leftSide γ) (h0 : w.im ≤ 0) : w.re < 0 := by
  have hi := h.h0
  have hd := Set.disjoint_left.1 (disjoint_leftSide_rightSide h.proper hi) hw
  have hs := leftSide_subset_compl γ hw
  have h00 : (γ 0).re = 0 := by rw [h.start]; rfl
  by_contra! hc
  rcases hc.lt_or_eq with h1 | h1
  · rcases h0.lt_or_eq with h2 | h2
    · exact hd (lowerRight_subset_rightSide h.proper.2.2.1 hi ⟨by rw [h00]; exact h1, h2⟩)
    · have e : w = ((w.re : ℝ) : ℂ) := Complex.ext rfl (by simp [h2])
      -- a positive real point off the curve is on the right side
      obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 (isOpen_leftSide h.proper) w hw
      have h3 : (⟨w.re, -(r / 2)⟩ : ℂ) ∈ leftSide γ := hb (by
        rw [Metric.mem_ball, dist_eq_norm]
        have : (⟨w.re, -(r / 2)⟩ : ℂ) - w = ((-(r / 2) : ℝ) : ℂ) * Complex.I := Complex.ext (by simp) (by simp [h2])
        rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hr)]; linarith)
      exact Set.disjoint_left.1 (disjoint_leftSide_rightSide h.proper hi) h3
        (lowerRight_subset_rightSide h.proper.2.2.1 hi ⟨by rw [h00]; exact h1, show -(r / 2) < 0 by linarith⟩)
  · exact hs (Or.inr ⟨by rw [h00, ← h1], by rw [hi]; exact h0⟩)

/-- The closed set does not meet the left side. -/
theorem Near.left_off {w : ℂ} (hw : w ∈ leftSide γ) : w ∉ K := fun hK => by
  have key : ∀ v ∈ leftSide γ, v ∈ K → ¬ 0 < v.im := fun v hv hvK h1 =>
    (eq_empty_iff_forall_notMem.1 h.off) v ⟨hvK, InteractingSLE.Theorem14.SB.leftSide_inter_H_subset_leftSideOf h.proper h.start ⟨hv, h1⟩⟩
  have h1 : w.im = 0 := le_antisymm (not_lt.1 (key w hw hK)) (h.im w hK)
  have h2 := h.left_neg hw h1.le
  have e : w = ((w.re : ℝ) : ℂ) := Complex.ext rfl (by simp [h1])
  have h3 := h.lim w.re h2 (e ▸ hK)
  rw [← e] at h3
  obtain ⟨v, h4, h5⟩ := mem_closure_iff.1 h3 _ (isOpen_leftSide h.proper) hw
  exact key v h4 h5.1 h5.2

/-- **The left side goes below.** -/
theorem Near.side_down : ∃ δ' > 0, δ' ≤ δ ∧ ∀ w ∈ leftSide γ, ‖w‖ < δ' → 0 ≤ w.im → G w ∈ downSet (lwl A c) := by
  have W := h.wall
  obtain ⟨o1, o2, -, -, -⟩ := W.line.sides
  have hs0 : seedLine γ 0 = 0 := by have := seedLine_coe γ 0; rw [NNReal.coe_zero] at this; rw [this, h.start]
  obtain ⟨P, _, hP, -, hP1, -, hP2⟩ := exists_local_sides h.proper h.h0 0 (N := Metric.ball (0 : ℂ) δ) (by rw [hs0]; exact Metric.ball_mem_nhds _ h.δ_pos)
  rw [hs0] at hP2
  obtain ⟨r, hr, hr1⟩ := Metric.eventually_nhds_iff.1 hP2
  set good : ℂ → Prop := fun w => w.im < 0 ∨ G w ∈ downSet (lwl A c) with hgood
  have hreal : ∀ w ∈ P, w.im = 0 → G w ∈ downSet (lwl A c) := fun w hw h1 => by
    have h2 := h.left_neg (hP1 hw).1 h1.le
    have e : w = ((w.re : ℝ) : ℂ) := Complex.ext rfl (by simp [h1])
    have h3 : -δ < w.re := by
      have := mem_ball_zero_iff.1 (hP1 hw).2
      rw [e, Complex.norm_real, Real.norm_eq_abs] at this; exact (abs_lt.1 this).1
    obtain ⟨b, hb, e1⟩ := h.neg w.re ⟨h3, h2⟩
    have h4 := h.out w (hP1 hw).2 (h.left_off (hP1 hw).1) (Or.inr ⟨h1, h2⟩)
    rw [e, e1] at h4 ⊢
    exact W.real_down hb h4
  have hnear : ∀ w ∈ P, 0 ≤ w.im → ∀ U : Set ℂ, IsOpen U → G w ∈ U → ∀ᶠ v in 𝓝[P] w, 0 ≤ v.im → G v ∈ U := fun w hw hw0 U hU hG => by
    have h1 := (h.cont w ⟨(hP1 hw).2, hw0⟩).eventually_mem (hU.mem_nhds hG)
    rw [eventually_nhdsWithin_iff] at h1 ⊢
    filter_upwards [h1] with v hv hvP hv0 using hv ⟨(hP1 hvP).2, hv0⟩
  have hloc : ∀ w ∈ P, ∀ᶠ v in 𝓝[P] w, (good w ↔ good v) := fun w hw => by
    rcases lt_trichotomy w.im 0 with h1 | h1 | h1
    · filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_lt Complex.continuous_im continuous_const).mem_nhds h1)] with v hv
      exact iff_of_true (Or.inl h1) (Or.inl hv)
    · have h2 := hreal w hw h1
      filter_upwards [hnear w hw h1.ge _ o2 h2] with v hv
      refine iff_of_true (Or.inr h2) ?_
      by_cases h3 : 0 ≤ v.im
      exacts [Or.inr (hv h3), Or.inl (not_le.1 h3)]
    · have h2 := h.out w (hP1 hw).2 (h.left_off (hP1 hw).1) (Or.inl h1)
      have h4 : {b : ℂ | 0 < b.im} ∈ 𝓝[P] w := mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds h1)
      rcases W.up_or h2 with h3 | h3
      · filter_upwards [hnear w hw h1.le _ o1 h3, h4] with v hv hv0
        have a1 : G w ∉ downSet (lwl A c) := W.not_down (subset_closure h3)
        have a2 : G v ∉ downSet (lwl A c) := W.not_down (subset_closure (hv (le_of_lt hv0)))
        exact iff_of_false (fun h => h.elim (fun h => absurd h1 (not_lt.2 h.le)) a1) (fun h => h.elim (fun h => lt_asymm h hv0) a2)
      · filter_upwards [hnear w hw h1.le _ o2 h3, h4] with v hv hv0
        exact iff_of_true (Or.inr h3) (Or.inr (hv (le_of_lt hv0)))
  have h00 : (γ 0).re = 0 := by rw [h.start]; rfl
  set q : ℂ := ⟨-(r / 3), -(r / 3)⟩ with hq
  have hqP : q ∈ P := (hr1 (by
    rw [dist_zero_right]
    refine (Complex.norm_le_abs_re_add_abs_im q).trans_lt ?_
    show |-(r / 3)| + |-(r / 3)| < r
    rw [abs_neg, abs_of_pos (by positivity)]; linarith)).1 (lowerLeft_subset_leftSide h.proper.2.2.1 h.h0 ⟨by rw [h00]; show -(r / 3) < 0; linarith, show -(r / 3) < 0 by linarith⟩)
  refine ⟨min r δ, lt_min hr h.δ_pos, min_le_right _ _, fun w hw hwr hw0 => ?_⟩
  have hwP : w ∈ P := (hr1 (by rw [dist_zero_right]; exact hwr.trans_le (min_le_left _ _))).1 hw
  have h5 := hP.induction₂ (fun a b => (good a ↔ good b)) (fun a ha => (hloc a ha)) (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) hqP hwP
  exact (h5.1 (Or.inl (show -(r / 3) < 0 by linarith))).resolve_left (not_lt.2 hw0)

/-- **The curve goes to the wall.** -/
theorem Near.on_wall : ∃ δ' > 0, δ' ≤ δ ∧ ∀ a ∈ range γ, ‖a‖ < δ' → G a ∈ range (lwl A c) := by
  have W := h.wall
  obtain ⟨δ', hδ', hle, h1⟩ := h.side_down
  refine ⟨δ', hδ', hle, fun a ha har => ?_⟩
  have haK := h.sub ha
  have ha0 := h.im a haK
  have hab : a ∈ Metric.ball (0 : ℂ) δ := mem_ball_zero_iff.2 (har.trans_le hle)
  have hdn := h.inn a hab ha0 haK
  rcases InteractingSLE.AuditFix.Frontier.range_subset_closure_union_Iic h.proper h.pos ha with h2 | ⟨x, hx, e⟩
  · have h3 : a ∈ closure (leftSide γ ∩ {z | 0 ≤ z.im}) := by
      refine closure_minimal ?_ isClosed_closure h2
      rintro z ⟨hz, hzH⟩
      have h4 : z ∈ closure (leftSide γ) := seedRayClosure_subset_closure_leftSide h.proper h.h0 (Or.inl hz)
      refine mem_closure_iff.2 fun U hU hzU => ?_
      obtain ⟨v, hv, hv1⟩ := mem_closure_iff.1 h4 _ (hU.inter (isOpen_lt continuous_const Complex.continuous_im)) ⟨hzU, hzH⟩
      exact ⟨v, hv.1, hv1, show (0 : ℝ) ≤ v.im from le_of_lt hv.2⟩
    have h5 : G a ∈ closure (downSet (lwl A c)) := by
      have h6 : a ∈ closure ((leftSide γ ∩ {z | 0 ≤ z.im}) ∩ Metric.ball 0 δ') :=
        mem_closure_iff.2 fun U hU haU => by
          obtain ⟨v, hv, hv1⟩ := mem_closure_iff.1 h3 _ (hU.inter Metric.isOpen_ball) ⟨haU, mem_ball_zero_iff.2 har⟩
          exact ⟨v, hv.1, hv1, hv.2⟩
      refine ((h.cont a ⟨hab, ha0⟩).mono ?_).mem_closure h6 fun v hv => h1 v hv.1.1 (mem_ball_zero_iff.1 hv.2) hv.1.2
      exact fun v hv => ⟨Metric.ball_subset_ball hle hv.2, hv.1.2⟩
    by_contra h6
    exact (W.up_or h6).elim (W.not_up h5) hdn
  · subst e
    rcases (mem_Iic.1 hx).lt_or_eq with h2 | h2
    · have h3 : -δ < x := by
        have := mem_ball_zero_iff.1 hab
        rw [Complex.norm_real, Real.norm_eq_abs] at this; exact (abs_lt.1 this).1
      obtain ⟨b, hb, e1⟩ := h.neg x ⟨h3, h2⟩
      rw [e1] at hdn ⊢
      by_contra h4
      exact hdn (W.real_down hb h4)
    · rw [h2, Complex.ofReal_zero, h.zero, ← W.zero]
      exact W.wall_mem ⟨le_rfl, zero_le_one⟩

end IGBlueprint.Lib.N72_7Fin.Ccb
