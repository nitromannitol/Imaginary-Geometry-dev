import IGBlueprint.Lib.StrongMarkovRestart
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N1_1Lift
import IGBlueprint.Lib.N7_3GeomBase
import IGBlueprint.Lib.N7_4CurveTools
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N27_5ExitCurve
import IGBlueprint.Lib.N42_1JoinGeometry
import IGBlueprint.Lib.N8_4FarPieces

/-!
# The part of a join after its first curve

A walk grows by joining a new segment to its past, and a piece of the walk is the part of
the new past after the old one.  These lemmas say that this part is the segment.
-/

set_option autoImplicit false
noncomputable section
open Set

namespace IGBlueprint.Lib.N10_7
open IGBlueprint

/-- A curve after a constant curve at its own start is the curve itself. -/
theorem after_const {c : Curve} {z : Sph} (hs : c.start = z) (hc : 0 < N1_1.Lc c) :
    c.after (Curve.const z) = c := by
  have h0 : c.part 0 0 = Curve.const z := by
    rw [N7_4.part_self_eq_const]; exact congrArg _ hs
  rw [← h0, StrongMarkov.after_part hc ⟨le_rfl, zero_le_one⟩, StrongMarkov.part_zero_one']

/-- The first segment of a walk: it follows the constant past at the origin. -/
theorem after_const_join {b : Curve} (hb : b.start = pt 0) (hc : 0 < N1_1.Lc b) :
    ((Curve.const (pt 0)).join b).after (Curve.const (pt 0)) = b := by
  rw [N7_3Geometry.const_join_eq hb, after_const hb hc]

/-- A later segment: the part of a matched join after its first curve is the second curve. -/
theorem after_join {a b : Curve} (hab : a.finish = b.start)
    (ha : ∃ x ∈ unitInterval, a.run x ≠ a.run 0) (hb : b.start ≠ b.finish)
    (hc : 0 < N1_1.Lc (a.join b)) : (a.join b).after a = b := by
  obtain ⟨θ, h0, h1, hpa, hpb⟩ := N1_1J.join_parts hab ha hb
  have h := StrongMarkov.after_part hc (τ := θ) ⟨h0.le, h1.le⟩
  rwa [hpa, hpb] at h

/-- If a matched join with a nonconstant second curve is simple, the second curve has
distinct ends. -/
theorem start_ne_finish_of_join_simple {a b : Curve} (hab : a.finish = b.start)
    (hs : (a.join b).Simple) (hb : ∃ y ∈ unitInterval, b.run y ≠ b.run 0) :
    b.start ≠ b.finish := by
  intro h
  obtain ⟨y, hy, hne⟩ := hb
  set F := N1_1J.joinF a b with hF
  have hFc : Continuous F := N1_1J.continuous_joinF hab
  have hmid : F (1 / 2) = b.start := by
    rw [hF]; unfold N1_1J.joinF; rw [if_pos le_rfl]
    rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num]; exact hab
  have hup : ∀ u : ℝ, 1 / 2 < u → F u = b.run (2 * u - 1) := fun u hu => by
    rw [hF]; unfold N1_1J.joinF; rw [if_neg (not_le.2 hu)]
  have hFy : F ((1 + y) / 2) ≠ F (1 / 2) := by
    rcases hy.1.lt_or_eq with h0 | h0
    · rw [hmid, hup _ (by linarith), show 2 * ((1 + y) / 2) - 1 = y by ring]
      exact hne
    · exact fun _ => hne (by rw [← h0])
  have hmI : (1 / 2 : ℝ) ∈ unitInterval := by constructor <;> norm_num
  have hyI : (1 + y) / 2 ∈ unitInterval := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hL : 0 < Curve.clock (N5_2.rawOf F) 1 :=
    N27_5.exit_clock_pos hFc.continuousOn hyI hmI hFy
  have hjoin : a.join b = Curve.ofFun F := N1_1J.join_eq a b
  have h1 : F 1 = F (1 / 2) := by
    rw [hmid, hup 1 (by norm_num), show (2 : ℝ) * 1 - 1 = 1 by norm_num]; exact h.symm
  have e1 := N5_2.run_Phi hFc.continuousOn hL ⟨1 / 2, hmI⟩
  have e2 := N5_2.run_Phi hFc.continuousOn hL 1
  rw [← hjoin] at e1 e2
  have hPhi : N4_3Rep.Phi (N5_2.rawOf F) ⟨1 / 2, hmI⟩ = N4_3Rep.Phi (N5_2.rawOf F) 1 := by
    refine Subtype.ext (hs (N4_3Rep.Phi _ _).2 (N4_3Rep.Phi _ _).2 ?_)
    rw [e1, e2]; exact h1.symm
  have hPy : N4_3Rep.Phi (N5_2.rawOf F) ⟨(1 + y) / 2, hyI⟩
      = N4_3Rep.Phi (N5_2.rawOf F) ⟨1 / 2, hmI⟩ := by
    refine le_antisymm ?_ (N4_3Rep.Phi_mono _ (show (1 / 2 : ℝ) ≤ (1 + y) / 2 by
      linarith [hy.1]))
    rw [hPhi]
    exact N4_3Rep.Phi_mono _ (show (1 + y) / 2 ≤ (1 : ℝ) by linarith [hy.2])
  have e3 := N5_2.run_Phi hFc.continuousOn hL ⟨(1 + y) / 2, hyI⟩
  rw [← hjoin, hPy, e1] at e3
  exact hFy e3.symm

/-- The part of a simple matched join after its first curve is the second curve.  The
first curve is either the constant past at the meeting point or itself simple. -/
theorem after_join_simple {a b : Curve} (hab : a.finish = b.start)
    (ha : a = Curve.const (pt 0) ∨ a.Simple)
    (hj : a.join b = Curve.const (pt 0) ∨ (a.join b).Simple) : (a.join b).after a = b := by
  have hconst : ∀ c : Curve, (¬ ∃ y ∈ unitInterval, c.run y ≠ c.run 0) →
      c = Curve.const c.start := by
    intro c hc
    push Not at hc
    conv_lhs => rw [← StrongMarkov.part_zero_one' c]
    unfold Curve.part Curve.const
    exact N5_2.ofFun_congr fun u hu => by
      rw [zero_add, sub_zero, one_mul]; exact hc u hu
  have hne : ∀ c : Curve, c.Simple → c.start ≠ c.finish := fun c hc h =>
    zero_ne_one (hc (show (0 : ℝ) ∈ unitInterval by simp)
      (show (1 : ℝ) ∈ unitInterval by simp) h)
  have hnc : a.join b = Curve.const (pt 0) → (∃ y ∈ unitInterval, b.run y ≠ b.run 0) → False := by
    rintro hj ⟨y, hy, hy'⟩
    have htr : b.trace ⊆ {pt 0} := by
      rw [← N7_3Base.curve_trace_const (pt 0), ← hj, N42_1JoinGeometry.trace_join hab]
      exact subset_union_right
    exact hy' ((htr ⟨y, hy, rfl⟩).trans
      (htr ⟨0, unitInterval.zero_mem, rfl⟩).symm)
  by_cases hb : ∃ y ∈ unitInterval, b.run y ≠ b.run 0
  swap
  · have hbc : b = Curve.const a.finish := by rw [hab]; exact hconst b hb
    have haj : a.join b = a := by rw [hbc]; exact N8_4.join_const_finish a
    rw [haj, hbc]
    rcases ha with ha | ha
    · have haz : a.finish = pt 0 := by
        rw [ha]; exact N7_4.curve_finish_const (pt 0)
      rw [haz, ha]
      have hpc : ∀ x y : ℝ, (Curve.const (pt 0)).part x y = Curve.const (pt 0) := fun x y => by
        unfold Curve.part
        conv_rhs => unfold Curve.const
        exact N5_2.ofFun_congr fun u _ => N7_3Base.curve_const_run (pt 0) _
      have hex : ∃ e, ∃ t ∈ unitInterval, (Curve.const (pt 0)).part 0 t = Curve.const (pt 0)
          ∧ (Curve.const (pt 0)).part t 1 = e :=
        ⟨_, 1, by simp, hpc 0 1, rfl⟩
      obtain ⟨t, _, _, h2⟩ := Classical.epsilon_spec hex
      show Classical.epsilon _ = _
      rw [← h2]; exact hpc t 1
    · have h := StrongMarkov.after_part (c := a) (N1_1.Lc_pos_of_ne (hne a ha))
        (τ := 1) ⟨zero_le_one, le_rfl⟩
      rw [StrongMarkov.part_zero_one', N7_4.part_self_eq_const] at h
      exact h
  have hbne : ∀ c : Curve, (∃ y ∈ unitInterval, c.run y ≠ c.run 0) → ¬ ∃ w, c = Curve.const w := by
    rintro c ⟨y, _, hy⟩ ⟨w, rfl⟩
    exact hy (by rw [N7_3Base.curve_const_run, N7_3Base.curve_const_run])
  rcases ha with ha | ha
  · have haz : b.start = pt 0 := by
      rw [← hab, ha]; exact N7_4.curve_finish_const (pt 0)
    have hbs : b.start ≠ b.finish := by
      rcases hj with hj | hj
      · exact (hnc hj hb).elim
      · exact start_ne_finish_of_join_simple hab hj hb
    have hjb : a.join b = b := by
      rw [ha]; exact N7_3Geometry.const_join_eq haz
    rw [hjb, ha]
    exact after_const haz (N1_1.Lc_pos_of_ne hbs)
  · have haj : ∃ x ∈ unitInterval, a.run x ≠ a.run 0 :=
      ⟨1, by simp, fun h => hne a ha h.symm⟩
    have hjs : (a.join b).Simple := by
      rcases hj with hj | hj
      · exact (hnc hj hb).elim
      · exact hj
    have hbs := start_ne_finish_of_join_simple hab hjs hb
    exact after_join hab haj hbs (N1_1.Lc_pos_of_ne (hne _ hjs))

end IGBlueprint.Lib.N10_7
