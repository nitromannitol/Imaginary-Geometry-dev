import IGBlueprint.Lib.N69_4FinStp
import IGBlueprint.Lib.N69_1FinArc
import IGBlueprint.Lib.N10_7FinVis

/-!
# Node 69.4: two simple curves, one after the other

`glue P T` follows `P` and then `T`. If both are simple and meet only in the common end, then `glue P T` is simple, its part up to this point is `P`, the rest is
`T`, its pieces after the point are the pieces of `T`, and the tests pending at a later point can be read first on `P` and then on `T` (`glue_pend`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N69_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N69_1Fin (arcF arcF_trace arcF_ends arcF_simple arcF_map arcF_congr arc_through arc_between pend_arc pendF_add pendF run_arcF)
open IGBlueprint.Lib.N60_4Fin (run_cont)

local notation "I" => unitInterval

/-- First `P`, then `T`. -/
def glF (P T : Curve) (t : ℝ) : Sph := if t ≤ 1 then P.run t else T.run (t - 1)

def glue (P T : Curve) : Curve := arcF (glF P T) 0 2

/-- `P` and `T` are simple and meet only in the end of `P`, which is the start of `T`. -/
structure Fit (P T : Curve) : Prop where
  sP : P.Simple
  sT : T.Simple
  e : P.finish = T.start
  meet : ∀ z ∈ P.trace, z ∈ T.trace → z = T.start

variable {P T : Curve} {Φ : SphereMap} {D : HitBook}

theorem glF_l {t : ℝ} (ht : t ≤ 1) : glF P T t = P.run t := ite_eq_left ht

theorem glF_r (e : P.finish = T.start) {t : ℝ} (ht : 1 ≤ t) : glF P T t = T.run (t - 1) := by
  rcases ht.eq_or_lt with h | h
  · subst h
    rw [glF_l le_rfl, sub_self]; exact e
  · exact ite_eq_right (not_le.2 h)

namespace Fit

variable (h : Fit P T)
include h

theorem cont : Continuous (glF P T) := by
  refine Continuous.if_le (run_cont P) ((run_cont T).comp (by fun_prop)) continuous_id continuous_const fun t ht => ?_
  subst ht
  show P.run 1 = T.run (1 - 1)
  rw [sub_self]; exact h.e

theorem inj : InjOn (glF P T) (Icc 0 2) := by
  have key : ∀ s ∈ Icc (0 : ℝ) 2, ∀ t ∈ Icc (0 : ℝ) 2, s ≤ 1 → 1 < t → glF P T s ≠ glF P T t := fun s hs t ht h1 h2 e => by
    have hs' : s ∈ I := ⟨hs.1, h1⟩
    have ht' : t - 1 ∈ I := ⟨by linarith, by linarith [ht.2]⟩
    rw [glF_l h1, glF_r h.e h2.le] at e
    have h3 := h.meet (P.run s) ⟨s, hs', rfl⟩ (e ▸ ⟨t - 1, ht', rfl⟩)
    rw [e] at h3
    have := h.sT ht' ⟨le_rfl, zero_le_one⟩ h3
    linarith
  intro s hs t ht e
  rcases le_or_gt s 1 with h1 | h1 <;> rcases le_or_gt t 1 with h2 | h2
  · rw [glF_l h1, glF_l h2] at e; exact h.sP ⟨hs.1, h1⟩ ⟨ht.1, h2⟩ e
  · exact absurd e (key s hs t ht h1 h2)
  · exact absurd e.symm (key t ht s hs h2 h1)
  · rw [glF_r h.e h1.le, glF_r h.e h2.le] at e
    have := h.sT ⟨by linarith, by linarith [hs.2]⟩ ⟨by linarith, by linarith [ht.2]⟩ e
    linarith

theorem simple : (glue P T).Simple := arcF_simple two_pos h.cont.continuousOn h.inj

theorem start : (glue P T).start = P.start :=
  (arcF_ends zero_le_two h.cont.continuousOn).1.trans (glF_l zero_le_one)

theorem finish : (glue P T).finish = T.finish := by
  refine (arcF_ends zero_le_two h.cont.continuousOn).2.trans ?_
  rw [glF_r h.e one_le_two]; norm_num; rfl

theorem trace : (glue P T).trace = P.trace ∪ T.trace := by
  refine (arcF_trace zero_le_two h.cont.continuousOn).trans ?_
  ext z; constructor
  · rintro ⟨t, ht, rfl⟩
    rcases le_total t 1 with h1 | h1
    · rw [glF_l h1]; exact Or.inl ⟨t, ⟨ht.1, h1⟩, rfl⟩
    · rw [glF_r h.e h1]; exact Or.inr ⟨t - 1, ⟨by linarith, by linarith [ht.2]⟩, rfl⟩
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact ⟨t, ⟨ht.1, ht.2.trans one_le_two⟩, glF_l ht.2⟩
    · refine ⟨t + 1, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      rw [glF_r h.e (by linarith [ht.1]), add_sub_cancel_right]

theorem arc_r {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : arcF (glF P T) (1 + a) (1 + b) = T.part a b := by
  have h1 : arcF (glF P T) (1 + a) (1 + b) = Curve.ofFun fun s => T.run (a + (b - a) * s) := by
    refine N5_2.ofFun_congr fun s hs => ?_
    show glF P T (1 + a + (1 + b - (1 + a)) * s) = _
    have h2 : 0 ≤ (b - a) * s := mul_nonneg (by linarith) hs.1
    rw [glF_r h.e (by nlinarith)]
    congr 1; ring
  exact h1

theorem through_r {b : ℝ} (hb : b ∈ I) : (glue P T).through {T.run b} = arcF (glF P T) 0 (1 + b) := by
  have e : glF P T (1 + b) = T.run b := by rw [glF_r h.e (by linarith [hb.1]), add_sub_cancel_left]
  have m : 1 + b ∈ Icc (0 : ℝ) 2 := ⟨by linarith [hb.1], by linarith [hb.2]⟩
  rw [← e]
  exact arc_through two_pos h.cont.continuousOn m fun t ht e => ht.2.ne (h.inj ⟨ht.1, ht.2.le.trans m.2⟩ m e)

theorem through_y : (glue P T).through {T.start} = P := by
  have h1 := h.through_r (b := 0) ⟨le_rfl, zero_le_one⟩
  rw [add_zero] at h1
  refine h1.trans ?_
  rw [arcF_congr zero_le_one fun t ht => glF_l ht.2, ← run_arcF]
  exact N1_1.part_zero_one P

theorem after_y : (glue P T).after P = T := by
  have h1 : (glue P T).after ((glue P T).through {T.start}) = _ := N14_1.after_through_simple h.simple _
  rw [h.through_y] at h1
  rw [h1]
  obtain ⟨κ, h0, h1', h2, h3⟩ := N69_1Fin.arc_clock two_pos h.cont.continuousOn
  have e : glF P T 1 = T.start := by rw [glF_r h.e le_rfl, sub_self]; rfl
  have m : (1 : ℝ) ∈ Icc (0 : ℝ) 2 := ⟨zero_le_one, one_le_two⟩
  have h4 := h3 1 m fun t ht e => ht.2.ne (h.inj ⟨ht.1, ht.2.le.trans m.2⟩ m e)
  rw [e] at h4
  show (arcF (glF P T) 0 2).part ((arcF (glF P T) 0 2).firstTime {T.start}) 1 = T
  have h6 := (h2 1 2 zero_le_one one_le_two le_rfl).2
  rw [h1'] at h6
  rw [h4, h6]
  have h5 := h.arc_r (a := 0) (b := 1) le_rfl zero_le_one
  rw [N1_1.part_zero_one] at h5
  convert h5 using 2 <;> norm_num

/-- The pieces after the common point. -/
theorem between_r {x z : Sph} (hp : T.precedes x z) : (glue P T).precedes x z ∧ (glue P T).between x z = T.between x z := by
  obtain ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, hab⟩ := hp
  rw [N15_1.firstTime_run h.sT ha, N15_1.firstTime_run h.sT hb] at hab
  have ea : glF P T (1 + a) = T.run a := by rw [glF_r h.e (by linarith [ha.1]), add_sub_cancel_left]
  have eb : glF P T (1 + b) = T.run b := by rw [glF_r h.e (by linarith [hb.1]), add_sub_cancel_left]
  have h1 := arc_between two_pos h.cont.continuousOn h.inj (p := 1 + a) (q := 1 + b) (by linarith [ha.1]) (by linarith) (by linarith [hb.2])
  rw [ea, eb, h.arc_r ha.1 hab] at h1
  refine ⟨h1.1, h1.2.trans ?_⟩
  unfold Curve.between
  rw [N15_1.firstTime_run h.sT ha, N15_1.firstTime_run h.sT hb]

/-- **The pending tests are read first on `P` and then on `T`.** -/
theorem glue_pend (hP : ContinuousOn Φ P.trace) (hT : ContinuousOn Φ T.trace) {z : Sph} (hz : z ∈ T.trace) (l : List (ℝ × HitName)) :
    pendingTests D l (((glue P T).through {z}).map Φ) = pendingTests D (pendingTests D l (P.map Φ)) ((T.through {z}).map Φ) := by
  obtain ⟨b, hb, rfl⟩ := hz
  have hc0 : ContinuousOn (Φ ∘ glF P T) (Icc 0 1) := by
    refine ContinuousOn.congr (f := Φ ∘ P.run) (hP.comp (run_cont P).continuousOn fun t ht => ⟨t, ht, rfl⟩) fun t ht => ?_
    show Φ (glF P T t) = _; rw [glF_l ht.2]; rfl
  have hc1 : ContinuousOn (Φ ∘ glF P T) (Icc 1 (1 + b)) := by
    refine ContinuousOn.congr (f := Φ ∘ fun t => T.run (t - 1)) (hT.comp ((run_cont T).comp (by fun_prop)).continuousOn fun t ht =>
      ⟨t - 1, ⟨by linarith [ht.1], by linarith [ht.2, hb.2]⟩, rfl⟩) fun t ht => ?_
    show Φ (glF P T t) = _; rw [glF_r h.e ht.1]; rfl
  have h1b : (1 : ℝ) ≤ 1 + b := by linarith [hb.1]
  have hc : ContinuousOn (Φ ∘ glF P T) (Icc 0 (1 + b)) := by
    rw [← Icc_union_Icc_eq_Icc zero_le_one h1b]; exact hc0.union_of_isClosed hc1 isClosed_Icc isClosed_Icc
  have e1 : P.map Φ = arcF (Φ ∘ glF P T) 0 1 := by
    rw [← arcF_map zero_le_one h.cont.continuousOn hc0]
    congr 1
    rw [arcF_congr zero_le_one fun t ht => glF_l ht.2, ← run_arcF]
    exact (N1_1.part_zero_one P).symm
  have e2 : (T.through {T.run b}).map Φ = arcF (Φ ∘ glF P T) 1 (1 + b) := by
    rw [← arcF_map h1b h.cont.continuousOn hc1]
    congr 1
    have h5 := h.arc_r (a := 0) (b := b) le_rfl hb.1
    rw [add_zero] at h5
    rw [h5]; unfold Curve.through
    rw [N15_1.firstTime_run h.sT hb]
  rw [h.through_r hb, arcF_map (by linarith) h.cont.continuousOn hc, e1, e2, pend_arc l (by linarith) hc, pend_arc _ zero_le_one hc0,
    pend_arc _ h1b hc1]
  exact pendF_add h1b l zero_le_one hc0

end Fit

end IGBlueprint.Lib.N69_4Fin
