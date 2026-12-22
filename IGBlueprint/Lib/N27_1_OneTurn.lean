import IGBlueprint.Lib.N27_2Turn
import IGBlueprint.Lib.N29_1TurnConstant
import IGBlueprint.Lib.N27_1WallGap
import IGBlueprint.Lib.ArcTurn
import IGBlueprint.Lib.N27_1_OldTurn

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem OneTurn {a : Passage} {T l r : ℝ} {f : Flattening} (h : arcStrip a f T l r)
    {K : Set ℂ} {g : ℂ → ℂ} {e : Side} {J : Set ℝ} {p : ℝ → ℝ} {L : ℂ → ℂ → ℝ}
    (hl : PairLift K g L)
    (hj : ∀ x ∈ J, (x : ℂ) ∈ K)
    (hp : ∀ x ∈ J, p x ∈ Ioo l r ∧ a.pos (p x) = g x)
    (ho : ∀ x ∈ J, ∀ y ∈ J, p x < p y ↔ 0 < e.sign * (x-y)) (hc : ContinuousOn p J)
    (hv : Convex ℝ J) :
    ∃ n : ℤ, ∀ x ∈ J, ∀ y ∈ J, p x < p y →
      a.arg (p x) (p y) - (e.select 0 π + L x y) = n * fullTurn := by
  let D : Set (ℝ × ℝ) := {q | q.1 ∈ J ∧ q.2 ∈ J ∧ 0 < e.sign * (q.1 - q.2)}
  let d : ℝ × ℝ → ℝ := fun q => a.arg (p q.1) (p q.2) - (e.select 0 π + L q.1 q.2)
  have hint : ∀ q ∈ D, ∃ n : ℤ, d q = n * fullTurn := fun q hq =>
    OldTurn h hl hj hp ho hq.1 hq.2.1 hq.2.2
  have hDv : Convex ℝ D := by
    intro u hu w hw s t hs ht hst
    refine ⟨hv hu.1 hw.1 hs ht hst, hv hu.2.1 hw.2.1 hs ht hst, ?_⟩
    have h1 : e.sign * ((s • u + t • w).1 - (s • u + t • w).2)
        = s * (e.sign * (u.1 - u.2)) + t * (e.sign * (w.1 - w.2)) := by
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [h1]
    rcases hs.lt_or_eq with hs' | hs'
    · exact add_pos_of_pos_of_nonneg (mul_pos hs' hu.2.2) (mul_nonneg ht hw.2.2.le)
    · have : t = 1 := by linarith
      rw [← hs', this]
      simpa using hw.2.2
  have hd : ContinuousOn d D := by
    have c1 : ContinuousOn (fun q : ℝ × ℝ => (p q.1, p q.2)) D :=
      (hc.comp continuousOn_fst fun q hq => hq.1).prodMk
        (hc.comp continuousOn_snd fun q hq => hq.2.1)
    have m1 : MapsTo (fun q : ℝ × ℝ => (p q.1, p q.2)) D (secantDomain (Icc l r)) :=
      fun q hq => ⟨Ioo_subset_Icc_self (hp _ hq.1).1, Ioo_subset_Icc_self (hp _ hq.2.1).1,
        (ho _ hq.1 _ hq.2.1).2 hq.2.2⟩
    have c2 : Continuous fun q : ℝ × ℝ => ((q.1 : ℂ), (q.2 : ℂ)) := by fun_prop
    have m2 : MapsTo (fun q : ℝ × ℝ => ((q.1 : ℂ), (q.2 : ℂ))) D
        {z : ℂ × ℂ | z.1 ∈ K ∧ z.2 ∈ K ∧ z.1 ≠ z.2} := fun q hq =>
      ⟨hj _ hq.1, hj _ hq.2.1, fun e0 => by
        have h' : q.1 = q.2 := Complex.ofReal_injective e0
        have h3 := hq.2.2
        rw [h', sub_self, mul_zero] at h3
        exact lt_irrefl _ h3⟩
    exact (h.2.2.2.1.1.comp c1 m1).sub
      (continuousOn_const.add (hl.1.comp c2.continuousOn m2))
  by_cases hne : D.Nonempty
  · obtain ⟨q0, hq0⟩ := hne
    obtain ⟨n, hn⟩ := hint q0 hq0
    refine ⟨n, fun x hx y hy hxy => ?_⟩
    have hm : (x, y) ∈ D := ⟨hx, hy, (ho x hx y hy).1 hxy⟩
    exact (N29_1.connected_turn_constant hDv.isPreconnected hd hint hm hq0).trans hn
  · exact ⟨0, fun x hx y hy hxy => absurd ⟨(x, y), hx, hy, (ho x hx y hy).1 hxy⟩ hne⟩

end IGBlueprint.Lib.N27_1
