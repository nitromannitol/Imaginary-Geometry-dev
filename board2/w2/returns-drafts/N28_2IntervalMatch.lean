import IGBlueprint.Lib.N28_2ClockMatch
import IGBlueprint.Lib.N28_2FreshInterval
import IGBlueprint.Lib.N17_2Chart

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N4_3Rep

/-- The affine clock on a closed directed interval. -/
def intervalTime (r t : ℝ) (x : unitInterval) : ℝ := r+(t-r)*x

theorem intervalTime_mem {r t : ℝ} (hrt : r ≤ t) (x : unitInterval) :
    intervalTime r t x ∈ Icc r t := by
  have hn := mul_nonneg (sub_nonneg.2 hrt) x.2.1
  have hle := mul_le_of_le_one_right (sub_nonneg.2 hrt) x.2.2
  dsimp [intervalTime]
  exact ⟨by linarith,by linarith⟩

theorem intervalTime_strictMono {r t : ℝ} (hrt : r < t) :
    StrictMono (intervalTime r t) := by
  intro x y hxy
  exact add_lt_add_left (mul_lt_mul_of_pos_left hxy (sub_pos.2 hrt)) _

theorem intervalTime_continuous (r t : ℝ) : Continuous (intervalTime r t) :=
  continuous_const.add (continuous_const.mul continuous_subtype_val)

/-- Raw curve obtained from the actual traversal on its time interval. -/
def intervalRaw (a : Passage) {r t : ℝ} (hrt : r ≤ t)
    (ha : ContinuousOn a.pos (Icc r t)) : RawCurve :=
  ⟨fun x => pt (a.pos (intervalTime r t x)),
    OnePoint.continuous_coe.comp (ha.comp_continuous (intervalTime_continuous r t)
      (intervalTime_mem hrt))⟩

theorem intervalRaw_piece (a : Passage) {r t : ℝ} (hrt : r ≤ t)
    (ha : ContinuousOn a.pos (Icc r t)) :
    a.piece r t = Curve.ofRaw (intervalRaw a hrt ha) :=
  N17_2Chart.ofFun_eq fun _ => rfl

/-- A directed equality with a fresh interval determines a continuous
monotone correspondence of the actual closed interval clocks. -/
theorem matching_interval_clock_of_piece {a b : Passage} {r t u v : ℝ}
    (hrt : r < t) (ha : ContinuousOn a.pos (Icc r t))
    (hf : b.freshInterval u v) (he : a.piece r t=b.piece u v) :
    ∃ R : unitInterval → unitInterval, Continuous R ∧ Monotone R ∧
      Function.Surjective R ∧ R 0 = 0 ∧ R 1 = 1 ∧
      (∀ x, b.pos (intervalTime u v (R x)) = a.pos (intervalTime r t x)) ∧
      ∀ J : Set unitInterval, InjOn (a.pos ∘ intervalTime r t) J → StrictMonoOn R J := by
  let p := intervalRaw a hrt.le ha
  let q := intervalRaw b hf.1.le (freshInterval_continuous hf)
  have hqi : Function.Injective q := by
    intro x y hxy
    apply (intervalTime_strictMono hf.1).injective
    exact freshInterval_injective hf (intervalTime_mem hf.1.le x) (intervalTime_mem hf.1.le y)
      (OnePoint.coe_injective hxy)
  have heq : Curve.ofRaw p = Curve.ofRaw q := by
    rw [← intervalRaw_piece,← intervalRaw_piece]
    exact he
  have hq : 0 < Curve.clock q 1 := by
    apply lt_of_le_of_ne (clock_nonneg q 1)
    intro h
    have hh : Curve.clock q 0 = Curve.clock q 1 := by rw [clock_zero,← h]
    have h01 := hqi (eq_of_clock_eq q (a := 0) (b := 1) (by simp) hh)
    exact zero_ne_one h01
  have hp : 0 < Curve.clock p 1 := by
    apply lt_of_le_of_ne (clock_nonneg p 1)
    intro h
    have hh : Curve.clock p 0 = Curve.clock p 1 := by rw [clock_zero,← h]
    have h01 := eq_of_clock_eq p (a := 0) (b := 1) (by simp) hh
    have hs := congrArg Curve.start heq
    have ht := congrArg Curve.finish heq
    rw [start_ofRaw,start_ofRaw] at hs
    rw [finish_ofRaw,finish_ofRaw] at ht
    exact zero_ne_one (hqi (hs.symm.trans (h01.trans ht)))
  obtain ⟨R,hRc,hRm,hRs,hR0,hR1,hR,hstrict⟩ := match_simple_raw hp hq hqi heq
  refine ⟨R,hRc,hRm,hRs,hR0,hR1,fun x => OnePoint.coe_injective (hR x),?_⟩
  intro J hJ
  apply hstrict J
  intro x hx y hy hxy
  exact hJ hx hy (OnePoint.coe_injective hxy)

/-- A directed agreement with a fresh interval determines a continuous
monotone correspondence of the actual closed interval clocks. -/
theorem matching_interval_clock {a b : Passage} {k r t u v : ℝ}
    (hrt : r < t) (ha : ContinuousOn a.pos (Icc r t))
    (hf : b.freshInterval u v) (he : a.agreesOn b k r t u v) :
    ∃ R : unitInterval → unitInterval, Continuous R ∧ Monotone R ∧
      Function.Surjective R ∧ R 0 = 0 ∧ R 1 = 1 ∧
      (∀ x, b.pos (intervalTime u v (R x)) = a.pos (intervalTime r t x)) ∧
      ∀ J : Set unitInterval, InjOn (a.pos ∘ intervalTime r t) J → StrictMonoOn R J := by
  exact matching_interval_clock_of_piece hrt ha hf he.1

end IGBlueprint.Lib.N28_2
