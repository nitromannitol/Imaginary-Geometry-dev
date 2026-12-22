import IGBlueprint.Lib.N26_2Hvalue
import IGBlueprint.Lib.N25_2Pin
import IGBlueprint.Lib.N25_5BankHarmonic
import IGBlueprint.Lib.N25_5BankProbe

/-! Pointwise values of a harmonic distribution under shifts and differences (Node 27.4, card 114). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem radial_value {U : Window} {M : HField} (hu : U ≤ hWin)
    (hm : HarmonicDist M (points U)) {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hb : closedBall z r ⊆ points U) :
    M (N25_5BankProbe.meanTest (V := hWin) z hr (hb.trans hu)) = hvalue M z := by
  obtain ⟨g, hg, hr'⟩ := hm
  rw [hr' _ ((N25_5BankProbe.tsupport_meanTest z hr _).trans hb),
    N26_2.hvalue_eq U.isOpen hu hg hr' (hb (mem_closedBall_self hr.le))]
  exact N25_5BankProbe.integral_meanTest (V := U) hg z hr hb

theorem shifted_value {U : Window} {M : HField} {c : ℝ} (hu : U ≤ hWin)
    (hm : HarmonicDist M (points U)) (hs : HarmonicDist (shift M c) (points U)) :
    EqOn (hvalue (shift M c)) (fun z => hvalue M z + c) (points U) := by
  intro z hz
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 U.isOpen z hz
  have hr : 0 < ε / 2 := half_pos hε
  have hb : closedBall z (ε / 2) ⊆ points U :=
    (closedBall_subset_ball (half_lt_self hε)).trans hball
  have h1 : mass (N25_5BankProbe.meanTest (V := hWin) z hr (hb.trans hu)) = 1 := by
    have h2 := N25_5BankProbe.integral_meanTest (V := hWin) (g := fun _ => (1 : ℝ))
      (InnerProductSpace.harmonicOnNhd_const 1) z hr (hb.trans hu)
    simp only [one_mul] at h2
    exact h2
  change hvalue (shift M c) z = hvalue M z + c
  rw [← radial_value hu hs hr hb, ← radial_value hu hm hr hb, N25_2Pin.shift_apply, h1, mul_one]

theorem difference_value {U V : Window} {M N : HField} (hu : U ≤ hWin) (hv : V ≤ U)
    (hm : HarmonicDist M (points V)) (hn : HarmonicDist N (points U)) :
    EqOn (hvalue (M - N)) (fun z => hvalue M z - hvalue N z) (points V) := by
  intro z hz
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 V.isOpen z hz
  have hr : 0 < ε / 2 := half_pos hε
  have hb : closedBall z (ε / 2) ⊆ points V :=
    (closedBall_subset_ball (half_lt_self hε)).trans hball
  have hd := N25_5BankHarmonic.harmonicDist_sub_of_le hv (hv.trans hu) hn hm
  change hvalue (M - N) z = hvalue M z - hvalue N z
  rw [← radial_value (hv.trans hu) hd hr hb, ← radial_value (hv.trans hu) hm hr hb,
    ← radial_value hu hn hr (hb.trans hv)]
  rfl

end IGBlueprint.Lib.N27_4
