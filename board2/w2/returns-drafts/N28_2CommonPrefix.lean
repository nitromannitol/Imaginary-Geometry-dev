import IGBlueprint.Lib.N28_2IntervalMatch
import IGBlueprint.Lib.N4_6TailPrefix

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N4_3Rep

/-- A nonconstant initial piece has strictly positive normalized
clock, even if the full curve eventually returns to its first point. -/
theorem raw_clock_pos_of_point {p : RawCurve} {x : unitInterval} (hx : p x ≠ p 0) :
    0 < Curve.clock p 1 := by
  apply lt_of_le_of_ne (clock_nonneg p 1)
  intro h
  have hh : Curve.clock p x = Curve.clock p 0 := by
    have h1 := clock_mono p (show x ≤ 1 from x.2.2)
    have h0 := clock_nonneg p x
    rw [clock_zero]
    linarith
  exact hx (eq_of_clock_eq p (show (0 : unitInterval) ≤ x from x.2.1) hh.symm).symm

/-- Equal directed curves with nonconstant initial parts admit a common
nondegenerate prefix inside any two specified such initial parts. -/
theorem common_short_raw_prefix {p q : RawCurve} {x y : unitInterval}
    (hx : p x ≠ p 0) (hy : q y ≠ q 0) (he : Curve.ofRaw p = Curve.ofRaw q) :
    ∃ u v : unitInterval, 0 < u ∧ u < x ∧ 0 < v ∧ v < y ∧
      Curve.ofRaw (N6_1C.cut.curry (p,u)) = Curve.ofRaw (N6_1C.cut.curry (q,v)) := by
  have hp := raw_clock_pos_of_point hx
  have hq := raw_clock_pos_of_point hy
  have hxclock : 0 < Phi p x := by
    apply lt_of_le_of_ne (show (0 : unitInterval) ≤ Phi p x from (Phi p x).2.1)
    intro h
    apply hx
    exact eq_of_Phi_eq p hp (h.symm.trans (Phi_zero p hp).symm)
  have hyclock : 0 < Phi q y := by
    apply lt_of_le_of_ne (show (0 : unitInterval) ≤ Phi q y from (Phi q y).2.1)
    intro h
    apply hy
    exact eq_of_Phi_eq q hq (h.symm.trans (Phi_zero q hq).symm)
  let z : unitInterval := ⟨min (Phi p x : ℝ) (Phi q y : ℝ)/2,
    ⟨by positivity,by have h := min_le_left (Phi p x : ℝ) (Phi q y : ℝ); linarith [(Phi p x).2.2]⟩⟩
  have hz : 0 < z := by
    change 0 < min (Phi p x : ℝ) (Phi q y : ℝ)/2
    exact half_pos (lt_min hxclock hyclock)
  have hzx : z < Phi p x := by
    change min (Phi p x : ℝ) (Phi q y : ℝ)/2 < (Phi p x : ℝ)
    have hh := min_le_left (Phi p x : ℝ) (Phi q y : ℝ)
    linarith [show 0 < (Phi p x : ℝ) from hxclock]
  have hzy : z < Phi q y := by
    change min (Phi p x : ℝ) (Phi q y : ℝ)/2 < (Phi q y : ℝ)
    have hh := min_le_right (Phi p x : ℝ) (Phi q y : ℝ)
    linarith [show 0 < (Phi q y : ℝ) from hyclock]
  obtain ⟨u,hu⟩ := Phi_surj p hp z
  obtain ⟨v,hv⟩ := Phi_surj q hq z
  have hu0 : 0 < u := by
    by_contra hn
    have h : u = 0 := le_antisymm (le_of_not_gt hn) u.2.1
    rw [h,Phi_zero p hp] at hu
    exact hz.ne hu
  have hv0 : 0 < v := by
    by_contra hn
    have h : v = 0 := le_antisymm (le_of_not_gt hn) v.2.1
    rw [h,Phi_zero q hq] at hv
    exact hz.ne hv
  have hux : u < x := by
    by_contra hn
    have hh := Phi_mono p (le_of_not_gt hn)
    rw [hu] at hh
    exact hzx.not_ge hh
  have hvy : v < y := by
    by_contra hn
    have hh := Phi_mono q (le_of_not_gt hn)
    rw [hv] at hh
    exact hzy.not_ge hh
  exact ⟨u,v,hu0,hux,hv0,hvy,by
    rw [N4_6TailPrefix.raw_cut_eq_part hp,N4_6TailPrefix.raw_cut_eq_part hq,hu,hv,he]⟩

end IGBlueprint.Lib.N28_2
