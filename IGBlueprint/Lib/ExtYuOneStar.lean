import IGBlueprint.Lib.ExtYuOneMean
import IGBlueprint.Lib.ExtYuOneBump
import IGBlueprint.Lib.ExtYuShift

/-!
# The star reversal: side functionals, scaling, and the bump away from the start
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint.Lib.N7_2Fin
open IGBlueprint.Lib.N3_2 (starPath measurable_starPath Free)
open IGBlueprint.Lib.N5_3Fin (Good)
open IGBlueprint.Lib.N1_1 (cmap iso_mirror map_eq_cmap measurable_cmap)
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtYuOne

open IGBlueprint IGBlueprint.Lib

variable {c : Curve} {k a b : ℝ}

theorem star_eq (c : Curve) : starPath c = cmap iso_mirror (changeEnds c) := by
  rw [← map_eq_cmap iso_mirror]
  exact (N61_1.map_comp_curve N17_2Rev.continuous_exchange iso_mirror.continuous c.rev).symm

theorem star_free_miss (hc : Free c) {x : ℝ} (hx : 0 < x) : realPt x ∉ c.trace := fun h =>
  Set.disjoint_left.1 hc.2.2 (show x ∈ c.realTrace from h) (ray_pos hx)

theorem good_of_free (hc : Free c) : Good c := ⟨hc.1, hc.2.1⟩

/-- **The side derivative of the star reversal.** -/
theorem sideD_star (hc : Free c) {x : ℝ} (hx : 0 < x) : sideD (starPath c) x = sideD c x⁻¹ := by
  have hg := good_of_free hc
  have hi := inv_pos.2 hx
  have h1 := N6_5Fin.sideD_exchange hg hi.ne' (star_free_miss hc hi)
  rw [inv_inv] at h1
  have hm : realPt (-x) ∉ (changeEnds c).trace := by
    rw [N6_5Fin.mem_changeEnds (neg_ne_zero.2 hx.ne')]
    rw [inv_neg, neg_neg]; exact star_free_miss hc hi
  have h2 := N6_5Fin.sideD_mirror (N6_5Fin.good_changeEnds hg) (neg_ne_zero.2 hx.ne') hm
  rw [neg_neg, map_eq_cmap iso_mirror, ← star_eq, h1] at h2
  exact h2

open IGBlueprint.Lib.ExtZhan ExtYuRatio in
theorem Jv_star (hc : Free c) {x : ℝ} (hx : 0 < x) : Jv (starPath c) x = (Jv c x⁻¹)⁻¹ := by
  have hs := hc.star
  have hi := inv_pos.2 hx
  rw [Jv, Jv, ite_eq_left hc, ite_eq_left hs]
  obtain ⟨h1, h2⟩ := Jr_spec hc hc.spec hi
  refine Jr_eq hs hs.spec (inv_pos.2 h1) ?_
  have h3 := N3_2.conjugate_chart (s := .right) hc.spec hs.spec
    (N9_8.realPt_mem_closure_half (Jr (incident c 1) x⁻¹)⁻¹)
  have h4 : (incident (starPath c) 1).chart (realPt (Jr (incident c 1) x⁻¹)⁻¹) = realPt x := by
    rw [h3, Function.comp_apply, Function.comp_apply, N3_2.anti_real (inv_ne_zero h1.ne'), inv_inv,
      (phr_pos hc.spec h1).2.1, h2, N3_2.anti_real hi.ne', inv_inv]
  rw [phr, h4]; rfl

/-- The pairs seen from the other end. -/
def fl (l : List (ℝ × ℝ)) : List (ℝ × ℝ) := l.map fun q => (q.2⁻¹, q.1⁻¹)

theorem Prs.fl {l : List (ℝ × ℝ)} (h : Prs l) : Prs (fl l) := fun q hq => by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
  obtain ⟨h1, h2⟩ := h r hr
  exact ⟨inv_pos.2 (h1.trans h2), inv_strictAnti₀ h1 h2⟩

theorem rat_star (hc : Free c) {l : List (ℝ × ℝ)} (hl : Prs l) : rat l (starPath c) = rat (fl l) c := by
  unfold rat fl
  rw [List.map_map]
  refine congrArg List.prod (List.map_congr_left fun q hq => ?_)
  obtain ⟨h1, h2⟩ := hl q hq
  have h3 := h1.trans h2
  show sideRatio (starPath c) q.1 q.2 = sideRatio c q.2⁻¹ q.1⁻¹
  rw [ExtYuRatio.sideRatio_eq hc.star h1 h3, ExtYuRatio.sideRatio_eq hc (inv_pos.2 h3) (inv_pos.2 h1),
    Jv_star hc h1, Jv_star hc h3, inv_div_inv]

/-- **The side derivative of a dilated curve.** -/
theorem sideD_dil (hc : Free c) {r : ℝ} (hr : 0 < r) :
    sideD (c.map (dilation r⁻¹)) 1 = sideD c r := by
  have hg := good_of_free hc
  have hr' := inv_pos.2 hr
  obtain ⟨p, hp⟩ := N6_5Fin.exists_pocket hg (star_free_miss hc hr)
  have hg' := N5_3Fin.good_dil hg hr'
  have hn : realPt 1 ∉ (c.map (dilation r⁻¹)).trace := by
    rw [N7_1C.trace_map c (N17_2Rev.continuous_dilation hr')]
    rintro ⟨z, hz, he⟩
    have e : z = realPt r := by
      rw [← N5_3Fin.dil_dil hr.ne' z, he, N61_1.dilation_realPt, mul_one]
    exact star_free_miss hc hr (e ▸ hz)
  obtain ⟨q, hq⟩ := N6_5Fin.exists_pocket hg' hn
  have hp1 : N9_8.ispec c (Side.right.sign * r) p := by simpa [Side.sign] using hp
  have hq1 : N9_8.ispec (c.map (dilation r⁻¹)) (Side.right.sign * 1) q := by simpa [Side.sign] using hq
  obtain ⟨s1, h1⟩ := N5_3Fin.markChart_spec hg hr hp1
  obtain ⟨s2, h2⟩ := N5_3Fin.markChart_spec hg' one_pos hq1
  obtain ⟨d, hd, d1, d2⟩ := N6_5Fin.sideD_deriv hp
  obtain ⟨e, he, e1, e2⟩ := N6_5Fin.sideD_deriv hq
  have hq2 : N9_8.ispec (c.map (dilation r⁻¹)) Side.right.sign q := by simpa [Side.sign] using hq
  have h3 := (N3_2.wallChart_and_fit hq2).1
  have hch : EqOn p.chart (fun z => dilation r (q.chart z)) (closure half) := fun z hz => by
    show p.chart z = dilation r (q.chart z)
    rw [← h1 hz, ← h3 hz, N3_2.fill_at _ hz, N3_2.fill_at _ hz, N5_3Fin.markChart, dite_eq_left hr]
    rfl
  have hloc : p.atReal =ᶠ[𝓝 (Side.right.sign : ℝ)] fun u => r * q.atReal u := by
    have hO : IsOpen {u : ℝ | 0 < q.side.sign * u} :=
      isOpen_lt continuous_const (continuous_const.mul continuous_id)
    filter_upwards [hO.mem_nhds (show 0 < q.side.sign * Side.right.sign by
      rw [s2, N6_6.sign_mul_self]; exact one_pos)] with u hu
    obtain ⟨y, hy, hye⟩ := hq.1.2.2.2.2.2.1 ⟨realPt u, ⟨u, hu, rfl⟩, rfl⟩
    show (value (p.chart (realPt u))).re = r * (value (q.chart (realPt u))).re
    rw [hch (N9_8.realPt_mem_closure_half u)]
    show (value (dilation r (q.chart (realPt u)))).re = _
    rw [← hye, N61_1.dilation_realPt]
    show (((r * y : ℝ) : ℂ)).re = r * ((y : ℂ)).re
    simp
  rw [s1] at d1
  rw [s2] at e1
  have hde : d = r * e := d1.unique ((e1.const_mul r).congr_of_eventuallyEq hloc)
  rw [d2, e2, hde, abs_of_pos hr, abs_one]
  field_simp

end IGBlueprint.Lib.ExtYuOne
