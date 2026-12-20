import IGBlueprint.Lib.N3_2Decode
import IGBlueprint.Lib.N3_2Cancel

/-! Reflection in the unit semicircle and reversal of the clock. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ComplexConjugate
namespace IGBlueprint.Lib.N3_2
open IGBlueprint

theorem anti_pt {z : ℂ} (hz : z ≠ 0) : antiExchange (pt z) = pt (conj (z⁻¹)) := by
  rw [antiExchange,Function.comp_apply,N6_3.exchange_pt hz,N1_1.mirror_pt]
  change pt (-conj (-z⁻¹)) = _
  simp

theorem anti_real {x : ℝ} (hx : x ≠ 0) : antiExchange (realPt x) = realPt (x⁻¹) := by
  unfold realPt
  rw [anti_pt (Complex.ofReal_ne_zero.mpr hx)]
  simp

theorem anti_zero : antiExchange (pt 0) = pole := by
  rw [antiExchange,Function.comp_apply,N6_3.exchange_zero,N1_1.mirror_pole]

theorem anti_pole : antiExchange pole = pt 0 := by
  rw [antiExchange,Function.comp_apply,N6_3.exchange_pole,N1_1.mirror_pt]
  simp

theorem anti_invol : Function.Involutive antiExchange := by
  intro x
  induction x using OnePoint.rec with
  | infty =>
    change antiExchange (antiExchange pole) = pole
    rw [anti_pole,anti_zero]
  | coe z =>
    change antiExchange (antiExchange (pt z)) = pt z
    rcases eq_or_ne z 0 with rfl|hz
    · rw [anti_zero,anti_pole]
    rw [anti_pt hz,anti_pt (by simp [hz])]
    simp

theorem upper_ne_zero {z : ℂ} (hz : z ∈ H) : z ≠ 0 := by
  change 0 < z.im at hz
  rintro rfl
  simp at hz

theorem anti_upper {z : ℂ} (hz : z ∈ H) : conj (z⁻¹) ∈ H := by
  change 0 < (conj (z⁻¹)).im
  rw [Complex.conj_im,Complex.inv_im,neg_div,neg_neg]
  exact div_pos hz (Complex.normSq_pos.mpr (upper_ne_zero hz))

theorem anti_half : MapsTo antiExchange half half := by
  rintro _ ⟨z,hz,rfl⟩
  rw [anti_pt (upper_ne_zero hz)]
  exact N6_6.pt_mem_half (anti_upper hz)

theorem anti_ray {s : Side} {t : ℝ} (ht : t ∈ s.ray) : t ≠ 0 ∧ t⁻¹ ∈ s.ray := by
  cases s
  · have h : t < 0 := by simpa [Side.ray,Side.sign] using ht
    exact ⟨h.ne,by simpa [Side.ray,Side.sign] using inv_lt_zero.mpr h⟩
  · have h : 0 < t := by simpa [Side.ray,Side.sign] using ht
    exact ⟨h.ne',by simpa [Side.ray,Side.sign] using inv_pos.mpr h⟩

theorem iso_anti : N1_1.Iso antiExchange := by
  intro x y
  unfold antiExchange
  rw [Function.comp_apply,Function.comp_apply,N1_1.iso_mirror,N6_3.iso_exchange]

theorem star_raw (c : Curve) :
    starPath c = Curve.ofRaw (N1_1.rawMap iso_anti (N17_2Rev.revRaw c.rep)) := by
  rw [starPath,N1_1.map_eq_cmap iso_anti,N17_2Rev.rev_eq,N1_1.cmap_ofRaw]

theorem trace_star (c : Curve) : (starPath c).trace = antiExchange '' c.trace := by
  rw [star_raw,N19_2.trace_ofRaw,N7_1C.trace_eq_range]
  ext z
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨_,mem_range_self (unitInterval.symm u),rfl⟩
  · rintro ⟨_,⟨u,rfl⟩,rfl⟩
    exact ⟨unitInterval.symm u,by simp [N17_2Rev.revRaw_apply]⟩

theorem star_trace_iff {c : Curve} {z : Sph} : antiExchange z ∈ (starPath c).trace ↔ z ∈ c.trace := by
  rw [trace_star]
  constructor
  · rintro ⟨x,hx,e⟩
    exact anti_invol.injective e ▸ hx
  · exact fun h => ⟨z,h,rfl⟩

theorem star_simple {c : Curve} (hc : c.Simple) : (starPath c).Simple := by
  rw [star_raw]
  apply N4_5B.simple_ofRaw
  intro a b he
  have e : unitInterval.symm a = unitInterval.symm b :=
    N7_1C.injective_rep hc (anti_invol.injective he)
  simpa using congrArg unitInterval.symm e

theorem star_half {c : Curve} (hc : halfChord c) : halfChord (starPath c) := by
  refine ⟨?_,?_,?_⟩
  · rw [star_raw,N4_3Rep.start_ofRaw,N1_1.rawMap_apply,N17_2Rev.revRaw_apply,
      unitInterval.symm_zero,N7_1C.rep_one]
    change antiExchange c.finish = _
    rw [hc.2.1,anti_pole]
  · rw [star_raw,N4_3Rep.finish_ofRaw,N1_1.rawMap_apply,N17_2Rev.revRaw_apply,
      unitInterval.symm_one,N7_1C.rep_zero]
    change antiExchange c.start = _
    rw [hc.1,anti_zero]
  · rw [trace_star]
    exact (mapsTo_antiExchange.mono_left hc.2.2).image_subset

theorem Free.star {c : Curve} (hc : Free c) : Free (starPath c) := by
  refine ⟨star_simple hc.1,star_half hc.2.1,Set.disjoint_left.2 ?_⟩
  intro t ht hy
  apply Set.disjoint_left.1 hc.2.2 _ (anti_ray hy).2
  change realPt (t⁻¹) ∈ c.trace
  rw [← anti_real (anti_ray hy).1,← star_trace_iff,anti_invol]
  exact ht

end IGBlueprint.Lib.N3_2
