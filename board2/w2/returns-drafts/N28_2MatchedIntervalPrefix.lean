import IGBlueprint.Lib.N28_2WeightedFreshPrefix

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N4_3Rep

/-- Directed equality on two simple intervals restricts to the
matching earlier subintervals at any common point. -/
theorem matched_interval_prefix_eq {a b : Passage} {r t u v x y : ℝ}
    (hrt : r<t) (ha : ContinuousOn a.pos (Icc r t)) (hai : InjOn a.pos (Icc r t))
    (hFresh : b.freshInterval u v) (hEq : a.piece r t=b.piece u v)
    (hrx : r<x) (huy : u<y) (hx : x∈Icc r t) (hy : y∈Icc u v)
    (hPos : a.pos x=b.pos y) : a.piece r x=b.piece u y := by
  obtain ⟨R,hRc,hRm,hRs,hR0,hR1,hR,hRstrict⟩ := matching_interval_clock_of_piece hrt ha hFresh hEq
  let S := intervalTime u v ∘ R ∘ intervalCoord r t
  have hS (z : ℝ) : S z∈Icc u v := intervalTime_mem hFresh.1.le _
  have hSz (z : ℝ) (hz : z∈Icc r t) : b.pos (S z)=a.pos z := by
    rw [show S z=intervalTime u v (R (intervalCoord r t z)) from rfl,hR,intervalTime_coord hrt hz]
  have hSi : StrictMonoOn S (Icc r t) := by
    intro z hz w hw hzw
    have hw' : intervalCoord r t z<intervalCoord r t w := by
      apply lt_of_not_ge
      intro h
      have he := (intervalTime_strictMono hrt).monotone h
      rw [intervalTime_coord hrt hw,intervalTime_coord hrt hz] at he
      exact hzw.not_ge he
    apply intervalTime_strictMono hFresh.1
    refine lt_of_le_of_ne (hRm hw'.le) (fun h=>?_)
    have h' : S z=S w := congrArg (intervalTime u v) h
    exact hzw.ne (hai hz hw (by rw [←hSz z hz,←hSz w hw,h']))
  have hSy : S x=y := freshInterval_injective hFresh (hS x) hy ((hSz x hx).trans hPos)
  have hSurj (w : ℝ) (hw : w∈Icc u v) : ∃ z∈Icc r t,S z=w := by
    obtain ⟨q,hq⟩ := hRs (intervalCoord u v w)
    let z := intervalTime r t q
    have hz := intervalTime_mem hrt.le q
    have he : intervalCoord r t z=q := (intervalTime_strictMono hrt).injective (intervalTime_coord hrt hz)
    exact ⟨z,hz,by rw [S,Function.comp_apply,Function.comp_apply,he,hq,intervalTime_coord hFresh.1 hw]⟩
  have hTrace : a.pos '' Icc r x=b.pos '' Icc u y := by
    ext p
    constructor
    · rintro ⟨z,hz,rfl⟩
      have hzI : z∈Icc r t := ⟨hz.1,hz.2.trans hx.2⟩
      have hSzle : S z≤y := (hSi.monotoneOn hzI hx hz.2).trans_eq hSy
      exact ⟨S z,⟨(hS z).1,hSzle⟩,hSz z hzI⟩
    · rintro ⟨w,hw,rfl⟩
      obtain ⟨z,hz,hzw⟩ := hSurj w ⟨hw.1,hw.2.trans hy.2⟩
      have hzx : z≤x := by
        by_contra hn
        have h := hSi hx hz (lt_of_not_ge hn)
        rw [hSy,hzw] at h
        exact h.not_ge hw.2
      exact ⟨z,⟨hz.1,hzx⟩,(hSz z hz).symm.trans (congrArg b.pos hzw)⟩
  have ha' := ha.mono (Icc_subset_Icc_right hx.2)
  have hb' := (freshInterval_continuous hFresh).mono (Icc_subset_Icc_right hy.2)
  apply N6_4.eq_of_trace (piece_simple_of_inj hrx ha' (hai.mono (Icc_subset_Icc_right hx.2)))
    (piece_simple_of_inj huy hb' ((freshInterval_injective hFresh).mono (Icc_subset_Icc_right hy.2)))
  · rw [piece_trace_eq hrx.le ha',piece_trace_eq huy.le hb',hTrace]
  · have h := congrArg Curve.start hEq
    rw [intervalRaw_piece a hrt.le ha,intervalRaw_piece b hFresh.1.le (freshInterval_continuous hFresh),start_ofRaw,start_ofRaw] at h
    rw [intervalRaw_piece a hrx.le ha',intervalRaw_piece b huy.le hb',start_ofRaw,start_ofRaw]
    simpa [intervalRaw,intervalTime] using h
  · rw [intervalRaw_piece a hrx.le ha',intervalRaw_piece b huy.le hb',finish_ofRaw,finish_ofRaw]
    simpa [intervalRaw,intervalTime] using congrArg pt hPos

end IGBlueprint.Lib.N28_2
