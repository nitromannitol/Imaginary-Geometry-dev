import IGBlueprint.Lib.N28_2FreshExtension
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.N6_4Retime

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N4_3Rep

/-- A closed physical time interval with injective continuous
position is a genuine simple canonical directed curve. -/
theorem piece_simple_of_inj {a : Passage} {s t : ℝ} (hst : s<t)
    (hc : ContinuousOn a.pos (Icc s t)) (hi : InjOn a.pos (Icc s t)) : (a.piece s t).Simple := by
  rw [intervalRaw_piece a hst.le hc]
  apply N4_5B.simple_ofRaw
  intro u v he
  exact (intervalTime_strictMono hst).injective
    (hi (intervalTime_mem hst.le u) (intervalTime_mem hst.le v) (OnePoint.coe_injective he))

theorem piece_trace_eq {a : Passage} {s t : ℝ} (hst : s≤t)
    (hc : ContinuousOn a.pos (Icc s t)) : (a.piece s t).trace = pt '' (a.pos '' Icc s t) := by
  rw [intervalRaw_piece a hst hc,N4_7Dim.trace_ofRaw]
  ext x
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨a.pos (intervalTime s t u),mem_image_of_mem _ (intervalTime_mem hst u),rfl⟩
  · rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
    by_cases h : s=t
    · subst t
      have hu' : u=s := hu.2.antisymm hu.1
      exact ⟨0,by simp [intervalRaw,intervalTime,hu']⟩
    · exact ⟨intervalCoord s t u,by change pt (a.pos (intervalTime s t (intervalCoord s t u))) = _;
        rw [intervalTime_coord (lt_of_le_of_ne hst h) hu]⟩

/-- If two actual simple directed pieces match before a cut and on
a forward subpiece after that cut, their concatenated pieces match
as directed canonical curves. -/
theorem piece_extend_eq {a b : Passage} {r s t u v w : ℝ}
    (hrs : r<s) (hst : s<t) (huv : u<v) (hvw : v<w)
    (ha : ContinuousOn a.pos (Icc r t)) (hb : ContinuousOn b.pos (Icc u w))
    (hia : InjOn a.pos (Icc r t)) (hib : InjOn b.pos (Icc u w))
    (hpre : a.piece r s=b.piece u v) (hsuf : a.piece s t=b.piece v w) :
    a.piece r t=b.piece u w := by
  have hpreA := piece_trace_eq hrs.le (ha.mono (Icc_subset_Icc_right hst.le))
  have hpreB := piece_trace_eq huv.le (hb.mono (Icc_subset_Icc_right hvw.le))
  have hsufA := piece_trace_eq hst.le (ha.mono (Icc_subset_Icc_left hrs.le))
  have hsufB := piece_trace_eq hvw.le (hb.mono (Icc_subset_Icc_left huv.le))
  have hpreTrace := hpreA.symm.trans ((congrArg Curve.trace hpre).trans hpreB)
  have hpostTrace := hsufA.symm.trans ((congrArg Curve.trace hsuf).trans hsufB)
  have hIA : Icc r t=Icc r s ∪ Icc s t := (Icc_union_Icc_eq_Icc hrs.le hst.le).symm
  have hIB : Icc u w=Icc u v ∪ Icc v w := (Icc_union_Icc_eq_Icc huv.le hvw.le).symm
  apply N6_4.eq_of_trace (piece_simple_of_inj (hrs.trans hst) ha hia) (piece_simple_of_inj (huv.trans hvw) hb hib)
  · rw [piece_trace_eq (hrs.trans hst).le ha,piece_trace_eq (huv.trans hvw).le hb,hIA,hIB]
    simp only [image_union,hpreTrace,hpostTrace]
  · have h := congrArg Curve.start hpre
    rw [intervalRaw_piece a hrs.le (ha.mono (Icc_subset_Icc_right hst.le)),
      intervalRaw_piece b huv.le (hb.mono (Icc_subset_Icc_right hvw.le)),start_ofRaw,start_ofRaw] at h
    rw [intervalRaw_piece a (hrs.trans hst).le ha,intervalRaw_piece b (huv.trans hvw).le hb,start_ofRaw,start_ofRaw]
    simpa [intervalRaw,intervalTime] using h
  · have h := congrArg Curve.finish hsuf
    rw [intervalRaw_piece a hst.le (ha.mono (Icc_subset_Icc_left hrs.le)),
      intervalRaw_piece b hvw.le (hb.mono (Icc_subset_Icc_left huv.le)),finish_ofRaw,finish_ofRaw] at h
    rw [intervalRaw_piece a (hrs.trans hst).le ha,intervalRaw_piece b (huv.trans hvw).le hb,finish_ofRaw,finish_ofRaw]
    simpa [intervalRaw,intervalTime] using h

/-- The variable closed physical prefix is continuous in its own
actual end time, without any choice of a random canonical clock. -/
theorem continuousOn_physical_prefix {a : Passage} {r t : ℝ} (hrt : r<t)
    (ha : ContinuousOn a.pos (Icc r t)) : ContinuousOn (a.piece r) (Icc r t) := by
  let p := intervalRaw a hrt.le ha
  let R := fun x : ℝ => (x-r)/(t-r)
  have hRc : Continuous R := (continuous_id.sub continuous_const).div_const _
  have hc : Continuous (fun x => Curve.ofRaw (CurveMeas.partOf p 0 (R x))) :=
    CurveBorel.continuous_ofRaw.comp (CurveMeas.continuous_partOf.comp
      (continuous_const.prodMk (continuous_const.prodMk hRc)))
  refine hc.continuousOn.congr fun x hx => ?_
  apply N17_2Chart.ofFun_eq
  intro s
  have hR : R x∈Icc (0:ℝ) 1 := by
    refine ⟨div_nonneg (sub_nonneg.2 hx.1) (sub_pos.2 hrt).le,
      (div_le_one (sub_pos.2 hrt)).2 (by linarith [hx.2])⟩
  have hRs : R x*(s:ℝ)∈Icc (0:ℝ) 1 := ⟨mul_nonneg hR.1 s.2.1,
    mul_le_one₀ hR.2 s.2.1 s.2.2⟩
  change p (CurveMeas.aff 0 (R x) s) = pt (a.pos (r+(x-r)*(s:ℝ)))
  unfold CurveMeas.aff
  rw [zero_add,sub_zero,projIcc_of_mem hRs]
  change pt (a.pos (intervalTime r t ⟨R x*s,hRs⟩)) = pt (a.pos (r+(x-r)*(s:ℝ)))
  congr 2
  dsimp [R,intervalTime]
  field_simp [sub_ne_zero.2 hrt.ne']
  ring

end IGBlueprint.Lib.N28_2
