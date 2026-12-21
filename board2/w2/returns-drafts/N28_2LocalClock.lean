import IGBlueprint.Lib.N28_2IntervalMatch
import IGBlueprint.Lib.N28_2GateTransport

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- The inverse affine coordinate, extended continuously by clipping
outside the actual time interval. -/
def intervalCoord (r t x : ℝ) : unitInterval :=
  projIcc 0 1 zero_le_one ((x-r)/(t-r))

theorem intervalCoord_continuous (r t : ℝ) : Continuous (intervalCoord r t) :=
  continuous_projIcc.comp ((continuous_id.sub continuous_const).div_const _)

theorem intervalTime_coord {r t x : ℝ} (hrt : r < t) (hx : x ∈ Icc r t) :
    intervalTime r t (intervalCoord r t x) = x := by
  have hn : 0 < t-r := sub_pos.2 hrt
  have hmem : (x-r)/(t-r) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.2 hx.1) hn.le,(div_le_one hn).2 (by linarith [hx.2])⟩
  have he : (intervalCoord r t x : ℝ) = (x-r)/(t-r) := by
    exact congrArg Subtype.val (projIcc_of_mem hmem)
  unfold intervalTime
  rw [he]
  field_simp
  ring

/-- A helper agreeing on a directed interval supplies the actual
local time correspondence at any locally simple interior visit.
The angle identity is the neighborhood identity in `agreesOn`. -/
theorem local_clock_of_agreement {a b : Passage} {k r s t u v : ℝ}
    (hrs : r < s) (hst : s < t) (hI : Icc r t ⊆ a.I)
    (ha : ContinuousOn a.pos (Icc r t)) (hs : a.localArc s)
    (hb : b.freshInterval u v) (he : a.agreesOn b k r t u v) :
    ∃ w ∈ Ioo u v, ∃ J : Set ℝ, J ∈ 𝓝 s ∧ J ⊆ a.I ∧
      ∃ R : ℝ → ℝ, R s = w ∧ MapsTo R J (Icc u v) ∧
      StrictMonoOn R J ∧ ContinuousOn R J ∧
      (∀ x ∈ J, b.pos (R x) = a.pos x) ∧
      ∀ x ∈ J, ∀ y ∈ J, x < y →
        a.offset + chi k * a.arg x y = b.offset + chi k * b.arg (R x) (R y) := by
  obtain ⟨F,hFc,hFm,hFs,hF0,hF1,hF,hFstrict⟩ :=
    matching_interval_clock (hrs.trans hst) ha hb he
  let R := intervalTime u v ∘ F ∘ intervalCoord r t
  have hRc : Continuous R := (intervalTime_continuous u v).comp
    (hFc.comp (intervalCoord_continuous r t))
  have hRI (x : ℝ) : R x ∈ Icc u v := intervalTime_mem hb.1.le _
  have hpos (x : ℝ) (hx : x ∈ Icc r t) : b.pos (R x) = a.pos x := by
    rw [show R x = intervalTime u v (F (intervalCoord r t x)) from rfl,hF,
      intervalTime_coord (hrs.trans hst) hx]
  obtain ⟨d,hd,_,_,hi,_⟩ := hs
  let K := Icc r t ∩ Icc (s-d) (s+d)
  have hK : K ∈ 𝓝 s := inter_mem (Icc_mem_nhds hrs hst)
    (Icc_mem_nhds (by linarith) (by linarith))
  have hKm : StrictMonoOn R K := by
    intro x hx y hy hxy
    have hxy' : intervalCoord r t x < intervalCoord r t y := by
      apply lt_of_not_ge
      intro hh
      have ht := (intervalTime_strictMono (hrs.trans hst)).monotone hh
      rw [intervalTime_coord (hrs.trans hst) hy.1,intervalTime_coord (hrs.trans hst) hx.1] at ht
      exact hxy.not_ge ht
    have hmono := hFm hxy'.le
    apply intervalTime_strictMono hb.1
    refine lt_of_le_of_ne hmono fun hh => ?_
    have hR : R x = R y := congrArg (intervalTime u v) hh
    have hxy'' : a.pos x = a.pos y := by rw [← hpos x hx.1,← hpos y hy.1,hR]
    exact hxy.ne (hi hx.2 hy.2 hxy'')
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.1 hK
  have hxK : s-ε/2 ∈ K := hball (by rw [Metric.mem_ball,Real.dist_eq];
    rw [show s-ε/2-s = -(ε/2) by ring,abs_neg,abs_of_pos (by positivity)]; linarith)
  have hyK : s+ε/2 ∈ K := hball (by rw [Metric.mem_ball,Real.dist_eq];
    rw [show s+ε/2-s = ε/2 by ring,abs_of_pos (by positivity)]; linarith)
  have hsK := mem_of_mem_nhds hK
  have hw : R s ∈ Ioo u v :=
    ⟨(hRI (s-ε/2)).1.trans_lt (hKm hxK hsK (by linarith)),
      (hKm hsK hyK (by linarith)).trans_le (hRI (s+ε/2)).2⟩
  have hsec := he.2 s hsK.1 (R s) (hRI s) (hpos s hsK.1).symm
  let z : ℝ → ℝ × ℝ := fun x => (x,R x)
  have hz : Continuous z := continuous_id.prodMk hRc
  have hprod : Tendsto (fun q : ℝ × ℝ => (z q.1,z q.2)) (𝓝 (s,s))
      (𝓝 ((s,R s),(s,R s))) :=
    ((hz.comp continuous_fst).prodMk (hz.comp continuous_snd)).tendsto (s,s)
  have hnear := hprod.eventually hsec
  obtain ⟨δ,hδ,hδb⟩ := Metric.eventually_nhds_iff.1 hnear
  let J := K ∩ Metric.ball s δ
  have hJ : J ∈ 𝓝 s := inter_mem hK (Metric.ball_mem_nhds s hδ)
  refine ⟨R s,hw,J,hJ,fun x hx => hI hx.1.1,R,rfl,fun x _ => hRI x,
    hKm.mono inter_subset_left,hRc.continuousOn,fun x hx => hpos x hx.1.1,?_⟩
  intro x hx y hy hxy
  have hdist : dist (x,y) (s,s) < δ := by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨hx.2,hy.2⟩
  exact hδb hdist hx.1.1 (hRI x) hy.1.1 (hRI y) hxy (hKm hx.1 hy.1 hxy)
    (hpos x hx.1.1).symm (hpos y hy.1.1).symm

end IGBlueprint.Lib.N28_2
