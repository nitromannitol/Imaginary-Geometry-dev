import IGBlueprint.Lib.N28_2FieldTransport
import IGBlueprint.Lib.N28_2RecordWordReady
import IGBlueprint.Lib.N29_1CutBank
import IGBlueprint.Lib.N21_2LaterPast
import IGBlueprint.Lib.N22_1Clip
import IGBlueprint.Lib.N22_1GroundClip
import IGBlueprint.Lib.N22_1MarkedRecord

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N28_2
open IGBlueprint PlaneTurn N21_2 N21_3 N22_1

/-- The actual retained physical observation uses the normalization
of the original reciprocal opening. It only reads the regular
field in its physical image. -/
def recordCapRead {U : Window} (p : Seed) (e : PlaneRay) (s : ℝ) (o : Opening) (H : Fld U) :=
  let f := localCoord (e.inv s) ∘ o.f
  pullAdd (hCap (2*o.R)) f (fun z=>o.correction p.q p.b z-e.chartTerm p s (f z)) H

/-- The two original chart changes compose exactly in the cap. -/
theorem recordCapRead_comp {p : Seed} {e : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) {w v : ℝ} {z : ℂ} {R x : ℝ}
    (hR : 0<R) (hz : 8*R<z.im) (H : PlaneField) :
    let o := before w v p.ρ z R x
    recordCapRead p e s o H=pullAdd (hCap (2*R)) o.f (o.correction p.q p.b)
      (N29_1.cutExteriorField p e s H) := by
  intro o
  let f := localCoord (e.inv s)
  have hF := isConformalBijection_chart hf
  have hfd : DifferentiableOn ℂ f (points punctured) := by rw [points_punctured];exact hF.1
  have hfi : InjOn f (points punctured) := by rw [points_punctured];exact hF.2.injOn
  have htop : MapsTo f (points punctured) (points (⊤:Window)) := fun _ _=>trivial
  have hCorr : ContinuousOn (fun u=>-e.chartTerm p s (f u)) (points punctured) := by
    rw [points_punctured]
    apply ((continuousOn_chartTerm hf p).comp hF.1.continuousOn ?_).neg
    rw [←exterior_eq hf]
    exact fun u hu=>⟨u,hu,rfl⟩
  obtain ⟨hd,hi,hm⟩ := opening_chart w v p.ρ z R x hR hz
  have hsub : points (hCap (2*R))⊆ball (0:ℂ) (3*R) := fun u hu=>
    mem_ball_zero_iff.2 ((mem_of_points_hCap hu).2.trans (by linarith))
  have ha := (continuousOn_correction w v p.ρ z R x hR hz p.q p.b).mono hsub
  unfold recordCapRead N29_1.cutExteriorField
  rw [N4_6FieldCompose.pullAdd_comp hfd hfi htop hCorr hd hi hm ha]
  apply N4_6FieldRead.pullAdd_congr_on
  · intro u hu;rfl
  · intro u hu;change _ - _ = -_+_;ring

/-- The real read on this physical cap carries the same quotient as
Opening.quotient of the literal original exterior rechart. The real
bank calibration therefore identifies the exact anchored field. -/
theorem recordCapRead_anchored {p : Seed} (hp : p.good) {e : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) {w v : ℝ} {z : ℂ} {R x : ℝ}
    (hR : 0<R) (hz : 8*R<z.im) (H : PlaneField)
    (hv : (before w v p.ρ z R x).valid)
    (hRead : (before w v p.ρ z R x).reads p.q (recordCapRead p e s (before w v p.ρ z R x) H)) :
    let o := before w v p.ρ z R x
    recordCapRead p e s o H=o.anchored p (e.rechart p s (reduceField p.r H)) := by
  intro o
  have hP : (points punctured).Nonempty := by
    rw [points_punctured]
    refine ⟨(1/2:ℂ),?_,?_⟩
    · change (1/2:ℂ)∈ball (0:ℂ) 1
      norm_num [Metric.mem_ball,dist_zero_right,Complex.norm_div]
    · norm_num
  have hU : (points (⊤:Window)).Nonempty := ⟨0,trivial⟩
  let f := localCoord (e.inv s)
  let b := fun u=>-e.chartTerm p s (f u)
  have hF := isConformalBijection_chart hf
  have hfd : DifferentiableOn ℂ f (points punctured) := by rw [points_punctured];exact hF.1
  have hfi : InjOn f (points punctured) := by rw [points_punctured];exact hF.2.injOn
  have htop : MapsTo f (points punctured) (points (⊤:Window)) := fun _ _=>trivial
  have hb : ContinuousOn b (points punctured) := by
    rw [points_punctured]
    apply ((continuousOn_chartTerm hf p).comp hF.1.continuousOn ?_).neg
    rw [←exterior_eq hf]
    exact fun u hu=>⟨u,hu,rfl⟩
  have hr := seed_r_pos hp
  obtain ⟨j,hj⟩ := reduce_eq_iff_window.mp ((N25_2Pin.rep_spec hU hr (reduceField p.r H)).1).symm
  have hE : e.rechart p s (reduceField p.r H)=reduceField p.r (N29_1.cutExteriorField p e s H) := by
    unfold PlaneRay.rechart ModField.inChart N29_1.cutExteriorField
    rw [hj,pullAdd_shift_window hfd hfi htop hb]
    exact (Quot.sound ⟨j,rfl⟩).symm
  obtain ⟨k,hk⟩ := reduce_eq_iff_window.mp ((N25_2Pin.rep_spec hP hr
    (reduceField p.r (N29_1.cutExteriorField p e s H))).1).symm
  obtain ⟨hd,hi,hm⟩ := opening_chart w v p.ρ z R x hR hz
  have hsub : points (hCap (2*R))⊆ball (0:ℂ) (3*R) := fun u hu=>
    mem_ball_zero_iff.2 ((mem_of_points_hCap hu).2.trans (by linarith))
  have ha := (continuousOn_correction w v p.ρ z R x hR hz p.q p.b).mono hsub
  let g := recordCapRead p e s o H
  have hg : reduceField p.r g=o.quotient p (e.rechart p s (reduceField p.r H)) := by
    unfold Opening.quotient ModField.inChart
    rw [hE,hk,pullAdd_shift_window hd hi hm ha,recordCapRead_comp hf hR hz]
    exact Quot.sound ⟨k,rfl⟩
  let g' := o.anchored p (e.rechart p s (reduceField p.r H))
  have hanchor : reduceField p.r g'=o.quotient p (e.rechart p s (reduceField p.r H)) ∧ o.reads p.q g' :=
    Classical.epsilon_spec ⟨g,hg,hRead⟩
  obtain ⟨i,hi'⟩ := reduce_eq_iff_window.mp (hg.trans hanchor.1.symm)
  have hshift : o.reads p.q (shift g ((i:ℝ)*p.r)) := hi'.symm ▸ hanchor.2
  have hzero := BankTest.reads_shift hv hRead hshift
  change g=g'
  rw [hi',hzero,shift_zero_window]

/-- Clipping the entire absolute ray after the first observed cap exit
preserves the complete radial stopped curve and physical field read. -/
theorem record_cut_before_clip {e : PlaneRay} {s T : ℝ} {o : Opening}
    (hs : s≤T) (hcap : s+(o.time (e.inward s):ℝ)≤T)
    (hhit : o.R≤‖o.inv ((e.inward s).tip (o.time (e.inward s)))‖) :
    o.time ((e.absolute T).inward s)=o.time (e.inward s) ∧
    o.cut ((e.absolute T).inward s)=o.cut (e.inward s) := by
  let r := e.inward s
  let r' := (e.absolute T).inward s
  let τ := o.time r
  have htip (u : ℝ≥0) (hu : u≤τ) : r'.tip u=r.tip u := by
    apply radialTip_congr_prefix
    intro v hv
    have hsT : s+(v:ℝ)≤T := (add_le_add_left (NNReal.coe_le_coe.2 (hv.trans hu)) s).trans hcap
    simp [r,r',PlaneRay.inward,PlaneRay.absolute,PlaneRay.w,min_eq_right hs,min_eq_right hsT]
  have hHit' : o.R≤‖o.inv (r'.tip τ)‖ := by rw [htip τ le_rfl];exact hhit
  let S := {u : ℝ≥0 | o.R≤‖o.inv (r.tip u)‖}
  let S' := {u : ℝ≥0 | o.R≤‖o.inv (r'.tip u)‖}
  have hb : BddBelow S := ⟨0,fun _ _=>zero_le _⟩
  have hb' : BddBelow S' := ⟨0,fun _ _=>zero_le _⟩
  have ht : o.time r'=τ := by
    apply le_antisymm (csInf_le hb' hHit')
    apply le_csInf ⟨τ,hHit'⟩
    intro u hu
    by_contra! hbad
    have hu' : u∈S := by change o.R≤‖o.inv (r'.tip u)‖ at hu; rwa [htip u hbad.le] at hu
    exact hbad.not_ge (csInf_le hb hu')
  refine ⟨ht,?_⟩
  unfold Opening.cut
  apply N17_2Chart.ofFun_congr
  intro u
  rw [show o.time ((e.absolute T).inward s)=τ from ht]
  congr 2
  apply htip
  rw [←NNReal.coe_le_coe,Real.coe_toNNReal _ (mul_nonneg (by positivity) u.2.1)]
  exact mul_le_of_le_one_right (by positivity) u.2.2

/-- Conversely an actual finite hit of the clipped observation
before the clipping clock is the very same first hit on the full
radial path. This lets a later physical gate certify its own room. -/
theorem record_cut_from_clipped_hit {e : PlaneRay} {s T : ℝ} {o : Opening}
    (hs : s≤T) (hcap : s+(o.time ((e.absolute T).inward s):ℝ)≤T)
    (hhit : o.R≤‖o.inv (((e.absolute T).inward s).tip (o.time ((e.absolute T).inward s)))‖) :
    o.time ((e.absolute T).inward s)=o.time (e.inward s) ∧
    o.cut ((e.absolute T).inward s)=o.cut (e.inward s) := by
  let r := e.inward s
  let r' := (e.absolute T).inward s
  let τ := o.time r'
  have htip (u : ℝ≥0) (hu : u≤τ) : r'.tip u=r.tip u := by
    apply radialTip_congr_prefix
    intro v hv
    have hsT : s+(v:ℝ)≤T := (add_le_add_left (NNReal.coe_le_coe.2 (hv.trans hu)) s).trans hcap
    simp [r,r',PlaneRay.inward,PlaneRay.absolute,PlaneRay.w,min_eq_right hs,min_eq_right hsT]
  have hHit : o.R≤‖o.inv (r.tip τ)‖ := by rw [←htip τ le_rfl];exact hhit
  let S := {u : ℝ≥0 | o.R≤‖o.inv (r.tip u)‖}
  let S' := {u : ℝ≥0 | o.R≤‖o.inv (r'.tip u)‖}
  have hb : BddBelow S := ⟨0,fun _ _=>zero_le _⟩
  have hb' : BddBelow S' := ⟨0,fun _ _=>zero_le _⟩
  have ht : o.time r=τ := by
    apply le_antisymm (csInf_le hb hHit)
    apply le_csInf ⟨τ,hHit⟩
    intro u hu
    by_contra! hbad
    have hu' : u∈S' := by change o.R≤‖o.inv (r.tip u)‖ at hu; rwa [←htip u hbad.le] at hu
    exact hbad.not_ge (csInf_le hb' hu')
  exact record_cut_before_clip hs (by rw [ht];exact hcap) (by rw [ht];exact hHit)

/-- Both the mark record and the normalized physical correction are
causal at the old capacity; later clipping or a full driver turn
cannot change the chart of the old physical hull. -/
theorem record_chart_lift_clip (p : Seed) (e : PlaneRay) (j : ℤ) {s T : ℝ} (hs : s≤T) :
    let E := (liftRay e j).absolute T
    E.record p.ρ s=e.record p.ρ s ∧ E.inv s=e.inv s ∧ E.chartTerm p s=e.chartTerm p s := by
  intro E
  have ht : E.trace s=e.trace s := by rw [trace_absolute,min_eq_right hs];rfl
  have hI : E.inv s=e.inv s := by unfold PlaneRay.inv;rw [ht]
  have hD : E.exterior s=e.exterior s := by unfold PlaneRay.exterior PlaneRay.domain;rw [ht]
  have hJ : E.jCoord s=e.jCoord s := by unfold PlaneRay.jCoord PlaneRay.j;rw [hI]
  have hL : E.extLog s=e.extLog s := by unfold PlaneRay.extLog;rw [hD]
  have hC : E.chartTerm p s=e.chartTerm p s := by funext u;simp [PlaneRay.chartTerm,hJ,hL]
  refine ⟨?_,hI,hC⟩
  have hRec : E.record p.ρ s=(liftRay e j).record p.ρ s := by
    unfold PlaneRay.record PlaneRay.initial PlaneRay.v PlaneRay.w PlaneRay.past E
    simp [PlaneRay.absolute,Function.comp_apply,min_eq_right hs,min_assoc,min_left_comm,min_comm]
  exact hRec.trans (liftRay_record p e j s)

/-- Reading a physical cap on a retained smaller field is exactly the
read of the full original field whenever the entire cap lies there. -/
theorem recordCapRead_restrict {p : Seed} {e : PlaneRay} {s : ℝ} {o : Opening}
    {U A : Window} (hA : A≤U) (H : Fld U)
    (hfd : DifferentiableOn ℂ (localCoord (e.inv s) ∘ o.f) (points (hCap (2*o.R))))
    (hfi : InjOn (localCoord (e.inv s) ∘ o.f) (points (hCap (2*o.R))))
    (hfm : MapsTo (localCoord (e.inv s) ∘ o.f) (points (hCap (2*o.R))) (points A))
    (hb : ContinuousOn (fun u=>o.correction p.q p.b u-e.chartTerm p s ((localCoord (e.inv s) ∘ o.f) u))
      (points (hCap (2*o.R)))) :
    recordCapRead p e s o (restrictField A H)=recordCapRead p e s o H := by
  unfold recordCapRead
  rw [←pullAdd_id_restrict hA,N4_6FieldCompose.pullAdd_comp differentiableOn_id (injOn_id _) hA
    continuousOn_const hfd hfi hfm hb]
  apply N4_6FieldRead.pullAdd_congr_on
  · intro u hu;rfl
  · intro u hu;simp

end IGBlueprint.Lib.N28_2
