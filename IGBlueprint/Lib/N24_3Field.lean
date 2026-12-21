import IGBlueprint.Lib.N24_3Chart
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N25_2Pin

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib

/-- On an interior observation window the quotient of the transformed
absolute field is exactly the frozen transported quotient observation.
This equality holds for every original field and every positive period. -/
theorem quotient_chart_restrict {c : InteriorChart} (hc : c.good) {O : Window}
    (hO : O≤c.U) (hne : (points O).Nonempty) {r : ℝ} (hr : 0<r)
    (k : ℝ) (h : Fld c.U) :
    (reduceField r (restrictField O h)).inChart (c.image O) c.g (fun z=> -chi k*c.a z)=
      reduceField r (restrictField (c.image O) (c.write k h)) := by
  let b := fun z : ℂ=> -chi k*c.a z
  obtain ⟨_,hg,hsub⟩ := image_points hc hO
  obtain ⟨_,hG⟩ := chart_bijections hc
  have hb : ContinuousOn b (points c.V) := continuousOn_const.mul hc.2.2.2.2.2.2.1
  have hbo := hb.mono hsub
  obtain ⟨n,hn⟩ := N25_2Pin.reduce_eq_iff.1
    (N25_2Pin.rep_spec hne hr (reduceField r (restrictField O h))).1.symm
  change (reduceField r (pullAdd (c.image O) c.g b (reduceField r (restrictField O h)).rep))=
    reduceField r (restrictField (c.image O) (pullAdd c.V c.g b h))
  rw [hn,N21_2.pullAdd_shift_window hg.1 hg.2.injOn hg.2.mapsTo hbo,
    N21_2.restrictField_pullAdd hsub hG.1 hG.2.injOn hG.2.mapsTo hb]
  have he : pullAdd (c.image O) c.g b (restrictField O h)=pullAdd (c.image O) c.g b h := by
    have hh := N4_6FieldCompose.pullAdd_comp (U:=c.U) (V:=O) (W:=c.image O)
      (f:=id) (a:=fun _=>0) differentiableOn_id (injOn_id _) hO continuousOn_const
      hg.1 hg.2.injOn hg.2.mapsTo hbo h
    rw [N21_2.pullAdd_id_restrict hO] at hh
    simpa only [Function.id_comp,zero_add] using hh
  rw [he]
  exact (N25_2Pin.reduce_eq_iff.2 ⟨n,rfl⟩).symm

/-- The frozen coordinate transform is measurable, using the unique
physical test-function push on each compact support. -/
theorem measurable_chart_write {c : InteriorChart} (hc : c.good) (k : ℝ) :
    Measurable (c.write k) := by
  have hg := (chart_bijections hc).2
  let b := fun z : ℂ=> -chi k*c.a z
  have hb : ContinuousOn b (points c.V) := continuousOn_const.mul hc.2.2.2.2.2.2.1
  obtain ⟨P,hPs,hPe,hPi,hPj⟩ := N4_6FieldCompose.pullAdd_rule hg.1 hg.2.injOn hg.2.mapsTo hb
  change Measurable (pullAdd c.V c.g b : Fld c.U → Fld c.V)
  rw [N25_2.measurable_fld_iff]
  intro φ
  have he : (fun h : Fld c.U=>pullAdd c.V c.g b h φ)=
      fun h=>h (P φ)+∫ z,b z*φ z := funext fun h=>hPe h φ
  rw [he]
  exact (N25_2.measurable_eval _).add_const _

/-- The target local quotient observation is a measurable function of
the source absolute field, with the source quotient representation
validated by the preceding identity. -/
theorem measurable_target_observation {c : InteriorChart} (hc : c.good) {O : Window}
    (hO : O≤c.U) (k r : ℝ) :
    Measurable (fun h : Fld c.U=>reduceField r (restrictField (c.image O) (c.write k h))) := by
  have hsub := (image_points hc hO).2.2
  exact (show Measurable (reduceField (U:=c.image O) r) from fun _ h=>h).comp
    ((N2_3R.measurable_restrictField hsub).comp (measurable_chart_write hc k))

end IGBlueprint.Lib.N24_3
