import IGBlueprint.Lib.N21_2PhysicalSew
import IGBlueprint.Lib.N21_2FieldSequence

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem pullAdd_id_restrict {U V : Window} (hVU : V≤U) (h : Fld U) :
    pullAdd V id (fun _=>0) h=restrictField V h := by
  obtain ⟨P,hPs,hP,hInt,hJ⟩ := N4_6FieldCompose.pullAdd_rule (U:=U) (V:=V) (f:=id) (b:=fun _=>0)
    differentiableOn_id (injOn_id _) hVU continuousOn_const
  apply DFunLike.ext
  intro φ
  rw [hP,N2_3R.restrictField_apply hVU]
  have he : P φ=asTest U φ := by
    ext z
    by_cases hz : z∈points V
    · have hh := hJ φ z hz
      simpa [deriv_id,asTest_apply_of_le hVU] using hh
    · have h1 : P φ z=0 := image_eq_zero_of_notMem_tsupport (fun h=>hz (by simpa using hPs φ h))
      have h2 : φ z=0 := image_eq_zero_of_notMem_tsupport (fun h=>hz (φ.tsupport_subset h))
      rw [h1,asTest_apply_of_le hVU,h2]
  rw [he]
  simp

/-- Restriction of a physical pullback is its pullback on the smaller
physical window, with the same chart and additive correction. -/
theorem restrictField_pullAdd {U V W : Window} {f : ℂ→ℂ} {b : ℂ→ℝ}
    (hWV : W≤V) (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V))
    (hm : MapsTo f (points V) (points U)) (hb : ContinuousOn b (points V))
    (h : Fld U) :
    restrictField W (pullAdd V f b h)=pullAdd W f b h := by
  rw [← pullAdd_id_restrict hWV,N4_6FieldCompose.pullAdd_comp hd hi hm hb
    (g:=id) (b:=fun _=>0) differentiableOn_id (injOn_id _) hWV continuousOn_const]
  apply N4_6FieldRead.pullAdd_congr_on
  · intro z hz;rfl
  · intro z hz;simp

theorem pullAdd_shift_window {U V : Window} {f : ℂ→ℂ} {b : ℂ→ℝ}
    (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V))
    (hm : MapsTo f (points V) (points U)) (hb : ContinuousOn b (points V))
    (g : Fld U) (c : ℝ) :
    pullAdd V f b (shift g c)=shift (pullAdd V f b g) c := by
  obtain ⟨P,_,hP,hInt,_⟩ := N4_6FieldCompose.pullAdd_rule hd hi hm hb
  apply DFunLike.ext
  intro φ
  have hmass : mass (P φ)=mass φ := by simpa only [one_mul,mass] using hInt (fun _=>1) φ
  rw [hP,shift_apply_window,shift_apply_window,hP,hmass]
  ring

theorem exterior_pull_restrict {e : PlaneRay} (he : e.generated) (p : Seed) (s : ℝ)
    {V W : Window} (hWV : W≤V) (hV : points V⊆e.exterior s) (g : DiskField) :
    restrictField W (pullAdd V (e.jCoord s) (e.chartTerm p s) g)=pullAdd W (e.jCoord s) (e.chartTerm p s) g := by
  have hf := ((he s).2.2.2 s le_rfl).2.1.1
  have hd := (N21_3.differentiableOn_jCoord hf).mono hV
  have hi : InjOn (e.jCoord s) (points V) := by
    intro x hx y hy h
    rw [← N21_3.chart_jCoord hf (hV hx),← N21_3.chart_jCoord hf (hV hy),h]
  have hm : MapsTo (e.jCoord s) (points V) (points dWin) := by
    intro z hz
    rw [N21_1Pair.points_diskWin]
    exact (N21_3.jCoord_mem hf (hV hz)).1
  have hQ := (N21_3.extLog_Q_spec hf).1.continuousOn.mono hV
  have hL := (N21_3.extLog_L_spec hf).1.continuousOn.mono hV
  have hb : ContinuousOn (e.chartTerm p s) (points V) := by
    unfold PlaneRay.chartTerm
    exact ((((Complex.continuous_im.comp_continuousOn hQ).const_mul p.a).sub ((Complex.continuous_im.comp_continuousOn hL).const_mul p.σ)).add
      ((Complex.continuous_re.comp_continuousOn hQ).const_mul p.b)).add_const _ |>.sub continuousOn_const
  exact restrictField_pullAdd hWV hd hi hm hb g

theorem exterior_pull_shift {e : PlaneRay} (he : e.generated) (p : Seed) (s : ℝ)
    (V : Window) (hV : points V⊆e.exterior s) (g : DiskField) (c : ℝ) :
    pullAdd V (e.jCoord s) (e.chartTerm p s) (shift g c)=shift (pullAdd V (e.jCoord s) (e.chartTerm p s) g) c := by
  have hf := ((he s).2.2.2 s le_rfl).2.1.1
  have hd := (N21_3.differentiableOn_jCoord hf).mono hV
  have hi : InjOn (e.jCoord s) (points V) := by
    intro x hx y hy h
    rw [← N21_3.chart_jCoord hf (hV hx),← N21_3.chart_jCoord hf (hV hy),h]
  have hm : MapsTo (e.jCoord s) (points V) (points dWin) := by
    intro z hz
    rw [N21_1Pair.points_diskWin]
    exact (N21_3.jCoord_mem hf (hV hz)).1
  have hQ := (N21_3.extLog_Q_spec hf).1.continuousOn.mono hV
  have hL := (N21_3.extLog_L_spec hf).1.continuousOn.mono hV
  have hb : ContinuousOn (e.chartTerm p s) (points V) := by
    unfold PlaneRay.chartTerm
    exact ((((Complex.continuous_im.comp_continuousOn hQ).const_mul p.a).sub ((Complex.continuous_im.comp_continuousOn hL).const_mul p.σ)).add
      ((Complex.continuous_re.comp_continuousOn hQ).const_mul p.b)).add_const _ |>.sub continuousOn_const
  exact pullAdd_shift_window hd hi hm hb g c

end IGBlueprint.Lib.N21_2
