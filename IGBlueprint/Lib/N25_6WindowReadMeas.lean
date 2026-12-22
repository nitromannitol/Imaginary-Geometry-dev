import IGBlueprint.Lib.N25_6RawWindowRead
import IGBlueprint.Lib.N25_6CurveRead

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N21_2 N21_3 N22_1 LQGMetric SupercriticalConformalCovariance

/-- Pullback of the entire retained field on a fixed analytic chart is
measurable by its original test-function formula. -/
theorem measurable_pullAdd_window {U V : Window} {f : ℂ→ℂ} {b : ℂ→ℝ}
    (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V))
    (hm : MapsTo f (points V) (points U)) (hb : ContinuousOn b (points V)) :
    Measurable (pullAdd V f b : Fld U→Fld V) := by
  obtain ⟨P,-,hP,-,-⟩ := N4_6FieldCompose.pullAdd_rule hd hi hm hb
  refine N25_2.measurable_fld_iff.2 fun φ=>?_
  simp only [hP]
  exact (N25_2.measurable_eval (P φ)).add_const _

/-- The actual full compact tube observation on a punctured disk
restart is almost surely measurable for every admissible tube. -/
theorem aemeasurable_rawWindowRead_of_escape (o : Opening) (N : Nest) (hu : o.usable N)
    (q b : ℝ) {P : Measure RawDiskPair}
    (h : ∀ᵐ r∂P.map Prod.fst,Continuous r.tip ∧ (∀ s,N20_1T.tipM s r.W=r.tip s) ∧
      (∀ t,r.tip t∈closure D) ∧ r.tip 0=o.f 0 ∧ (∃ t,r.tip t∉o.f '' closure (points N.inner.inside))) :
    AEMeasurable (rawWindowRead o N q b) P := by
  have hz : 0<o.z.im := by linarith [hu.1.2.1,hu.1.2.2.1]
  have hf : IsConformalBijection o.f H D := by
    have h : IsConformalBijection o.f H (points dWin) :=
      N29_1.opening_full_disk o.a.w 0 0 o.z o.R o.x hz
    rwa [show points dWin=D from Metric.isOpen_ball.interior_eq] at h
  have hMK : points N.middle.inside⊆closure (points N.outer.inside) :=
    (N4_1.middle_subset_outer hu.2.1).trans subset_closure
  have hd := hf.1.mono (fun _ h=>N4_1.inside_le_hWin hu.2.1.2.1 h)
  have hi := hf.2.injOn.mono (fun _ h=>N4_1.inside_le_hWin hu.2.1.2.1 h)
  have hfm : MapsTo o.f (points N.middle.inside) (points punctured) := by
    intro z hz
    rw [points_punctured_disk]
    exact ⟨hf.2.mapsTo (N4_1.inside_le_hWin hu.2.1.2.1 hz),
      ((opening_sameBranch_specs o N hu).1.2.2 z (hMK hz)).1⟩
  exact ((aemeasurable_toEdge_of_escape o N hu h).comp_measurable measurable_fst).prodMk
    ((measurable_pullAdd_window hd hi hfm ((continuousOn_windowTerm o N hu q b).mono hMK)).comp
      measurable_snd).aemeasurable

theorem aemeasurable_rawWindowRead (o : Opening) (N : Nest) (hu : o.usable N)
    (q b : ℝ) {P : Measure RawDiskPair}
    (h : ∀ᵐ r∂P.map Prod.fst,Continuous r.tip ∧ (∀ s,N20_1T.tipM s r.W=r.tip s) ∧
      (∀ t,r.tip t∈closure D) ∧ r.tip 0=o.f 0 ∧ Tendsto r.tip atTop (𝓝 0)) :
    AEMeasurable (rawWindowRead o N q b) P := by
  have hz : 0<o.z.im := by linarith [hu.1.2.1,hu.1.2.2.1]
  obtain ⟨hK,h0⟩ := opening_inner_image_avoids_target o N hu.2.1 hz hu.2.2
  apply aemeasurable_rawWindowRead_of_escape o N hu q b
  filter_upwards [h] with r hr
  obtain ⟨S,hS⟩ := eventually_atTop.1 (hr.2.2.2.2.eventually (hK.isClosed.isOpen_compl.mem_nhds h0))
  exact ⟨hr.1,hr.2.1,hr.2.2.1,hr.2.2.2.1,S,hS S le_rfl⟩

end IGBlueprint.Lib.N25_6
