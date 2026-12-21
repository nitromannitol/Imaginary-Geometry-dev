import IGBlueprint.Lib.N22_1ExitClock
import IGBlueprint.Lib.N21_3Chart
import IGBlueprint.Lib.N22_1CenterObservation

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N20_0 N21_3

/-- Borel continuous center paths, using the actual truncated capacity
rather than evaluating the linear drift at the untruncated clock. -/
theorem stopped_center_read {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {R : Ω→PlaneRay} (hR : Measurable R) (V : Window) (p : Seed) (s : ℝ)
    (hGood : ∀ᵐ x∂P,R x∈planeCont ∧ (R x).stoppedAt V ∧ s≤(R x).exitTime V) :
    let ℱ := absoluteExitFiltration P R (hGood.mono fun _ h=>h.1)
    let T (x : Ω) := ((planeContinuous (R x)).exitTime V-s).toNNReal
    let N (u : ℝ≥0) (x : Ω) := centerValue (planeContinuous (R x)) p (s+min u (T x))
    (∀ u : ℝ≥0,Measurable[ℱ (s+u)] (fun x=>min u (T x))) ∧
    (∀ u : ℝ≥0,StronglyMeasurable[ℱ (s+u)] (N u)) ∧ (∀ x,Continuous (N · x)) ∧
    (∀ᵐ x∂P, ∀ u : ℝ≥0,N u x=centerValue (R x) p (min (s+u) ((R x).exitTime V))) := by
  intro ℱ T N
  let e := planeContinuous ∘ R
  have he : Measurable e := measurable_planeContinuous.comp hR
  have hec (x : Ω) : e x∈planeCont := planeContinuous_cont _
  have hTm : Measurable T := ((measurable_exitTime_version V).comp hR).sub_const s |>.real_toNNReal
  have hN (u : ℝ≥0) : Measurable (N u) := by
    have htime : Measurable (fun x=>s+((min u (T x):ℝ≥0):ℝ)) :=
      measurable_const.add (NNReal.continuous_coe.measurable.comp (measurable_const.min hTm))
    have hv := measurable_planeEval he hec htime
    have hEq : N u=fun x=>p.C+cc p*(e x).U (s+min u (T x))+
        uu p*((e x).U (s+min u (T x))+(e x).X (s+min u (T x)))+
        p.b*(s+min u (T x))-π*p.σ := by
      funext x
      exact centerValue_explicit p (e x) _
    rw [hEq]
    exact (((measurable_const.add (hv.1.const_mul _)).add ((hv.1.add hv.2.1).const_mul _)).add
      (htime.const_mul _)).sub_const _
  have hTread (u : ℝ≥0) :
      ∀ᵐ x∂P,((min u (T x):ℝ≥0):ℝ)=exitClockRead V (s+u) ((R x).absolute (s+u))-s := by
    filter_upwards [hGood] with x hx
    rw [exitClockRead_absolute hx.1 hx.2.1]
    change ((min u ((planeContinuous (R x)).exitTime V-s).toNNReal:ℝ≥0):ℝ)=_
    rw [planeContinuous,if_pos hx.1,NNReal.coe_min,Real.coe_toNNReal _ (sub_nonneg.2 hx.2.2)]
    rw [←min_sub_sub_right]
    ring_nf
  have hNread (u : ℝ≥0) :
      N u=ᵐ[P] fun x=>centerValue (planeContinuous ((R x).absolute (s+u))) p
        (exitClockRead V (s+u) ((R x).absolute (s+u))) := by
    filter_upwards [hGood,hTread u] with x hx hTx
    have hc : (R x).absolute (s+u)∈planeCont :=
      ⟨⟨hx.1.1.1.comp (continuous_const.min continuous_id),hx.1.1.2.comp (continuous_const.min continuous_id)⟩,
        hx.1.2.comp (continuous_const.min continuous_id)⟩
    have ht := (exitClockRead_absolute hx.1 hx.2.1 (s+u))
    change N u x=_
    rw [show N u x=centerValue (planeContinuous (R x)) p (s+min u (T x)) from rfl,
      planeContinuous,if_pos hx.1,hTx,add_sub_cancel,planeContinuous,if_pos hc,ht]
    simp [centerValue_explicit,PlaneRay.absolute,PlaneRay.V,Function.comp_apply,min_eq_right (min_le_left _ _)]
  have hRecord (u : ℝ≥0) : Measurable (fun e : PlaneRay=>centerValue (planeContinuous e) p (exitClockRead V (s+u) e)) := by
    have hv := measurable_planeEval measurable_planeContinuous planeContinuous_cont
      (measurable_exitClockRead V (s+u))
    simp_rw [centerValue_explicit,PlaneRay.V]
    exact (((measurable_const.add (hv.1.const_mul _)).add ((hv.1.add hv.2.1).const_mul _)).add
      ((measurable_exitClockRead V (s+u)).const_mul _)).sub_const _
  refine ⟨?_,?_,?_,?_⟩
  · intro u
    apply measurable_readSigma_of_ae P (fun x=>(R x).absolute (s+u)) (measurable_const.min hTm)
    let A (x : Ω) := (R x).absolute (s+u)
    have hA := aemeasurable_absolute hR (hGood.mono fun _ h=>h.1) (aemeasurable_const (b:=s+u))
    let B := hA.mk A
    have hB : Measurable[readSigma P A] B := by
      rw [N21_1Pair.disk_readSigma_congr hA.ae_eq_mk]
      exact N21_3.measurable_readSigma P measurable_id hA.measurable_mk (fun _=>rfl)
    have hRead := ((measurable_exitClockRead V (s+u)).sub_const s |>.real_toNNReal).comp hB
    refine hRead.stronglyMeasurable.aestronglyMeasurable.congr ?_
    filter_upwards [hA.ae_eq_mk,hTread u] with x hx hy
    change (exitClockRead V (s+u) (B x)-s).toNNReal=min u (T x)
    change (R x).absolute (s+u)=B x at hx
    rw [←hx,←hy,Real.toNNReal_coe]
  · intro u
    apply Measurable.stronglyMeasurable
    apply measurable_readSigma_of_ae P (fun x=>(R x).absolute (s+u)) (hN u)
    let A (x : Ω) := (R x).absolute (s+u)
    have hA := aemeasurable_absolute hR (hGood.mono fun _ h=>h.1) (aemeasurable_const (b:=s+u))
    let B := hA.mk A
    have hB : Measurable[readSigma P A] B := by
      rw [N21_1Pair.disk_readSigma_congr hA.ae_eq_mk]
      exact N21_3.measurable_readSigma P measurable_id hA.measurable_mk (fun _=>rfl)
    refine ((hRecord u).comp hB).stronglyMeasurable.aestronglyMeasurable.congr ?_
    filter_upwards [hA.ae_eq_mk,hNread u] with x hx hy
    change A x=B x at hx
    change centerValue (planeContinuous (B x)) p (exitClockRead V (s+u) (B x))=N u x
    rw [←hx]
    exact hy.symm
  · intro x
    exact (continuous_absolute_center p (hec x)).comp (continuous_const.add (NNReal.continuous_coe.comp (continuous_id.min continuous_const)))
  · filter_upwards [hGood] with x hx
    intro u
    simp [N,T,planeContinuous,hx.1,NNReal.coe_min,Real.coe_toNNReal _ (sub_nonneg.2 hx.2.2),add_min]
    rw [max_eq_left (by linarith [hx.2.2] : 0≤(R x).exitTime V-s)]
    ring_nf

end IGBlueprint.Lib.N22_1
