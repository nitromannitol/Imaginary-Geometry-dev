import IGBlueprint.Lib.N21_3Uniq
import IGBlueprint.Lib.N24_3DiskChartInverseRead
import IGBlueprint.Lib.N24_3LogReader
import IGBlueprint.Lib.N24_3ImageClock
import IGBlueprint.Lib.N29_2ExteriorCorrection

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open TopologicalSpace (NonemptyCompacts)
namespace IGBlueprint.Lib.N24_3
open IGBlueprint N21_3 N23_1 N29_2
attribute [local instance] N21_3.ncSigma N21_3.ncBorel

theorem measurable_joint_derivativeRead {Ω : Type} [MeasurableSpace Ω]
    {F : Ω× ℂ→ℂ} (hF : Measurable F) :
    Measurable (fun p : Ω× ℂ=>derivativeRead (fun z=>F (p.1,z)) p.2) := by
  exact (StronglyMeasurable.limUnder (l:=atTop) (f:=fun (n : ℕ) (p : Ω× ℂ)=>
    (n:ℂ)*(F (p.1,p.2+(n:ℂ)⁻¹)-F p)) fun n=>
      ((hF.comp (measurable_fst.prodMk (measurable_snd.add_const _))).sub hF |>.const_mul _).stronglyMeasurable).measurable

/-- The actual source mark read, normalized interior logarithms, and
reciprocal chart inverse are jointly Borel on every valid hull. -/
theorem exists_marked_hull_reads :
    ∃ F I Q L : NonemptyCompacts ℂ× ℂ→ℂ,
      Measurable F ∧ Measurable I ∧ Measurable Q ∧ Measurable L ∧
      ∀ (e : PlaneRay) (s : ℝ) (K : NonemptyCompacts ℂ),
        K∈ExteriorHull→(K:Set ℂ)=e.trace s→ reciprocalDisk (e.trace s) s (e.inv s)→
        ∀ z∈D,F (K,z)=recipChart (e.inv s) z ∧
          I (K,F (K,z))=z ∧ Q (K,z)=extQ e s z ∧ L (K,z)=extL e s z := by
  obtain ⟨F,hFm,hFe⟩ := exists_joint_hullChart
  obtain ⟨I,hIm,hIe⟩ := exists_pointwise_disk_inverse hFm
  obtain ⟨θ,hθm,hθe⟩ := exists_measurable_hullCapacity
  let A (p : NonemptyCompacts ℂ× ℂ) : ℂ :=
    if p.2=0 then 1 else ((Real.exp (θ p.1):ℂ)*(F p/p.2))⁻¹
  let B (p : NonemptyCompacts ℂ× ℂ) : ℂ :=
    ((Real.exp (θ p.1):ℂ)*derivativeRead (fun z=>F (p.1,z)) p.2)⁻¹
  have hθ : Measurable (fun p : NonemptyCompacts ℂ× ℂ=>(Real.exp (θ p.1):ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (Real.measurable_exp.comp (hθm.comp measurable_fst))
  have hA : Measurable A := Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
    measurable_const (hθ.mul (hFm.div measurable_snd)).inv
  have hB : Measurable B := (hθ.mul (measurable_joint_derivativeRead hFm)).inv
  obtain ⟨Q,hQm,hQ⟩ := exists_normalized_log_reader hA
  obtain ⟨L,hLm,hL⟩ := exists_normalized_log_reader hB
  refine ⟨F,I,Q,L,hFm,hIm,hQm,hLm,?_⟩
  intro e s K hK hKs hf z hz
  have hcap : hullCapacity K=s := capacity_eq_of_exterior_eq hK.1 (zero_mem_trace e s)
    (reciprocal_hullChart hK) hf (by rw [hKs])
  have hchart : reciprocalDisk (e.trace s) s (hullChart K) := by
    simpa only [hKs,hcap] using reciprocal_hullChart hK
  have hEq : EqOn (recipChart (hullChart K)) (recipChart (e.inv s)) D := by
    intro w hw
    have he := IGBlueprint.Lib.N21_3.eqOn_disc_of_reciprocalDisk hchart hf (zero_mem_trace e s) (mem_image_of_mem pt hw)
    change value (invert (hullChart K (pt w)))=value (invert (e.inv s (pt w)))
    rw [he]
  have hF : EqOn (fun w=>F (K,w)) (recipChart (e.inv s)) D := fun w hw=>
    (hFe K hK w hw).trans (hEq hw)
  have hFc := (differentiableOn_recipChart hf (zero_mem_trace e s)).continuousOn.congr hF
  have hFi : InjOn (fun w=>F (K,w)) D := fun a ha b hb hab=>
    injOn_recipChart hf (zero_mem_trace e s) ha hb (by simpa only [hF ha,hF hb] using hab)
  have hAeq : ∀ w∈D,Complex.exp (extQ e s w)=A (K,w) := by
    intro w hw
    rw [exp_extQ_eq hf hw]
    by_cases h : w=0
    · subst w;simp [A,(denQ_props hf).2.2]
    · simp [A,h,hθe hK,hcap,denQ,dslope_of_ne _ h,slope_def_field,recipChart_zero hf,hF hw]
  have hBeq : ∀ w∈D,Complex.exp (extL e s w)=B (K,w) := by
    intro w hw
    have hd := (differentiableOn_recipChart hf (zero_mem_trace e s)).differentiableAt (isOpen_ball.mem_nhds hw)
    have hfd := hd.hasDerivAt.congr_of_eventuallyEq (eventuallyEq_of_mem
      (isOpen_ball.mem_nhds hw) fun x hx=>hF hx)
    rw [exp_extL_eq hf hw]
    simp only [B,denL,hθe hK,hcap,derivativeRead_eq hfd.differentiableAt,hfd.deriv]
  exact ⟨hF hz,hIe K hFc hFi z hz,
    hQ K _ (differentiableOn_extDisc hf (extLog_Q_spec hf).1 (extLog_Q_spec hf).2.1).continuousOn
      (extDisc_zero _) hAeq z hz,
    hL K _ (differentiableOn_extDisc hf (extLog_L_spec hf).1 (extLog_L_spec hf).2.1).continuousOn
      (extDisc_zero _) hBeq z hz⟩

end IGBlueprint.Lib.N24_3
