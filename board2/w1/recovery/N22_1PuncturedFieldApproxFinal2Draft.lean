import IGBlueprint.Lib.N22_1PuncturedTestApprox
import IGBlueprint.Lib.N22_1PlaneModel
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import LQGMetric.Field.CircleAvgAffine

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Real
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N25_2 LQGMetric

/-- The punctured tests approximate every full test almost surely under
the unpinned plane intensity. Restoring mass makes the error
independent of the unpinned constant. -/
theorem punctured_field_ae_approx {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω→PlaneField} (hh : IsWholePlaneGFF h P)
    {α : PlaneTest} (hα : mass α=1) (hα₀ : 0∉tsupport α) (φ : PlaneTest) :
    ∃ ψ : ℕ→PlaneTest,(∀ n,0∉tsupport (ψ n)) ∧
      ∀ᵐ g∂(P.prod volume).map (model 1 h),
        Tendsto (fun n=>g (ψ n)) atTop (𝓝 (g φ)) := by
  obtain ⟨ψ,hψ,hvar⟩ := punctured_test_approx hh hα hα₀ φ
  let ξ (n : ℕ) : TestC0 := ⟨φ-ψ n,by
    change mass (φ-ψ n)=0
    have h := (hψ n).2
    rw [show φ-ψ n=φ-(1:ℝ) • ψ n by simp,N21_2.mass_sub_smul,h,one_mul,sub_self]⟩
  let E (n : ℕ) (x : Ω) := h x (ξ n).1
  have hI (n : ℕ) : Integrable (fun x=>E n x^2) P := (CircleAvg.integral_sq_pair hh (ξ n)).1
  have hVar : Tendsto (fun n=>∫ x,E n x^2∂P) atTop (𝓝 0) := by
    have he (n : ℕ) : (∫ x,E n x^2∂P)=logCov (φ-ψ n) (φ-ψ n) :=
      (CircleAvg.integral_sq_pair hh (ξ n)).2
    simpa only [he] using hvar
  have hMeas : TendstoInMeasure P E atTop 0 := by
    rw [tendstoInMeasure_iff_measureReal_norm]
    intro ε hε
    have hBound (n : ℕ) : P.real {x|ε≤‖E n x-0‖}≤(∫ x,E n x^2∂P)/(ε^2) := by
      have hSub : {x|ε≤‖E n x-0‖}⊆{x|ε^2≤E n x^2} := by
        intro x hx
        change ε≤‖E n x-(0:ℝ)‖ at hx
        rw [sub_zero,Real.norm_eq_abs] at hx
        change ε^2≤E n x^2
        rw [←sq_abs (E n x)]
        exact pow_le_pow_left₀ hε.le hx 2
      have hb := mul_meas_ge_le_integral_of_nonneg
        (ae_of_all _ fun x=>sq_nonneg (E n x)) (hI n) (ε^2)
      exact (measureReal_mono hSub (measure_ne_top _ _)).trans
        ((le_div_iff₀ (sq_pos_of_pos hε)).2 (by simpa [mul_comm] using hb))
    exact squeeze_zero (fun _=>measureReal_nonneg) hBound (by simpa using hVar.div_const (ε^2))
  obtain ⟨ns,_,hlim⟩ := hMeas.exists_seq_tendsto_ae
  refine ⟨ψ∘ns,fun n=>(hψ (ns n)).1,?_⟩
  have hm (n : ℕ) : Measurable (fun g : PlaneField=>g (ψ (ns n))) := measurable_distOn_apply _
  have hSet : MeasurableSet {g : PlaneField|Tendsto (fun n=>g (ψ (ns n))) atTop (𝓝 (g φ))} := by
    have he : {g : PlaneField|Tendsto (fun n=>g (ψ (ns n))) atTop (𝓝 (g φ))} =
        {g : PlaneField|Tendsto (fun n=>g (ψ (ns n))-g φ) atTop (𝓝 (0:ℝ))} := by
      ext g
      exact tendsto_sub_nhds_zero_iff.symm
    rw [he]
    exact measurableSet_tendsto (𝓝 (0:ℝ)) (fun n=>(hm n).sub (measurable_distOn_apply φ))
  apply (ae_map_iff (measurable_model 1 hh.measurable).aemeasurable hSet).2
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hlim] with z hz
  have hErr (n : ℕ) : model 1 h z φ-model 1 h z (ψ (ns n))=E (ns n) z.1 := by
    rw [←map_sub]
    simp only [E,ξ,model,GFFInv.addConst_apply,one_mul]
    rw [show (∫ x,(φ-ψ (ns n)) x)=0 from (ξ (ns n)).2,zero_mul,add_zero]
  have hlim' : Tendsto (fun n=>model 1 h z φ-E (ns n) z.1) atTop (𝓝 (model 1 h z φ)) := by
    simpa only [sub_zero] using (tendsto_const_nhds.sub hz : Tendsto (fun n=>model 1 h z φ-E (ns n) z.1) atTop (𝓝 (model 1 h z φ-0)))
  apply hlim'.congr
  intro n
  rw [←hErr]
  ring

end IGBlueprint.Lib.N22_1
