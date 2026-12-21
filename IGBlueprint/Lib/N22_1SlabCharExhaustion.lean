import IGBlueprint.Lib.N22_1FieldChar
import IGBlueprint.Lib.RadialFlow
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped ENNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_2 LQGMetric

/-- Equality of the normalized slab characteristic integrals implies
equality on every finite ray rectangle of the original intensities. -/
theorem slab_char_exhaustion {J J' : Measure (PlaneRay×PlaneField)}
    (hRay : J.map Prod.fst=J'.map Prod.fst)
    {C : PlaneRay×PlaneField→ℝ} (hC : Measurable C) (φ : PlaneTest)
    (hSlab : ∀ n : ℕ,∀ S : Set PlaneRay,MeasurableSet S→
      let E := C ⁻¹' Icc (-(n+1:ℝ)) (n+1)
      let c := ENNReal.ofReal ((n+1:ℝ)-(-(n+1:ℝ)))
      ∫ x in Prod.fst ⁻¹' S,cis (x.2 φ)∂(c⁻¹ • J.restrict E)=
        ∫ x in Prod.fst ⁻¹' S,cis (x.2 φ)∂(c⁻¹ • J'.restrict E)) :
    ∀ S : Set PlaneRay,MeasurableSet S→J (Prod.fst ⁻¹' S)≠∞→
      ∫ x in Prod.fst ⁻¹' S,cis (x.2 φ)∂J=∫ x in Prod.fst ⁻¹' S,cis (x.2 φ)∂J' := by
  intro S hS hSf
  let B : Set (PlaneRay×PlaneField) := Prod.fst ⁻¹' S
  let P := J.restrict B
  let Q := J'.restrict B
  have hB : MeasurableSet B := measurable_fst hS
  have hSf' : J' B≠∞ := by
    change J' (Prod.fst ⁻¹' S)≠∞
    rw [←Measure.map_apply measurable_fst hS,←hRay,Measure.map_apply measurable_fst hS]
    exact hSf
  haveI : IsFiniteMeasure P := isFiniteMeasure_restrict.2 hSf
  haveI : IsFiniteMeasure Q := isFiniteMeasure_restrict.2 hSf'
  let E (n : ℕ) := C ⁻¹' Icc (-(n+1:ℝ)) (n+1)
  have hE (n : ℕ) : MeasurableSet (E n) := hC measurableSet_Icc
  let f (x : PlaneRay×PlaneField) := cis (x.2 φ)
  have hf : Measurable f := N21_2.continuous_cis.measurable.comp ((measurable_distOn_apply φ).comp measurable_snd)
  have hEq (n : ℕ) : (∫ x,(E n).indicator f x∂P)=∫ x,(E n).indicator f x∂Q := by
    let c := ENNReal.ofReal ((n+1:ℝ)-(-(n+1:ℝ)))
    have hc : c≠0 := ENNReal.ofReal_ne_zero_iff.2 (by linarith [show (0:ℝ)≤(n:ℝ) by positivity])
    have hc' : c≠∞ := ENNReal.ofReal_ne_top
    have hh := hSlab n S hS
    change (∫ x,f x∂((c⁻¹ • J.restrict (E n)).restrict B))=
      ∫ x,f x∂((c⁻¹ • J'.restrict (E n)).restrict B) at hh
    rw [Measure.restrict_smul,Measure.restrict_smul,integral_smul_measure,integral_smul_measure,
      Measure.restrict_restrict hB,Measure.restrict_restrict hB,inter_comm B (E n)] at hh
    have hcpos : (c⁻¹).toReal≠0 := ENNReal.toReal_ne_zero.2 ⟨ENNReal.inv_ne_zero.2 hc',ENNReal.inv_ne_top.2 hc⟩
    rw [integral_indicator (hE n),integral_indicator (hE n)]
    change (∫ x,f x∂((J.restrict B).restrict (E n)))=∫ x,f x∂((J'.restrict B).restrict (E n))
    rw [Measure.restrict_restrict (hE n),Measure.restrict_restrict (hE n)]
    exact (smul_right_injective (M:=ℂ) hcpos) hh
  have hpt (x : PlaneRay×PlaneField) : Tendsto (fun n=>(E n).indicator f x) atTop (𝓝 (f x)) := by
    obtain ⟨n,hn⟩ := exists_nat_gt |C x|
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop n] with m hm
    have hm' : (n:ℝ)≤m := Nat.cast_le.2 hm
    have hx : x∈E m := ⟨by linarith [neg_abs_le (C x)],by linarith [le_abs_self (C x)]⟩
    exact (indicator_of_mem hx _).symm
  have hlim {R : Measure (PlaneRay×PlaneField)} [IsFiniteMeasure R] :
      Tendsto (fun n=>∫ x,(E n).indicator f x∂R) atTop (𝓝 (∫ x,f x∂R)) :=
    tendsto_integral_of_dominated_convergence (fun _=>1)
      (fun n=>(hf.indicator (hE n)).aestronglyMeasurable) (integrable_const _)
      (fun n=>ae_of_all _ fun x=>by by_cases hx:x∈E n <;> simp [Set.indicator_apply,hx,f,IGBlueprint.Lib.norm_cis])
      (ae_of_all _ hpt)
  exact tendsto_nhds_unique_of_eventuallyEq (hlim (R:=P)) (hlim (R:=Q)) (Eventually.of_forall hEq)

end IGBlueprint.Lib.N22_1
