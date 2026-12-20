import IGBlueprint.Lib.N21_1PairCode
import InteractingSLE.Spec.Sec2.AssemblyMeasurable

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N21_1Pair

variable {α : Type*} [MeasurableSpace α]

/-- Sections on a variable finite clock interval retain measurable
integrability and measurable primitives. -/
theorem measurable_intervalIntegrable_at {g : α → ℝ → ℝ}
    (hg : Measurable (fun p : α × ℝ => g p.1 p.2)) {T : α → ℝ≥0} (hT : Measurable T) :
    Measurable (fun x => IntervalIntegrable (g x) volume 0 (T x)) := by
  let S : Set (α × ℝ) := {p | p.2 ∈ Ioc 0 (T p.1:ℝ)}
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd ((NNReal.continuous_coe.measurable.comp hT).comp measurable_fst))
  have hI := measurableSet_integrable (μ := volume)
    (f := fun x u => (Ioc 0 (T x:ℝ)).indicator (g x) u)
    (show StronglyMeasurable (Function.uncurry fun x u => (Ioc 0 (T x:ℝ)).indicator (g x) u) from
      (hg.indicator hS).stronglyMeasurable)
  apply measurableSet_setOfPred.1
  have he : {x | IntervalIntegrable (g x) volume 0 (T x)} =
      {x | Integrable ((Ioc 0 (T x:ℝ)).indicator (g x)) volume} := by
    ext x
    rw [mem_setOf_eq,mem_setOf_eq,intervalIntegrable_iff_integrableOn_Ioc_of_le (show 0 ≤ (T x:ℝ) from (T x).2),
      integrable_indicator_iff measurableSet_Ioc]
  rw [he]; exact hI

theorem measurable_intervalIntegral_at {g : α → ℝ → ℝ}
    (hg : Measurable (fun p : α × ℝ => g p.1 p.2)) {T : α → ℝ≥0} (hT : Measurable T) :
    Measurable (fun x => ∫ u in (0:ℝ)..(T x:ℝ), g x u) := by
  let S : Set (α × ℝ) := {p | p.2 ∈ Ioc 0 (T p.1:ℝ)}
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd ((NNReal.continuous_coe.measurable.comp hT).comp measurable_fst))
  have he : (fun x => ∫ u in (0:ℝ)..(T x:ℝ), g x u) =
      fun x => ∫ u, (Ioc 0 (T x:ℝ)).indicator (g x) u := by
    funext x
    rw [intervalIntegral.integral_of_le (show 0 ≤ (T x:ℝ) from (T x).2),integral_indicator measurableSet_Ioc]
  rw [he]
  exact ((show StronglyMeasurable (Function.uncurry fun x u => (Ioc 0 (T x:ℝ)).indicator (g x) u) from
    (hg.indicator hS).stronglyMeasurable).integral_prod_right (ν := volume)).measurable

theorem measurable_noCollisionTime_at {g : α → Angle}
    (hg : Measurable (fun p : α × ℝ≥0 => g p.1 p.2)) {T : α → ℝ≥0} (hT : Measurable T) :
    Measurable (fun x => noCollisionTime (g x) (T x)) := by
  have hgr : Measurable (fun p : α × ℝ => g p.1 p.2.toNNReal) :=
    hg.comp (measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd))
  let S : Set (α × ℝ) := {p | p.2 ∈ Icc 0 (T p.1:ℝ) ∧ g p.1 p.2.toNNReal ∉ Ioo 0 (2*π)}
  have hS : MeasurableSet S := (((measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd ((NNReal.continuous_coe.measurable.comp hT).comp measurable_fst)))).inter
      (hgr measurableSet_Ioo.compl)
  have he : (fun x => ∀ᵐ u ∂volume.restrict (Icc 0 (T x:ℝ)), g x u.toNNReal ∈ Ioo 0 (2*π)) =
      fun x => volume (Prod.mk x ⁻¹' S)=0 := by
    funext x
    apply propext
    rw [ae_iff,Measure.restrict_apply]
    · have hset : {u : ℝ | g x u.toNNReal ∉ Ioo 0 (2*π)} ∩ Icc 0 (T x:ℝ)=Prod.mk x ⁻¹' S := by
        ext u; simp [S,and_comm]
      rw [hset]
    · exact ((hg.comp (measurable_const.prodMk measurable_real_toNNReal)) measurableSet_Ioo.compl)
  change Measurable (fun x => (∀ᵐ u ∂volume.restrict (Icc 0 (T x:ℝ)), g x u.toNNReal ∈ Ioo 0 (2*π)) ∧
    IntervalIntegrable (fun u : ℝ => (g x u.toNNReal)⁻¹) volume 0 (T x) ∧
    IntervalIntegrable (fun u : ℝ => (2*π-g x u.toNNReal)⁻¹) volume 0 (T x))
  have hm : Measurable (fun x => ∀ᵐ u ∂volume.restrict (Icc 0 (T x:ℝ)), g x u.toNNReal ∈ Ioo 0 (2*π)) := by
    rw [he]
    exact InteractingSLE.Sec2.Assembly.measurable_volume_eq_zero hS
  exact hm.and ((measurable_intervalIntegrable_at hgr.inv hT).and (measurable_intervalIntegrable_at ((measurable_const.sub hgr).inv) hT))

theorem measurable_cotInt_at {g : α → Angle}
    (hg : Measurable (fun p : α × ℝ≥0 => g p.1 p.2)) {T : α → ℝ≥0} (hT : Measurable T) :
    Measurable (fun x => cotInt (g x) (T x)) := by
  have h := (hg.comp (measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd))).div_const 2
  have hcot : Measurable (fun p : α × ℝ => Real.cot (g p.1 p.2.toNNReal/2)) := by
    simp only [Real.cot_eq_cos_div_sin]
    exact (Real.continuous_cos.measurable.comp h).div (Real.continuous_sin.measurable.comp h)
  exact measurable_intervalIntegral_at hcot hT

end IGBlueprint.Lib.N21_1Pair
