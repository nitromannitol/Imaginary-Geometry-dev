import IGBlueprint.Lib.N25_2Markov
import IGBlueprint.Lib.N21_1DiskMarginal

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open LQGMetric

theorem measurable_killedRadial : Measurable killedRadial := by
  apply measurable_comap_iff.2
  have he (a : CircleWord) : (killedRadial a).V=fun i _ => wordV a i := by
    funext i t
    by_cases hi : i<a.data.length
    · simp [killedRadial,wordV,CircleWord.v,hi,List.getElem?_eq_getElem]
    · have hge := Nat.le_of_not_gt hi
      simp [killedRadial,wordV,hi,List.getElem?_eq_none hge]
  have hcont (a : CircleWord) : decide (Continuous (killedRadial a).W ∧ ∀ i,Continuous ((killedRadial a).V i))=true :=
    decide_eq_true ⟨continuous_const,fun _ => continuous_const⟩
  change Measurable (fun a : CircleWord => ((killedRadial a).W,(killedRadial a).V,(killedRadial a).life,
    decide (Continuous (killedRadial a).W ∧ ∀ i,Continuous ((killedRadial a).V i))))
  have hcont' (a : CircleWord) : decide (Continuous (killedRadial a).W ∧ ∀ i,Continuous (fun _ : ℝ≥0 => wordV a i))=true :=
    decide_eq_true ⟨continuous_const,fun _ => continuous_const⟩
  simp only [he,hcont']
  refine (Measurable.of_eval fun t : ℝ≥0 => IGBlueprint.Lib.RMk.measurable_cw).prodMk ?_
  exact (Measurable.of_eval fun i => Measurable.of_eval fun t : ℝ≥0 => measurable_wordV i).prodMk
    (measurable_const.prodMk measurable_const)

/-- The initially killed joint fibers form one genuine measurable
probability kernel, including the prescribed absolute field law. -/
theorem measurable_killedDiskFiber (q C : ℝ) : Measurable fun a => killedDiskFiber a q C := by
  let ν := gffLaw dWin fun _ => (0:ℝ)
  haveI : IsProbabilityMeasure ν := IGBlueprint.Lib.N25_2.isProbabilityMeasure_gffLaw diskWin_admissible locallyIntegrableOn_zero
  have hr : Measurable (fun a : CircleWord => regular dWin (a.harmonic q C)) := by
    apply measurable_distOn_iff.2
    intro φ
    have he : (fun a : CircleWord => regular dWin (a.harmonic q C) φ)=fun a : CircleWord => ∫ z,a.harmonic q C z*φ z :=
      funext fun a => IGBlueprint.Lib.N25_2.regular_apply (locallyIntegrable_diskHarmonic a q C) φ
    rw [he]
    exact ((measurable_wordHarmonic q C).mul (φ.continuous.measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  let f (p : CircleWord × DiskField) := (killedRadial p.1,p.2+regular dWin (p.1.harmonic q C))
  have hf : Measurable f := by
    refine (measurable_killedRadial.comp measurable_fst).prodMk ?_
    exact measurable_distOn_iff.2 fun φ => ((measurable_distOn_apply φ).comp measurable_snd).add
      ((measurable_distOn_apply φ).comp (hr.comp measurable_fst))
  have he : (fun a => killedDiskFiber a q C)=fun a => ν.map (fun h => f (a,h)) := by
    funext a
    rw [killedDiskFiber,diskGffLaw_eq_map_add (locallyIntegrable_diskHarmonic a q C)]
    exact Measure.map_map (measurable_const.prodMk measurable_id : Measurable fun h : DiskField => (killedRadial a,h))
      (IGBlueprint.Lib.N25_2.measurable_add_fld _)
  rw [he]
  refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
  have hF : (fun a => (ν.map (fun h => f (a,h))) E)=fun a => ν (Prod.mk a ⁻¹' (f ⁻¹' E)) := by
    funext a
    have hm : Measurable (fun h : DiskField => f (a,h)) := hf.comp (measurable_const.prodMk measurable_id)
    exact Measure.map_apply hm hE
  rw [hF]
  exact measurable_measure_prodMk_left (hf hE)

theorem killedDiskFiber_probKernelOn (q C : ℝ) :
    ProbKernelOn {a : CircleWord | a.ordered ∧ a.killed} (fun a => killedDiskFiber a q C) := by
  refine ⟨⟨_,measurable_killedDiskFiber q C,fun _ _ => rfl⟩,fun a ha => ?_⟩
  haveI := IGBlueprint.Lib.N25_2.isProbabilityMeasure_gffLaw diskWin_admissible (locallyIntegrable_diskHarmonic a q C)
  unfold killedDiskFiber
  exact (Measure.isProbabilityMeasure_map_iff (measurable_const.prodMk measurable_id).aemeasurable).2 inferInstance

end IGBlueprint.Lib.N21_1Pair
