import IGBlueprint.Lib.N20_0SampleLaw
import IGBlueprint.Lib.N20_0RecordWord

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real ENNReal Classical

namespace IGBlueprint.Lib.N20_0

/-- Measurable plane paths on the continuity locus of the frozen observation. -/
def planeCont : Set PlaneRay :=
  {a | (Continuous a.U ∧ Continuous a.η) ∧ Continuous a.X}

theorem measurableSet_planeCont : MeasurableSet planeCont := by
  have h₁ : Measurable (fun a : PlaneRay => decide (Continuous a.U ∧ Continuous a.η)) :=
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).comp measurable_planeTuple
  have h₂ : Measurable (fun a : PlaneRay => decide (Continuous a.X)) :=
    (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).comp measurable_planeTuple
  have he : planeCont = {a | decide (Continuous a.U ∧ Continuous a.η) = true} ∩ {a | decide (Continuous a.X) = true} := by
    ext a; simp [planeCont]
  rw [he]
  exact (measurableSet_eq_fun h₁ measurable_const).inter (measurableSet_eq_fun h₂ measurable_const)

/-- A measurable continuous version of evaluation, including off the continuity
locus. The same version is used for the record and continued radial path. -/
def planeContinuous (a : PlaneRay) : PlaneRay :=
  if a ∈ planeCont then a else ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩

theorem measurable_planeContinuous : Measurable planeContinuous :=
  measurable_id.ite measurableSet_planeCont measurable_const

theorem planeContinuous_cont (a : PlaneRay) : planeContinuous a ∈ planeCont := by
  by_cases ha : a ∈ planeCont
  · simpa [planeContinuous, ha] using ha
  · simp only [planeContinuous, if_neg ha]
    exact ⟨⟨continuous_const, continuous_const⟩, continuous_const⟩

theorem measurable_planeEval {Ω : Type} [MeasurableSpace Ω] {R : Ω → PlaneRay}
    (hR : Measurable R) (hc : ∀ ω, R ω ∈ planeCont) {s : Ω → ℝ} (hs : Measurable s) :
    Measurable (fun ω => (R ω).U (s ω)) ∧ Measurable (fun ω => (R ω).X (s ω)) ∧
      Measurable (fun ω => (R ω).η (s ω)) := by
  have hU : Measurable (Function.uncurry fun t ω => (R ω).U t) :=
    measurable_uncurry_of_continuous_of_measurable (fun ω => (hc ω).1.1)
      (fun t => (measurable_pi_apply t).comp (measurable_planeU.comp hR))
  have hX : Measurable (Function.uncurry fun t ω => (R ω).X t) :=
    measurable_uncurry_of_continuous_of_measurable (fun ω => (hc ω).2)
      (fun t => (measurable_pi_apply t).comp (measurable_planeX.comp hR))
  have hη : Measurable (Function.uncurry fun t ω => (R ω).η t) :=
    measurable_uncurry_of_continuous_of_measurable (fun ω => (hc ω).1.2)
      (fun t => (measurable_pi_apply t).comp (measurable_planeη.comp hR))
  exact ⟨hU.comp (hs.prodMk measurable_id), hX.comp (hs.prodMk measurable_id), hη.comp (hs.prodMk measurable_id)⟩

theorem measurable_record_of_cont {Ω : Type} [MeasurableSpace Ω] {R : Ω → PlaneRay}
    (hR : Measurable R) (hc : ∀ ω, R ω ∈ planeCont) {s : Ω → ℝ} (hs : Measurable s) (ρ : ℝ) :
    Measurable (fun ω => (R ω).record ρ (s ω)) := by
  have hcis : Continuous cis := by unfold cis; fun_prop
  have hU := (measurable_planeEval hR hc hs).1
  have hX := (measurable_planeEval hR hc hs).2.1
  have hw : Measurable (fun ω => (R ω).w (s ω)) :=
    (Complex.measurable_arg.comp (hcis.measurable.comp hU)).neg
  have hp : Measurable (fun ω => (R ω).past (s ω)) := by
    apply Measurable.of_eval
    intro t
    obtain ⟨hU', hX', hη'⟩ := measurable_planeEval hR hc ((measurable_const : Measurable (fun _ : Ω => t)).min hs)
    exact (hcis.measurable.comp hU').prodMk (hX'.prodMk hη')
  exact hs.prodMk (hp.prodMk ((measurable_reciprocalWord ρ).comp (hw.prodMk (hw.sub hX))))

theorem measurable_inward_of_cont {Ω : Type} [MeasurableSpace Ω] {R : Ω → PlaneRay}
    (hR : Measurable R) (hc : ∀ ω, R ω ∈ planeCont) {s : Ω → ℝ} (hs : Measurable s) :
    Measurable (fun ω => (R ω).inward (s ω)) := by
  have hcis : Continuous cis := by unfold cis; fun_prop
  have hU := (measurable_planeEval hR hc hs).1
  have hw : Measurable (fun ω => (R ω).w (s ω)) :=
    (Complex.measurable_arg.comp (hcis.measurable.comp hU)).neg
  have hW (t : ℝ≥0) : Measurable (fun ω => ((R ω).inward (s ω)).W t) :=
    hw.sub ((measurable_planeEval hR hc (hs.add_const (t : ℝ))).1.sub hU)
  have hV (i : ℕ) (t : ℝ≥0) : Measurable (fun ω => ((R ω).inward (s ω)).V i t) := by
    by_cases hi : i = 0
    · simp only [PlaneRay.inward, hi, if_true]
      exact (hW t).sub (measurable_planeEval hR hc (hs.add_const (t : ℝ))).2.1
    · simp [PlaneRay.inward, hi]
  have hcont (ω : Ω) : Continuous ((R ω).inward (s ω)).W ∧ ∀ i, Continuous (((R ω).inward (s ω)).V i) := by
    have hcw : Continuous ((R ω).inward (s ω)).W :=
      continuous_const.sub (((hc ω).1.1.comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const)
    refine ⟨hcw, fun i => ?_⟩
    by_cases hi : i = 0
    · subst i
      change Continuous (fun t : ℝ≥0 => ((R ω).inward (s ω)).W t - (R ω).X (s ω + (t : ℝ)))
      exact hcw.sub (show Continuous (fun t : ℝ≥0 => (R ω).X (s ω + (t : ℝ))) from
        (hc ω).2.comp (continuous_const.add NNReal.continuous_coe))
    · simp only [PlaneRay.inward, if_neg hi]
      exact continuous_const
  apply measurable_comap_iff.2
  change Measurable (fun ω => (((R ω).inward (s ω)).W, ((R ω).inward (s ω)).V,
    ((R ω).inward (s ω)).life, decide (Continuous ((R ω).inward (s ω)).W ∧ ∀ i, Continuous (((R ω).inward (s ω)).V i))))
  simp only [hcont, decide_true]
  exact (Measurable.of_eval hW).prodMk ((Measurable.of_eval fun i => Measurable.of_eval (hV i)).prodMk
    (measurable_const.prodMk measurable_const))

theorem aemeasurable_plane_record {P : Measure PlaneRay} (hP : ∀ᵐ a ∂P, a ∈ planeCont)
    {s : PlaneRay → ℝ} (hs : AEMeasurable s P) (ρ : ℝ) : AEMeasurable (fun a => a.record ρ (s a)) P := by
  refine (measurable_record_of_cont measurable_planeContinuous planeContinuous_cont hs.measurable_mk ρ).aemeasurable.congr ?_
  filter_upwards [hP, hs.ae_eq_mk] with a ha he
  rw [← he, planeContinuous, if_pos ha]

theorem aemeasurable_plane_inward {P : Measure PlaneRay} (hP : ∀ᵐ a ∂P, a ∈ planeCont)
    {s : PlaneRay → ℝ} (hs : AEMeasurable s P) : AEMeasurable (fun a => a.inward (s a)) P := by
  refine (measurable_inward_of_cont measurable_planeContinuous planeContinuous_cont hs.measurable_mk).aemeasurable.congr ?_
  filter_upwards [hP, hs.ae_eq_mk] with a ha he
  rw [← he, planeContinuous, if_pos ha]

end IGBlueprint.Lib.N20_0
