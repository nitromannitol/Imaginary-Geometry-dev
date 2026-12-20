import IGBlueprint.Lib.N20_0View

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real Classical

namespace IGBlueprint.Lib.N20_0

/-- The observable coordinates defining the measurable space of plane rays. -/
theorem measurable_planeTuple : Measurable (fun a : PlaneRay =>
    (a.U, a.X, a.η, decide (Continuous a.U ∧ Continuous a.η), decide (Continuous a.X))) :=
  Measurable.of_comap_le le_rfl

theorem measurable_planeU : Measurable (fun a : PlaneRay => a.U) :=
  measurable_fst.comp measurable_planeTuple

theorem measurable_planeX : Measurable (fun a : PlaneRay => a.X) :=
  (measurable_fst.comp measurable_snd).comp measurable_planeTuple

theorem measurable_planeη : Measurable (fun a : PlaneRay => a.η) :=
  (measurable_fst.comp (measurable_snd.comp measurable_snd)).comp measurable_planeTuple

/-- Generation implies continuity of the whole angular driver and the physical
trace on the original real clock. -/
theorem continuous_of_generated {a : PlaneRay} (ha : a.generated) : Continuous a.U ∧ Continuous a.η := by
  refine ⟨continuous_iff_continuousAt.2 fun s => ?_, continuous_iff_continuousAt.2 fun s => ?_⟩
  · exact ((ha (s + 1)).2.1 s (show s ≤ s + 1 by linarith)).continuousAt (Iic_mem_nhds (by linarith))
  · exact ((ha (s + 1)).2.2.1 s (show s ≤ s + 1 by linarith)).continuousAt (Iic_mem_nhds (by linarith))

/-- Measurable raw path coordinates and their almost sure continuity suffice
for an almost everywhere measurable plane ray in the frozen observation space. -/
theorem exists_measurable_plane_version {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {R : Ω → PlaneRay}
    (hmU : Measurable (fun ω => (R ω).U)) (hmX : Measurable (fun ω => (R ω).X))
    (hmη : Measurable (fun ω => (R ω).η))
    (hcont : ∀ᵐ ω ∂P, (Continuous (R ω).U ∧ Continuous (R ω).η) ∧ Continuous (R ω).X) :
    ∃ R' : Ω → PlaneRay, Measurable R' ∧
      (∀ ω, (Continuous (R' ω).U ∧ Continuous (R' ω).η) ∧ Continuous (R' ω).X) ∧ R =ᵐ[P] R' := by
  let E := (toMeasurable P {ω | ¬((Continuous (R ω).U ∧ Continuous (R ω).η) ∧ Continuous (R ω).X)})ᶜ
  have hEm : MeasurableSet E := (measurableSet_toMeasurable _ _).compl
  have hEa : ∀ᵐ ω ∂P, ω ∈ E := by
    rw [ae_iff, show {ω | ω ∉ E} = toMeasurable P {ω | ¬((Continuous (R ω).U ∧ Continuous (R ω).η) ∧ Continuous (R ω).X)} by
      ext ω; simp [E], measure_toMeasurable]
    exact ae_iff.1 hcont
  have hEc (ω : Ω) (hω : ω ∈ E) : (Continuous (R ω).U ∧ Continuous (R ω).η) ∧ Continuous (R ω).X := by
    by_contra h
    exact hω (subset_toMeasurable _ _ h)
  let z : PlaneRay := ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩
  let R' (ω : Ω) := if ω ∈ E then R ω else z
  have hu : Measurable (fun ω => (R' ω).U) := by
    rw [show (fun ω => (R' ω).U) = fun ω => if ω ∈ E then (R ω).U else z.U by
      funext ω; by_cases hw : ω ∈ E <;> simp [R', hw]]
    exact Measurable.ite hEm hmU measurable_const
  have hx : Measurable (fun ω => (R' ω).X) := by
    rw [show (fun ω => (R' ω).X) = fun ω => if ω ∈ E then (R ω).X else z.X by
      funext ω; by_cases hw : ω ∈ E <;> simp [R', hw]]
    exact Measurable.ite hEm hmX measurable_const
  have hη : Measurable (fun ω => (R' ω).η) := by
    rw [show (fun ω => (R' ω).η) = fun ω => if ω ∈ E then (R ω).η else z.η by
      funext ω; by_cases hw : ω ∈ E <;> simp [R', hw]]
    exact Measurable.ite hEm hmη measurable_const
  have hc (ω : Ω) : (Continuous (R' ω).U ∧ Continuous (R' ω).η) ∧ Continuous (R' ω).X := by
    by_cases hω : ω ∈ E
    · simpa only [R', if_pos hω] using hEc ω hω
    · simp only [R', if_neg hω, z]
      exact ⟨⟨continuous_const, continuous_const⟩, continuous_const⟩
  have hm : Measurable R' := by
    apply measurable_comap_iff.2
    have he : (fun ω => ((R' ω).U, (R' ω).X, (R' ω).η,
        decide (Continuous (R' ω).U ∧ Continuous (R' ω).η), decide (Continuous (R' ω).X))) =
        fun ω => ((R' ω).U, (R' ω).X, (R' ω).η, true, true) := by
      funext ω; simp [hc ω]
    change Measurable (fun ω => ((R' ω).U, (R' ω).X, (R' ω).η,
        decide (Continuous (R' ω).U ∧ Continuous (R' ω).η), decide (Continuous (R' ω).X)))
    rw [he]
    exact hu.prodMk (hx.prodMk (hη.prodMk measurable_const))
  exact ⟨R', hm, hc, hEa.mono fun _ hw => (if_pos hw).symm⟩

theorem aemeasurable_plane_of_paths {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {R : Ω → PlaneRay}
    (hmU : Measurable (fun ω => (R ω).U)) (hmX : Measurable (fun ω => (R ω).X))
    (hmη : Measurable (fun ω => (R ω).η))
    (hcont : ∀ᵐ ω ∂P, (Continuous (R ω).U ∧ Continuous (R ω).η) ∧ Continuous (R ω).X) :
    AEMeasurable R P := by
  obtain ⟨R', hm, -, he⟩ := exists_measurable_plane_version hmU hmX hmη hcont
  exact ⟨R', hm, he⟩

/-- The shifted plane ray is measurable almost everywhere under a measure
concentrated on continuous generated rays. -/
theorem aemeasurable_viewedAt {P : Measure PlaneRay} (hP : ∀ᵐ a ∂P, a.generated ∧ Continuous a.X) (s : ℝ) :
    AEMeasurable (fun a => a.viewedAt s) P := by
  have hcis : Continuous cis := by unfold cis; fun_prop
  have hfrac : Measurable fracTurn := Complex.measurable_arg.comp hcis.measurable
  have hU (t : ℝ) : Measurable (fun a : PlaneRay => a.U t) := (measurable_pi_apply t).comp measurable_planeU
  apply aemeasurable_plane_of_paths
  · exact Measurable.of_eval fun t => (hfrac.comp (hU s)).add ((hU (t+s)).sub (hU s))
  · exact Measurable.of_eval fun t => (measurable_pi_apply (t+s)).comp measurable_planeX
  · exact Measurable.of_eval fun t => measurable_const.mul ((measurable_pi_apply (t+s)).comp measurable_planeη)
  · exact hP.mono fun a ha => ⟨continuous_of_generated (generated_viewedAt ha.1 s),
      ha.2.comp (continuous_id.add continuous_const)⟩

end IGBlueprint.Lib.N20_0
