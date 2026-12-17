import IGBlueprint.Lib.PlaneIndex
import IGBlueprint.Lib.N29_1AlignmentOrbit
import IGBlueprint.Lib.N29_1Sampling

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Set ProbabilityTheory

namespace IGBlueprint.Lib.N29_2

open IGBlueprint N29_1

/-- A measurable change of the observed variable pushes forward its conditional law. -/
theorem given_comp_output {Ω X Y Z : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] {P : Measure Ω} {F : Ω → X} {G : Ω → Y}
    {Q : X → Measure Y} (h : Given P F G Q) {T : Y → Z} (hT : Measurable T) :
    Given P F (T ∘ G) (fun x => (Q x).map T) := by
  obtain ⟨hF, hG, hQ, hprob, hrect⟩ := h
  refine ⟨hF, hT.comp_aemeasurable hG, (Measure.measurable_map T hT).comp_aemeasurable hQ, ?_, ?_⟩
  · filter_upwards [hprob] with x hx
    exact (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 hx
  · intro A B hA hB
    have he := hrect A (T ⁻¹' B) hA (hB.preimage hT)
    change P {ω | F ω ∈ A ∧ G ω ∈ T ⁻¹' B} = _
    rw [he]
    exact lintegral_congr fun ω => (Measure.map_apply hT hB).symm

/-- Measurably transforming an injectively selected family of coordinates preserves
conditional independence given the original field. -/
theorem independentOver_precomp_map {Ω X Y Z ι κ : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] {P : Measure Ω} {F : Ω → X} {G : Ω → ι → Y}
    (h : IndependentOver P F G) (π : κ → ι) (hπ : Function.Injective π) (A : κ → Y → Z) (hm : ∀ i, Measurable (A i)) :
    IndependentOver P F (fun ω i => A i (G ω (π i))) := by
  classical
  obtain ⟨Q, hQ, hInd⟩ := h
  let T : (ι → Y) → (κ → Z) := fun y i => A i (y (π i))
  have hT : Measurable T := measurable_pi_iff.2 fun i => (hm i).comp (measurable_pi_apply (π i))
  refine ⟨fun x => (Q x).map T, given_comp_output hQ hT, ?_⟩
  filter_upwards [hInd] with x hx
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S B hB
  have hmB (i : κ) (hi : i ∈ S) : MeasurableSet ((fun z : κ → Z => z i) ⁻¹' B i) :=
    (hB i hi).preimage (measurable_pi_apply i)
  have hI : MeasurableSet (⋂ i ∈ S, (fun z : κ → Z => z i) ⁻¹' B i) :=
    MeasurableSet.biInter S.countable_toSet hmB
  have hInd' := (iIndepFun.precomp hπ hx).comp A hm
  have he := hInd'.measure_inter_preimage_eq_mul S hB
  rw [Measure.map_apply hT hI]
  have hs : T ⁻¹' (⋂ i ∈ S, (fun z : κ → Z => z i) ⁻¹' B i) =
      ⋂ i ∈ S, (fun y : ι → Y => A i (y (π i))) ⁻¹' B i := by ext y; simp [T]
  rw [hs]
  simp only [Function.comp_def] at he
  rw [he]
  apply Finset.prod_congr rfl
  intro i hi
  exact (Measure.map_apply hT (hmB i hi)).symm

/-- Applying a measurable operation separately to each observed coordinate preserves
conditional independence given the original field. -/
theorem independentOver_coordinate_map {Ω X Y Z ι : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] {P : Measure Ω} {F : Ω → X} {G : Ω → ι → Y}
    (h : IndependentOver P F G) (A : ι → Y → Z) (hm : ∀ i, Measurable (A i)) :
    IndependentOver P F (fun ω i => A i (G ω i)) :=
  independentOver_precomp_map h id Function.injective_id A hm

/-- Reordering an injectively selected subfamily preserves the plane sampling law. -/
theorem rayFamily_precomp {Ω ι κ : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : Seed}
    {θ : ι → ℝ} {h : Ω → PlaneField} {γ : Ω → ι → Ray}
    (hg : RayFamily (.plane p.r) p P (fun _ => 0) θ h γ) (π : κ → ι) (hπ : Function.Injective π) :
    RayFamily (.plane p.r) p P (fun _ => 0) (θ ∘ π) h (fun x i => γ x (π i)) :=
  ⟨hg.1, hg.2.1, hg.2.2.1, fun i => hg.2.2.2.1 (π i),
    independentOver_precomp_map hg.2.2.2.2 π hπ (fun _ => id) fun _ => measurable_id⟩

/-- Adding any signed integral number of angular periods to a sampled plane ray shifts its
stored deck by that integer. Generatedness of the entrance history is explicit. -/
theorem raySample_reindex {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : Seed}
    (hp : p.good) (hσ : p.σ ≠ 0) {θ : ℝ} {h : Ω → PlaneField} {γ : Ω → Ray}
    (hs : RaySample (.plane p.r) p P 0 θ h γ)
    (hgen : ∀ᵐ y ∂entrance p, y.1.generated) (j : ℤ) :
    RaySample (.plane p.r) p P 0 (θ + (j : ℝ) * (p.r / p.σ)) h (fun ω => Ray.addIndex (γ ω) j) := by
  obtain ⟨hz, hγ, hs⟩ := hs
  refine ⟨hz, (PlaneTurn.measurable_ray_addIndex j).comp_aemeasurable hγ, ?_⟩
  simp only [show (Background.plane p.r).U = ⊤ from rfl, ite_true] at hs ⊢
  obtain ⟨e, hlaw, hsample⟩ := hs
  let H := fun ω => moveField ⊤ 0 (θ * p.σ) (h ω)
  have hshift (ω : Ω) : moveField ⊤ 0 ((θ + (j : ℝ) * (p.r/p.σ)) * p.σ) (h ω) =
      shift (H ω) ((j : ℝ) * p.r) := by
    unfold H
    rw [moveField_plane_zero, moveField_plane_zero, N25_2Pin.shift_shift]
    congr 1
    field_simp
  have hred (ω : Ω) : reduceField p.r (moveField ⊤ 0 ((θ + (j : ℝ) * (p.r/p.σ)) * p.σ) (h ω)) =
      reduceField p.r (H ω) := by
    rw [hshift]
    exact (N21_2.reduce_eq_iff.2 ⟨j, rfl⟩).symm
  refine ⟨e, ?_, ?_⟩
  · have heq : (fun ω => (e ω, reduceField p.r (moveField ⊤ 0 ((θ + (j : ℝ) * (p.r/p.σ)) * p.σ) (h ω)))) =
        fun ω => (e ω, reduceField p.r (H ω)) := funext fun ω => Prod.ext rfl (hred ω)
    change HasLawOn P (fun ω : Ω => (e ω, reduceField p.r (moveField ⊤ 0 ((θ + (j : ℝ) * (p.r/p.σ)) * p.σ) (h ω)))) (entrance p)
    rw [heq]
    exact hlaw
  · have hgen' : ∀ᵐ ω ∂P, (e ω).generated := by
      refine ae_of_ae_map hlaw.1 (p := fun y : PlanePair p => y.1.generated) ?_
      rwa [hlaw.2]
    filter_upwards [hgen', hsample] with ω he hsa
    obtain ⟨i, hi, hseq⟩ := hsa
    refine ⟨i+j, ?_, ?_⟩
    · change ((e ω).addIndex (i+j)).aligned p (moveField ⊤ 0 ((θ + (j : ℝ) * (p.r/p.σ)) * p.σ) (h ω))
      rw [hshift]
      exact aligned_add_int (N24_5Ray.atTip_of_generated he 0).1 hi j
    · rw [hseq, PlaneTurn.sequence_addIndex, PlaneTurn.addIndex_addIndex]

/-- Independent plane families survive separate integer-period changes at their angles. -/
theorem rayFamily_reindex {Ω ι : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : Seed} (hp : p.good)
    (hσ : p.σ ≠ 0) {θ : ι → ℝ} {h : Ω → PlaneField} {γ : Ω → ι → Ray}
    (hg : RayFamily (.plane p.r) p P (fun _ => 0) θ h γ)
    (hgen : ∀ᵐ y ∂entrance p, y.1.generated) (j : ι → ℤ) :
    RayFamily (.plane p.r) p P (fun _ => 0) (fun i => θ i + (j i : ℝ) * (p.r / p.σ)) h
      (fun ω i => Ray.addIndex (γ ω i) (j i)) :=
  ⟨hg.1, hg.2.1, hg.2.2.1, fun i => raySample_reindex hp hσ (hg.2.2.2.1 i) hgen (j i),
    independentOver_coordinate_map hg.2.2.2.2 (fun i γ => Ray.addIndex γ (j i))
      (fun i => PlaneTurn.measurable_ray_addIndex (j i))⟩

end IGBlueprint.Lib.N29_2
