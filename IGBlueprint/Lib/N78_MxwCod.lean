import IGBlueprint.Lib.N78_MxwStp
import IGBlueprint.Lib.N78_McoCon
import IGBlueprint.Lib.N79_1FedRwfTop
import IGBlueprint.Lib.N7_3OnePass

/-!
# Node 78.1, `ChordStepB`: measure theory of the fibres

`exists_code`: the sections of a measurable set are read from a point of the Cantor space. `fibre_eq`: a measurable function of the condition with values in a standard space is
constant on almost every fibre (`Three` itself has no measurable diagonal). `restrict_law`: the conditional law on an event which has full mass in the fibre.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mxw
open IGBlueprint

/-- **The sections of a measurable set depend on countably many bits.** -/
theorem exists_code {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {M : Set (X × Y)} (hM : MeasurableSet M) :
    ∃ φ : X → ℕ → Bool, Measurable φ ∧ ∀ x x', φ x = φ x' → ∀ y, ((x, y) ∈ M ↔ (x', y) ∈ M) := by
  have hgen : (inferInstance : MeasurableSpace (X × Y)) = MeasurableSpace.generateFrom (image2 (· ×ˢ ·) {s : Set X | MeasurableSet s} {t : Set Y | MeasurableSet t}) :=
    generateFrom_prod.symm
  induction M, hM using MeasurableSpace.induction_on_inter hgen isPiSystem_prod with
  | empty => exact ⟨fun _ _ => false, measurable_const, fun _ _ _ y => by simp⟩
  | basic t ht =>
    obtain ⟨A, hA, B, -, rfl⟩ := ht
    refine ⟨fun x _ => decide (x ∈ A), measurable_pi_iff.2 fun _ => measurable_to_bool ?_, fun x x' h y => ?_⟩
    · convert (show MeasurableSet A from hA) using 1
      ext x; simp
    · have h1 : decide (x ∈ A) = decide (x' ∈ A) := congrFun h 0
      have h2 : x ∈ A ↔ x' ∈ A := by simpa using h1
      simp only [mem_prod, h2]
  | compl t _ ih =>
    obtain ⟨φ, h1, h2⟩ := ih
    exact ⟨φ, h1, fun x x' h y => not_congr (h2 x x' h y)⟩
  | iUnion f _ _ ih =>
    choose φ h1 h2 using ih
    refine ⟨fun x n => φ (Nat.unpair n).1 x (Nat.unpair n).2, measurable_pi_iff.2 fun n => (measurable_pi_apply _).comp (h1 _), fun x x' h y => ?_⟩
    have h3 : ∀ i, φ i x = φ i x' := fun i => funext fun k => by
      have := congrFun h (Nat.pair i k)
      simpa using this
    simp only [mem_iUnion]
    exact exists_congr fun i => h2 i x x' (h3 i) y

variable {Ω X Y Z : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace X] [MeasurableSpace Z] {P : Measure Ω} [IsFiniteMeasure P]

/-- A measurable reading of the condition is constant in the fibre, and almost sure facts hold there. -/
theorem fibre_eq [StandardBorelSpace Z] {F : Ω → X} (hF : Measurable F) {φ : X → Z} (hφ : Measurable φ) {Q : Ω → Prop} (h : ∀ᵐ ω ∂P, Q ω) :
    ∀ᵐ ω₀ ∂P, ∀ᵐ ω ∂condDistrib id F P (F ω₀), φ (F ω) = φ (F ω₀) ∧ Q ω := by
  refine ae_of_ae_map (p := fun c => ∀ᵐ ω ∂condDistrib id F P c, φ (F ω) = φ c ∧ Q ω) hF.aemeasurable ?_
  refine Measure.ae_ae_of_ae_compProd (p := fun q : X × Ω => φ (F q.2) = φ q.1 ∧ Q q.2) ?_
  rw [compProd_map_condDistrib hF.aemeasurable aemeasurable_id]
  have h1 : ∀ᵐ q ∂P.map fun ω => (F ω, id ω), φ (F q.2) = φ q.1 :=
    (ae_map_iff (hF.prodMk measurable_id).aemeasurable (measurableSet_eq_fun (hφ.comp (hF.comp measurable_snd)) (hφ.comp measurable_fst))).2 (.of_forall fun _ => rfl)
  have h2 : (P.map fun ω => (F ω, id ω)).map Prod.snd = P := by
    rw [Measure.map_map measurable_snd (hF.prodMk measurable_id)]; exact Measure.map_id
  rw [← h2] at h
  exact h1.and (ae_of_ae_map measurable_snd.aemeasurable h)

/-- **The conditional law on an event.** Where the event has full mass in the fibre, the conditional law under the restricted measure is the image of the fibre law. -/
theorem restrict_law [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] {F : Ω → X} (hF : Measurable F) {A : Set Ω} (hA : NullMeasurableSet A P)
    {G : Ω → Y} (hG : AEMeasurable G (P.restrict A)) :
    ∀ᵐ ω₀ ∂P, (∀ᵐ ω ∂condDistrib id F P (F ω₀), ω ∈ A) → condDistrib G F (P.restrict A) (F ω₀) = (condDistrib id F P (F ω₀)).map G := by
  obtain ⟨A', hsub, hA', hAe⟩ := hA.exists_measurable_subset_ae_eq
  have hr : P.restrict A = P.restrict A' := Measure.restrict_congr_set hAe.symm
  set κ := condDistrib id F P with hκ
  set B : Set X := {c | κ c A'ᶜ = 0} with hB
  have hBm : MeasurableSet B := (κ.measurable_coe hA'.compl) (measurableSet_singleton 0)
  obtain ⟨G', hG'm, hGG'⟩ := id hG
  have hGe : ∀ᵐ ω ∂P, ω ∈ A' → G ω = G' ω := by
    rw [hr] at hGG'
    exact (ae_restrict_iff' hA').1 hGG'
  -- on the good conditions the event is sure
  have hfull : ∀ᵐ ω ∂P, F ω ∈ B → ω ∈ A' := by
    have h1 : P (F ⁻¹' B ∩ A'ᶜ) = 0 := by
      have g := (N21_2.given_condDistrib (P := P) hF.aemeasurable (aemeasurable_id (μ := P))).2.2.2.2 B A'ᶜ hBm hA'.compl
      have e : {ω | F ω ∈ B ∧ id ω ∈ A'ᶜ} = F ⁻¹' B ∩ A'ᶜ := rfl
      rw [e] at g
      rw [g]
      exact setLIntegral_eq_zero (hF hBm) fun ω hω => hω
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with ω h2 h3
    by_contra h4
    exact h2 ⟨h3, h4⟩
  have hres : (P.restrict A).restrict (F ⁻¹' B) = P.restrict (F ⁻¹' B) := by
    rw [hr, Measure.restrict_restrict (hF hBm)]
    refine Measure.restrict_congr_set ?_
    filter_upwards [hfull] with ω h
    exact propext ⟨fun h1 => h1.1, fun h1 => ⟨h1, h h1⟩⟩
  have hF1 : AEMeasurable F (P.restrict A) := hF.aemeasurable
  have g1 := N7_3OnePass.given_restrict_preimage (N21_2.given_condDistrib hF1 hG) hBm
  rw [hres] at g1
  have g2 : Given P F G' (κ.map G') := by
    have h1 := N21_2.given_condDistrib (P := P) hF.aemeasurable (aemeasurable_id (μ := P))
    refine ⟨h1.1, hG'm.aemeasurable, (κ.map G').measurable.aemeasurable, ?_, fun S T hS hT => ?_⟩
    · have : IsMarkovKernel (κ.map G') := Kernel.IsMarkovKernel.map _ hG'm
      exact ae_of_all _ fun x => inferInstance
    · have h2 := h1.2.2.2.2 S (G' ⁻¹' T) hS (hG'm hT)
      refine Eq.trans h2 ?_
      refine lintegral_congr fun ω => ?_
      rw [Kernel.map_apply' _ hG'm _ hT]
  have g3 := N7_3OnePass.given_restrict_preimage g2 hBm
  have hGG : G =ᵐ[P.restrict (F ⁻¹' B)] G' := by
    refine (ae_restrict_iff' (hF hBm)).2 ?_
    filter_upwards [hGe, hfull] with ω h1 h2 h3
    exact h1 (h2 h3)
  have g4 := N7_3OnePass.given_congr_ae g3 (Filter.EventuallyEq.refl _ F) hGG.symm
  have : IsMarkovKernel (κ.map G') := Kernel.IsMarkovKernel.map _ hG'm
  have key := (ae_restrict_iff' (hF hBm)).1 (N21_2.given_kernel_unique g1 g4)
  have hfib := fibre_eq (Z := Unit) (P := P) hF (φ := fun _ => ()) measurable_const (hGe.and (show ∀ᵐ ω ∂P, ω ∈ A → ω ∈ A' from hAe.mono fun ω h h1 => (Eq.mpr h h1 : ω ∈ A')))
  filter_upwards [key, hfib] with ω₀ h1 h2 h3
  have h4 : ∀ᵐ ω ∂κ (F ω₀), ω ∈ A' := by
    filter_upwards [h2, h3] with ω h5 h6 using h5.2.2 h6
  rw [h1 (show κ (F ω₀) A'ᶜ = 0 from h4), Kernel.map_apply _ hG'm]
  refine Measure.map_congr ?_
  filter_upwards [h2, h4] with ω h5 h6 using (h5.2.1 h6).symm

end IGBlueprint.Lib.N78_Mxw
