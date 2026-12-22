import IGBlueprint.Lib.N27_1FinBcA
import IGBlueprint.Lib.N27_1Q16

/-!
# Node 27.1: conditional laws for the last step

`indep_code`: conditionally independent coordinates stay so after a measurable map of each. `pair_given`:
given the field and the first member, another member has its conditional law given the field alone.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal unitInterval

namespace IGBlueprint.Lib.N27_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N21_2Fin (GivenL)

variable {Ω X A C : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace C]

theorem indep_code {P : Measure Ω} {h : Ω → X} {δ : Ω → ℕ → A} (hI : IndependentOver P h δ) {φ : A → C}
    (hφ : Measurable φ) : IndependentOver P h fun x i => φ (δ x i) := by
  obtain ⟨K, ⟨h1, h2, h3, h4, h5⟩, h6⟩ := hI
  have hT : Measurable fun (z : ℕ → A) i => φ (z i) :=
    measurable_pi_iff.2 fun i => hφ.comp (measurable_pi_apply i)
  refine ⟨fun x => (K x).map fun (z : ℕ → A) i => φ (z i), ⟨h1, hT.comp_aemeasurable h2,
    (Measure.measurable_map _ hT).comp_aemeasurable h3, ?_, fun B D hB hD => ?_⟩, ?_⟩
  · filter_upwards [h4] with x hx
    exact (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 hx
  · simp only [Measure.map_apply hT hD]
    exact h5 B _ hB (hT hD)
  · filter_upwards [h6] with x hx
    have h7 : iIndepFun (fun i (z : ℕ → A) => φ (z i)) (K x) := hx.comp (fun _ => φ) fun _ => hφ
    refine iIndepFun_iff_measure_inter_preimage_eq_mul.2 fun S sets hS => ?_
    have h8 := iIndepFun_iff_measure_inter_preimage_eq_mul.1 h7 S hS
    have h9 : MeasurableSet (⋂ i ∈ S, (fun z : ℕ → C => z i) ⁻¹' sets i) :=
      S.measurableSet_biInter fun i hi => (measurable_pi_apply i) (hS i hi)
    rw [Measure.map_apply hT h9]
    have h10 : ∀ i ∈ S, ((K x).map fun z i => φ (z i)) ((fun z : ℕ → C => z i) ⁻¹' sets i) =
        K x ((fun z : ℕ → A => φ (z i)) ⁻¹' sets i) := fun i hi => by
      rw [Measure.map_apply hT ((measurable_pi_apply i) (hS i hi))]; rfl
    rw [Finset.prod_congr rfl h10, ← h8]
    congr 1
    ext z; simp

theorem pair_given [Nonempty A] [StandardBorelSpace A] {P : Measure Ω} [IsProbabilityMeasure P] {g : Ω → X}
    {δ : Ω → ℕ → A} (hg : Measurable g) (hδ : Measurable δ) (hI : IndependentOver P g δ) {κ : ℕ → Kernel X A}
    [∀ j, IsMarkovKernel (κ j)] (hκ : ∀ j, GivenL P g (fun ω => δ ω (j + 1)) (κ j)) (j : ℕ) :
    GivenL P (fun ω => (g ω, δ ω 0)) (fun ω => δ ω (j + 1)) ((κ j).comap Prod.fst measurable_fst) := by
  choose f hf hfκ using fun j => (κ j).exists_measurable_map_eq_unitInterval
  have hlaw := N27_5FinLR.family_law hI (Φ := fun _ a => a) (fun _ => measurable_id) hκ hf hfκ
  have hπ : Measurable fun ω => (g ω, δ ω 0) := hg.prodMk ((measurable_pi_apply 0).comp hδ)
  have hm : ∀ i, Measurable fun ω => δ ω i := fun i => (measurable_pi_apply i).comp hδ
  have hall : Measurable fun ω => ((g ω, δ ω 0), fun j => δ ω (j + 1)) :=
    hπ.prodMk (measurable_pi_iff.2 fun j => hm (j + 1))
  have hΨ : Measurable fun p : (X × A) × (ℕ → I) => (p.1, fun j => f j p.1.1 (p.2 j)) :=
    measurable_fst.prodMk (measurable_pi_iff.2 fun j => (hf j).comp
      (measurable_fst.fst.prodMk ((measurable_pi_apply j).comp measurable_snd)))
  have : IsProbabilityMeasure (P.map fun ω => (g ω, δ ω 0)) :=
    (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).2 inferInstance
  refine ⟨hπ.aemeasurable, (hm _).aemeasurable, fun w hw => ?_⟩
  have hv : Measurable fun p : (X × A) × (ℕ → A) => w (p.1, p.2 j) :=
    hw.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
  have h1 : ∫⁻ ω, w ((g ω, δ ω 0), δ ω (j + 1)) ∂P =
      ∫⁻ p, w (p.1, p.2 j) ∂P.map fun ω => ((g ω, δ ω 0), fun j => δ ω (j + 1)) :=
    (lintegral_map hv hall).symm
  rw [h1, hlaw, lintegral_map hv hΨ]
  refine (lintegral_prod (fun a : (X × A) × (ℕ → I) => w (a.1, f j a.1.1 (a.2 j)))
    (hv.comp hΨ).aemeasurable).trans ?_
  have h2 : ∀ y : X × A, ∫⁻ u, w (y, f j y.1 (u j)) ∂Measure.infinitePi (fun _ : ℕ => (volume : Measure I)) =
      ∫⁻ c, w (y, c) ∂κ j y.1 := fun y => by
    have h3 : Measurable fun t : I => w (y, f j y.1 t) :=
      (hw.comp measurable_prodMk_left).comp ((hf j).comp measurable_prodMk_left)
    have h4 : (Measure.infinitePi fun _ : ℕ => (volume : Measure I)).map (fun u => u j) = volume :=
      Measure.infinitePi_map_eval (fun _ : ℕ => (volume : Measure I)) j
    have e1 : ∫⁻ c, w (y, c) ∂(volume : Measure I).map (f j y.1) = ∫⁻ t, w (y, f j y.1 t) :=
      lintegral_map (hw.comp measurable_prodMk_left) ((hf j).comp measurable_prodMk_left)
    have e2 := lintegral_map (μ := Measure.infinitePi fun _ : ℕ => (volume : Measure I)) h3 (measurable_pi_apply j)
    rw [h4] at e2
    rw [← hfκ j y.1]
    exact e2.symm.trans e1.symm
  refine (lintegral_congr h2).trans ?_
  have h5 : Measurable fun y : X × A => ∫⁻ c, w (y, c) ∂κ j y.1 :=
    hw.lintegral_kernel_prod_right' (κ := (κ j).comap Prod.fst measurable_fst)
  exact lintegral_map h5 hπ

/-- Almost sure properties of the data pass to the fibres. -/
theorem ae_fibre' [StandardBorelSpace Ω] [StandardBorelSpace X] [StandardBorelSpace C] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Ω → X} {G : Ω → C} (hF : Measurable F) (hG : Measurable G) {K : Kernel X C}
    [IsMarkovKernel K] (hK : GivenL P F G K) {p : X × C → Prop} (hp : ∀ᵐ x ∂P, p (F x, G x)) :
    ∀ᵐ x ∂P, ∀ᵐ w ∂K (F x), p (F x, w) :=
  ae_of_ae_map (p := fun v => ∀ᵐ w ∂K v, p (v, w)) hF.aemeasurable (N27_1Q16.ae_kernel hF hG hK hp)

end IGBlueprint.Lib.N27_1Fin
