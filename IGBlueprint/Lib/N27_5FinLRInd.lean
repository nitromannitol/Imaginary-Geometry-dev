import IGBlueprint.Gauges
import IGBlueprint.Lib.N21_2FinGiven
import IGBlueprint.Lib.N7_3FinGiven
import IGBlueprint.Lib.N28_2FinNoise

/-!
# Node 27.5: independent readings of a conditionally independent family

`graph_law`: a conditional law which is the law of `f x u` for an independent label `u`.
`family_law`: for a family that is independent given `g`, the readings of the members `1, 2, …`, given
`g` and the member `0`, are `f i (g x) (u i)` with independent labels `u i`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N27_5FinLR

open IGBlueprint
open N21_2Fin (GivenL)

variable {Ω X A C N : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace A]
  [MeasurableSpace C] [MeasurableSpace N]

theorem graph_law {P : Measure Ω} [IsProbabilityMeasure P] {g : Ω → X} {G : Ω → C} {K : Kernel X C}
    [IsMarkovKernel K] (h : GivenL P g G K) {ν : Measure N} [IsProbabilityMeasure ν] {f : X → N → C}
    (hf : Measurable (Function.uncurry f)) (hfK : ∀ x, ν.map (f x) = K x) :
    P.map (fun ω => (g ω, G ω)) = ((P.map g).prod ν).map fun y => (y.1, f y.1 y.2) := by
  have : IsProbabilityMeasure (P.map g) := (Measure.isProbabilityMeasure_map_iff h.mF).2 inferInstance
  rw [h.map_eq, N28_2Fin.map_graph (P.map g) ν K hf hfK]

/-- Two conditional laws of one reading agree almost everywhere. -/
theorem givenL_unique [StandardBorelSpace C] {P : Measure Ω} [IsProbabilityMeasure P] {g : Ω → X}
    {G : Ω → C} {K K' : Kernel X C} [IsMarkovKernel K] [IsMarkovKernel K'] (h : GivenL P g G K)
    (h' : GivenL P g G K') : ∀ᵐ x ∂P.map g, K x = K' x := by
  have : IsProbabilityMeasure (P.map g) := (Measure.isProbabilityMeasure_map_iff h.mF).2 inferInstance
  exact Kernel.ae_eq_of_compProd_eq (h.map_eq.symm.trans h'.map_eq)

/-- The first member of an independent sequence is independent of readings of the other members. -/
theorem split_law {μ : Measure (ℕ → A)} [IsProbabilityMeasure μ]
    (hμ : iIndepFun (fun i (z : ℕ → A) => z i) μ) {Φ : ℕ → A → C} (hΦ : ∀ i, Measurable (Φ i)) :
    μ.map (fun z => (z 0, fun i => Φ i (z (i + 1)))) =
      (μ.map fun z => z 0).prod (Measure.infinitePi fun i => μ.map fun z => Φ i (z (i + 1))) := by
  have ht : Measurable fun z : ℕ → A => fun i => Φ i (z (i + 1)) :=
    measurable_pi_iff.2 fun i => (hΦ i).comp (measurable_pi_apply _)
  have h1 : iIndepFun (fun i (z : ℕ → A) => Φ i (z (i + 1))) μ :=
    (hμ.precomp (g := fun i => i + 1) fun a b h => Nat.succ_injective h).comp _ hΦ
  have h2 : μ.map (fun z i => Φ i (z (i + 1))) =
      Measure.infinitePi fun i => μ.map fun z => Φ i (z (i + 1)) :=
    h1.map_fun_eq_infinitePi_map fun i => (hΦ i).comp (measurable_pi_apply _)
  rw [← h2]
  refine (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply 0).aemeasurable
    ht.aemeasurable).1 ?_
  rw [IndepFun_iff_Indep]
  have h3 := indep_iSup_of_disjoint (fun i => (measurable_pi_apply (X := fun _ : ℕ => A) i).comap_le)
    ((iIndepFun_iff_iIndep _ _ _).1 hμ) (S := {0}) (T := {0}ᶜ) disjoint_compl_right
  refine indep_of_indep_of_le_left (indep_of_indep_of_le_right h3 ?_) ?_
  · show MeasurableSpace.comap _ (⨆ i, MeasurableSpace.comap (fun c : ℕ → C => c i) _) ≤ _
    rw [MeasurableSpace.comap_iSup]
    refine iSup_le fun i => ?_
    rw [MeasurableSpace.comap_comp]
    show MeasurableSpace.comap (Φ i ∘ fun z : ℕ → A => z (i + 1)) _ ≤ _
    rw [← MeasurableSpace.comap_comp]
    refine (MeasurableSpace.comap_mono (hΦ i).comap_le).trans ?_
    exact le_iSup₂_of_le (f := fun (j : ℕ) (_ : j ∈ ({0}ᶜ : Set ℕ)) =>
      MeasurableSpace.comap (fun z : ℕ → A => z j) inferInstance) (i + 1) (by simp) le_rfl
  · exact le_iSup₂_of_le (f := fun (j : ℕ) (_ : j ∈ ({0} : Set ℕ)) =>
      MeasurableSpace.comap (fun z : ℕ → A => z j) inferInstance) 0 rfl le_rfl

/-- **Independent readings.** -/
theorem family_law [Nonempty A] [StandardBorelSpace C] {P : Measure Ω} [IsProbabilityMeasure P]
    {g : Ω → X} {δ : Ω → ℕ → A} (hI : IndependentOver P g δ) {Φ : ℕ → A → C}
    (hΦ : ∀ i, Measurable (Φ i)) {ν : Measure N} [IsProbabilityMeasure ν] {κ : ℕ → Kernel X C}
    [∀ i, IsMarkovKernel (κ i)] (h : ∀ i, GivenL P g (fun ω => Φ i (δ ω (i + 1))) (κ i))
    {f : ℕ → X → N → C} (hf : ∀ i, Measurable (Function.uncurry (f i)))
    (hfκ : ∀ i x, ν.map (f i x) = κ i x) :
    P.map (fun ω => ((g ω, δ ω 0), fun i => Φ i (δ ω (i + 1)))) =
      ((P.map fun ω => (g ω, δ ω 0)).prod (Measure.infinitePi fun _ : ℕ => ν)).map fun y =>
        (y.1, fun i => f i y.1.1 (y.2 i)) := by
  obtain ⟨Q₀, hQ₀, hi₀⟩ := hI
  obtain ⟨Q, hQ, hQe⟩ := N7_3Fin.exists_kernel_of_given hQ₀
  have hG : GivenL P g δ Q := N21_2Fin.givenL_of_given hQ₀ (ae_of_ae_map hQ₀.1 hQe)
  have hi : ∀ᵐ x ∂P.map g, iIndepFun (fun i (z : ℕ → A) => z i) (Q x) := by
    filter_upwards [hi₀, hQe] with x h1 h2
    rwa [← h2]
  -- the readings of one member
  have hΦ' : ∀ i, Measurable fun z : ℕ → A => Φ i (z (i + 1)) := fun i =>
    (hΦ i).comp (measurable_pi_apply _)
  have h1 : ∀ᵐ x ∂P.map g, ∀ i, (Q x).map (fun z => Φ i (z (i + 1))) = κ i x := ae_all_iff.2 fun i => by
    have h2 : GivenL P g (fun ω => Φ i (δ ω (i + 1))) (Q.map fun z => Φ i (z (i + 1))) :=
      hG.output (T := fun x => Φ i (x.2 (i + 1))) ((hΦ' i).comp measurable_snd)
        (ae_of_all _ fun ω => (Kernel.map_apply _ (hΦ' i) _).symm)
    have : IsMarkovKernel (Q.map fun z => Φ i (z (i + 1))) := Kernel.IsMarkovKernel.map _ (hΦ' i)
    filter_upwards [givenL_unique h2 (h i)] with x hx
    rw [← hx, Kernel.map_apply _ (hΦ' i)]
  have hF : Measurable fun y : X × (ℕ → N) => fun i => f i y.1 (y.2 i) := measurable_pi_iff.2 fun i =>
    (hf i).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hδ : AEMeasurable (fun ω => δ ω 0) P := (measurable_pi_apply 0).comp_aemeasurable hG.mG
  have ht : Measurable fun z : ℕ → A => fun i => Φ i (z (i + 1)) := measurable_pi_iff.2 hΦ'
  have hT : Measurable fun y : (X × A) × (ℕ → N) => (y.1, fun i => f i y.1.1 (y.2 i)) :=
    measurable_fst.prodMk (hF.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  have h0 : GivenL P g (fun ω => δ ω 0) (Q.map fun z => z 0) :=
    hG.output (T := fun x => x.2 0) ((measurable_pi_apply 0).comp measurable_snd)
      (ae_of_all _ fun ω => (Kernel.map_apply _ (measurable_pi_apply 0) _).symm)
  refine Measure.ext_of_lintegral _ fun w hw => ?_
  have hd : AEMeasurable (fun ω => fun i => Φ i (δ ω (i + 1))) P := ht.comp_aemeasurable hG.mG
  have hwT : Measurable fun y : (X × A) × (ℕ → N) => w (y.1, fun i => f i y.1.1 (y.2 i)) := hw.comp hT
  rw [lintegral_map' hw.aemeasurable ((hG.mF.prodMk hδ).prodMk hd),
    lintegral_map hw hT, lintegral_prod _ hwT.aemeasurable]
  have hH : Measurable fun y : X × A => ∫⁻ u, w (y, fun i => f i y.1 (u i))
      ∂Measure.infinitePi fun _ : ℕ => ν := hwT.lintegral_prod_right'
  have h2 := hG.test (fun y => w ((y.1, y.2 0), fun i => Φ i (y.2 (i + 1))))
    (hw.comp ((measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)).prodMk
      (ht.comp measurable_snd)))
  have h3 := h0.test (fun y => ∫⁻ u, w (y, fun i => f i y.1 (u i)) ∂Measure.infinitePi fun _ : ℕ => ν) hH
  refine h2.trans ?_
  rw [lintegral_map' hH.aemeasurable (hG.mF.prodMk hδ)]
  refine Eq.trans ?_ h3.symm
  refine lintegral_congr_ae ?_
  filter_upwards [ae_of_ae_map hG.mF hi, ae_of_ae_map hG.mF h1] with ω h4 h5
  have h6 := split_law h4 hΦ
  have h7 : (Measure.infinitePi fun i => (Q (g ω)).map fun z => Φ i (z (i + 1))) =
      (Measure.infinitePi fun _ : ℕ => ν).map fun u i => f i (g ω) (u i) := by
    have hfi : ∀ i, Measurable (f i (g ω)) := fun i => (hf i).comp measurable_prodMk_left
    rw [Measure.infinitePi_map_pi _ hfi]
    congr 1
    funext i
    rw [h5 i, hfκ]
  rw [h7] at h6
  have hFx : Measurable fun (u : ℕ → N) i => f i (g ω) (u i) := hF.comp measurable_prodMk_left
  have hwx : Measurable fun y : A × (ℕ → C) => w ((g ω, y.1), y.2) :=
    hw.comp ((measurable_prodMk_left.comp measurable_fst).prodMk measurable_snd)
  have hm0 : Measurable fun z : ℕ → A => z 0 := measurable_pi_apply 0
  calc ∫⁻ z, w ((g ω, z 0), fun i => Φ i (z (i + 1))) ∂Q (g ω)
      = ∫⁻ y, w ((g ω, y.1), y.2) ∂(Q (g ω)).map fun z => (z 0, fun i => Φ i (z (i + 1))) :=
        (lintegral_map hwx (hm0.prodMk ht)).symm
    _ = ∫⁻ a, ∫⁻ c, w ((g ω, a), c) ∂(Measure.infinitePi fun _ : ℕ => ν).map
          (fun u i => f i (g ω) (u i)) ∂(Q (g ω)).map fun z => z 0 := by
        have : IsProbabilityMeasure ((Measure.infinitePi fun _ : ℕ => ν).map
          fun u i => f i (g ω) (u i)) := (Measure.isProbabilityMeasure_map_iff hFx.aemeasurable).2 inferInstance
        rw [h6, lintegral_prod _ hwx.aemeasurable]
    _ = _ := by
        rw [Kernel.map_apply _ hm0]
        refine lintegral_congr fun a => ?_
        exact lintegral_map (hw.comp measurable_prodMk_left) hFx

end IGBlueprint.Lib.N27_5FinLR
