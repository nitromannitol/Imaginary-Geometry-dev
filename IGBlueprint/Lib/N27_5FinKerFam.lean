import IGBlueprint.Lib.N27_5FinKer

/-!
# Node 27.5: one ray of a family given the field and the other rays

`split_law`: for conditionally independent rays, the law of one reading given the field and the other rays
is a kernel of the local field, when it is local given the field. `fam_law`: in an ordinary family over a
proper window the curve of one ray, stopped at an exit, has the law `cl` of the local field given the field
and all other rays, up to null sets in both directions.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N27_5Fin

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin

theorem indep_others {ι Γ : Type} [MeasurableSpace Γ] {ν : Measure (ι → Γ)}
    (hi : iIndepFun (fun i (g : ι → Γ) => g i) ν) (i₀ : ι) :
    IndepFun (fun g : ι → Γ => fun i : {i // i ≠ i₀} => g i) (fun g => g i₀) ν := by
  have h1 := indep_iSup_of_disjoint (m := fun i => MeasurableSpace.comap (fun g : ι → Γ => g i) inferInstance)
    (fun i => (measurable_pi_apply i).comap_le) hi (S := {i | i ≠ i₀}) (T := {i₀})
    (disjoint_singleton_right.2 fun h => h rfl)
  refine indep_of_indep_of_le_left (indep_of_indep_of_le_right h1 ?_) ?_
  · exact le_iSup₂_of_le i₀ rfl le_rfl
  · show MeasurableSpace.comap _ (⨆ a, MeasurableSpace.comap _ _) ≤ _
    rw [MeasurableSpace.comap_iSup]
    refine iSup_le fun i => ?_
    rw [MeasurableSpace.comap_comp]
    exact le_iSup₂_of_le i.1 i.2 le_rfl

section Split

variable {Ω B X E Γ ι C : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace B] [MeasurableSpace X]
  [MeasurableSpace E] [MeasurableSpace Γ] [Nonempty Γ] [MeasurableSpace C] [StandardBorelSpace C] [Nonempty C]
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- **The law of one reading given the field and the other rays.** -/
theorem split_law {h : Ω → B} (hh : Measurable h) {γ : Ω → ι → Γ} (hγ : ∀ i, Measurable fun x => γ x i)
    (hI : IndependentOver P h γ) (i₀ : ι) {Y : ({i // i ≠ i₀} → Γ) → E} (hY : Measurable Y)
    {R : Γ → C} (hR : Measurable R) {r : B → X} (hr : Measurable r)
    (hloc : ∀ D, MeasurableSet D → AEStronglyMeasurable[observed fun x => r (h x)]
      (cp (observed h) P {x | R (γ x i₀) ∈ D}) P) :
    P.map (fun x => ((h x, Y fun i => γ x i), R (γ x i₀))) =
      (P.map fun x => (h x, Y fun i => γ x i)) ⊗ₘ
        (condDistrib (fun x => R (γ x i₀)) (fun x => r (h x)) P).comap (fun y => r y.1)
          (hr.comp measurable_fst) := by
  obtain ⟨K, hG, hK⟩ := hI
  obtain ⟨κ, hκ, hκK, hj⟩ := N1_1.map_pair_eq_compProd hG
  have hγm : Measurable γ := measurable_pi_iff.2 hγ
  set κ₀ := condDistrib (fun x => R (γ x i₀)) (fun x => r (h x)) P with hκ₀
  have hC : Measurable fun x => R (γ x i₀) := hR.comp (hγ i₀)
  have hYm : Measurable fun x => (h x, Y fun i => γ x i) :=
    hh.prodMk (hY.comp (measurable_pi_iff.2 fun i => hγ i))
  have hRi : Measurable fun g : ι → Γ => R (g i₀) := hR.comp (measurable_pi_apply i₀)
  have hYi : Measurable fun g : ι → Γ => Y fun i => g i :=
    hY.comp (measurable_pi_iff.2 fun i => measurable_pi_apply i.1)
  -- one reading given the field
  have h1 : condDistrib (fun x => R (γ x i₀)) h P =ᵐ[P.map h] κ.map fun g => R (g i₀) := by
    have : IsMarkovKernel (κ.map fun g => R (g i₀)) := Kernel.IsMarkovKernel.map _ hRi
    refine condDistrib_ae_eq_of_measure_eq_compProd hh.aemeasurable hC.aemeasurable ?_
    rw [Measure.compProd_map hRi, ← hj, Measure.map_map (measurable_id.prodMap hRi) (hh.prodMk hγm)]
    rfl
  have le3 : observed (fun x => r (h x)) ≤ observed h := by
    rintro _ ⟨A, hA, rfl⟩; exact ⟨r ⁻¹' A, hr hA, rfl⟩
  have h2 : ∀ D, MeasurableSet D → ∀ᵐ x ∂P, κ (h x) {g | R (g i₀) ∈ D} = κ₀ (r (h x)) D := by
    intro D hD
    have e1 := condDistrib_ae_eq_condExp (μ := P) hh hC hD
    have e2 := condDistrib_ae_eq_condExp (μ := P) (hr.comp hh) hC hD
    have e3 : cp (observed fun x => r (h x)) P {x | R (γ x i₀) ∈ D} =ᵐ[P]
        cp (observed h) P {x | R (γ x i₀) ∈ D} :=
      (condExp_condExp_of_le le3 hh.comap_le).symm.trans
        (condExp_of_aestronglyMeasurable' (le3.trans hh.comap_le) (hloc D hD) integrable_condExp)
    filter_upwards [e1, e2, e3, ae_of_ae_map hh.aemeasurable h1] with x x1 x2 x3 x4
    have x5 : (condDistrib (fun x => R (γ x i₀)) h P (h x)).real D = (κ₀ (r (h x))).real D :=
      x1.trans (x3.symm.trans x2.symm)
    rw [x4, Kernel.map_apply _ hRi, measureReal_def, measureReal_def] at x5
    have x6 := (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 x5
    rwa [Measure.map_apply hRi hD] at x6
  refine Measure.ext_prod fun {A D} hA hD => ?_
  have hS : MeasurableSet {y : B × (ι → Γ) | (y.1, Y fun i => y.2 i) ∈ A} :=
    (measurable_fst.prodMk (hYi.comp measurable_snd)) hA
  have hT : MeasurableSet {y : B × (ι → Γ) | R (y.2 i₀) ∈ D} := (hRi.comp measurable_snd) hD
  rw [Measure.map_apply (hYm.prodMk hC) (hA.prod hD), Measure.compProd_apply_prod hA hD]
  have hf : Measurable fun y : B × E => κ₀ (r y.1) D :=
    (Kernel.measurable_coe κ₀ hD).comp (hr.comp measurable_fst)
  have hfS : Measurable ({y : B × (ι → Γ) | (y.1, Y fun i => y.2 i) ∈ A}.indicator
      fun y => κ₀ (r y.1) D) :=
    Measurable.indicator ((Kernel.measurable_coe κ₀ hD).comp (hr.comp measurable_fst)) hS
  have e4 : ∫⁻ y in A, κ₀ (r y.1) D
      ∂(P.map fun x => (h x, Y fun i => γ x i)) =
      ∫⁻ y, {y : B × (ι → Γ) | (y.1, Y fun i => y.2 i) ∈ A}.indicator (fun y => κ₀ (r y.1) D) y
        ∂(P.map fun x => (h x, γ x)) := by
    rw [← lintegral_indicator hA, lintegral_map (hf.indicator hA) hYm,
      lintegral_map hfS (hh.prodMk hγm)]
    rfl
  have e5 : P ((fun x => ((h x, Y fun i => γ x i), R (γ x i₀))) ⁻¹' A ×ˢ D) =
      (P.map fun x => (h x, γ x)) ({y | (y.1, Y fun i => y.2 i) ∈ A} ∩ {y | R (y.2 i₀) ∈ D}) := by
    rw [Measure.map_apply (hh.prodMk hγm) (hS.inter hT)]; rfl
  refine Eq.trans ?_ e4.symm
  rw [e5, hj, Measure.compProd_apply (hS.inter hT),
    Measure.lintegral_compProd hfS]
  refine lintegral_congr_ae ?_
  have h2' : ∀ᵐ g ∂P.map h, κ g {a | R (a i₀) ∈ D} = κ₀ (r g) D := by
    refine (ae_map_iff hh.aemeasurable ?_).2 (h2 D hD)
    exact measurableSet_eq_fun (Kernel.measurable_coe κ (hRi hD)) ((Kernel.measurable_coe κ₀ hD).comp hr)
  filter_upwards [h2', hK, hκK] with g g1 g2 g3
  rw [← g3] at g2
  have hgY : Measurable fun a => (g, Y a) := measurable_const.prodMk hY
  have g4 : IndepFun (fun b : ι → Γ => (g, Y fun i => b i)) (fun b => R (b i₀)) (κ g) :=
    (indep_others g2 i₀).comp hgY hR
  have g5 := (indepFun_iff_measure_inter_preimage_eq_mul.1 g4) A D hA hD
  have hS' : MeasurableSet {a : ι → Γ | (g, Y fun i => a i) ∈ A} := (measurable_const.prodMk hYi) hA
  calc κ g (Prod.mk g ⁻¹' ({y | (y.1, Y fun i => y.2 i) ∈ A} ∩ {y | R (y.2 i₀) ∈ D}))
      = κ g {a | (g, Y fun i => a i) ∈ A} * κ g {a | R (a i₀) ∈ D} := g5
    _ = κ₀ (r g) D * κ g {a | (g, Y fun i => a i) ∈ A} := by rw [g1, mul_comm]
    _ = ∫⁻ a, {a | (g, Y fun i => a i) ∈ A}.indicator (fun _ => κ₀ (r g) D) a ∂κ g := by
        rw [lintegral_indicator hS', lintegral_const, Measure.restrict_apply_univ]
    _ = _ := rfl

end Split

instance : Nonempty Ray := ⟨fun _ => default⟩

/-- **One ray given the field and the others.** -/
theorem fam_law {p : Seed} (hp : p.good) {Ω ι E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {V : Window} {m : ℂ → ℝ} (hVt : V ≠ ⊤) {z : ι → ℂ} {θ : ι → ℝ} {h : Ω → Fld V}
    (hh : Measurable h) {γ : Ω → ι → Ray} (hγ : ∀ i, Measurable fun x => γ x i)
    (hf : RayFamily (.proper V m) p P z θ h γ) (i₀ : ι) {w : Window × Window}
    (hw : N43_1Fin.Pair (points V) w) (hz : z i₀ ∈ points w.1) {Y : ({i // i ≠ i₀} → Ray) → E}
    (hY : Measurable Y) :
    ∃ R : Ray → Curve, Measurable R ∧ (∀ᵐ x ∂P, N43_1Fin.Reads V (z i₀) (γ x i₀) w.1 (R (γ x i₀))) ∧
      Equivalent (P.map fun x => ((h x, Y fun i => γ x i), R (γ x i₀)))
        ((P.map fun x => (h x, Y fun i => γ x i)) ⊗ₘ (cl p (z i₀) (θ i₀ * p.σ) w.1 w.2).comap
          (fun y => restrictField w.2 y.1) ((N25_2.measurable_restrictField
            (subset_closure.trans hw.sub)).comp measurable_fst)) := by
  have hP : IsProbabilityMeasure P := hf.2.1
  have hO : w.2 ≤ V := subset_closure.trans hw.sub
  obtain ⟨R, hR, h1, h2, h3⟩ := one_law hp hf.1 hVt hh hf.2.2.1.2 (hγ i₀) (hf.2.2.2.1 i₀) hw hz
  refine ⟨R, hR, h1, ?_⟩
  have hr : Measurable (restrictField w.2 : Fld V → Fld w.2) := N25_2.measurable_restrictField hO
  have hm : Measurable fun x => restrictField w.2 (h x) := hr.comp hh
  have hC : Measurable fun x => R (γ x i₀) := hR.comp (hγ i₀)
  have hYm : Measurable fun x => (h x, Y fun i => γ x i) :=
    hh.prodMk (hY.comp (measurable_pi_iff.2 fun i => hγ i))
  rw [split_law hh hγ hf.2.2.2.2 i₀ hY hR hr h3]
  set κ₀ := condDistrib (fun x => R (γ x i₀)) (fun x => restrictField w.2 (h x)) P with hκ₀
  have := cl_markov hp hw hz (θ i₀ * p.σ)
  have : IsProbabilityMeasure (P.map fun x => restrictField w.2 (h x)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 hP
  have : IsProbabilityMeasure (P.map fun x => (h x, Y fun i => γ x i)) :=
    (Measure.isProbabilityMeasure_map_iff hYm.aemeasurable).2 hP
  rw [← compProd_map_condDistrib (μ := P) hm.aemeasurable hC.aemeasurable] at h2
  have b1 := h2.1.kernel_of_compProd
  have b2 := h2.2.kernel_of_compProd
  have hmap : (P.map fun x => (h x, Y fun i => γ x i)).map (fun y => restrictField w.2 y.1) =
      P.map fun x => restrictField w.2 (h x) := Measure.map_map (hr.comp measurable_fst) hYm
  rw [← hmap] at b1 b2
  exact ⟨Measure.AbsolutelyContinuous.compProd_right
      (ae_of_ae_map (hr.comp measurable_fst).aemeasurable b1),
    Measure.AbsolutelyContinuous.compProd_right
      (ae_of_ae_map (hr.comp measurable_fst).aemeasurable b2)⟩

end IGBlueprint.Lib.N27_5Fin
