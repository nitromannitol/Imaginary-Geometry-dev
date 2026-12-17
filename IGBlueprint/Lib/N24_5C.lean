import IGBlueprint.Lib.N24_5B

/-!
# Node 24.5, step 1 setwise: the kernel shift without countable generation

IG.tex 10223-10224 ("invariant by disintegration"). The ray space `PlaneRay` carries the
cylinder σ-field of functions of `ℝ`, which is not countably generated, so two disintegrations
need not agree as measures almost surely. The argument only needs the shift set by set:

* `kernel_shift_set`: if the joint law is invariant under `(x, h) ↦ (ρ x, D h)` and `D` has a
  measurable a.e. left inverse `E`, then for every measurable `C`,
  `κ (D h) C = κ h (ρ ⁻¹' C)` for a.e. `h`;
* `rank_shift`: with the invariance clause of `Ranks`, the setwise shift gives the invariance of
  the rank `κ h {y | lt h x y}` (equality of two compound measures on rectangles, then of their
  sections);
* `ae_tie_of_inverse`: steps 1-5 of 24.5 with this hypothesis in place of a kernel equality.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N24_5

open IGBlueprint

/-- **The kernel shift, set by set.** -/
theorem kernel_shift_set {Hf S : Type} [MeasurableSpace Hf] [MeasurableSpace S]
    {J : Measure (S × Hf)} [IsProbabilityMeasure J] {ρ : S → S} {D E : Hf → Hf}
    (hρ : Measurable ρ) (hD : Measurable D) (hE : Measurable E)
    (hT : J.map (fun z : S × Hf => (ρ z.1, D z.2)) = J)
    (hED : ∀ᵐ h ∂J.map Prod.snd, E (D h) = h)
    {κ : Kernel Hf S} [IsMarkovKernel κ]
    (hlaw : J.map (fun ω : S × Hf => (ω.2, ω.1)) = (J.map Prod.snd) ⊗ₘ κ)
    {C : Set S} (hC : MeasurableSet C) :
    ∀ᵐ h ∂J.map Prod.snd, κ (D h) C = κ h (ρ ⁻¹' C) := by
  have hTm : Measurable fun z : S × Hf => (ρ z.1, D z.2) :=
    (hρ.comp measurable_fst).prodMk (hD.comp measurable_snd)
  have hsw : Measurable fun ω : S × Hf => (ω.2, ω.1) := measurable_snd.prodMk measurable_fst
  have hμD : (J.map Prod.snd).map D = J.map Prod.snd := by
    rw [Measure.map_map hD measurable_snd]
    have e : D ∘ Prod.snd = Prod.snd ∘ (fun z : S × Hf => (ρ z.1, D z.2)) := rfl
    rw [e, ← Measure.map_map measurable_snd hTm, hT]
  have hrect : ∀ {A : Set Hf} {B : Set S}, MeasurableSet A → MeasurableSet B →
      J ((fun ω : S × Hf => (ω.2, ω.1)) ⁻¹' (A ×ˢ B)) = ∫⁻ h in A, κ h B ∂(J.map Prod.snd) := by
    intro A B hA hB
    rw [← Measure.map_apply hsw (hA.prod hB), hlaw, Measure.compProd_apply_prod hA hB]
  have hκC : Measurable fun h => κ h C := κ.measurable_coe hC
  have hκρC : Measurable fun h => κ h (ρ ⁻¹' C) := κ.measurable_coe (hρ hC)
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (f := fun h => κ (D h) C)
    (g := fun h => κ h (ρ ⁻¹' C)) (hκC.comp hD) hκρC fun A hA _ => ?_
  have hA' : MeasurableSet (E ⁻¹' A) := hE hA
  have hAe : (D ⁻¹' (E ⁻¹' A) : Set Hf) =ᵐ[J.map Prod.snd] A := by
    filter_upwards [hED] with h hh
    show (E (D h) ∈ A) = (h ∈ A)
    rw [hh]
  calc ∫⁻ h in A, κ (D h) C ∂(J.map Prod.snd)
      = ∫⁻ h in D ⁻¹' (E ⁻¹' A), κ (D h) C ∂(J.map Prod.snd) := setLIntegral_congr hAe.symm
    _ = ∫⁻ h in E ⁻¹' A, κ h C ∂((J.map Prod.snd).map D) :=
        (setLIntegral_map hA' hκC hD).symm
    _ = J ((fun ω : S × Hf => (ω.2, ω.1)) ⁻¹' ((E ⁻¹' A) ×ˢ C)) := by
        rw [hμD, hrect hA' hC]
    _ = J ((fun z : S × Hf => (ρ z.1, D z.2)) ⁻¹'
          ((fun ω : S × Hf => (ω.2, ω.1)) ⁻¹' ((E ⁻¹' A) ×ˢ C))) := by
        rw [← Measure.map_apply hTm (hsw (hA'.prod hC)), hT]
    _ = J ((fun ω : S × Hf => (ω.2, ω.1)) ⁻¹' ((D ⁻¹' (E ⁻¹' A)) ×ˢ (ρ ⁻¹' C))) := rfl
    _ = ∫⁻ h in D ⁻¹' (E ⁻¹' A), κ h (ρ ⁻¹' C) ∂(J.map Prod.snd) := hrect (hD hA') (hρ hC)
    _ = ∫⁻ h in A, κ h (ρ ⁻¹' C) ∂(J.map Prod.snd) := setLIntegral_congr hAe

/-- **Invariance of the rank from the setwise shift.** -/
theorem rank_shift {Hf S : Type} [MeasurableSpace Hf] [MeasurableSpace S]
    {μ : Measure Hf} [IsProbabilityMeasure μ] {κ : Kernel Hf S} [IsMarkovKernel κ]
    {ρ : S → S} {D : Hf → Hf} (hρ : Measurable ρ) (hD : Measurable D)
    (hshift : ∀ C : Set S, MeasurableSet C → ∀ᵐ h ∂μ, κ (D h) C = κ h (ρ ⁻¹' C))
    {lt : Hf → S → S → Prop} (hlt : MeasurableSet {z : Hf × S × S | lt z.1 z.2.1 z.2.2})
    (hinv : ∀ᵐ h ∂μ, ∀ᵐ x ∂(κ h).prod (κ h), (lt h x.1 x.2 ↔ lt (D h) (ρ x.1) (ρ x.2))) :
    ∀ᵐ z ∂μ ⊗ₘ κ, κ (D z.1) {y | lt (D z.1) (ρ z.2) y} = κ z.1 {y | lt z.1 z.2 y} := by
  have hfst : Measurable (Prod.fst : Hf × S → Hf) := measurable_fst
  have hDf : Measurable (fun z : Hf × S => D z.1) := hD.comp hfst
  obtain ⟨K₁, hK₁⟩ : ∃ K : Kernel (Hf × S) S, K = κ.comap (fun z : Hf × S => D z.1) hDf :=
    ⟨_, rfl⟩
  obtain ⟨K₃, hK₃⟩ : ∃ K : Kernel (Hf × S) S, K = κ.comap Prod.fst hfst := ⟨_, rfl⟩
  haveI : IsMarkovKernel K₁ := by
    rw [hK₁]
    infer_instance
  haveI : IsMarkovKernel K₃ := by
    rw [hK₃]
    infer_instance
  have hK₁a : ∀ z, K₁ z = κ (D z.1) := fun z => by rw [hK₁, Kernel.comap_apply]
  have hK₃a : ∀ z, K₃ z = κ z.1 := fun z => by rw [hK₃, Kernel.comap_apply]
  have hφ : Measurable fun w : (Hf × S) × S => (w.1, ρ w.2) :=
    measurable_fst.prodMk (hρ.comp measurable_snd)
  -- the two compound measures agree
  have hM : (μ ⊗ₘ κ) ⊗ₘ K₁ =
      ((μ ⊗ₘ κ) ⊗ₘ K₃).map (fun w : (Hf × S) × S => (w.1, ρ w.2)) := by
    refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
    · rintro _ ⟨G, hG, C, hC, rfl⟩
      have hG' : MeasurableSet G := hG
      have hC' : MeasurableSet C := hC
      rw [Measure.map_apply hφ (hG'.prod hC'),
        show (fun w : (Hf × S) × S => (w.1, ρ w.2)) ⁻¹' (G ×ˢ C) = G ×ˢ (ρ ⁻¹' C) from rfl,
        Measure.compProd_apply_prod hG' hC', Measure.compProd_apply_prod hG' (hρ hC')]
      refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      have h1 : ∀ᵐ h ∂(μ ⊗ₘ κ).map Prod.fst, κ (D h) C = κ h (ρ ⁻¹' C) := by
        rw [show (μ ⊗ₘ κ).map Prod.fst = μ from Measure.fst_compProd μ κ]
        exact hshift C hC'
      filter_upwards [ae_of_ae_map hfst.aemeasurable h1] with z hz
      rw [hK₁a, hK₃a]
      exact hz
    · rw [Measure.map_apply hφ MeasurableSet.univ, preimage_univ, measure_univ, measure_univ]
  -- sections
  obtain ⟨L, hL⟩ : ∃ L : Set ((Hf × S) × S), L = {w | lt (D w.1.1) (ρ w.1.2) w.2} := ⟨_, rfl⟩
  have hLm : MeasurableSet L := by
    have hm : Measurable fun w : (Hf × S) × S => (D w.1.1, ρ w.1.2, w.2) :=
      (hD.comp (measurable_fst.comp measurable_fst)).prodMk
        ((hρ.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
    rw [hL]
    exact hm hlt
  have hL2m : MeasurableSet ((fun w : (Hf × S) × S => (w.1, ρ w.2)) ⁻¹' L) := hφ hLm
  have hF₁m : Measurable fun z => K₁ z (Prod.mk z ⁻¹' L) :=
    Kernel.measurable_kernel_prodMk_left hLm
  have hF₂m : Measurable fun z =>
      K₃ z (Prod.mk z ⁻¹' ((fun w : (Hf × S) × S => (w.1, ρ w.2)) ⁻¹' L)) :=
    Kernel.measurable_kernel_prodMk_left hL2m
  have hsec : ∀ (K : Kernel (Hf × S) S) [IsMarkovKernel K] {M : Set ((Hf × S) × S)},
      MeasurableSet M → ∀ {G : Set (Hf × S)}, MeasurableSet G →
      ((μ ⊗ₘ κ) ⊗ₘ K) (M ∩ G ×ˢ univ) = ∫⁻ z in G, K z (Prod.mk z ⁻¹' M) ∂(μ ⊗ₘ κ) := by
    intro K _ M hM G hG
    rw [Measure.compProd_apply (hM.inter (hG.prod MeasurableSet.univ)),
      ← lintegral_indicator hG]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ G
    · rw [indicator_of_mem hz]
      have e : Prod.mk z ⁻¹' (M ∩ G ×ˢ univ) = Prod.mk z ⁻¹' M := by
        ext y
        simp [hz]
      rw [e]
    · rw [indicator_of_notMem hz]
      have e : Prod.mk z ⁻¹' (M ∩ G ×ˢ univ) = ∅ := by
        ext y
        simp [hz]
      rw [e, measure_empty]
  have hF : (fun z => K₁ z (Prod.mk z ⁻¹' L)) =ᵐ[μ ⊗ₘ κ]
      fun z => K₃ z (Prod.mk z ⁻¹' ((fun w : (Hf × S) × S => (w.1, ρ w.2)) ⁻¹' L)) := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hF₁m hF₂m fun G hG _ => ?_
    rw [← hsec K₁ hLm hG, ← hsec K₃ hL2m hG, hM,
      Measure.map_apply hφ (hLm.inter (hG.prod MeasurableSet.univ))]
    rfl
  have hval₁ : ∀ z : Hf × S,
      K₁ z (Prod.mk z ⁻¹' L) = κ (D z.1) {y | lt (D z.1) (ρ z.2) y} := fun z => by
    rw [hK₁a, hL]
    rfl
  have hval₂ : ∀ z : Hf × S,
      K₃ z (Prod.mk z ⁻¹' ((fun w : (Hf × S) × S => (w.1, ρ w.2)) ⁻¹' L)) =
        κ z.1 {y | lt (D z.1) (ρ z.2) (ρ y)} := fun z => by
    rw [hK₃a, hL]
    rfl
  -- the invariance clause
  have hm2 : Measurable fun z : Hf × S => κ z.1 {y | lt (D z.1) (ρ z.2) (ρ y)} := by
    have e : (fun z : Hf × S =>
        K₃ z (Prod.mk z ⁻¹' ((fun w : (Hf × S) × S => (w.1, ρ w.2)) ⁻¹' L))) =
          fun z => κ z.1 {y | lt (D z.1) (ρ z.2) (ρ y)} := funext hval₂
    rw [← e]
    exact hF₂m
  have hL0 : MeasurableSet {w : (Hf × S) × S | lt w.1.1 w.1.2 w.2} := by
    have hm : Measurable fun w : (Hf × S) × S => (w.1.1, w.1.2, w.2) :=
      (measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    exact hm hlt
  have hm0 : Measurable fun z : Hf × S => κ z.1 {y | lt z.1 z.2 y} := by
    have h0 := Kernel.measurable_kernel_prodMk_left (κ := K₃) hL0
    have e : (fun z : Hf × S => K₃ z (Prod.mk z ⁻¹' {w : (Hf × S) × S | lt w.1.1 w.1.2 w.2})) =
        fun z => κ z.1 {y | lt z.1 z.2 y} := funext fun z => by
      rw [hK₃a]
      rfl
    rw [← e]
    exact h0
  have hinvz : ∀ᵐ z ∂μ ⊗ₘ κ,
      κ z.1 {y | lt (D z.1) (ρ z.2) (ρ y)} = κ z.1 {y | lt z.1 z.2 y} := by
    refine Measure.ae_compProd_of_ae_ae (measurableSet_eq_fun hm2 hm0) ?_
    filter_upwards [hinv] with h hh
    filter_upwards [Measure.ae_ae_of_ae_prod hh] with x hx
    refine measure_congr ?_
    filter_upwards [hx] with y hy
    exact propext hy.symm
  filter_upwards [hF, hinvz] with z h1 h2
  rw [← hval₁ z, h1, hval₂ z, h2]

/-- **Steps 1-5 of 24.5 without a kernel equality.** A measurable a.e. left inverse of the field
shift replaces the kernel shift. -/
theorem ae_tie_of_inverse {Hf S : Type} [MeasurableSpace Hf] [MeasurableSpace S] [Nonempty S]
    {J : Measure (S × Hf)} [IsProbabilityMeasure J] {ρ : S → S} {D E : Hf → Hf}
    (hρ : Measurable ρ) (hD : Measurable D) (hE : Measurable E)
    (hED : ∀ᵐ h ∂J.map Prod.snd, E (D h) = h)
    (hT : HasLawOn J (fun z : S × Hf => (ρ z.1, D z.2)) J)
    (hmix : ∀ A B : Set (S × Hf), MeasurableSet A → MeasurableSet B →
      Tendsto (fun n : ℕ => J.real (A ∩ ((fun z : S × Hf => (ρ z.1, D z.2))^[n]) ⁻¹' B))
        atTop (𝓝 (J.real A * J.real B)))
    {Q : Hf → Measure S} (hQ : Given J Prod.snd Prod.fst Q)
    {lt : Hf → S → S → Prop} (hlt : MeasurableSet {z : Hf × S × S | lt z.1 z.2.1 z.2.2})
    (hasym : ∀ᵐ h ∂J.map Prod.snd, ∀ᵐ x ∂(Q h).prod (Q h), ¬ (lt h x.1 x.2 ∧ lt h x.2 x.1))
    (hinv : ∀ᵐ h ∂J.map Prod.snd, ∀ᵐ x ∂(Q h).prod (Q h),
      (lt h x.1 x.2 ↔ lt (D h) (ρ x.1) (ρ x.2)))
    (htr : ∀ᵐ h ∂J.map Prod.snd, ∀ᵐ x ∂(Q h).prod ((Q h).prod (Q h)),
      lt h x.1 x.2.1 → lt h x.2.1 x.2.2 → lt h x.1 x.2.2) :
    ∀ᵐ h ∂J.map Prod.snd, ∀ᵐ x ∂(Q h).prod (Q h), ¬ lt h x.1 x.2 ∧ ¬ lt h x.2 x.1 := by
  obtain ⟨κ, hκ, hκQ, hlaw⟩ := N1_1.map_pair_eq_compProd hQ
  have : IsProbabilityMeasure (J.map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  have hTm : Measurable fun z : S × Hf => (ρ z.1, D z.2) :=
    (hρ.comp measurable_fst).prodMk (hD.comp measurable_snd)
  -- the setwise kernel shift and the rank invariance
  have hshift : ∀ C : Set S, MeasurableSet C →
      ∀ᵐ h ∂J.map Prod.snd, κ (D h) C = κ h (ρ ⁻¹' C) := fun C hC =>
    kernel_shift_set hρ hD hE hT.2 hED hlaw hC
  have hinvκ : ∀ᵐ h ∂J.map Prod.snd, ∀ᵐ x ∂(κ h).prod (κ h),
      (lt h x.1 x.2 ↔ lt (D h) (ρ x.1) (ρ x.2)) := by
    filter_upwards [hκQ, hinv] with h e1 e2
    rw [← e1] at e2
    exact e2
  have hRT0 := rank_shift hρ hD hshift hlt hinvκ
  -- the rank, read with the Markov version `κ`
  obtain ⟨R, hRdef⟩ : ∃ R : S × Hf → ℝ≥0∞, R = fun z => κ z.2 {y | lt z.2 z.1 y} := ⟨_, rfl⟩
  have ht : MeasurableSet {w : (S × Hf) × S | lt w.1.2 w.1.1 w.2} := by
    have hm : Measurable fun w : (S × Hf) × S => (w.1.2, w.1.1, w.2) :=
      (measurable_snd.comp measurable_fst).prodMk
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    exact hm hlt
  have hRm : Measurable R := by
    have hsm : Measurable (Prod.snd : S × Hf → Hf) := measurable_snd
    obtain ⟨K2, hK2⟩ : ∃ K2 : Kernel (S × Hf) S, K2 = κ.comap Prod.snd hsm := ⟨_, rfl⟩
    haveI : IsMarkovKernel K2 := by
      rw [hK2]
      infer_instance
    have e : R = fun a : S × Hf =>
        K2 a (Prod.mk a ⁻¹' {w : (S × Hf) × S | lt w.1.2 w.1.1 w.2}) := by
      rw [hRdef, hK2]
      funext a
      rw [Kernel.comap_apply]
      rfl
    rw [e]
    exact Kernel.measurable_kernel_prodMk_left ht
  have hRT : R ∘ (fun z : S × Hf => (ρ z.1, D z.2)) =ᵐ[J] R := by
    rw [← hlaw] at hRT0
    have h2 := ae_of_ae_map (measurable_snd.prodMk measurable_fst).aemeasurable hRT0
    filter_upwards [h2] with z hz
    rw [hRdef]
    exact hz
  -- constant rank
  obtain ⟨c, hc⟩ := ae_const_of_mixing hT hmix hRm hRT
  have hEc : MeasurableSet {w : Hf × S | R (w.2, w.1) = c} :=
    measurableSet_eq_fun (hRm.comp measurable_swap) measurable_const
  have hcK : ∀ᵐ h ∂J.map Prod.snd, ∀ᵐ x ∂κ h, R (x, h) = c := by
    have h1 : ∀ᵐ w ∂J.map (fun ω : S × Hf => (ω.2, ω.1)), R (w.2, w.1) = c := by
      rw [ae_map_iff (measurable_snd.prodMk measurable_fst).aemeasurable hEc]
      filter_upwards [hc] with z hz
      exact hz
    rw [hlaw] at h1
    exact (Measure.ae_compProd_iff hEc).1 h1
  have hcQ : ∀ᵐ h ∂J.map Prod.snd, ∀ᵐ x ∂Q h, Q h {y | lt h x y} = c := by
    filter_upwards [hcK, hκQ] with h hh e
    rw [← e]
    filter_upwards [hh] with x hx
    rw [hRdef] at hx
    exact hx
  exact ae_tie_of_rank hlt hQ.2.2.2.1 hasym htr hcQ

end IGBlueprint.Lib.N24_5

