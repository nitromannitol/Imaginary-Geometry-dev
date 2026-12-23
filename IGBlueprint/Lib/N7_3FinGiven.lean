import IGBlueprint.Laws

/-!
# Node 7.3: conditional laws in kernel form

`CL P F G K`: the kernel `K` is the conditional law of `G` given `F`, tested against all measurable
functions of the pair. It gives the frozen `Given` for Markov kernels (`CL.given`).

* `CL.step`: if the observation is refined by a function `S` of the pair and, on almost every fibre,
  the conditional law of a further output given `S` is known, then so it is on the whole space;
* `cl_fiber`: the conditional law on a space carried by a disintegration.
-/

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace IGBlueprint.Lib.N7_3Fin

variable {Ω X Y Z C A : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace Z] [MeasurableSpace C] [MeasurableSpace A]

structure CL (P : Measure Ω) (F : Ω → X) (G : Ω → C) (K : Kernel X C) : Prop where
  mF : AEMeasurable F P
  mG : AEMeasurable G P
  test : ∀ f : X × C → ℝ≥0∞, Measurable f →
    ∫⁻ ω, f (F ω, G ω) ∂P = ∫⁻ ω, ∫⁻ c, f (F ω, c) ∂K (F ω) ∂P

theorem cl_of_map_eq {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X} {G : Ω → C}
    {K : Kernel X C} [IsMarkovKernel K] (hF : AEMeasurable F P) (hG : AEMeasurable G P)
    (h : P.map (fun ω => (F ω, G ω)) = (P.map F) ⊗ₘ K) : CL P F G K := by
  refine ⟨hF, hG, fun f hf => ?_⟩
  rw [← lintegral_map' (f := f) hf.aemeasurable (hF.prodMk hG), h, Measure.lintegral_compProd hf]
  exact lintegral_map' hf.lintegral_kernel_prod_right'.aemeasurable hF

theorem CL.given {P : Measure Ω} {F : Ω → X} {G : Ω → C} {K : Kernel X C}
    [IsMarkovKernel K] (h : CL P F G K) : Given P F G K := by
  refine ⟨h.mF, h.mG, K.measurable.aemeasurable, Eventually.of_forall fun x => inferInstance,
    fun A B hA hB => ?_⟩
  have h1 := h.test ((A ×ˢ B).indicator 1) (measurable_one.indicator (hA.prod hB))
  have h2 : ∫⁻ ω, (A ×ˢ B).indicator 1 (F ω, G ω) ∂P = P {ω | F ω ∈ A ∧ G ω ∈ B} := by
    exact lintegral_indicator_one₀ (s := F ⁻¹' A ∩ G ⁻¹' B)
      ((h.mF.nullMeasurableSet_preimage hA).inter (h.mG.nullMeasurableSet_preimage hB))
  rw [← h2, h1, ← lintegral_indicator₀ (h.mF.nullMeasurableSet_preimage hA)]
  refine lintegral_congr fun ω => ?_
  by_cases hω : F ω ∈ A
  · rw [indicator_of_mem (show ω ∈ F ⁻¹' A from hω), ← lintegral_indicator_one hB]
    refine lintegral_congr fun c => ?_
    by_cases hc : c ∈ B
    · rw [indicator_of_mem (show (F ω, c) ∈ A ×ˢ B from ⟨hω, hc⟩), indicator_of_mem hc]; rfl
    · rw [indicator_of_notMem (show (F ω, c) ∉ A ×ˢ B from fun h => hc h.2), indicator_of_notMem hc]
  · rw [indicator_of_notMem (show ω ∉ F ⁻¹' A from hω)]
    refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun c => ?_)
    exact indicator_of_notMem (show (F ω, c) ∉ A ×ˢ B from fun h => hω h.1) _

theorem cl_of_given {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X} {G : Ω → C}
    {K₀ : X → Measure C} {K : Kernel X C} [IsMarkovKernel K] (h : Given P F G K₀)
    (he : ∀ᵐ ω ∂P, K₀ (F ω) = K (F ω)) : CL P F G K := by
  refine cl_of_map_eq h.1 h.2.1 ?_
  have : IsFiniteMeasure (P.map F) := inferInstance
  have : IsFiniteMeasure (P.map fun ω => (F ω, G ω)) := inferInstance
  refine Measure.ext_prod fun {A B} hA hB => ?_
  rw [Measure.map_apply_of_aemeasurable (h.1.prodMk h.2.1) (hA.prod hB),
    Measure.compProd_apply_prod hA hB]
  have h1 := h.2.2.2.2 A B hA hB
  have h2 : (fun ω => (F ω, G ω)) ⁻¹' (A ×ˢ B) = {ω | F ω ∈ A ∧ G ω ∈ B} := rfl
  rw [h2, h1, Measure.restrict_map_of_aemeasurable h.1 hA,
    lintegral_map' (K.measurable_coe hB).aemeasurable h.1.restrict]
  exact lintegral_congr_ae (ae_restrict_of_ae
    (he.mono fun ω hω => congrArg (fun μ : Measure C => μ B) hω))

/-- The Markov kernel behind a disintegration. -/
theorem exists_kernel_of_given [Nonempty C] {P : Measure Ω} {F : Ω → X} {G : Ω → C}
    {K₀ : X → Measure C} (h : Given P F G K₀) :
    ∃ K : Kernel X C, IsMarkovKernel K ∧ ∀ᵐ x ∂P.map F, K₀ x = K x := by
  classical
  obtain ⟨-, -, hm, hp, -⟩ := h
  set M := hm.mk K₀ with hM
  have hMm : Measurable M := hm.measurable_mk
  have hB : MeasurableSet {x | M x univ = 1} :=
    (Measure.measurable_coe MeasurableSet.univ).comp hMm (measurableSet_singleton 1)
  let c₀ : C := Classical.arbitrary C
  let K : Kernel X C := ⟨fun x => if M x univ = 1 then M x else Measure.dirac c₀,
    Measurable.ite hB hMm measurable_const⟩
  refine ⟨K, ⟨fun x => ?_⟩, ?_⟩
  · show IsProbabilityMeasure (if M x univ = 1 then M x else Measure.dirac c₀)
    split_ifs with hx
    · exact ⟨hx⟩
    · infer_instance
  · filter_upwards [hm.ae_eq_mk, hp] with x hx hpx
    show K₀ x = if M x univ = 1 then M x else Measure.dirac c₀
    rw [ite_eq_left (by rw [hM, ← hx]; exact hpx.measure_univ), hM, ← hx]

theorem CL.congr {P : Measure Ω} {F F' : Ω → X} {G G' : Ω → C} {K : Kernel X C}
    (h : CL P F G K) (hF : F =ᵐ[P] F') (hG : G =ᵐ[P] G') : CL P F' G' K := by
  refine ⟨h.mF.congr hF, h.mG.congr hG, fun f hf => ?_⟩
  have h1 : ∫⁻ ω, f (F ω, G ω) ∂P = ∫⁻ ω, f (F' ω, G' ω) ∂P :=
    lintegral_congr_ae ((hF.and hG).mono fun ω hω => by
      show f (F ω, G ω) = f (F' ω, G' ω)
      rw [hω.1, hω.2])
  have h2 : ∫⁻ ω, ∫⁻ c, f (F ω, c) ∂K (F ω) ∂P = ∫⁻ ω, ∫⁻ c, f (F' ω, c) ∂K (F' ω) ∂P :=
    lintegral_congr_ae (hF.mono fun ω hω => by
      show ∫⁻ c, f (F ω, c) ∂K (F ω) = ∫⁻ c, f (F' ω, c) ∂K (F' ω)
      rw [hω])
  rw [← h1, ← h2, h.test f hf]

/-- A coarser observation, when the kernel depends on it only. -/
theorem CL.coarsen {P : Measure Ω} {F : Ω → X} {G : Ω → C} {K : Kernel X C} {K' : Kernel Z C}
    (h : CL P F G K) {g : X → Z} (hg : Measurable g) (hK : ∀ᵐ ω ∂P, K (F ω) = K' (g (F ω))) :
    CL P (fun ω => g (F ω)) G K' := by
  refine ⟨hg.comp_aemeasurable h.mF, h.mG, fun f hf => ?_⟩
  rw [h.test (fun x => f (g x.1, x.2)) (hf.comp ((hg.comp measurable_fst).prodMk measurable_snd))]
  exact lintegral_congr_ae (hK.mono fun ω hω => by
    show ∫⁻ c, f (g (F ω), c) ∂K (F ω) = _
    rw [hω])

/-- The output may be changed by a map that depends on the observation. -/
theorem CL.output {P : Measure Ω} {F : Ω → X} {G : Ω → C} {K : Kernel X C} {K' : Kernel X Y}
    (h : CL P F G K) {T : X × C → Y} (hT : Measurable T)
    (hK : ∀ᵐ ω ∂P, (K (F ω)).map (fun c => T (F ω, c)) = K' (F ω)) :
    CL P F (fun ω => T (F ω, G ω)) K' := by
  refine ⟨h.mF, hT.comp_aemeasurable (h.mF.prodMk h.mG), fun f hf => ?_⟩
  rw [h.test (fun x => f (x.1, T x)) (hf.comp (measurable_fst.prodMk hT))]
  refine lintegral_congr_ae (hK.mono fun ω hω => ?_)
  show ∫⁻ c, f (F ω, T (F ω, c)) ∂K (F ω) = ∫⁻ c, f (F ω, c) ∂K' (F ω)
  rw [← hω]
  exact (lintegral_map (f := fun c => f (F ω, c)) (hf.comp measurable_prodMk_left)
    (hT.comp measurable_prodMk_left)).symm

/-- Restriction to an event of the observation. -/
theorem CL.restrict {P : Measure Ω} {F : Ω → X} {G : Ω → C} {K : Kernel X C}
    [IsMarkovKernel K] (h : CL P F G K) {B : Set X} (hB : MeasurableSet B) :
    CL (P.restrict (F ⁻¹' B)) F G K := by
  refine ⟨h.mF.restrict, h.mG.restrict, fun f hf => ?_⟩
  have hn : NullMeasurableSet (F ⁻¹' B) P := h.mF.nullMeasurableSet_preimage hB
  have h1 := h.test ((B ×ˢ univ).indicator f) (hf.indicator (hB.prod MeasurableSet.univ))
  rw [← lintegral_indicator₀ hn, ← lintegral_indicator₀ hn]
  calc _ = ∫⁻ ω, (B ×ˢ univ).indicator f (F ω, G ω) ∂P := by
        refine lintegral_congr fun ω => ?_
        by_cases hω : F ω ∈ B
        · rw [indicator_of_mem (show ω ∈ F ⁻¹' B from hω),
            indicator_of_mem (show (F ω, G ω) ∈ B ×ˢ univ from ⟨hω, mem_univ _⟩)]
        · rw [indicator_of_notMem (show ω ∉ F ⁻¹' B from hω),
            indicator_of_notMem (show (F ω, G ω) ∉ B ×ˢ univ from fun h => hω h.1)]
    _ = _ := h1
    _ = _ := by
        refine lintegral_congr fun ω => ?_
        by_cases hω : F ω ∈ B
        · rw [indicator_of_mem (show ω ∈ F ⁻¹' B from hω)]
          exact lintegral_congr fun c =>
            indicator_of_mem (show (F ω, c) ∈ B ×ˢ univ from ⟨hω, mem_univ _⟩) _
        · rw [indicator_of_notMem (show ω ∉ F ⁻¹' B from hω)]
          refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun c => ?_)
          exact indicator_of_notMem (show (F ω, c) ∉ B ×ˢ univ from fun h => hω h.1) _

/-- **One step.** -/
theorem CL.step {P : Measure Ω} {F : Ω → X} {G : Ω → C} {K : Kernel X C} [IsMarkovKernel K]
    (h : CL P F G K) {S : X × C → A} (hS : Measurable S) {T : X × (A × C) → Y} (hT : Measurable T)
    {Λ : Kernel (X × A) Y} [IsMarkovKernel Λ] {E : Set (X × A)} (hE : MeasurableSet E)
    (hfib : ∀ᵐ ω ∂P, CL (((K (F ω)).map fun c => (S (F ω, c), c)).restrict
        {p | (F ω, p.1) ∈ E}) (fun p => (F ω, p.1)) (fun p => T (F ω, p)) Λ) :
    CL (P.restrict {ω | (F ω, S (F ω, G ω)) ∈ E}) (fun ω => (F ω, S (F ω, G ω)))
      (fun ω => T (F ω, (S (F ω, G ω), G ω))) Λ := by
  have hFG := h.mF.prodMk h.mG
  have hSa : AEMeasurable (fun ω => S (F ω, G ω)) P := hS.comp_aemeasurable hFG
  have hE' : MeasurableSet {x : X × C | (x.1, S x) ∈ E} :=
    (measurable_fst.prodMk hS) hE
  have hEn : NullMeasurableSet {ω | (F ω, S (F ω, G ω)) ∈ E} P := hFG.nullMeasurableSet_preimage hE'
  have hTa : AEMeasurable (fun ω => T (F ω, (S (F ω, G ω), G ω))) P :=
    hT.comp_aemeasurable (h.mF.prodMk (hSa.prodMk h.mG))
  refine ⟨(h.mF.prodMk hSa).restrict, hTa.restrict, fun f hf => ?_⟩
  -- the two sides as integrals of functions of the pair
  have key : ∀ g : X × (A × C) → ℝ≥0∞, Measurable g →
      ∫⁻ ω in {ω | (F ω, S (F ω, G ω)) ∈ E}, g (F ω, (S (F ω, G ω), G ω)) ∂P =
        ∫⁻ ω, ∫⁻ p in {p | (F ω, p.1) ∈ E}, g (F ω, p)
          ∂(K (F ω)).map (fun c => (S (F ω, c), c)) ∂P := by
    intro g hg
    have hg' : Measurable fun x : X × C => g (x.1, (S x, x.2)) :=
      hg.comp (measurable_fst.prodMk (hS.prodMk measurable_snd))
    rw [← lintegral_indicator₀ hEn]
    have h1 := h.test ({x : X × C | (x.1, S x) ∈ E}.indicator fun x => g (x.1, (S x, x.2)))
      (hg'.indicator hE')
    refine Eq.trans ?_ (h1.trans ?_)
    · refine lintegral_congr fun ω => ?_
      by_cases hω : (F ω, S (F ω, G ω)) ∈ E
      · rw [indicator_of_mem (show ω ∈ {ω | (F ω, S (F ω, G ω)) ∈ E} from hω),
          indicator_of_mem (show (F ω, G ω) ∈ {x : X × C | (x.1, S x) ∈ E} from hω)]
      · rw [indicator_of_notMem (show ω ∉ {ω | (F ω, S (F ω, G ω)) ∈ E} from hω),
          indicator_of_notMem (show (F ω, G ω) ∉ {x : X × C | (x.1, S x) ∈ E} from hω)]
    · refine lintegral_congr fun ω => ?_
      have hm : Measurable fun c => (S (F ω, c), c) :=
        (hS.comp measurable_prodMk_left).prodMk measurable_id
      have hEω : MeasurableSet {p : A × C | (F ω, p.1) ∈ E} :=
        (measurable_const.prodMk measurable_fst) hE
      have hgω : Measurable fun p : A × C => g (F ω, p) := hg.comp measurable_prodMk_left
      rw [← lintegral_indicator hEω, lintegral_map (hgω.indicator hEω) hm]
      refine lintegral_congr fun c => ?_
      by_cases hc : (F ω, S (F ω, c)) ∈ E
      · rw [indicator_of_mem (show (F ω, c) ∈ {x : X × C | (x.1, S x) ∈ E} from hc),
          indicator_of_mem (show (S (F ω, c), c) ∈ {p : A × C | (F ω, p.1) ∈ E} from hc)]
      · rw [indicator_of_notMem (show (F ω, c) ∉ {x : X × C | (x.1, S x) ∈ E} from hc),
          indicator_of_notMem (show (S (F ω, c), c) ∉ {p : A × C | (F ω, p.1) ∈ E} from hc)]
  have hL := key (fun x => f ((x.1, x.2.1), T x))
    (hf.comp ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk hT))
  have hR := key (fun x => ∫⁻ y, f ((x.1, x.2.1), y) ∂Λ (x.1, x.2.1))
    (hf.lintegral_kernel_prod_right'.comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
  refine hL.trans (Eq.trans ?_ hR.symm)
  exact lintegral_congr_ae (hfib.mono fun ω hω => hω.test f hf)

/-- **The conditional law on a space carried by a disintegration.** -/
theorem cl_fiber [Nonempty C] {ρ : Measure (Ω × C)} [IsFiniteMeasure ρ] {G : Ω → A}
    (hG : Measurable G) {K₀ : Ω → Measure C} (h : Given ρ Prod.fst Prod.snd K₀)
    {T : A × C → Y} (hT : Measurable T) {Λ : Kernel A Y} [IsMarkovKernel Λ] {E : Set A}
    (hE : MeasurableSet E)
    (hfib : ∀ᵐ c ∂ρ.map Prod.fst, G c ∈ E → (K₀ c).map (fun h => T (G c, h)) = Λ (G c)) :
    CL ((ρ.map fun p => (G p.1, p.2)).restrict (Prod.fst ⁻¹' E)) Prod.fst T Λ := by
  obtain ⟨K, hKm, hK⟩ := exists_kernel_of_given h
  have hK' : ∀ᵐ p ∂ρ, K₀ p.1 = K p.1 := ae_of_ae_map measurable_fst.aemeasurable hK
  have hfib' : ∀ᵐ p ∂ρ, G p.1 ∈ E → (K₀ p.1).map (fun h => T (G p.1, h)) = Λ (G p.1) :=
    ae_of_ae_map measurable_fst.aemeasurable hfib
  have hc := cl_of_given h hK'
  have hGm : Measurable fun p : Ω × C => (G p.1, p.2) :=
    (hG.comp measurable_fst).prodMk measurable_snd
  refine ⟨measurable_fst.aemeasurable, hT.aemeasurable, fun f hf => ?_⟩
  have hg : Measurable fun x : A × C => f (x.1, T x) := hf.comp (measurable_fst.prodMk hT)
  have hE1 : MeasurableSet (Prod.fst ⁻¹' E : Set (A × C)) := measurable_fst hE
  have e1 : ∫⁻ x in Prod.fst ⁻¹' E, f (x.1, T x) ∂ρ.map (fun p => (G p.1, p.2)) =
      ∫⁻ p, (G ⁻¹' E).indicator 1 p.1 * f (G p.1, T (G p.1, p.2)) ∂ρ := by
    rw [← lintegral_indicator hE1, lintegral_map (hg.indicator hE1) hGm]
    refine lintegral_congr fun p => ?_
    by_cases hp : G p.1 ∈ E
    · rw [indicator_of_mem (show (G p.1, p.2) ∈ Prod.fst ⁻¹' E from hp),
        indicator_of_mem (show p.1 ∈ G ⁻¹' E from hp)]
      simp
    · rw [indicator_of_notMem (show (G p.1, p.2) ∉ Prod.fst ⁻¹' E from hp),
        indicator_of_notMem (show p.1 ∉ G ⁻¹' E from hp), zero_mul]
  have e2 := hc.test (fun x => (G ⁻¹' E).indicator 1 x.1 * f (G x.1, T (G x.1, x.2)))
    (((measurable_one.indicator (hG hE)).comp measurable_fst).mul (hg.comp hGm))
  have hΛm : Measurable fun x : A × C => ∫⁻ y, f (x.1, y) ∂Λ x.1 :=
    hf.lintegral_kernel_prod_right'.comp measurable_fst
  have e3 : ∫⁻ x in Prod.fst ⁻¹' E, ∫⁻ y, f (x.1, y) ∂Λ x.1 ∂ρ.map (fun p => (G p.1, p.2)) =
      ∫⁻ p, (G ⁻¹' E).indicator 1 p.1 * ∫⁻ y, f (G p.1, y) ∂Λ (G p.1) ∂ρ := by
    rw [← lintegral_indicator hE1, lintegral_map (hΛm.indicator hE1) hGm]
    refine lintegral_congr fun p => ?_
    by_cases hp : G p.1 ∈ E
    · rw [indicator_of_mem (show (G p.1, p.2) ∈ Prod.fst ⁻¹' E from hp),
        indicator_of_mem (show p.1 ∈ G ⁻¹' E from hp)]
      simp
    · rw [indicator_of_notMem (show (G p.1, p.2) ∉ Prod.fst ⁻¹' E from hp),
        indicator_of_notMem (show p.1 ∉ G ⁻¹' E from hp), zero_mul]
  refine e1.trans (e2.trans (Eq.trans ?_ e3.symm))
  refine lintegral_congr_ae ?_
  filter_upwards [hK', hfib'] with p h1 h2
  have hm1 : Measurable fun c : C => f (G p.1, T (G p.1, c)) := hg.comp measurable_prodMk_left
  show ∫⁻ c, (G ⁻¹' E).indicator 1 p.1 * f (G p.1, T (G p.1, c)) ∂K p.1 = _
  rw [lintegral_const_mul _ hm1]
  by_cases hp : G p.1 ∈ E
  · rw [← h1, ← h2 hp]
    congr 1
    exact (lintegral_map (f := fun y => f (G p.1, y)) (hf.comp measurable_prodMk_left)
      (hT.comp measurable_prodMk_left)).symm
  · rw [indicator_of_notMem (show p.1 ∉ G ⁻¹' E from hp), zero_mul, zero_mul]

end IGBlueprint.Lib.N7_3Fin
