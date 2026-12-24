import IGBlueprint.Laws

/-!
# Gluing two one-sided conditional laws into an equivalence with a product (node 77.5)

`equivalent_of_given`: if almost every conditional law of `G` given `F`, restricted to `E`,
is equivalent to one fixed measure, then so is the law of `G` restricted to `E`.

`equivalent_prod`: if moreover the conditional law of a first variable given a second one,
restricted to `S`, is equivalent to a fixed `ν₁`, and the law of a function of the second
variable, restricted to `E`, is equivalent to `ν₂`, then their joint law restricted to
`S × E` is equivalent to `ν₁ × ν₂`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N77_5Glue
open IGBlueprint

variable {Ω X Y M O : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace M] [MeasurableSpace O]

/-- A conditional law in the sense of `Given` is a Markov kernel whose composition with the
law of the condition is the joint law. -/
theorem exists_kernel_of_given (μ : Measure Ω) [IsFiniteMeasure μ] {F : Ω → X} {G : Ω → Y}
    {K : X → Measure Y} [Nonempty Y] (h : Given μ F G K) :
    ∃ κ : Kernel X Y, IsMarkovKernel κ ∧ (∀ᵐ x ∂μ.map F, K x = κ x) ∧
      μ.map (fun ω => (F ω, G ω)) = μ.map F ⊗ₘ κ := by
  classical
  obtain ⟨hF, hG, hK, hprob, hrect⟩ := h
  obtain ⟨y0⟩ := ‹Nonempty Y›
  have hm : Measurable (hK.mk K) := hK.measurable_mk
  set s : Set X := {x | hK.mk K x univ = 1} with hs
  have hsm : MeasurableSet s :=
    (Measure.measurable_coe MeasurableSet.univ).comp hm (measurableSet_singleton 1)
  set k : X → Measure Y := fun x => if x ∈ s then hK.mk K x else Measure.dirac y0 with hk
  have hkm : Measurable k := Measurable.ite hsm hm measurable_const
  refine ⟨⟨k, hkm⟩, ⟨fun x => ?_⟩, ?_, ?_⟩
  · change IsProbabilityMeasure (k x)
    by_cases hx : x ∈ s
    · rw [hk]; simp only [if_pos hx]; exact ⟨hx⟩
    · rw [hk]; simp only [if_neg hx]; infer_instance
  · filter_upwards [hprob, hK.ae_eq_mk] with x h1 h2
    have hx : x ∈ s := by
      rw [hs, mem_setOf_eq, ← h2]; exact h1.measure_univ
    change K x = k x
    rw [hk]; simp only [if_pos hx]; exact h2
  · have hae : ∀ᵐ x ∂μ.map F, K x = k x := by
      filter_upwards [hprob, hK.ae_eq_mk] with x h1 h2
      have hx : x ∈ s := by
        rw [hs, mem_setOf_eq, ← h2]; exact h1.measure_univ
      rw [hk]; simp only [if_pos hx]; exact h2
    have : IsMarkovKernel (⟨k, hkm⟩ : Kernel X Y) := ⟨fun x => by
      change IsProbabilityMeasure (k x)
      by_cases hx : x ∈ s
      · rw [hk]; simp only [if_pos hx]; exact ⟨hx⟩
      · rw [hk]; simp only [if_neg hx]; infer_instance⟩
    refine Measure.ext_prod fun {A B} hA hB => ?_
    rw [Measure.compProd_apply_prod hA hB,
      Measure.map_apply_of_aemeasurable (hF.prodMk hG) (hA.prod hB)]
    change μ {ω | F ω ∈ A ∧ G ω ∈ B} = _
    rw [hrect A B hA hB]
    have hBm : Measurable fun x => k x B := (Measure.measurable_coe hB).comp hkm
    change _ = ∫⁻ x in A, k x B ∂μ.map F
    rw [Measure.restrict_map_of_aemeasurable hF hA, lintegral_map' hBm.aemeasurable hF.restrict]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [ae_of_ae_map hF hae] with ω hω
    rw [hω]

/-- If almost every conditional law, restricted to `E`, is equivalent to `ν`, then so is the
law, restricted to `E`. -/
theorem equivalent_of_given (μ : Measure Ω) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {F : Ω → X}
    {G : Ω → O} {K : X → Measure O} [Nonempty O] (h : Given μ F G K) {E : Set O}
    (hE : MeasurableSet E) {ν : Measure O}
    (hν : ∀ᵐ x ∂μ.map F, Equivalent ((K x).restrict E) ν) :
    Equivalent ((μ.map G).restrict E) ν := by
  obtain ⟨κ, hκ, heq, hjoint⟩ := exists_kernel_of_given μ h
  have hF := h.1
  have hG := h.2.1
  have hmap : μ.map G = (μ.map F ⊗ₘ κ).snd := by
    rw [← hjoint, Measure.snd, AEMeasurable.map_map_of_aemeasurable
      measurable_snd.aemeasurable (hF.prodMk hG)]
    rfl
  have h0 : μ.map F ≠ 0 := fun h0 => hμ ((Measure.map_eq_zero_iff hF).1 h0)
  have key : ∀ T : Set O, MeasurableSet T →
      ((μ.map G).restrict E T = 0 ↔ ∀ᵐ x ∂μ.map F, κ x (T ∩ E) = 0) := by
    intro T hT
    rw [Measure.restrict_apply hT, hmap, Measure.snd_apply (hT.inter hE),
      Measure.compProd_apply (measurable_snd (hT.inter hE)),
      lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left (measurable_snd (hT.inter hE)))]
    rfl
  have key' : ∀ T : Set O, MeasurableSet T →
      ∀ᵐ x ∂μ.map F, (κ x (T ∩ E) = 0 ↔ ν T = 0) := by
    intro T hT
    filter_upwards [hν, heq] with x h1 h2
    rw [← Measure.restrict_apply hT, ← h2]
    exact ⟨fun h => h1.2 h, fun h => h1.1 h⟩
  constructor
  · refine Measure.AbsolutelyContinuous.mk fun T hT hz => (key T hT).2 ?_
    filter_upwards [key' T hT] with x hx using hx.2 hz
  · refine Measure.AbsolutelyContinuous.mk fun T hT hz => ?_
    have : (ae (μ.map F)).NeBot := ae_neBot.2 h0
    obtain ⟨x, h1, h2⟩ := (((key T hT).1 hz).and (key' T hT)).exists
    exact h2.1 h1

/-- Gluing: a conditional equivalence for the first variable given the second, and an
equivalence for a function of the second, give an equivalence of the joint law with the
product. -/
theorem equivalent_prod (μ : Measure Ω) [IsFiniteMeasure μ] {f : Ω → M} {g : Ω → Y}
    {K : Y → Measure M} [Nonempty M] (hgiv : Given μ g f K) {h : Y → O} (hh : Measurable h)
    {S : Set M} (hS : MeasurableSet S) {E : Set O} (hE : MeasurableSet E)
    {ν₁ : Measure M} [SFinite ν₁] {ν₂ : Measure O} [SFinite ν₂]
    (h1 : ∀ᵐ y ∂μ.map g, h y ∈ E → Equivalent ((K y).restrict S) ν₁)
    (h2 : Equivalent ((μ.map (h ∘ g)).restrict E) ν₂) :
    Equivalent ((μ.restrict {ω | f ω ∈ S ∧ h (g ω) ∈ E}).map fun ω => (f ω, h (g ω)))
      (ν₁.prod ν₂) := by
  obtain ⟨κ, hκ, heq, hjoint⟩ := exists_kernel_of_given μ hgiv
  have hg := hgiv.1
  have hf := hgiv.2.1
  set q : Y × M → M × O := fun z => (z.2, h z.1) with hq
  have hqm : Measurable q := measurable_snd.prodMk (hh.comp measurable_fst)
  set D : Set (Y × M) := (h ⁻¹' E) ×ˢ S with hD
  have hDm : MeasurableSet D := (hh hE).prod hS
  have hlaw : (μ.restrict {ω | f ω ∈ S ∧ h (g ω) ∈ E}).map (fun ω => (f ω, h (g ω)))
      = ((μ.map g ⊗ₘ κ).restrict D).map q := by
    have hpair : AEMeasurable (fun ω => (g ω, f ω)) μ := hg.prodMk hf
    have hset : {ω | f ω ∈ S ∧ h (g ω) ∈ E} = (fun ω => (g ω, f ω)) ⁻¹' D := by
      ext ω; simp [hD, and_comm]
    rw [← hjoint, hset, Measure.restrict_map_of_aemeasurable hpair hDm,
      AEMeasurable.map_map_of_aemeasurable hqm.aemeasurable hpair.restrict]
    rfl
  rw [hlaw]
  have key : ∀ T : Set (M × O), MeasurableSet T →
      (((μ.map g ⊗ₘ κ).restrict D).map q T = 0 ↔
        ∀ᵐ y ∂μ.map g, h y ∈ E → ν₁ {m | (m, h y) ∈ T} = 0) := by
    intro T hT
    have hm : MeasurableSet (q ⁻¹' T ∩ D) := (hqm hT).inter hDm
    rw [Measure.map_apply hqm hT, Measure.restrict_apply (hqm hT), Measure.compProd_apply hm,
      lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hm)]
    refine Filter.eventually_congr ?_
    filter_upwards [h1, heq] with y hy hk
    simp only [Pi.zero_apply]
    by_cases hyE : h y ∈ E
    · have hsec : Prod.mk y ⁻¹' (q ⁻¹' T ∩ D) = {m | (m, h y) ∈ T} ∩ S := by
        ext m; simp [hq, hD, hyE]
      have hTm : MeasurableSet {m | (m, h y) ∈ T} := measurable_prodMk_right hT
      rw [hsec, ← Measure.restrict_apply hTm, ← hk]
      exact ⟨fun h0 _ => (hy hyE).2 h0, fun h0 => (hy hyE).1 (h0 hyE)⟩
    · have hsec : Prod.mk y ⁻¹' (q ⁻¹' T ∩ D) = ∅ := by
        ext m; simp [hq, hD, hyE]
      rw [hsec, measure_empty]
      exact ⟨fun _ h' => absurd h' hyE, fun _ => rfl⟩
  have key2 : ∀ T : Set (M × O), MeasurableSet T →
      ((ν₁.prod ν₂) T = 0 ↔ ∀ᵐ y ∂μ.map g, h y ∈ E → ν₁ {m | (m, h y) ∈ T} = 0) := by
    intro T hT
    have hφ : Measurable fun o : O => ν₁ {m | (m, o) ∈ T} := measurable_measure_prodMk_right hT
    have hZ : MeasurableSet {o : O | ν₁ {m | (m, o) ∈ T} = 0} := hφ (measurableSet_singleton 0)
    have step : (ν₁.prod ν₂) T = 0 ↔ ∀ᵐ o ∂ν₂, ν₁ {m | (m, o) ∈ T} = 0 := by
      rw [Measure.prod_apply_symm hT, lintegral_eq_zero_iff (measurable_measure_prodMk_right hT)]
      rfl
    have move : (∀ᵐ o ∂ν₂, ν₁ {m | (m, o) ∈ T} = 0) ↔
        ∀ᵐ o ∂(μ.map (h ∘ g)).restrict E, ν₁ {m | (m, o) ∈ T} = 0 :=
      ⟨fun a => h2.1.ae_le a, fun a => h2.2.ae_le a⟩
    have push : μ.map (h ∘ g) = (μ.map g).map h :=
      (AEMeasurable.map_map_of_aemeasurable hh.aemeasurable hg).symm
    rw [step, move, ae_restrict_iff' hE, push, ae_map_iff hh.aemeasurable]
    exact (hE.imp hZ)
  constructor
  · refine Measure.AbsolutelyContinuous.mk fun T hT hz => ?_
    exact (key T hT).2 ((key2 T hT).1 hz)
  · refine Measure.AbsolutelyContinuous.mk fun T hT hz => ?_
    exact (key2 T hT).2 ((key T hT).1 hz)

end IGBlueprint.Lib.N77_5Glue
