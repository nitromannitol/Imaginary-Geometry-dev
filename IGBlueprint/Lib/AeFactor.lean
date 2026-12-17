import IGBlueprint.Lib.MathlibAll
import IGBlueprint.Laws

/-!
# Kernels read off a measurable map, on standard Borel spaces

Let `π : Ω → C` be a measurable map from a standard Borel space `Ω`. A function on `Ω` that agrees
almost surely with a function `ψ ∘ π` (where `ψ` is any function on `C`) is almost surely
`g ∘ π` for a **measurable** `g`, and `ψ = g` almost everywhere for the image law (`ae_factor`).
The proof uses the Lusin separation theorem and the Doob–Dynkin lemma (`exists_factor`), and the
compact images of a finer Polish topology in which `π` is continuous (`ae_map_of_image`).

`given_of_ae` applies this to conditional laws. A family of laws `Q ω`, measurable in `ω`, with
`P {F (π ω) ∈ A₁ ∧ G' ω ∈ A} = ∫⁻_{F (π ω) ∈ A₁} Q ω A` and almost surely a function of
`F (π ω)`, is a version of the conditional law of `G` given `F` under `P.map π`. No measurability
of the function of `F` is assumed.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.AeFactor

/-! ### Compact images -/

/-- **A full set maps onto a set of full image measure**, for a continuous map on a Polish space:
the images of compact subsets are closed. -/
theorem ae_map_of_image_cont {Ω C : Type} [TopologicalSpace Ω] [PolishSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] [TopologicalSpace C] [T2Space C] [MeasurableSpace C]
    [OpensMeasurableSpace C] {P : Measure Ω} [IsFiniteMeasure P] {π : Ω → C}
    (hπ : Continuous π) (hπm : Measurable π) {E : Set Ω} (hE : MeasurableSet E)
    (hEc : P Eᶜ = 0) {p : C → Prop} (hp : ∀ ω ∈ E, p (π ω)) : ∀ᵐ x ∂P.map π, p x := by
  have hε : ∀ n : ℕ, ((n : ℝ≥0∞) + 1)⁻¹ ≠ 0 := fun n => by simp
  choose K hKE hKc hKlt using fun n : ℕ =>
    hE.exists_isCompact_lt_add (measure_ne_top P E) (hε n)
  set T : Set C := ⋃ n, π '' K n with hT
  have hTm : MeasurableSet T :=
    MeasurableSet.iUnion fun n => ((hKc n).image hπ).isClosed.measurableSet
  have hTsub : T ⊆ {x | p x} := by
    intro x hx
    obtain ⟨n, ω, hω, rfl⟩ := mem_iUnion.1 hx
    exact hp ω (hKE n hω)
  have h0 : P (π ⁻¹' Tᶜ) = 0 := by
    have hle : ∀ n : ℕ, P (π ⁻¹' Tᶜ) ≤ ((n : ℝ≥0∞) + 1)⁻¹ := fun n => by
      have hsub : π ⁻¹' Tᶜ ⊆ Eᶜ ∪ (E \ K n) := by
        intro ω hω
        by_cases hωE : ω ∈ E
        · refine Or.inr ⟨hωE, fun hωK => hω ?_⟩
          exact mem_iUnion.2 ⟨n, ω, hωK, rfl⟩
        · exact Or.inl hωE
      have hKm : MeasurableSet (K n) := (hKc n).isClosed.measurableSet
      calc P (π ⁻¹' Tᶜ) ≤ P (Eᶜ ∪ (E \ K n)) := measure_mono hsub
        _ ≤ P Eᶜ + P (E \ K n) := measure_union_le _ _
        _ = P E - P (K n) := by
          rw [hEc, zero_add, measure_diff (hKE n) hKm.nullMeasurableSet (measure_ne_top P _)]
        _ ≤ ((n : ℝ≥0∞) + 1)⁻¹ :=
          (ENNReal.sub_lt_of_lt_add (measure_mono (hKE n)) (by rw [add_comm]; exact hKlt n)).le
    have hlim : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
      have h := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
      refine h.congr fun n => ?_
      simp
    exact nonpos_iff_eq_zero.1 (ge_of_tendsto' hlim hle)
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_) ((Measure.map_apply hπm hTm.compl).trans h0)
  exact fun hxT => hx (hTsub hxT)

/-- **A full set maps onto a set of full image measure**, for a measurable map between standard
Borel spaces. -/
theorem ae_map_of_image {Ω C : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace C] [StandardBorelSpace C] {P : Measure Ω} [IsFiniteMeasure P] {π : Ω → C}
    (hπ : Measurable π) {E : Set Ω} (hE : MeasurableSet E) (hEc : P Eᶜ = 0) {p : C → Prop}
    (hp : ∀ ω ∈ E, p (π ω)) : ∀ᵐ x ∂P.map π, p x := by
  letI := upgradeStandardBorel C
  letI := upgradeStandardBorel Ω
  obtain ⟨t', hle, hc, hpol⟩ := hπ.exists_continuous
  have hb : @BorelSpace Ω t' _ :=
    ⟨(eq_borel_upgradeStandardBorel Ω).trans (@borel_eq_borel_of_le Ω t' (upgradeStandardBorel Ω).toTopologicalSpace hpol
      (upgradeStandardBorel Ω).toPolishSpace hle).symm⟩
  exact @ae_map_of_image_cont Ω C t' hpol _ hb _ _ _ _ P _ π hc hπ E hE hEc p hp

/-! ### Lusin separation and Doob–Dynkin -/

/-- **A measurable function that factors through `π` on a measurable set factors measurably.** -/
theorem exists_factor {Ω C Z : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace C] [StandardBorelSpace C] [MeasurableSpace Z] [StandardBorelSpace Z]
    [Nonempty Z] {π : Ω → C} (hπ : Measurable π) {φ : Ω → Z} (hφ : Measurable φ) {E : Set Ω}
    (hE : MeasurableSet E) {ψ : C → Z} (h : ∀ ω ∈ E, φ ω = ψ (π ω)) :
    ∃ g : C → Z, Measurable g ∧ ∀ ω ∈ E, φ ω = g (π ω) := by
  letI := upgradeStandardBorel C
  haveI : StandardBorelSpace E := hE.standardBorel
  set πE : E → C := fun ω => π ω
  set φE : E → Z := fun ω => φ ω
  have hm : Measurable[MeasurableSpace.comap πE inferInstance] φE := by
    intro B hB
    have h1 : AnalyticSet (π '' (E ∩ φ ⁻¹' B)) := (hE.inter (hφ hB)).analyticSet_image hπ
    have h2 : AnalyticSet (π '' (E ∩ φ ⁻¹' Bᶜ)) := (hE.inter (hφ hB.compl)).analyticSet_image hπ
    have hd : Disjoint (π '' (E ∩ φ ⁻¹' B)) (π '' (E ∩ φ ⁻¹' Bᶜ)) := by
      rw [Set.disjoint_left]
      rintro x ⟨ω₁, ⟨hω₁E, hω₁B⟩, rfl⟩ ⟨ω₂, ⟨hω₂E, hω₂B⟩, he⟩
      apply hω₂B
      rw [h ω₂ hω₂E, he, ← h ω₁ hω₁E]
      exact hω₁B
    obtain ⟨M, hM1, hM2, hMm⟩ := h1.measurablySeparable h2 hd
    refine ⟨M, hMm, ?_⟩
    ext ⟨ω, hω⟩
    simp only [mem_preimage, πE, φE]
    constructor
    · intro hωM
      by_contra hωB
      exact Set.disjoint_left.1 hM2 ⟨ω, ⟨hω, hωB⟩, rfl⟩ hωM
    · intro hωB
      exact hM1 ⟨ω, ⟨hω, hωB⟩, rfl⟩
  obtain ⟨g, hg, hfac⟩ := hm.exists_eq_measurable_comp
  exact ⟨g, hg, fun ω hω => congrFun hfac ⟨ω, hω⟩⟩

/-- **The a.e. factor lemma.** If `φ = ψ ∘ π` almost surely, with `φ` and `π` measurable on a
standard Borel space, then `ψ` agrees with a measurable function almost everywhere for the image
law, and `φ = g ∘ π` almost surely. -/
theorem ae_factor {Ω C Z : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace C] [StandardBorelSpace C] [MeasurableSpace Z] [StandardBorelSpace Z]
    [Nonempty Z] {P : Measure Ω} [IsFiniteMeasure P] {π : Ω → C} (hπ : Measurable π)
    {φ : Ω → Z} (hφ : Measurable φ) {ψ : C → Z} (h : ∀ᵐ ω ∂P, φ ω = ψ (π ω)) :
    ∃ g : C → Z, Measurable g ∧ (∀ᵐ x ∂P.map π, ψ x = g x) ∧ ∀ᵐ ω ∂P, φ ω = g (π ω) := by
  set N := toMeasurable P {ω | ¬ φ ω = ψ (π ω)}
  have hN0 : P N = 0 := by rw [measure_toMeasurable]; exact ae_iff.1 h
  have hE : MeasurableSet Nᶜ := (measurableSet_toMeasurable _ _).compl
  have hgood : ∀ ω ∈ Nᶜ, φ ω = ψ (π ω) := fun ω hω => by
    by_contra hne
    exact hω (subset_toMeasurable _ _ hne)
  obtain ⟨g, hg, hfac⟩ := exists_factor hπ hφ hE hgood
  have hEc : P Nᶜᶜ = 0 := by rw [compl_compl]; exact hN0
  refine ⟨g, hg, ae_map_of_image hπ hE hEc fun ω hω => ?_, ?_⟩
  · rw [← hgood ω hω, hfac ω hω]
  · exact measure_mono_null (fun ω hω => by_contra fun hωN => hω (hfac ω (by simpa using hωN)))
      hN0

/-- A function almost surely read off `π` is almost everywhere measurable for the image law. -/
theorem aemeasurable_of_factor {Ω C Z : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace C] [StandardBorelSpace C] [MeasurableSpace Z] [StandardBorelSpace Z]
    [Nonempty Z] {P : Measure Ω} [IsFiniteMeasure P] {π : Ω → C} (hπ : Measurable π)
    {φ : Ω → Z} (hφ : Measurable φ) {ψ : C → Z} (h : ∀ᵐ ω ∂P, φ ω = ψ (π ω)) :
    AEMeasurable ψ (P.map π) := by
  obtain ⟨g, hg, hae, -⟩ := ae_factor hπ hφ h
  exact ⟨g, hg, hae⟩

/-- An almost sure property read off `π` holds almost everywhere for the image law (no
measurability of the property is needed). -/
theorem ae_map_of_ae {Ω C : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace C] [StandardBorelSpace C] {P : Measure Ω} [IsFiniteMeasure P] {π : Ω → C}
    (hπ : Measurable π) {p : C → Prop} (h : ∀ᵐ ω ∂P, p (π ω)) : ∀ᵐ x ∂P.map π, p x := by
  set N := toMeasurable P {ω | ¬ p (π ω)}
  have hN0 : P N = 0 := by rw [measure_toMeasurable]; exact ae_iff.1 h
  refine ae_map_of_image hπ (measurableSet_toMeasurable _ _).compl (by rwa [compl_compl])
    fun ω hω => ?_
  by_contra hne
  exact hω (subset_toMeasurable _ _ hne)

/-! ### Conditional laws read off a map -/

/-- An enumeration of the countable generating set. -/
def genEnum (Y : Type) [MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Y] : ℕ → Set Y :=
  Classical.choose ((MeasurableSpace.countable_countableGeneratingSet (α := Y)).exists_eq_range
    MeasurableSpace.nonempty_countableGeneratingSet)

theorem genEnum_spec (Y : Type) [MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Y] :
    MeasurableSpace.countableGeneratingSet Y = range (genEnum Y) :=
  Classical.choose_spec ((MeasurableSpace.countable_countableGeneratingSet (α := Y)).exists_eq_range
    MeasurableSpace.nonempty_countableGeneratingSet)

/-- A countable π-system generating a countably generated measurable space: the finite
intersections of an enumeration of its generating set. -/
def piGen (Y : Type) [MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Y] (s : Finset ℕ) :
    Set Y :=
  ⋂ i ∈ s, genEnum Y i

section PiGen

variable {Y : Type} [MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Y]

theorem measurableSet_piGen (s : Finset ℕ) : MeasurableSet (piGen Y s) := by
  refine Finset.measurableSet_biInter s fun i _ => ?_
  refine MeasurableSpace.measurableSet_countableGeneratingSet ?_
  rw [genEnum_spec]
  exact mem_range_self i

theorem isPiSystem_piGen : IsPiSystem (range (piGen Y)) := by
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ -
  refine ⟨s ∪ t, ?_⟩
  ext y
  simp only [piGen, mem_inter_iff, mem_iInter, Finset.mem_union]
  exact ⟨fun h => ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩,
    fun h i hi => hi.elim (h.1 i) (h.2 i)⟩

theorem generateFrom_piGen : ‹MeasurableSpace Y› = MeasurableSpace.generateFrom (range (piGen Y)) := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · conv_lhs => rw [← MeasurableSpace.generateFrom_countableGeneratingSet (α := Y)]
    refine MeasurableSpace.generateFrom_le fun t ht => ?_
    rw [genEnum_spec] at ht
    obtain ⟨i, rfl⟩ := ht
    refine MeasurableSpace.measurableSet_generateFrom ⟨{i}, ?_⟩
    simp only [piGen, Finset.set_biInter_singleton]
  · rintro _ ⟨s, rfl⟩
    exact measurableSet_piGen s

theorem piGen_empty : piGen Y ∅ = univ := by simp [piGen]

/-- Two finite measures agreeing on `piGen` are equal. -/
theorem ext_piGen {μ ν : Measure Y} [IsFiniteMeasure μ] (h : ∀ s, μ (piGen Y s) = ν (piGen Y s)) :
    μ = ν := by
  refine ext_of_generate_finite _ generateFrom_piGen isPiSystem_piGen ?_ ?_
  · rintro _ ⟨s, rfl⟩
    exact h s
  · rw [← piGen_empty]
    exact h ∅

end PiGen

/-- **Conditional laws read off a map.** Let `Q ω` be laws, measurable in `ω`, such that
`P {F (π ω) ∈ A₁ ∧ G' ω ∈ A} = ∫⁻_{F (π ω) ∈ A₁} Q ω A`, where `G' = G ∘ π` almost surely, and
`Q ω = L (F (π ω))` almost surely for some function `L` (not assumed measurable). Then under the
image law `P.map π`, the conditional law of `G` given `F` has a version satisfying every relation
that `Q ω` satisfies with `F (π ω)` almost surely. -/
theorem conditional_of_ae {Ω C X Y : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace C] [StandardBorelSpace C] [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {P : Measure Ω} [IsFiniteMeasure P] {π : Ω → C} (hπ : Measurable π)
    {F : C → X} (hF : Measurable F) {G : C → Y} {G' : Ω → Y} (hG' : Measurable G')
    (hGG : ∀ᵐ ω ∂P, G' ω = G (π ω))
    {Q : Ω → Measure Y} (hQ : ∀ A, MeasurableSet A → Measurable fun ω => Q ω A)
    {L : X → Measure Y} (hQL : ∀ᵐ ω ∂P, Q ω = L (F (π ω)))
    (hjoint : ∀ A₁ A, MeasurableSet A₁ → MeasurableSet A →
      P {ω | F (π ω) ∈ A₁ ∧ G' ω ∈ A} = ∫⁻ ω in (fun ω => F (π ω)) ⁻¹' A₁, Q ω A ∂P)
    {R : X → Measure Y → Prop} (hR : ∀ᵐ ω ∂P, R (F (π ω)) (Q ω)) :
    IGBlueprint.Conditional (P.map π) F G R := by
  set ρ : Ω → X := fun ω => F (π ω) with hρ
  have hρm : Measurable ρ := hF.comp hπ
  -- a measurable version of `G`
  obtain ⟨gG, hgG, hGae, hG'ae⟩ := ae_factor hπ hG' hGG
  have hGm : AEMeasurable G (P.map π) := ⟨gG, hgG, hGae⟩
  set κ := condDistrib G F (P.map π)
  refine ⟨κ, ⟨hF.aemeasurable, hGm, κ.measurable.aemeasurable, ae_of_all _ fun x => inferInstance,
    fun A B hA hB => (setLIntegral_preimage_condDistrib hF hGm hB hA).symm⟩, ?_⟩
  have hν : (P.map π).map F = P.map ρ := Measure.map_map hF hπ
  rw [hν]
  -- the values of `Q` on the π-system, read off `ρ`
  haveI : StandardBorelSpace (Finset ℕ → ℝ≥0∞) := StandardBorelSpace.pi_countable
  have hφm : Measurable fun ω (s : Finset ℕ) => Q ω (piGen Y s) :=
    measurable_pi_iff.2 fun s => hQ _ (measurableSet_piGen s)
  have hφψ : ∀ᵐ ω ∂P, (fun s : Finset ℕ => Q ω (piGen Y s)) =
      (fun x (s : Finset ℕ) => L x (piGen Y s)) (ρ ω) := by
    filter_upwards [hQL] with ω h
    rw [h]
  obtain ⟨g, hg, hψg, hφg⟩ :=
    ae_factor (ψ := fun x (s : Finset ℕ) => L x (piGen Y s)) hρm hφm hφψ
  -- the kernel agrees with `g` on the π-system
  have hκg : ∀ s, ∀ᵐ x ∂P.map ρ, κ x (piGen Y s) = g x s := fun s => by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
      (κ.measurable_coe (measurableSet_piGen s)) (f := fun x => κ x (piGen Y s))
      (g := fun x => g x s) ((measurable_pi_apply s).comp hg)
      fun A hA _ => ?_
    have hBs := measurableSet_piGen (Y := Y) s
    rw [← hν, setLIntegral_map hA (κ.measurable_coe hBs) hF,
      setLIntegral_preimage_condDistrib hF hGm hBs hA]
    have e1 : (P.map π) (F ⁻¹' A ∩ G ⁻¹' piGen Y s) = (P.map π) (F ⁻¹' A ∩ gG ⁻¹' piGen Y s) := by
      refine measure_congr ?_
      filter_upwards [hGae] with c hc
      simp only [eq_iff_iff]
      show c ∈ F ⁻¹' A ∩ G ⁻¹' piGen Y s ↔ c ∈ F ⁻¹' A ∩ gG ⁻¹' piGen Y s
      simp only [mem_inter_iff, mem_preimage, hc]
    rw [e1, Measure.map_apply hπ ((hF hA).inter (hgG hBs))]
    have e2 : P (π ⁻¹' (F ⁻¹' A ∩ gG ⁻¹' piGen Y s)) = P {ω | ρ ω ∈ A ∧ G' ω ∈ piGen Y s} := by
      refine measure_congr ?_
      filter_upwards [hG'ae] with ω hω
      simp only [eq_iff_iff]
      show (F (π ω) ∈ A ∧ gG (π ω) ∈ piGen Y s) ↔ (F (π ω) ∈ A ∧ G' ω ∈ piGen Y s)
      rw [hω]
    have hgs : Measurable fun x => g x s := (measurable_pi_apply s).comp hg
    rw [e2, hjoint A _ hA hBs, hν, setLIntegral_map hA hgs hρm]
    refine setLIntegral_congr_fun_ae (hρm hA) ?_
    filter_upwards [hφg] with ω hω _
    exact congrFun hω s
  have hall := ae_all_iff.2 hκg
  have hRL : ∀ᵐ x ∂P.map ρ, R x (L x) := by
    refine ae_map_of_ae hρm ?_
    filter_upwards [hR, hQL] with ω h1 h2
    rw [← h2]
    exact h1
  filter_upwards [hall, hψg, hRL] with x h1 h2 h3
  have hκL : κ x = L x := by
    refine ext_piGen fun s => ?_
    rw [h1 s, ← h2]
  rw [hκL]
  exact h3

/-! ### Through a standard Borel code -/

section Code

variable {Ω Ω₀ : Type} [MeasurableSpace Ω] [MeasurableSpace Ω₀] {P : Measure Ω}
  {code : Ω → Ω₀} {decode : Ω₀ → Ω}

/-- An almost sure property passes to the code, read through the decoding. -/
theorem ae_map_code (hc : Measurable code) (hd : Measurable decode)
    (hdc : ∀ᵐ ω ∂P, decode (code ω) = ω) {p : Ω → Prop} (h : ∀ᵐ ω ∂P, p ω) :
    ∀ᵐ z ∂P.map code, p (decode z) := by
  set N := toMeasurable P {ω | ¬ p ω}
  have hN0 : P N = 0 := by rw [measure_toMeasurable]; exact ae_iff.1 h
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  rw [ae_iff]
  refine measure_mono_null (t := decode ⁻¹' N) (fun z hz => subset_toMeasurable _ _ hz) ?_
  rw [Measure.map_apply hc (hd hNm)]
  refine (measure_congr ?_).trans hN0
  filter_upwards [hdc] with ω hω
  simp only [eq_iff_iff]
  show decode (code ω) ∈ N ↔ ω ∈ N
  rw [hω]

theorem map_code (hc : Measurable code) (hd : Measurable decode)
    (hdc : ∀ᵐ ω ∂P, decode (code ω) = ω) {C : Type} [MeasurableSpace C] {π : Ω → C}
    (hπ : Measurable π) : (P.map code).map (π ∘ decode) = P.map π := by
  rw [Measure.map_map (hπ.comp hd) hc]
  refine Measure.map_congr ?_
  filter_upwards [hdc] with ω hω
  simp only [Function.comp_apply, hω]

/-- **`conditional_of_ae` on a space with a standard Borel code.** -/
theorem conditional_of_ae_code [StandardBorelSpace Ω₀] [IsFiniteMeasure P]
    (hc : Measurable code) (hd : Measurable decode) (hdc : ∀ᵐ ω ∂P, decode (code ω) = ω)
    {C X Y : Type} [MeasurableSpace C] [StandardBorelSpace C] [MeasurableSpace X]
    [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {π : Ω → C} (hπ : Measurable π)
    {F : C → X} (hF : Measurable F) {G : C → Y} {G' : Ω → Y} (hG' : Measurable G')
    (hGG : ∀ᵐ ω ∂P, G' ω = G (π ω))
    {Q : Ω → Measure Y} (hQ : ∀ A, MeasurableSet A → Measurable fun ω => Q ω A)
    {L : X → Measure Y} (hQL : ∀ᵐ ω ∂P, Q ω = L (F (π ω)))
    (hjoint : ∀ A₁ A, MeasurableSet A₁ → MeasurableSet A →
      P {ω | F (π ω) ∈ A₁ ∧ G' ω ∈ A} = ∫⁻ ω in (fun ω => F (π ω)) ⁻¹' A₁, Q ω A ∂P)
    {R : X → Measure Y → Prop} (hR : ∀ᵐ ω ∂P, R (F (π ω)) (Q ω)) :
    IGBlueprint.Conditional (P.map π) F G R := by
  rw [← map_code hc hd hdc hπ]
  refine conditional_of_ae (P := P.map code) (hπ.comp hd) hF (hG'.comp hd)
    (ae_map_code hc hd hdc hGG) (Q := fun z => Q (decode z)) (fun A hA => (hQ A hA).comp hd)
    (ae_map_code hc hd hdc hQL) (fun A₁ A hA₁ hA => ?_) (ae_map_code hc hd hdc hR)
  have hρ : Measurable fun z => F (π (decode z)) := hF.comp (hπ.comp hd)
  show (P.map code) ((fun z => F (π (decode z))) ⁻¹' A₁ ∩ (fun z => G' (decode z)) ⁻¹' A) =
    ∫⁻ z in (fun z => F (π (decode z))) ⁻¹' A₁, Q (decode z) A ∂(P.map code)
  have hGd : MeasurableSet ((fun z => G' (decode z)) ⁻¹' A) := (hG'.comp hd) hA
  have hQd : Measurable fun z => Q (decode z) A := (hQ A hA).comp hd
  rw [Measure.map_apply hc ((hρ hA₁).inter hGd), setLIntegral_map (hρ hA₁) hQd hc]
  have e1 : P (code ⁻¹' ((fun z => F (π (decode z))) ⁻¹' A₁ ∩ (fun z => G' (decode z)) ⁻¹' A)) =
      P {ω | F (π ω) ∈ A₁ ∧ G' ω ∈ A} := by
    refine measure_congr ?_
    filter_upwards [hdc] with ω hω
    simp only [eq_iff_iff]
    show (F (π (decode (code ω))) ∈ A₁ ∧ G' (decode (code ω)) ∈ A) ↔ (F (π ω) ∈ A₁ ∧ G' ω ∈ A)
    rw [hω]
  have hset : code ⁻¹' ((fun z => F (π (decode z))) ⁻¹' A₁) =ᵐ[P]
      (fun ω => F (π ω)) ⁻¹' A₁ := by
    filter_upwards [hdc] with ω hω
    simp only [eq_iff_iff]
    show F (π (decode (code ω))) ∈ A₁ ↔ F (π ω) ∈ A₁
    rw [hω]
  rw [e1, hjoint A₁ A hA₁ hA, Measure.restrict_congr_set hset]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hdc] with ω hω
  rw [hω]

end Code

end IGBlueprint.Lib.AeFactor
