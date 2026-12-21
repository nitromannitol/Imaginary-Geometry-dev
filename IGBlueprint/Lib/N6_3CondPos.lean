import IGBlueprint.Lib.N4_5ConditionalAll
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N4_1Loc

/-!
# Node 6.3: positive conditional probability of merger

IG.tex 2408-2410: "Thus the terminal null event cannot occur with positive probability for the
restricted `A`, by positive conditional probability of merger."

The positivity clause of `N6_3MergeAC.MergeCouplingAC` asks that every event of positive mass in
the first line meets the merger event with positive mass. This file reduces that clause to a
statement about the conditional field laws of node 4.5.

* `exists_kernel`: a finite kernel agreeing almost everywhere with a conditional law (`Given`).
* `map_eq_compProd`: the joint law is the composition of the first marginal with that kernel.
* `pos_of_compProd`, `pos_of_given`, `pos_of_condKernel`: if the conditional mass of the section
  of `M` is positive almost everywhere on `E`, then `M` charges every positive event of the first
  observation inside `E` (composition product, `Given` and Mathlib's `condKernel` forms).
* **`pos_of_pocketFields`**: on the paired law of node 4.5, it suffices that every probability
  law `Q` with `PocketFields k w c Q` charges the section of `M` at `c`, for almost every `c` in
  `E`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace IGBlueprint.Lib.N6_3CondPos
open IGBlueprint

variable {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]

/-- A finite kernel agreeing almost everywhere with a conditional law. -/
theorem exists_kernel {P : Measure Ω} {F : Ω → X} {G : Ω → Y} {K : X → Measure Y}
    (h : Given P F G K) :
    ∃ κ : Kernel X Y, IsFiniteKernel κ ∧ ∀ᵐ x ∂P.map F, κ x = K x := by
  obtain ⟨-, -, hK, hprob, -⟩ := h
  have hm : Measurable (hK.mk K) := hK.measurable_mk
  have hs : MeasurableSet {x | hK.mk K x univ ≤ 1} :=
    measurableSet_le ((Measure.measurable_coe MeasurableSet.univ).comp hm) measurable_const
  let κ0 : Kernel X Y := ⟨hK.mk K, hm⟩
  refine ⟨Kernel.piecewise hs κ0 0, ⟨⟨1, ENNReal.one_lt_top, fun x => ?_⟩⟩, ?_⟩
  · rw [Kernel.piecewise_apply]
    split_ifs with hx
    · exact hx
    · simp
  · filter_upwards [hK.ae_eq_mk, hprob] with x hx hp
    have hx1 : hK.mk K x univ ≤ 1 := by
      rw [← hx]
      exact (measure_univ (μ := K x)).le
    rw [Kernel.piecewise_apply]
    split_ifs with hmem
    · exact hx.symm
    · exact absurd hx1 hmem

/-- **The joint law is the composition** of the first marginal with the conditional kernel. -/
theorem map_eq_compProd {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X} {G : Ω → Y}
    {K : X → Measure Y} (h : Given P F G K) (hF : Measurable F) (hG : Measurable G)
    {κ : Kernel X Y} [IsFiniteKernel κ] (hκ : ∀ᵐ x ∂P.map F, κ x = K x) :
    P.map (fun ω => (F ω, G ω)) = (P.map F) ⊗ₘ κ := by
  have hFG : Measurable (fun ω => (F ω, G ω)) := hF.prodMk hG
  have hκ' : ∀ᵐ ω ∂P, κ (F ω) = K (F ω) := ae_of_ae_map hF.aemeasurable hκ
  have hrect : ∀ A B, MeasurableSet A → MeasurableSet B →
      P.map (fun ω => (F ω, G ω)) (A ×ˢ B) = ((P.map F) ⊗ₘ κ) (A ×ˢ B) := by
    intro A B hA hB
    rw [Measure.map_apply hFG (hA.prod hB), Measure.compProd_apply_prod hA hB]
    have he : (fun ω => (F ω, G ω)) ⁻¹' (A ×ˢ B) = {ω | F ω ∈ A ∧ G ω ∈ B} := rfl
    rw [he, h.2.2.2.2 A B hA hB, setLIntegral_map hA (κ.measurable_coe hB) hF]
    refine lintegral_congr_ae (ae_restrict_of_ae (hκ'.mono fun ω hω => ?_))
    show K (F ω) B = κ (F ω) B
    rw [hω]
  refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
  · rintro _ ⟨A, hA, B, hB, rfl⟩
    exact hrect A B hA hB
  · rw [← univ_prod_univ]
    exact hrect _ _ MeasurableSet.univ MeasurableSet.univ

/-- **Positivity in a composition product**: a set whose sections have positive kernel mass at
almost every point of `E` charges every positive cylinder over `E`. -/
theorem pos_of_compProd {μ : Measure X} [SFinite μ] {κ : Kernel X Y} [IsSFiniteKernel κ]
    {M : Set (X × Y)} (hM : MeasurableSet M) {E : Set X}
    (hpos : ∀ᵐ x ∂μ, x ∈ E → 0 < κ x (Prod.mk x ⁻¹' M))
    {S : Set X} (hS : MeasurableSet S) (hSE : S ⊆ E) (h0 : 0 < μ S) :
    0 < (μ ⊗ₘ κ) (S ×ˢ (univ : Set Y) ∩ M) := by
  have hT : MeasurableSet (S ×ˢ (univ : Set Y) ∩ M) := (hS.prod MeasurableSet.univ).inter hM
  rw [Measure.compProd_apply hT]
  have hmeas : Measurable fun x => κ x (Prod.mk x ⁻¹' M) := Kernel.measurable_kernel_prodMk_left hM
  have hle : ∫⁻ x in S, κ x (Prod.mk x ⁻¹' M) ∂μ ≤
      ∫⁻ x, κ x (Prod.mk x ⁻¹' (S ×ˢ (univ : Set Y) ∩ M)) ∂μ := by
    calc ∫⁻ x in S, κ x (Prod.mk x ⁻¹' M) ∂μ =
          ∫⁻ x in S, κ x (Prod.mk x ⁻¹' (S ×ˢ (univ : Set Y) ∩ M)) ∂μ := by
          refine setLIntegral_congr_fun hS (fun x hx => ?_)
          congr 1
          ext y
          simp [hx]
      _ ≤ _ := setLIntegral_le_lintegral _ _
  refine lt_of_lt_of_le (pos_iff_ne_zero.2 fun hzero => ?_) hle
  have hz := (lintegral_eq_zero_iff hmeas).1 hzero
  have hposS : ∀ᵐ x ∂μ.restrict S, 0 < κ x (Prod.mk x ⁻¹' M) :=
    (ae_restrict_iff' hS).2 (hpos.mono fun x hx hxS => hx (hSE hxS))
  have hfalse : ∀ᵐ x ∂μ.restrict S, False := by
    filter_upwards [hz, hposS] with x hx1 hx3
    exact hx3.ne' hx1
  have hν : μ.restrict S = 0 := ae_eq_bot.1 (Filter.eventually_false_iff_eq_bot.1 hfalse)
  rw [Measure.restrict_eq_zero] at hν
  exact h0.ne' hν

/-- **Positive conditional mass gives positive joint mass** on every positive event of the first
observation. -/
theorem pos_of_given {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X} {G : Ω → Y}
    {K : X → Measure Y} (h : Given P F G K) (hF : Measurable F) (hG : Measurable G)
    {M : Set (X × Y)} (hM : MeasurableSet M) {E : Set X}
    (hpos : ∀ᵐ x ∂P.map F, x ∈ E → 0 < K x (Prod.mk x ⁻¹' M))
    {S : Set X} (hS : MeasurableSet S) (hSE : S ⊆ E) (h0 : 0 < P (F ⁻¹' S)) :
    0 < P (F ⁻¹' S ∩ (fun ω => (F ω, G ω)) ⁻¹' M) := by
  obtain ⟨κ, hκf, hκ⟩ := exists_kernel h
  have hFG : Measurable (fun ω => (F ω, G ω)) := hF.prodMk hG
  have hT : MeasurableSet (S ×ˢ (univ : Set Y) ∩ M) := (hS.prod MeasurableSet.univ).inter hM
  have he : F ⁻¹' S ∩ (fun ω => (F ω, G ω)) ⁻¹' M =
      (fun ω => (F ω, G ω)) ⁻¹' (S ×ˢ (univ : Set Y) ∩ M) := by
    ext ω
    simp
  rw [he, ← Measure.map_apply hFG hT, map_eq_compProd h hF hG hκ]
  refine pos_of_compProd hM ?_ hS hSE (by rwa [Measure.map_apply hF hS])
  filter_upwards [hκ, hpos] with x hx1 hx2 hxE
  rw [hx1]
  exact hx2 hxE

/-- **Positive conditional mass for the conditional kernel** of a finite law on a product with a
standard Borel second factor. -/
theorem pos_of_condKernel [StandardBorelSpace Y] [Nonempty Y] {P : Measure (X × Y)}
    [IsFiniteMeasure P] {M : Set (X × Y)} (hM : MeasurableSet M) {E : Set X}
    (hpos : ∀ᵐ x ∂P.fst, x ∈ E → 0 < P.condKernel x (Prod.mk x ⁻¹' M))
    {S : Set X} (hS : MeasurableSet S) (hSE : S ⊆ E) (h0 : 0 < P (Prod.fst ⁻¹' S)) :
    0 < P (Prod.fst ⁻¹' S ∩ M) := by
  have he : Prod.fst ⁻¹' S ∩ M = S ×ˢ (univ : Set Y) ∩ M := by
    ext z
    simp
  rw [he, ← P.disintegrate P.condKernel]
  exact pos_of_compProd hM hpos hS hSE (by rwa [Measure.fst_apply hS])

/-- **Positive conditional probability of merger, through node 4.5.** On the paired law, the
event `M` charges every positive event of the curve inside `E`, provided every pocket-field law
charges the section of `M` at almost every curve of `E`. -/
theorem pos_of_pocketFields {k : ℝ} {w : Word} (hk : ordinary k) (hw : w.ready)
    {M : Set (Curve × HField)} (hM : MeasurableSet M) {E : Set Curve}
    (hQ : ∀ᵐ c ∂chordal k w, c ∈ E → ∀ Q : Measure HField, IsProbabilityMeasure Q →
      PocketFields k w c Q → 0 < Q (Prod.mk c ⁻¹' M))
    {S : Set Curve} (hS : MeasurableSet S) (hSE : S ⊆ E)
    (h0 : 0 < paired k w (Prod.fst ⁻¹' S)) :
    0 < paired k w (Prod.fst ⁻¹' S ∩ M) := by
  have : IsProbabilityMeasure (paired k w) := N4_1.isProbabilityMeasure_paired hk.1 hw.1
  obtain ⟨K, hgiven, hR⟩ := Lib.N4_5ConditionalAll.C2 hk hw
  have hfst : (paired k w).map Prod.fst = chordal k w := N15_6.paired_fst hk.1 hw.1
  have hpos : ∀ᵐ c ∂(paired k w).map Prod.fst, c ∈ E → 0 < K c (Prod.mk c ⁻¹' M) := by
    have hQ' : ∀ᵐ c ∂(paired k w).map Prod.fst, c ∈ E → ∀ Q : Measure HField,
        IsProbabilityMeasure Q → PocketFields k w c Q → 0 < Q (Prod.mk c ⁻¹' M) := by
      rw [hfst]
      exact hQ
    filter_upwards [hR, hgiven.2.2.2.1, hQ'] with c hc hp hq hcE
    exact hq hcE (K c) hp hc
  have h := pos_of_given hgiven measurable_fst measurable_snd hM hpos hS hSE h0
  simpa only [Prod.mk.eta, preimage_id'] using h

end IGBlueprint.Lib.N6_3CondPos
