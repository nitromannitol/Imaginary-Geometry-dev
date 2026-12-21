import IGBlueprint.Lib.N6_3CondPos
import IGBlueprint.Lib.N5_2PairedComparison

/-!
# Node 6.3: positive conditional merger for two boundary lines

IG.tex 2398-2410 couples the boundary line `A` from `u` with the boundary line `B` from `v` of one
field, and needs every positive event of `A` to meet the merger event with positive probability.

`boundary_paired` turns events of the recentred pair `(A, B)` into events of the paired law, and
`pos_of_boundaryLines` (pocket field laws) and `pos_of_boundaryLines_condKernel` (conditional
kernel) reduce the positivity to the conditional field laws of node 4.5. Write `Bof H` for
the line of the word at `v` read from the field recentred at `v`. If, for almost every curve `c`
of `E` and every law `Q` with `PocketFields k w c Q`, the field `H` puts positive `Q`-mass on
`(c, Bof H) ∈ M`, then the pair of recentred lines `(A, B)` lies in `M` with positive probability
on every positive event of `A` inside `E`.

The proof follows `N5_2.ae_actual_bank_closing`: the recentred line `A` and its recentred field
have the paired law (`pathOf_boundary_all`), the recentred field of `B` is the recentring of that
field, and `B` is the graph of its own field (`fieldGraph_graphPath`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace IGBlueprint.Lib.N6_3CondLine
open IGBlueprint IGBlueprint.Lib.N5_2

/-- The second line read from the field recentred at its seed. -/
def secondLine (k : ℝ) (w : Word) (x : ℝ) (H : HField) : Curve :=
  graphPath k w (pullAdd hWin (fun z => z + x) (fun _ => 0) H)

theorem measurable_secondLine {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) (x : ℝ) :
    Measurable (secondLine k w x) :=
  (N5_4.fieldGraph_graphPath hk hw).1.comp (measurable_recenter x)

/-- **The coupled events are events of the paired law.** For boundary lines `A` from `u` and `B`
from `v` of one field, events of the recentred pair `(A, B)` are events of the paired law of the
word at `u`, with `B` read from the field by `secondLine`. -/
theorem boundary_paired {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k u v θ : ℝ} (hk : 0 < k) {b : Steps}
    (hv : (b.word k v θ).ordered)
    {h : Ω → HField} {A B : Ω → Curve}
    (hA : BoundaryLine k b u θ P h A) (hB : BoundaryLine k b v θ P h B)
    {M : Set (Curve × Curve)} (hM : MeasurableSet M) {S : Set Curve} (hS : MeasurableSet S) :
    P ((fun ω => (A ω).map (translate (-u))) ⁻¹' S) = paired k (b.word k u θ) (Prod.fst ⁻¹' S) ∧
    P ((fun ω => (A ω).map (translate (-u))) ⁻¹' S ∩
      {ω | ((A ω).map (translate (-u)), (B ω).map (translate (-v))) ∈ M}) =
      paired k (b.word k u θ) (Prod.fst ⁻¹' S ∩
        {p | (p.1, secondLine k (b.word k v θ) (v - u) p.2) ∈ M}) := by
  obtain ⟨HA, hTA, hPA⟩ := pathOf_boundary_all hk hA
  obtain ⟨HB, hTB, hPB⟩ := pathOf_boundary_all hk hB
  set Ac : Ω → Curve := fun ω => (A ω).map (translate (-u)) with hAc
  set Bc : Ω → Curve := fun ω => (B ω).map (translate (-v)) with hBc
  set Bof : HField → Curve := secondLine k (b.word k v θ) (v - u) with hBof
  have hBofm : Measurable Bof := measurable_secondLine hk hv (v - u)
  have he₁ (ω : Ω) : pullAdd hWin (fun z => z + (v - u : ℝ)) (fun _ => 0) (HA ω) = HB ω := by
    rw [translate_eq_pullAdd (hTA ω), translate_eq_pullAdd (hTB ω), recenter_comp]
  have hGB : ∀ᵐ ω ∂P, graphPath k (b.word k v θ) (HB ω) = Bc ω := by
    have hG := (N5_4.fieldGraph_graphPath hk hv).2
    rw [← hPB.2] at hG
    exact ae_of_ae_map hPB.1 hG
  have hBe : ∀ᵐ ω ∂P, Bc ω = Bof (HA ω) := by
    filter_upwards [hGB] with ω hω
    rw [← hω, hBof, secondLine, he₁]
  set M' : Set (Curve × HField) := {p | (p.1, Bof p.2) ∈ M} with hM'
  have hM'm : MeasurableSet M' := hM.preimage (measurable_fst.prodMk (hBofm.comp measurable_snd))
  set Φ : Ω → Curve × HField := fun ω => (Ac ω, HA ω) with hΦ
  have hΦm : AEMeasurable Φ P := hPA.1
  have hΦl : P.map Φ = paired k (b.word k u θ) := hPA.2
  have hT : MeasurableSet (Prod.fst ⁻¹' S ∩ M') := (measurable_fst hS).inter hM'm
  have hset : Ac ⁻¹' S ∩ {ω | (Ac ω, Bc ω) ∈ M} =ᵐ[P] Φ ⁻¹' (Prod.fst ⁻¹' S ∩ M') := by
    filter_upwards [hBe] with ω hω
    change (ω ∈ Ac ⁻¹' S ∩ {ω | (Ac ω, Bc ω) ∈ M}) = (Φ ω ∈ Prod.fst ⁻¹' S ∩ M')
    simp only [mem_inter_iff, mem_preimage, mem_setOf_eq, hΦ, hM', hω]
  refine ⟨?_, ?_⟩
  · rw [← hΦl, Measure.map_apply_of_aemeasurable hΦm (measurable_fst hS)]
    rfl
  · rw [measure_congr hset, ← Measure.map_apply_of_aemeasurable hΦm hT, hΦl]

/-- **Positive conditional merger for two boundary lines of one field**, through the pocket field
laws of node 4.5. -/
theorem pos_of_boundaryLines {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k u v θ : ℝ} (hk : ordinary k) {b : Steps}
    (hu : (b.word k u θ).ready) (hv : (b.word k v θ).ordered)
    {h : Ω → HField} {A B : Ω → Curve}
    (hA : BoundaryLine k b u θ P h A) (hB : BoundaryLine k b v θ P h B)
    {M : Set (Curve × Curve)} (hM : MeasurableSet M) {E : Set Curve}
    (hQ : ∀ᵐ c ∂chordal k (b.word k u θ), c ∈ E → ∀ Q : Measure HField, IsProbabilityMeasure Q →
      PocketFields k (b.word k u θ) c Q →
        0 < Q {H | (c, secondLine k (b.word k v θ) (v - u) H) ∈ M})
    {S : Set Curve} (hS : MeasurableSet S) (hSE : S ⊆ E)
    (h0 : 0 < P ((fun ω => (A ω).map (translate (-u))) ⁻¹' S)) :
    0 < P ((fun ω => (A ω).map (translate (-u))) ⁻¹' S ∩
      {ω | ((A ω).map (translate (-u)), (B ω).map (translate (-v))) ∈ M}) := by
  obtain ⟨h1, h2⟩ := boundary_paired hk.1 hv hA hB hM hS
  have hM'm : MeasurableSet {p : Curve × HField | (p.1, secondLine k (b.word k v θ) (v - u) p.2) ∈ M} :=
    hM.preimage (measurable_fst.prodMk ((measurable_secondLine hk.1 hv (v - u)).comp measurable_snd))
  rw [h2]
  rw [h1] at h0
  refine N6_3CondPos.pos_of_pocketFields hk hu hM'm ?_ hS hSE h0
  filter_upwards [hQ] with c hc hcE Q hQp hQc
  exact hc hcE Q hQp hQc

/-- **Positive conditional merger for two boundary lines of one field**, through the conditional
kernel of the paired law (the form produced by `N5_2.fixed_conditional_comparison`). -/
theorem pos_of_boundaryLines_condKernel {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k u v θ : ℝ} (hk : ordinary k) {b : Steps}
    (hu : (b.word k u θ).ready) (hv : (b.word k v θ).ordered)
    {h : Ω → HField} {A B : Ω → Curve}
    (hA : BoundaryLine k b u θ P h A) (hB : BoundaryLine k b v θ P h B)
    {M : Set (Curve × Curve)} (hM : MeasurableSet M) {E : Set Curve}
    [IsProbabilityMeasure (paired k (b.word k u θ))]
    (hQ : ∀ᵐ c ∂(paired k (b.word k u θ)).fst, c ∈ E →
      0 < (paired k (b.word k u θ)).condKernel c
        {H | (c, secondLine k (b.word k v θ) (v - u) H) ∈ M})
    {S : Set Curve} (hS : MeasurableSet S) (hSE : S ⊆ E)
    (h0 : 0 < P ((fun ω => (A ω).map (translate (-u))) ⁻¹' S)) :
    0 < P ((fun ω => (A ω).map (translate (-u))) ⁻¹' S ∩
      {ω | ((A ω).map (translate (-u)), (B ω).map (translate (-v))) ∈ M}) := by
  obtain ⟨h1, h2⟩ := boundary_paired hk.1 hv hA hB hM hS
  have hM'm : MeasurableSet {p : Curve × HField | (p.1, secondLine k (b.word k v θ) (v - u) p.2) ∈ M} :=
    hM.preimage (measurable_fst.prodMk ((measurable_secondLine hk.1 hv (v - u)).comp measurable_snd))
  rw [h2]
  rw [h1] at h0
  exact N6_3CondPos.pos_of_condKernel hM'm hQ hS hSE h0

end IGBlueprint.Lib.N6_3CondLine
