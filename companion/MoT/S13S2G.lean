import MoT.S13S2A
import MoT.S13S2B
import MoT.S13S2E
import MoT.S13R1

/-!
# 13.S2, part G: conditioning on the outer data

`cond_law`: let `A` be independent of the chain of surfaces of `E`, a labelled chain. Then `A` is independent of this chain cut by independent chords, although the
labels and charts of `E` may depend on `A`. Instead of conditional laws given `A` (the σ-algebra of surfaces need not be countably generated) the events
`A ∈ S` are used one by one; to each of them 13.R1 applies.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter IGBlueprint
open scoped ENNReal Classical

namespace MoT.S13S2

open MoT.Anc MoT.Sk13
open MoT.S15O1 (measurable_attach)

variable {γ : ℝ}

/-- If `B` has the law `μ` under all conditions `A ∈ S`, then it is independent of `A`. -/
theorem law_prod_of_cond {Q E 𝒜 X : Type} [MeasurableSpace Q] [MeasurableSpace E] [MeasurableSpace 𝒜] [MeasurableSpace X] {M : Measure Q}
    [IsProbabilityMeasure M] {PP : Measure E} [IsProbabilityMeasure PP] {A : Q → 𝒜} (hA : Measurable A) {B : Q × E → X} {μ : Measure X}
    [IsProbabilityMeasure μ] (h : ∀ S, MeasurableSet S → M (A ⁻¹' S) ≠ 0 → HasLawOn ((M[|A ⁻¹' S]).prod PP) B μ) :
    HasLawOn (M.prod PP) (fun p => (A p.1, B p)) ((M.map A).prod μ) := by
  have hB : AEMeasurable B (M.prod PP) := by
    have := (h univ MeasurableSet.univ (by simp)).1
    rwa [preimage_univ, cond_univ] at this
  have hp : AEMeasurable (fun p : Q × E => (A p.1, B p)) (M.prod PP) := (hA.comp measurable_fst).aemeasurable.prodMk hB
  have : IsProbabilityMeasure (M.map A) := (Measure.isProbabilityMeasure_map_iff hA.aemeasurable).2 inferInstance
  refine ⟨hp, (Measure.prod_eq fun S T hS hT => ?_).symm⟩
  have hU : MeasurableSet (A ⁻¹' S) := hA hS
  rw [Measure.map_apply_of_aemeasurable hp (hS.prod hT), Measure.map_apply hA hS]
  have e : (fun p : Q × E => (A p.1, B p)) ⁻¹' S ×ˢ T = B ⁻¹' T ∩ (A ⁻¹' S) ×ˢ (univ : Set E) := by ext p; simp [and_comm]
  rw [e]
  by_cases h0 : M (A ⁻¹' S) = 0
  · rw [h0, zero_mul]
    refine measure_mono_null inter_subset_right ?_
    rw [Measure.prod_prod, h0, zero_mul]
  · have h1 := h S hS h0
    have h2 : ((M[|A ⁻¹' S]).prod PP) (B ⁻¹' T) = μ T := by rw [← h1.2, Measure.map_apply_of_aemeasurable h1.1 hT]
    have h3 : (M[|A ⁻¹' S]).prod PP = (M (A ⁻¹' S))⁻¹ • (M.prod PP).restrict ((A ⁻¹' S) ×ˢ univ) := by
      rw [ProbabilityTheory.cond, Measure.prod_smul_left, ← Measure.prod_restrict, Measure.restrict_univ]
    rw [h3, Measure.smul_apply, Measure.restrict_apply' (hU.prod MeasurableSet.univ), smul_eq_mul] at h2
    rw [← h2, ← mul_assoc, ENNReal.mul_inv_cancel h0 (measure_ne_top _ _), one_mul]

/-- The law of a chain cut by chords depends only on the law of the chain of surfaces: 13.R1, clause 2. -/
theorem cut_law (hγ : γ ∈ Ioo 0 2) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {ρ ρ' : Measure (RawChain HField)} [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure ρ'] (h : ρ.map (plainBeads γ) = ρ'.map (plainBeads γ)) (hreg : ∀ᵐ r ∂ρ', RegChain γ r) :
    HasLawOn (cutAux γ a b ρ) (withSides γ) ((cutAux γ a b ρ').map (withSides γ)) := by
  rw [fan_one hγ ha hb, fan_one hγ ha hb]
  obtain ⟨g, hg, hge⟩ := plain_forget (γ := γ)
  have hG : Measurable fun p : Chain (DBead γ 1) × (Fin 2 → Chain (Bead γ)) => (g p.1, p.2 0, p.2 1) :=
    (hg.comp measurable_fst).prodMk (((measurable_pi_apply 0).comp measurable_snd).prodMk ((measurable_pi_apply 1).comp measurable_snd))
  have e : (fun r => (g (beads γ r), sector γ (0 : Fin 2) r, sector γ (1 : Fin 2) r)) = withSides γ := funext fun r => by rw [← hge]
  have h1 := law_comp ((MoT.S13R1.same_law hγ h hreg).2 ![a, b] (pos2 ha hb)).1 hG
  have h2 := law_comp ((MoT.S13R1.same_law hγ rfl hreg).2 ![a, b] (pos2 ha hb)).1 hG
  have h1' : HasLawOn (decorate ρ (fanLaw γ ![a, b])) (withSides γ) _ := e ▸ h1
  have h2' : HasLawOn (decorate ρ' (fanLaw γ ![a, b])) (withSides γ) _ := e ▸ h2
  exact ⟨h1'.1, h1'.2.trans h2'.2.symm⟩

/-- `cutAux` as a law on pairs. -/
theorem cutAux_eq (a b : ℝ) [IsProbabilityMeasure (oneCurve (adjLaw (γ ^ 2) (a - 2) (b - 2)))] {Q : Type} [MeasurableSpace Q] {M : Measure Q}
    [IsProbabilityMeasure M] {E : Q → RawChain HField} (hE : Measurable E) :
    (M.prod (Measure.infinitePi fun _ : ℕ => oneCurve (adjLaw (γ ^ 2) (a - 2) (b - 2)))).map (fun p => attach (E p.1, p.2)) =
      cutAux γ a b (M.map E) := by
  have hm : Measurable fun p : Q × (ℕ → Fin 1 → Curve) => (E p.1, p.2) := (hE.comp measurable_fst).prodMk measurable_snd
  unfold cutAux decorate
  have h1 := Measure.map_prod_map M (Measure.infinitePi fun _ : ℕ => oneCurve (adjLaw (γ ^ 2) (a - 2) (b - 2))) hE measurable_id
  rw [Measure.map_id] at h1
  rw [asProb_eq, h1, Measure.map_map measurable_attach (hE.prodMap measurable_id)]
  rfl

/-- **Conditioning on the outer data.** -/
theorem cond_law (hγ : γ ∈ Ioo 0 2) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) [IsProbabilityMeasure (oneCurve (adjLaw (γ ^ 2) (a - 2) (b - 2)))]
    {Q 𝒜 : Type} [MeasurableSpace Q] [MeasurableSpace 𝒜] {M : Measure Q} [IsProbabilityMeasure M] {E : Q → RawChain HField} (hE : Measurable E)
    {A : Q → 𝒜} {α : Measure 𝒜} [IsProbabilityMeasure α] {ρV : Measure (RawChain HField)} [IsProbabilityMeasure ρV]
    (hreg : ∀ᵐ r ∂ρV, RegChain γ r) (hA : HasLawOn M (fun q => (A q, plainBeads γ (E q))) (α.prod (ρV.map (plainBeads γ)))) :
    HasLawOn (M.prod (Measure.infinitePi fun _ : ℕ => oneCurve (adjLaw (γ ^ 2) (a - 2) (b - 2))))
      (fun p => (A p.1, withSides γ (attach (E p.1, p.2)))) (α.prod ((cutAux γ a b ρV).map (withSides γ))) := by
  have hpl := measurable_plainBeads γ
  have hβ : IsProbabilityMeasure (ρV.map (plainBeads γ)) := (Measure.isProbabilityMeasure_map_iff hpl.aemeasurable).2 inferInstance
  have hcp : IsProbabilityMeasure (cutAux γ a b ρV) := prob_decorate _ _
  have hself := cut_law hγ ha hb (ρ := ρV) rfl hreg
  have hμ : IsProbabilityMeasure ((cutAux γ a b ρV).map (withSides γ)) := (Measure.isProbabilityMeasure_map_iff hself.1).2 inferInstance
  have hA0 : AEMeasurable A M := measurable_fst.comp_aemeasurable hA.1
  obtain ⟨A', hA', hAA⟩ := hA0
  have h1 : HasLawOn M (fun q => (A' q, plainBeads γ (E q))) (α.prod (ρV.map (plainBeads γ))) :=
    law_congr hA (hAA.mono fun q e => by rw [e])
  have hAlaw : M.map A' = α := by
    have := (law_comp h1 measurable_fst).2
    rwa [Measure.map_fst_prod, measure_univ, one_smul] at this
  have key := law_prod_of_cond (PP := Measure.infinitePi fun _ : ℕ => oneCurve (adjLaw (γ ^ 2) (a - 2) (b - 2))) hA'
    (B := fun p => withSides γ (attach (E p.1, p.2))) (μ := (cutAux γ a b ρV).map (withSides γ)) (M := M) fun S hS h0 => by
      have hc : IsProbabilityMeasure (M[|A' ⁻¹' S]) := cond_isProbabilityMeasure h0
      have hρS : IsProbabilityMeasure ((M[|A' ⁻¹' S]).map E) := (Measure.isProbabilityMeasure_map_iff hE.aemeasurable).2 inferInstance
      have hlaw : ((M[|A' ⁻¹' S]).map E).map (plainBeads γ) = ρV.map (plainBeads γ) := by
        rw [Measure.map_map hpl hE]
        refine Measure.ext fun T hT => ?_
        rw [Measure.map_apply (hpl.comp hE) hT, cond_apply (hA' hS)]
        have h2 : M (A' ⁻¹' S ∩ plainBeads γ ∘ E ⁻¹' T) = α S * ρV.map (plainBeads γ) T := by
          rw [← Measure.prod_prod, ← h1.2, Measure.map_apply_of_aemeasurable h1.1 (hS.prod hT)]
          rfl
        have h3 : M (A' ⁻¹' S) = α S := by rw [← hAlaw, Measure.map_apply hA' hS]
        rw [h2, h3, ← mul_assoc, ENNReal.inv_mul_cancel (h3 ▸ h0) (measure_ne_top _ _), one_mul]
      have h4 := cut_law hγ ha hb hlaw hreg
      rw [← cutAux_eq a b hE] at h4
      exact law_map (measurable_attach.comp ((hE.comp measurable_fst).prodMk measurable_snd)) h4
  rw [hAlaw] at key
  refine law_congr key ?_
  have h5 : ∀ᵐ p ∂M.prod (Measure.infinitePi fun _ : ℕ => oneCurve (adjLaw (γ ^ 2) (a - 2) (b - 2))), A p.1 = A' p.1 :=
    Measure.quasiMeasurePreserving_fst.ae hAA
  exact h5.mono fun p e => by rw [e]

end MoT.S13S2
