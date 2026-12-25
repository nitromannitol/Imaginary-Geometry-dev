import MoT.S13T2E
import MoT.S03A11

/-!
# 13.V1, part F: Lusin's theorem, transport of "almost surely" between chains with one law, and the observation for chains

* `ae_mem_image`: the image of a Borel set of full measure under a Borel map carries the image measure.
* `transport`: if the ordered chain `F ω` has the law of the regular chain `ρ'`, then almost surely `F ω` is the chain of some `r'` with the almost sure
  properties of `ρ'` (they need not be measurable, nor invariant).
* `observation_aux`: 13.V1.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S13T2

open MoT.Anc MoT.Sk13

variable {γ : ℝ}

theorem standard_raw (X : Type) [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] :
    StandardBorelSpace (RawChain X) := by
  have : StandardBorelSpace (Option (ℝ × X)) := Lib.N79_1Std.option_standard
  infer_instance

/-- **Lusin**: a Borel map carries a set of full measure to a set of full measure. -/
theorem ae_mem_image {Ω E : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace E] [StandardBorelSpace E] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → E} (hf : Measurable f) {S : Set Ω} (hS : ∀ᵐ ω ∂P, ω ∈ S) : ∀ᵐ x ∂P.map f, x ∈ f '' S := by
  let _ := upgradeStandardBorel E
  obtain ⟨N, hN, hNm, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 hS)
  have hsub : Nᶜ ⊆ S := fun ω hω => by by_contra h; exact hω (hN h)
  have ha : AnalyticSet (f '' Nᶜ) := hNm.compl.analyticSet_image hf
  have hn : NullMeasurableSet (f '' Nᶜ) (P.map f) := QuantumZipper.Thm18Asm.G4Core.analyticSet_nullMeasurableSet ha _
  have h1 : ∀ᵐ x ∂P.map f, x ∈ f '' Nᶜ := by
    rw [ae_iff]
    show P.map f (f '' Nᶜ)ᶜ = 0
    rw [Measure.map_apply₀ hf.aemeasurable hn.compl]
    exact measure_mono_null (fun ω hω => by by_contra h; exact hω (mem_image_of_mem f h)) h0
  exact h1.mono fun x hx => image_mono hsub hx

/-- **Transport.** Two random ordered chains with the same law, one of them made of regular chains. -/
theorem transport {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {F : Ω → Chain (Bead γ)} {ρ' : Measure (RawChain HField)} [IsFiniteMeasure ρ']
    (hF : HasLawOn P F (ρ'.map (plainBeads γ))) (hreg : ∀ᵐ r ∂ρ', RegChain γ r) {Q : RawChain HField → Prop} (hQ : ∀ᵐ r ∂ρ', Q r) :
    ∀ᵐ ω ∂P, ∃ r', RegChain γ r' ∧ Q r' ∧ plainBeads γ r' = F ω := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : Nonempty HField := ⟨0⟩
  have := standard_raw HField
  obtain ⟨K, D, G, mK, -, mG, hD, hG⟩ := plain_code γ
  have mb := measurable_plainBeads γ
  have h1 : ∀ᵐ ω ∂P, F ω ∈ G := by
    refine ae_of_ae_map hF.1 ?_
    rw [hF.2]
    exact (ae_map_iff mb.aemeasurable mG).2 (hreg.mono fun r hr => hG r hr)
  have h2 : ∀ᵐ ω ∂P, K (F ω) ∈ (fun r => K (plainBeads γ r)) '' {r | RegChain γ r ∧ Q r} := by
    refine ae_of_ae_map (mK.comp_aemeasurable hF.1) ?_
    have e : P.map (fun ω => K (F ω)) = ρ'.map fun r => K (plainBeads γ r) := by
      have e1 := AEMeasurable.map_map_of_aemeasurable mK.aemeasurable hF.1
      rw [hF.2, Measure.map_map mK mb] at e1
      exact e1.symm
    rw [show P.map (K ∘ F) = _ from e]
    exact ae_mem_image (mK.comp mb) (hreg.and hQ)
  filter_upwards [h1, h2] with ω h3 ⟨r', ⟨h4, h5⟩, h6⟩
  refine ⟨r', h4, h5, ?_⟩
  rw [← hD _ h3, ← h6]
  exact (hD _ (hG r' h4)).symm

/-- **13.V1.** -/
theorem observation_aux {P : Measure (RawChain (Dec hWin 1))} [IsProbabilityMeasure P] {ρA ρB : Measure (RawChain HField)}
    [IsProbabilityMeasure ρA] [IsProbabilityMeasure ρB] (hA : ∀ᵐ r ∂ρA, RegChain γ r) (hB : ∀ᵐ r ∂ρB, RegChain γ r)
    (hP : ∀ᵐ r ∂P, RegChain γ (forget r)) (hS : HasLawOn P (sides γ) ((ρA.map (plainBeads γ)).prod (ρB.map (plainBeads γ))))
    {G : Set (RawChain (Dec hWin 1))} (hG : ∀ᵐ r ∂P, r ∈ G) (hdet : ∀ r ∈ G, ∀ r' ∈ G, sides γ r = sides γ r' → beads γ r = beads γ r') :
    Recovers P (sides γ) (beads γ) := by
  have := standard_dec 1
  have : Nonempty (Dec hWin 1) := ⟨(0, fun _ => default)⟩
  have := standard_raw (Dec hWin 1)
  obtain ⟨K₀, D₀, G₀, mK₀, -, mG₀, hD₀, hG₀⟩ := plain_code γ
  obtain ⟨K, D, G₁, mK, mD, -, hD, hG₁⟩ := bead_code γ 1
  have mb := measurable_plainBeads γ
  have pA : IsProbabilityMeasure (ρA.map (plainBeads γ)) := (Measure.isProbabilityMeasure_map_iff mb.aemeasurable).2 inferInstance
  have pB : IsProbabilityMeasure (ρB.map (plainBeads γ)) := (Measure.isProbabilityMeasure_map_iff mb.aemeasurable).2 inferInstance
  -- the sides are readable
  have h1 : ∀ᵐ r ∂P, sector γ 0 r ∈ G₀ ∧ sector γ 1 r ∈ G₀ := by
    have a1 : ∀ᵐ C ∂ρA.map (plainBeads γ), C ∈ G₀ := (ae_map_iff mb.aemeasurable mG₀).2 (hA.mono fun r hr => hG₀ r hr)
    have a2 : ∀ᵐ C ∂ρB.map (plainBeads γ), C ∈ G₀ := (ae_map_iff mb.aemeasurable mG₀).2 (hB.mono fun r hr => hG₀ r hr)
    have a3 : ∀ᵐ p ∂(ρA.map (plainBeads γ)).prod (ρB.map (plainBeads γ)), p.1 ∈ G₀ ∧ p.2 ∈ G₀ :=
      (Measure.quasiMeasurePreserving_fst.ae a1).and (Measure.quasiMeasurePreserving_snd.ae a2)
    rw [← hS.2] at a3
    exact ae_of_ae_map hS.1 a3
  let k : Chain (Bead γ) × Chain (Bead γ) → (ℕ → ℝ≥0∞ × ℝ≥0∞) × (ℕ → ℝ≥0∞ × ℝ≥0∞) := fun p => (K₀ p.1, K₀ p.2)
  have mk : Measurable k := (mK₀.comp measurable_fst).prodMk (mK₀.comp measurable_snd)
  have hX : AEMeasurable (fun r => k (sides γ r)) P := mk.comp_aemeasurable hS.1
  let X := hX.mk _
  have mX : Measurable X := hX.measurable_mk
  let Y : RawChain (Dec hWin 1) → ℕ → ℝ≥0∞ × ℝ≥0∞ := fun r => K (beads γ r)
  have mY : Measurable Y := mK.comp (measurable_beads γ 1)
  let T : Set (RawChain (Dec hWin 1)) := {r | r ∈ G ∧ (sector γ 0 r ∈ G₀ ∧ sector γ 1 r ∈ G₀) ∧ k (sides γ r) = X r}
  have hT : ∀ᵐ r ∂P, r ∈ T := by
    filter_upwards [hG, h1, hX.ae_eq_mk] with r a b c using ⟨a, b, c⟩
  -- on the image of `T` the second entry is a function of the first
  have hfun : ∀ x y y', (x, y) ∈ (fun r => (X r, Y r)) '' T → (x, y') ∈ (fun r => (X r, Y r)) '' T → y = y' := by
    rintro x y y' ⟨r, hr, e⟩ ⟨r', hr', e'⟩
    simp only [Prod.mk.injEq] at e e'
    have e1 : k (sides γ r) = k (sides γ r') := by rw [hr.2.2, hr'.2.2, e.1, e'.1]
    have e2 : sector γ 0 r = sector γ 0 r' := by
      rw [← hD₀ _ hr.2.1.1, ← hD₀ _ hr'.2.1.1]; exact congrArg (fun p => D₀ p.1) e1
    have e3 : sector γ 1 r = sector γ 1 r' := by
      rw [← hD₀ _ hr.2.1.2, ← hD₀ _ hr'.2.1.2]; exact congrArg (fun p => D₀ p.2) e1
    rw [← e.2, ← e'.2]
    exact congrArg K (hdet r hr.1 r' hr'.1 (Prod.ext e2 e3))
  have hI := ae_mem_image (mX.prodMk mY) hT
  have hdiag : ∀ᵐ p ∂((P.map X) ⊗ₘ (condDistrib Y X P ×ₖ condDistrib Y X P)), p.2.1 = p.2.2 := by
    have hm : MeasurableSet {p : ((ℕ → ℝ≥0∞ × ℝ≥0∞) × (ℕ → ℝ≥0∞ × ℝ≥0∞)) × (ℕ → ℝ≥0∞ × ℝ≥0∞) × (ℕ → ℝ≥0∞ × ℝ≥0∞) | p.2.1 = p.2.2} :=
      measurableSet_eq_fun (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
    refine (Measure.ae_compProd_iff hm).2 ?_
    rw [← compProd_map_condDistrib mX.aemeasurable mY.aemeasurable] at hI
    filter_upwards [Measure.ae_ae_of_ae_compProd hI] with x hx
    rw [Kernel.prod_apply]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hx, Measure.quasiMeasurePreserving_snd.ae hx] with p a b using hfun x _ _ a b
  obtain ⟨f, mf, hf, -⟩ := S03A11.determination P mX.aemeasurable mY.aemeasurable hdiag
  refine ⟨hS.1, fun p => D (f (k p)), mD.comp (mf.comp mk), ?_⟩
  filter_upwards [hf, hT, hP] with r a b c
  show D (f (k (sides γ r))) = _
  rw [b.2.2, ← a]
  exact hD _ (hG₁ r c)

end MoT.S13T2
