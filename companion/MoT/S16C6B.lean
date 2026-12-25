import MoT.Sk16C1
import MoT.S16C3BA

/-!
# 16.C6b: if the cut determines the decorated cone, it does so by a Borel map

Text: `paper/parts/22-zip.tex`, 874 to 878.
A shorter way than the plan: no normal form of the cone and no rotation read from the curve are needed. The chain has a Borel record `Ψ`
(5.M5, `S05M5.record_borel`) in a standard Borel space. The conditional law of the sample given the record is a Markov kernel, hence the image of the uniform
law on `[0,1]` by a Borel map (Mathlib); for almost every fixed value of the uniform variable this map picks, for almost every record, a sample of the
good event with the same record.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT.Anc
open scoped NNReal ENNReal Real Classical

namespace MoT.S16C6

/-- **A Borel choice of a preimage.** `X` is a random variable with values in a standard Borel space. There is a Borel map `σ` which takes almost
every value `X ω` to a point of the almost sure event `E` with the same value. -/
theorem exists_choice {Ω S : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace S] [StandardBorelSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → S} (hX : AEMeasurable X P) {E : Set Ω} (hE : ∀ᵐ ω ∂P, ω ∈ E) :
    ∃ σ : S → Ω, Measurable σ ∧ ∀ᵐ ω ∂P, σ (X ω) ∈ E ∧ X (σ (X ω)) = X ω := by
  -- a Borel event on which `X` is a Borel map
  obtain ⟨G, hGE, hGm, hG0⟩ := ae_iff_exists_measurableSet_conull (hE.and hX.ae_eq_mk)
  have hXm := hX.measurable_mk
  set Y := hX.mk X with hY
  have : IsProbabilityMeasure (P.map Y) := (Measure.isProbabilityMeasure_map_iff hXm.aemeasurable).2 inferInstance
  let κ : Kernel S Ω := condDistrib id Y P
  have hκ : (P.map Y) ⊗ₘ κ = P.map fun ω => (Y ω, ω) := compProd_map_condDistrib hXm.aemeasurable aemeasurable_id
  obtain ⟨f, hf, hfκ⟩ := κ.exists_measurable_map_eq_unitInterval
  let A : Set (S × Ω) := {x | x.2 ∈ G ∧ Y x.2 = x.1}
  have hA : MeasurableSet A := (measurable_snd hGm).inter (measurableSet_eq_fun (hXm.comp measurable_snd) measurable_fst)
  have h1 : ∀ᵐ x ∂(P.map Y) ⊗ₘ κ, x ∈ A := by
    rw [hκ]
    refine (ae_map_iff (hXm.prodMk measurable_id).aemeasurable hA).2 ?_
    have h2 : ∀ᵐ ω ∂P, ω ∈ G := hG0
    filter_upwards [h2] with ω hω using ⟨hω, rfl⟩
  have h2 : ∀ᵐ s ∂P.map Y, ∀ᵐ u : unitInterval, (s, f s u) ∈ A := by
    filter_upwards [Measure.ae_ae_of_ae_compProd h1] with s hs
    rw [← hfκ s] at hs
    exact ae_of_ae_map (hf.comp measurable_prodMk_left).aemeasurable hs
  have h3 : ∀ᵐ u : unitInterval, ∀ᵐ s ∂P.map Y, (s, f s u) ∈ A :=
    (Measure.ae_ae_comm (p := fun s u => (s, f s u) ∈ A) (measurable_fst.prodMk hf hA)).1 h2
  obtain ⟨u, hu⟩ := h3.exists
  refine ⟨fun s => f s u, hf.comp measurable_prodMk_right, ?_⟩
  filter_upwards [ae_of_ae_map hXm.aemeasurable hu, hX.ae_eq_mk] with ω h4 h5
  obtain ⟨h6, h7⟩ := h4
  have h8 := hGE _ h6
  rw [h5]
  exact ⟨h8.1, h8.2.trans h7⟩

/-- The wedge as the chain of the beads without curves. -/
theorem record_law (γ W : ℝ) (μ : Measure (Fin 0 → Curve)) : (rawDecorated γ W μ).map (beads γ) = wedge γ W := by
  unfold rawDecorated wedge
  rw [Measure.map_map (measurable_beads γ 0) S15O1.measurable_attach]
  have e : beads γ ∘ attach = plainBeads γ ∘ (Prod.fst : RawChain HField × (ℕ → Fin 0 → Curve) → _) := by
    funext ⟨r, c⟩
    rw [Function.comp_apply, S16C3B.beads_zero, S16C3B.forget_attach]; rfl
  rw [e, ← Measure.map_map (measurable_plainBeads γ) measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]

/-- **16.C6b, the Borel map** . -/
theorem borel_map : ∀ {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) {E : Set (Dec ⊤ 1)} (hE : ∀ᵐ q ∂coneSlit γ W, q ∈ E)
    (hi : ∀ q ∈ E, ∀ q' ∈ E, coneCut γ q = coneCut γ q' → DSphere.mk γ q = DSphere.mk γ q'),
    Recovers (coneSlit γ W) (coneCut γ) (DSphere.mk γ) := by
  intro γ W hγ hW E hE hi
  have : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : StandardBorelSpace (Option (ℝ × Dec hWin 0)) := Lib.N79_1Std.option_standard
  have : StandardBorelSpace Curve := Lib.N56_3Fin.borel_curve
  have : IsProbabilityMeasure (wpTrace (γ ^ 2) (W - 2) 0) := Sk16.outLaw_prob hγ hW
  have : IsProbabilityMeasure (oneCurve (wpTrace (γ ^ 2) (W - 2) 0)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_iff.2 fun _ => measurable_id).aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (coneSlit γ W) := by unfold coneSlit; infer_instance
  obtain ⟨hm, hl⟩ := Sk16.n16_C1 hγ hW
  -- the record of the chain
  let μ : Measure (Fin 0 → Curve) := Measure.dirac Fin.elim0
  have e1 : (rawDecorated γ W μ).map (beads γ) = wedge γ W := record_law γ W μ
  obtain ⟨Ψ, hΨ, h1⟩ := S05M5.record_borel hγ hW μ
  rw [e1, ← hl] at h1
  have h2 : ∀ᵐ q ∂coneSlit γ W, beads γ (Ψ (coneCut γ q)) = coneCut γ q := (ae_of_ae_map hm h1).mono fun q h => h.1
  obtain ⟨σ, hσ, h3⟩ := exists_choice (hΨ.comp_aemeasurable hm) (hE.and h2)
  refine ⟨hm, fun x => DSphere.mk γ (σ (Ψ x)), (DSphere.measurable_mk γ 1).comp (hσ.comp hΨ), ?_⟩
  filter_upwards [h3, hE, h2] with q h4 h5 h6
  obtain ⟨⟨h7, h8⟩, h9⟩ := h4
  refine hi _ h7 _ h5 ?_
  rw [← h8, ← h6]
  exact congrArg (beads γ) h9

end MoT.S16C6
