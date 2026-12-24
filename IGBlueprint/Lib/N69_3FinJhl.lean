import IGBlueprint.Lib.N69_3FinRdL
import IGBlueprint.Lib.N62_6FinQCHld
import IGBlueprint.Lib.N42_1FinWMean
import IGBlueprint.Lib.RMkGiven

/-!
# Node 69.3, `JunctStep`: held stages from conditional laws

`given_back`: `Given` pulls back along a map. `given_coarse`: a coarser condition. `given_mixed`: `Given` under almost every conditional law gives `Given`.
`held_of`: the field with the law of its word, and the sampled stage, are a held stage. **`held_pad`**: the same off an event, with an independent field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N69_3Fin

open IGBlueprint IGBlueprint.Lib

section Gen

variable {Ω Ω' X X' Y : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace X] [MeasurableSpace X'] [MeasurableSpace Y]
  {P : Measure Ω} {K : X → Measure Y}

/-- `Given` pulls back along a map. -/
theorem given_back {Q : Measure Ω'} {φ : Ω → Ω'} (hφ : AEMeasurable φ P) (hQ : P.map φ = Q) {F : Ω' → X} {G : Ω' → Y} (h : Given Q F G K) :
    Given P (F ∘ φ) (G ∘ φ) K := by
  subst hQ
  have hF := h.1.comp_aemeasurable hφ
  have hG := h.2.1.comp_aemeasurable hφ
  have e : (P.map φ).map F = P.map (F ∘ φ) := AEMeasurable.map_map_of_aemeasurable h.1 hφ
  refine ⟨hF, hG, e ▸ h.2.2.1, e ▸ h.2.2.2.1, fun A B hA hB => ?_⟩
  have h1 := h.2.2.2.2 A B hA hB
  have h2 : NullMeasurableSet {x | F x ∈ A ∧ G x ∈ B} (P.map φ) := (h.1.nullMeasurableSet_preimage hA).inter (h.2.1.nullMeasurableSet_preimage hB)
  rw [Measure.map_apply₀ hφ h2] at h1
  rw [show {x | (F ∘ φ) x ∈ A ∧ (G ∘ φ) x ∈ B} = φ ⁻¹' {x | F x ∈ A ∧ G x ∈ B} from rfl, h1]
  have h3 : AEMeasurable (fun x => K (F x) B) (P.map φ) := by
    have := (Measure.measurable_coe hB).comp_aemeasurable h.2.2.1
    exact this.comp_aemeasurable h.1
  rw [← lintegral_indicator₀ (h.1.nullMeasurableSet_preimage hA), ← lintegral_indicator₀ (hF.nullMeasurableSet_preimage hA),
    lintegral_map' (h3.indicator₀ (h.1.nullMeasurableSet_preimage hA)) hφ]
  rfl

/-- A coarser condition which still determines the kernel. -/
theorem given_coarse {F : Ω → X} {G : Ω → Y} {φ : X → X'} (hφ : Measurable φ) {K' : X' → Measure Y} (hK : Measurable K')
    (hp : ∀ x, IsProbabilityMeasure (K' x)) (h : Given P F G K) (he : ∀ x, K x = K' (φ x)) : Given P (φ ∘ F) G K' :=
  ⟨hφ.comp_aemeasurable h.1, h.2.1, hK.aemeasurable, ae_of_all _ hp, fun A B hA hB => (h.2.2.2.2 (φ ⁻¹' A) B (hφ hA) hB).trans
    (lintegral_congr fun x => by rw [he]; rfl)⟩

/-- The measure is the mixture of the conditional laws. -/
theorem mix_apply {old : Ω → X} {κ : X → Measure Ω} (hG : Given P old id κ) {f : Ω → ℝ≥0∞} (hf : AEMeasurable f P) :
    ∫⁻ x, f x ∂P = ∫⁻ x, ∫⁻ y, f y ∂κ (old x) ∂P := by
  have hκ : AEMeasurable (κ ∘ old) P := hG.2.2.1.comp_aemeasurable hG.1
  have h1 : P = P.bind (κ ∘ old) := Measure.ext fun B hB => by
    rw [Measure.bind_apply hB hκ]
    have := hG.2.2.2.2 univ B MeasurableSet.univ hB
    simpa using this
  conv_lhs => rw [h1]
  exact Measure.lintegral_bind hκ (h1 ▸ hf)

/-- **`Given` under almost every conditional law gives `Given`.** -/
theorem given_mixed {Z : Type} [MeasurableSpace Z] {old : Ω → Z} {κ : Z → Measure Ω} (hG : Given P old id κ) {F : Ω → X} {G : Ω → Y} {E : Set Ω}
    (hF : AEMeasurable F P) (hY : AEMeasurable G P) (hE : NullMeasurableSet E P) (hK : Measurable K) (hp : ∀ x, IsProbabilityMeasure (K x))
    (hnull : ∀ᵐ x ∂P, NullMeasurableSet E (κ (old x))) (h : ∀ᵐ x ∂P, Given ((κ (old x)).restrict E) F G K) : Given (P.restrict E) F G K := by
  refine ⟨hF.restrict, hY.restrict, hK.aemeasurable, ae_of_all _ hp, fun A B hA hB => ?_⟩
  have m1 : NullMeasurableSet (F ⁻¹' A) P := hF.nullMeasurableSet_preimage hA
  have m2 : NullMeasurableSet (G ⁻¹' B) P := hY.nullMeasurableSet_preimage hB
  have hKB : AEMeasurable (fun x => K (F x) B) P := ((Measure.measurable_coe hB).comp hK).comp_aemeasurable hF
  have hi : ∀ (μ : Measure Ω), AEMeasurable F (μ.restrict E) → NullMeasurableSet E μ → ∀ f : Ω → ℝ≥0∞,
      ∫⁻ x in F ⁻¹' A, f x ∂(μ.restrict E) = ∫⁻ x, E.indicator ((F ⁻¹' A).indicator f) x ∂μ := fun μ h1 h2 f => by
    rw [← lintegral_indicator₀ (h1.nullMeasurableSet_preimage hA), ← lintegral_indicator₀ h2]
  have hS : {x | F x ∈ A ∧ G x ∈ B} = F ⁻¹' A ∩ G ⁻¹' B := rfl
  have hl : ∀ (μ : Measure Ω), NullMeasurableSet E μ → AEMeasurable F (μ.restrict E) → AEMeasurable G (μ.restrict E) →
      (μ.restrict E) {x | F x ∈ A ∧ G x ∈ B} = ∫⁻ x, E.indicator ((F ⁻¹' A ∩ G ⁻¹' B).indicator 1) x ∂μ := fun μ h1 h2 h3 => by
    rw [lintegral_indicator₀ h1, lintegral_indicator₀ ((h2.nullMeasurableSet_preimage hA).inter (h3.nullMeasurableSet_preimage hB)), hS]
    simp
  rw [hi P hF.restrict hE, hl P hE hF.restrict hY.restrict, mix_apply hG (((measurable_one.aemeasurable : AEMeasurable (1 : Ω → ℝ≥0∞) P).indicator₀ (m1.inter m2)).indicator₀ hE),
    mix_apply hG ((hKB.indicator₀ m1).indicator₀ hE)]
  refine lintegral_congr_ae ?_
  filter_upwards [hnull, h] with x h1 h2
  show ∫⁻ y, _ ∂κ (old x) = ∫⁻ y, _ ∂κ (old x)
  rw [← hl _ h1 h2.1 h2.2.1, ← hi _ h2.1 h1]
  exact h2.2.2.2.2 A B hA hB

end Gen

/-! ### Held stages -/

variable {k : ℝ} {T : Type} [MeasurableSpace T] {M : Measure T}

/-- The stage which is sampled from a word and a field. -/
def heldS (k : ℝ) (p : Word × (ℕ → ℝ)) (g : HField) : HeldStage := ⟨p.1, p.2, g, sampleStage (k, p.1, g)⟩

theorem held_congr {A A' : T → HeldStage} (h : heldLaw k M A) (he : A =ᵐ[M] A') : heldLaw k M A' := by
  obtain ⟨κ, h1, h2⟩ := h
  have e1 : (fun x => ((A x).w, (A x).probes)) =ᵐ[M] fun x => ((A' x).w, (A' x).probes) := he.mono fun x hx => by show (_, _) = (_, _); rw [hx]
  exact ⟨κ, RMk.given_congr h1 e1 (he.mono fun x hx => by show (_, _) = (_, _); rw [hx]), by rw [← Measure.map_congr e1]; exact h2⟩

/-- **The field with the law of its word is the field of a held stage.** -/
theorem held_of [IsFiniteMeasure M] (hk : flowing k) {ρ : T → Word × (ℕ → ℝ)} {γ : T → HField} (hG : Given M ρ γ fun b => b.1.field k)
    (hr : ∀ᵐ x ∂M, (ρ x).1.ready) : heldLaw k M fun x => heldS k (ρ x) (γ x) := by
  have hne : Nonempty HField := ⟨0⟩
  have hρ := hG.1
  have e := hρ.ae_eq_mk
  refine held_congr (A := fun x => heldS k (hρ.mk ρ x) (γ x)) ?_ (e.mono fun x hx => by show heldS k _ _ = _; rw [← hx])
  let T₂ : (Word × (ℕ → ℝ)) × HField → Stage × HField := fun p => (sampleStage (k, p.1.1, p.2), p.2)
  have hT : Measurable T₂ := (N42_1Fin.sampler.1.comp (measurable_const.prodMk ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).prodMk measurable_snd
  refine ⟨_, N14_1.given_dependent_output hρ.measurable_mk (RMk.given_congr hG e (ae_eq_refl _)) hT, ?_⟩
  show ∀ᵐ b ∂M.map (fun x => ((hρ.mk ρ x).1, (hρ.mk ρ x).2)), _
  have hm : MeasurableSet {b : Word × (ℕ → ℝ) | b.1.ready} := measurable_fst (N42_1Fin.measurableSet_ready measurable_id)
  rw [show (fun x => ((hρ.mk ρ x).1, (hρ.mk ρ x).2)) = hρ.mk ρ from rfl]
  have h1 : ∀ᵐ b ∂M.map (hρ.mk ρ), b.1.ready := by
    rw [ae_map_iff hρ.measurable_mk.aemeasurable hm]
    filter_upwards [hr, e] with x a b
    rwa [← b]
  filter_upwards [h1] with b hb
  exact ⟨hb, Measure.absolutelyContinuous_of_eq (N40_1Fin.sample_law hk hb)⟩

/-- **A held stage on an event**, off the event with an independent field. -/
theorem held_pad (hk : flowing k) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {E : Set Ω} (hE : NullMeasurableSet E P)
    {ρ : Ω → Word × (ℕ → ℝ)} {γ : Ω → HField} (hG : Given (P.restrict E) ρ γ fun b => b.1.field k) (hr : ∀ᵐ x ∂P, x ∈ E → (ρ x).1.ready)
    {w₀ : Word} (hw : w₀.ready) : ∃ A : Ω × HField → HeldStage, heldLaw k (P.prod (w₀.field k)) A ∧
      ∀ x, x.1 ∈ E → A x = heldS k (ρ x.1) (γ x.1) := by
  classical
  have hp : ∀ w : Word, IsProbabilityMeasure (w.field k) := N7_1F.isProb_word k
  have hν := hp w₀
  have hKm : Measurable fun b : Word × (ℕ → ℝ) => b.1.field k := (N42_1Fin.measurable_wfield k).comp measurable_fst
  set M := P.prod (w₀.field k)
  let ρ' : Ω × HField → Word × (ℕ → ℝ) := fun x => if x.1 ∈ E then ρ x.1 else (w₀, 0)
  let γ' : Ω × HField → HField := fun x => if x.1 ∈ E then γ x.1 else x.2
  have hEM : NullMeasurableSet (Prod.fst ⁻¹' E : Set (Ω × HField)) M := hE.preimage Measure.quasiMeasurePreserving_fst
  have hres : ∀ S : Set Ω, NullMeasurableSet S P → M.restrict (Prod.fst ⁻¹' S) = (P.restrict S).prod (w₀.field k) := fun S hS => by
    rw [show (Prod.fst ⁻¹' S : Set (Ω × HField)) = S ×ˢ univ by ext x; simp, ← Measure.prod_restrict, Measure.restrict_univ]
  have a1 : Given (M.restrict (Prod.fst ⁻¹' E)) ρ' γ' fun b => b.1.field k := by
    have h1 : Given ((P.restrict E).prod (w₀.field k)) (ρ ∘ Prod.fst) (γ ∘ Prod.fst) fun b => b.1.field k :=
      given_back measurable_fst.aemeasurable (by rw [Measure.map_fst_prod, measure_univ, one_smul]) hG
    rw [← hres E hE] at h1
    refine RMk.given_congr h1 ?_ ?_
    · exact (ae_restrict_iff'₀ hEM).2 (ae_of_all _ fun x hx => (ite_eq_left (show x.1 ∈ E from hx)).symm)
    · exact (ae_restrict_iff'₀ hEM).2 (ae_of_all _ fun x hx => (ite_eq_left (show x.1 ∈ E from hx)).symm)
  have a2 : Given (M.restrict (Prod.fst ⁻¹' E)ᶜ) ρ' γ' fun b => b.1.field k := by
    have h1 : Given ((P.restrict Eᶜ).prod (w₀.field k)) (fun _ => (w₀, (0 : ℕ → ℝ))) Prod.snd fun b => b.1.field k := by
      refine ⟨aemeasurable_const, measurable_snd.aemeasurable, hKm.aemeasurable, ae_of_all _ fun b => hp b.1, fun A B hA hB => ?_⟩
      show _ = ∫⁻ x in _, (w₀.field k) B ∂_
      rw [setLIntegral_const]
      by_cases h : ((w₀, (0 : ℕ → ℝ)) : Word × (ℕ → ℝ)) ∈ A
      · rw [show {x : Ω × HField | (w₀, (0 : ℕ → ℝ)) ∈ A ∧ x.2 ∈ B} = univ ×ˢ B by ext x; simp [h],
          show (fun _ : Ω × HField => (w₀, (0 : ℕ → ℝ))) ⁻¹' A = univ ×ˢ univ by ext x; simp [h], Measure.prod_prod, Measure.prod_prod, measure_univ (μ := w₀.field k),
          mul_one, mul_comm]
      · rw [show {x : Ω × HField | (w₀, (0 : ℕ → ℝ)) ∈ A ∧ x.2 ∈ B} = ∅ by ext x; simp [h],
          show (fun _ : Ω × HField => (w₀, (0 : ℕ → ℝ))) ⁻¹' A = ∅ by ext x; simp [h]]
        simp
    rw [← hres Eᶜ hE.compl] at h1
    refine RMk.given_congr h1 ?_ ?_
    · exact (ae_restrict_iff'₀ hEM.compl).2 (ae_of_all _ fun x hx => (ite_eq_right (show x.1 ∉ E from hx)).symm)
    · exact (ae_restrict_iff'₀ hEM.compl).2 (ae_of_all _ fun x hx => (ite_eq_right (show x.1 ∉ E from hx)).symm)
  have a3 := N48_3Fin.given_add hKm (fun b => hp b.1) a1 a2
  rw [show M.restrict (Prod.fst ⁻¹' E) + M.restrict (Prod.fst ⁻¹' E)ᶜ = M from Measure.ext fun S hS => by
    rw [Measure.add_apply, Measure.restrict_apply hS, Measure.restrict_apply hS]; exact measure_inter_add_diff₀ S hEM] at a3
  refine ⟨fun x => heldS k (ρ' x) (γ' x), held_of hk a3 ?_, fun x hx => ?_⟩
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hr] with x hx
    show (if x.1 ∈ E then ρ x.1 else (w₀, 0)).1.ready
    split_ifs with h
    · exact hx h
    · exact hw
  · show heldS k (if x.1 ∈ E then _ else _) (if x.1 ∈ E then _ else _) = _
    rw [ite_eq_left hx, ite_eq_left hx]

end IGBlueprint.Lib.N69_3Fin
