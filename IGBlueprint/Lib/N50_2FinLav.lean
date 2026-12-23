import IGBlueprint.Lib.N57_2FinTwr

/-!
# Node 50.2, `LawStep`: the average over a finer record

`avg`: `G` has the law `J` under `P`, `η` is the law given the record `V`, and the record determines `Z₀ ∘ G`. Then the conditional law of `J` given `Z₀`
is the image of a law `ρ` of samples with the same value of `Z₀`, and `ρ` is an average of the laws `η (V h')`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin (cond_ae cond_fibre cond_tower cond_map)

variable {Ω S E Y : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace S] [StandardBorelSpace S]
  [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
  {P : Measure Ω} [IsProbabilityMeasure P] {V : Ω → S} {η : Kernel S Ω} [IsMarkovKernel η]

omit [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace S] in
/-- What holds almost surely holds for almost every sample with the same record. -/
theorem ker_ae (hV : Measurable V) (hη : P.map (fun h => (V h, h)) = P.map V ⊗ₘ η) {p : Ω → Prop} (hp : ∀ᵐ h ∂P, p h) :
    ∀ᵐ h ∂P, ∀ᵐ h' ∂η (V h), p h' := by
  have h1 : η ∘ₘ P.map V = P := by
    have hm : Measurable fun h => (V h, h) := hV.prodMk measurable_id
    rw [← Measure.snd_compProd, ← hη, Measure.snd, Measure.map_map measurable_snd hm]
    exact Measure.map_id
  rw [← h1] at hp
  exact ae_of_ae_map hV.aemeasurable (Measure.ae_ae_of_ae_comp hp)

theorem avg (hV : Measurable V) (hη : P.map (fun h => (V h, h)) = P.map V ⊗ₘ η) {G : Ω → E} {J : Measure E} [IsProbabilityMeasure J]
    (hG : HasLawOn P G J) {Z₀ : E → Y} (hZ : AEMeasurable Z₀ J) {p : Ω → Prop} (hp : ∀ᵐ h ∂P, p h)
    (hdet : ∀ᵐ h ∂P, ∀ᵐ h' ∂η (V h), Z₀ (G h') = Z₀ (G h)) :
    ∀ᵐ h ∂P, ∃ ρ : Measure Ω, IsProbabilityMeasure ρ ∧ AEMeasurable G ρ ∧
      condDistrib (id : E → E) (hZ.mk Z₀) J (hZ.mk Z₀ (G h)) = ρ.map G ∧
      (∀ᵐ h' ∂ρ, p h' ∧ Z₀ (G h') = Z₀ (G h)) ∧
      (∀ᵐ h' ∂ρ, AEMeasurable G (η (V h'))) ∧ ∀ B, MeasurableSet B → ρ.map G B = ∫⁻ h', (η (V h')).map G B ∂ρ := by
  set Z₁ := hZ.mk Z₀
  have hZ₁ : Measurable Z₁ := hZ.measurable_mk
  set G₁ := hG.1.mk G
  have hG₁ : Measurable G₁ := hG.1.measurable_mk
  have eG : ∀ᵐ h ∂P, G h = G₁ h := hG.1.ae_eq_mk
  have hJ : P.map G₁ = J := by rw [← hG.2]; exact (Measure.map_congr eG).symm
  have eZ : ∀ᵐ h ∂P, Z₀ (G h) = Z₁ (G h) := ae_of_ae_map hG.1 (by rw [hG.2]; exact hZ.ae_eq_mk)
  set W : Ω → Y := fun h => Z₁ (G₁ h)
  have hW : Measurable W := hZ₁.comp hG₁
  have eW : ∀ᵐ h ∂P, Z₀ (G h) = W h := by
    filter_upwards [eZ, eG] with h h1 h2
    rw [h1, h2]
  -- the record determines the value
  let ψ : S → Y := fun s => if h : ∃ z, ∀ᵐ h' ∂η s, W h' = z then h.choose else Classical.arbitrary Y
  have hψ : ∀ᵐ h ∂P, W h = ψ (V h) := by
    filter_upwards [hdet, ker_ae hV hη eW, eW] with h h1 h2 h3
    have h4 : ∀ᵐ h' ∂η (V h), W h' = W h := by
      filter_upwards [h1, h2] with h' a1 a2
      rw [← a2, a1, h3]
    have hex : ∃ z, ∀ᵐ h' ∂η (V h), W h' = z := ⟨_, h4⟩
    have e : ψ (V h) = hex.choose := dite_eq_left hex
    obtain ⟨h', a1, a2⟩ := (h4.and hex.choose_spec).exists
    rw [e, ← a1, a2]
  have e1 : ∀ᵐ h ∂P, condDistrib (id : Ω → Ω) V P (V h) = η (V h) :=
    ae_of_ae_map hV.aemeasurable (condDistrib_ae_eq_of_measure_eq_compProd hV.aemeasurable aemeasurable_id hη)
  have hcv : ∀ f : E → ℝ≥0∞, Measurable f → ∀ A, MeasurableSet A → ∫⁻ g in Z₁ ⁻¹' A, f g ∂J = ∫⁻ h in W ⁻¹' A, f (G₁ h) ∂P := fun f hf A hA => by
    conv_lhs => rw [← hJ]
    exact setLIntegral_map (hZ₁ hA) hf hG₁
  have e2 : ∀ᵐ h ∂P, W h ∈ (univ : Set Y) →
      (condDistrib (id : Ω → Ω) W P (W h)).map G₁ = condDistrib (id : E → E) Z₁ J (W h) := by
    refine cond_map hW hG₁ MeasurableSet.univ (condDistrib (id : E → E) Z₁ J) fun A B hA _ hB => ?_
    have h1 : P (W ⁻¹' A ∩ G₁ ⁻¹' B) = J (Z₁ ⁻¹' A ∩ id ⁻¹' B) := by
      show _ = J (Z₁ ⁻¹' A ∩ B)
      rw [← hJ, Measure.map_apply hG₁ ((hZ₁ hA).inter hB)]; rfl
    rw [h1, ← setLIntegral_preimage_condDistrib hZ₁ aemeasurable_id hB hA]
    exact hcv _ ((Kernel.measurable_coe _ hB).comp hZ₁) A hA
  filter_upwards [cond_fibre hW (P := P), cond_ae hW hp, cond_ae hW eW, cond_ae hW e1, cond_ae hW eG, cond_tower hV hW hψ, e2, eW, eG,
    cond_ae hW (ker_ae hV hη eG)] with h a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  refine ⟨condDistrib (id : Ω → Ω) W P (W h), inferInstance, ⟨G₁, hG₁, a5⟩, ?_, ?_, a10.mono fun h' b => ⟨G₁, hG₁, b⟩, fun B hB => ?_⟩
  · rw [a9, Measure.map_congr a5]
    exact (a7 (mem_univ _)).symm
  · filter_upwards [a1, a2, a3] with h' b1 b2 b3
    exact ⟨b2, by rw [b3, b1, a8]⟩
  · rw [Measure.map_congr a5, Measure.map_apply hG₁ hB, ← a6 _ (hG₁ hB)]
    refine lintegral_congr_ae ?_
    filter_upwards [a4, a10] with h' b1 b2
    rw [b1, Measure.map_congr b2, Measure.map_apply hG₁ hB]

end IGBlueprint.Lib.N50_2Fin
