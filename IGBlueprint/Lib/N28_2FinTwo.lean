import IGBlueprint.Lib.N28_2FinOneB
import IGBlueprint.Lib.N25_6FinRed

/-!
# Node 28.2, second clause: the rule at two arbitrary visits

`helpers_rule`: the frozen 27.5 for two ordinary helpers over two proper fields which agree with one
field in `O`. `local_pair`: the second clause of node 28.2 on one disc, by replacing both rays by
helpers.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N28_2Fin

open IGBlueprint N25_6Fin

/-- The field of a gate chart is read in any window which contains the chart. -/
theorem gate_restrict {B O : Window} (hB : B ≤ O) (k : ℝ) (f : Fld O) (C : GateChart)
    (hC : C.good B) : C.good O ∧
      coordField C.cap C.map C.arg (chi k) f =
        coordField C.cap C.map C.arg (chi k) (restrictField B f) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hC
  refine ⟨⟨h1, h2, h3, h4, h5.mono_right hB, h6, h7, h8⟩, ?_⟩
  exact (pullAdd_restr h3 h4 h5 hB (continuousOn_const.mul h6.1) f).symm

section Comp

variable {Ω S W W' : Type} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace W]
  [MeasurableSpace W'] {J : Measure W} {P : Measure Ω} {Λ : Measure S} {X : W → Ω} {Y : W → S}
  {k : ℝ} {b : Background} {p : Seed} {θ : ℝ} {h : Ω → Fld b.U} {γ : Ω → Ray} {O : Window}
  {l : Sheet} {V : Window} {z : ℕ → ℂ} {φ : ℝ} {g : S → Fld V} {δ : S → ℕ → Ray}

/-- The joint situation seen from a larger space. -/
theorem Cast.comp (C : Cast J P Λ X Y k b p θ h γ O l V z φ g δ) {J' : Measure W'}
    [IsProbabilityMeasure J'] {Z : W' → W} (hZ : Measurable Z) (hJ : J'.map Z = J) :
    Cast J' P Λ (fun w => X (Z w)) (fun w => Y (Z w)) k b p θ h γ O l V z φ g δ := by
  refine ⟨inferInstance, C.mX.comp hZ, C.mY.comp hZ, ?_, ?_, C.sheet, C.fam, C.mg, C.mδ, ?_, C.le,
    C.dom, ?_⟩
  · rw [← C.lX, ← hJ, Measure.map_map C.mX hZ]; rfl
  · have : J'.map (fun w => Y (Z w)) = J.map Y := by rw [← hJ, Measure.map_map C.mY hZ]; rfl
    rw [this]; exact C.lY
  · have h1 := C.field
    rw [← hJ] at h1
    exact ae_of_ae_map hZ.aemeasurable h1
  · obtain ⟨κ, hκ, F, hF, k1, k2, k3⟩ := C.law
    refine ⟨κ, hκ, F, hF, k1, k2, ?_⟩
    rw [← k3, ← hJ, Measure.map_map (C.mX.prodMk C.mY) hZ]
    rfl

end Comp

/-- **The rule for two helpers.** -/
theorem helpers_rule (h275 : Frozen27_5) {W S₀ S₁ : Type} [MeasurableSpace W] [MeasurableSpace S₀]
    [MeasurableSpace S₁] {J : Measure W} [IsProbabilityMeasure J] {Λ₀ : Measure S₀}
    {Λ₁ : Measure S₁} {Y₀ : W → S₀} {Y₁ : W → S₁} (m₀ : Measurable Y₀) (m₁ : Measurable Y₁)
    (a₀ : J.map Y₀ ≪ Λ₀) (a₁ : J.map Y₁ ≪ Λ₁) {k : ℝ} {V : Window} {z₀ z₁ : ℕ → ℂ} {φ₀ φ₁ : ℝ}
    {g₀ : S₀ → Fld V} {g₁ : S₁ → Fld V} {δ₀ : S₀ → ℕ → Ray} {δ₁ : S₁ → ℕ → Ray}
    (f₀ : OrdinaryFamily (.proper V 0) k Λ₀ z₀ (fun _ => φ₀) g₀ δ₀)
    (f₁ : OrdinaryFamily (.proper V 0) k Λ₁ z₁ (fun _ => φ₁) g₁ δ₁)
    {T : GatePair → Set HField} (hT : Typical k T) {B : Window} (hB : B ≤ V) {j₀ j₁ : Sheet}
    {i₀ i₁ : ℕ} (e₀ : j₀.z = z₀ i₀) (e₁ : j₁.z = z₁ i₁) (o₀ : j₀.over B) (o₁ : j₁.over B) :
    ∀ᵐ w ∂J, restrictField B (g₀ (Y₀ w)) = restrictField B (g₁ (Y₁ w)) → ∀ s t : ℝ,
      (Passage.ray V (z₀ i₀) (δ₀ (Y₀ w) i₀) k φ₀).freshAt
        (Passage.ray V (z₁ i₁) (δ₁ (Y₁ w) i₁) k φ₁) s t →
      (Passage.ray V (z₀ i₀) (δ₀ (Y₀ w) i₀) k φ₀).pos s ∈ points B →
      j₀.marked V (δ₀ (Y₀ w) i₀) s 0 → j₁.marked V (δ₁ (Y₁ w) i₁) t 0 →
        LocalRule k T (restrictField B (g₀ (Y₀ w)))
          (Passage.ray V (z₀ i₀) (δ₀ (Y₀ w) i₀) k φ₀)
          (Passage.ray V (z₁ i₁) (δ₁ (Y₁ w) i₁) k φ₁) s t := by
  have hP₀ : IsProbabilityMeasure Λ₀ := f₀.2.2.1
  have hP₁ : IsProbabilityMeasure Λ₁ := f₁.2.2.1
  have hm : Measurable fun w => (Y₀ w, Y₁ w) := m₀.prodMk m₁
  refine ae_of_ae_map (p := fun e : S₀ × S₁ => restrictField B (g₀ e.1) = restrictField B (g₁ e.2) →
    ∀ s t : ℝ, (Passage.ray V (z₀ i₀) (δ₀ e.1 i₀) k φ₀).freshAt
        (Passage.ray V (z₁ i₁) (δ₁ e.2 i₁) k φ₁) s t →
      (Passage.ray V (z₀ i₀) (δ₀ e.1 i₀) k φ₀).pos s ∈ points B →
      j₀.marked V (δ₀ e.1 i₀) s 0 → j₁.marked V (δ₁ e.2 i₁) t 0 →
        LocalRule k T (restrictField B (g₀ e.1)) (Passage.ray V (z₀ i₀) (δ₀ e.1 i₀) k φ₀)
          (Passage.ray V (z₁ i₁) (δ₁ e.2 i₁) k φ₁) s t) hm.aemeasurable
    (ae_of_couplings Λ₀ Λ₁ _ ?_ ?_ fun Q hQ q0 q1 => ?_)
  · rw [Measure.map_map measurable_fst hm]; exact a₀
  · rw [Measure.map_map measurable_snd hm]; exact a₁
  · have hg := N26_1Fin.flow_good k f₀.1
    have s₀ : OnSheet Q k (.proper V 0) (.flow k 0 0) φ₀ (fun e => g₀ e.1) (fun e => δ₀ e.1 i₀) B j₀ :=
      ⟨hg, rfl, f₀.2.1, hasLawOn_comp measurable_fst q0 f₀.2.2.2.1,
        by rw [e₀]; exact raySample_comp measurable_fst q0 (f₀.2.2.2.2.1 i₀), hB, o₀⟩
    have s₁ : OnSheet Q k (.proper V 0) (.flow k 0 0) φ₁ (fun e => g₁ e.2) (fun e => δ₁ e.2 i₁) B j₁ :=
      ⟨hg, rfl, f₁.2.1, hasLawOn_comp measurable_snd q1 f₁.2.2.2.1,
        by rw [e₁]; exact raySample_comp measurable_snd q1 (f₁.2.2.2.2.1 i₁), hB, o₁⟩
    have h1 := h275 Q k B _ _ _ _ j₀ j₁ φ₀ φ₁ _ _ _ _ f₀.1 hQ s₀ s₁ T hT
    filter_upwards [h1] with e he h2 s t h3 h4 h5 h6
    have u₀ := flow_field f₀.1.1 j₀ B (U := V) (g₀ e.1)
    have u₁ := flow_field f₀.1.1 j₁ B (U := V) (g₁ e.2)
    have h7 : LocalRule k T (j₀.field B (.flow k 0 0) (U := V) (g₀ e.1))
        (Passage.fromRay V j₀.z (δ₀ e.1 i₀) (.flow k 0 0) φ₀ 0)
        (Passage.fromRay V j₁.z (δ₁ e.2 i₁) (.flow k 0 0) φ₁ 0) s t :=
      he (u₀.trans (h2.trans u₁.symm)) 0 0 s t (by rw [e₀, e₁]; exact h3) (by rw [e₀]; exact h4)
        h5 h6
    rw [u₀, e₀, e₁] at h7
    exact h7

end IGBlueprint.Lib.N28_2Fin
