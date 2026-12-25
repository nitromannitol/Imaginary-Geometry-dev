import IGBlueprint.Lib.N29_13FinCst
import IGBlueprint.Lib.N29_8PropLaw

/-!
# Node 29.13: the rule 27.5 for two proper fields which differ by a constant

`raySample_shift`: a constant moved from the angle to the field, for every seed point. `helpers_shift`: the rule for two
ordinary rays whose fields differ by a constant near the contact; the second ray is read with the angle which makes up
for the constant.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N29_13Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
  IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N22_1Fin

/-- **A constant moved from the angle to the field.** -/
theorem raySample_shift {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : Seed} {U : Window} {m : ℂ → ℝ}
    (hU : U ≠ ⊤) {z : ℂ} {θ θ' d : ℝ} (hθ : θ' * p.σ + d = θ * p.σ) {h : Ω → Fld U} {γ : Ω → Ray}
    (hs : RaySample (.proper U m) p P z θ h γ) :
    RaySample (.proper U fun w => m w + d) p P z θ' (fun x => shift (h x) d) γ := by
  refine ⟨hs.1, hs.2.1, ?_⟩
  have h1 := hs.2.2
  dsimp only at h1 ⊢
  rw [ite_eq_right (show ¬ (Background.proper U m).U = ⊤ from hU)] at h1
  rw [ite_eq_right (show ¬ (Background.proper U fun w => m w + d).U = ⊤ from hU)]
  have e1 : (fun x => (γ x, moveField (around U z) z (θ' * p.σ) (shift (h x) d))) =
      fun x => (γ x, moveField (around U z) z (θ * p.σ) (h x)) := by
    funext x
    rw [N29_8Prop.moveField_shift around_maps, hθ]
  have e2 : (fun w => m (w + z) + d + θ' * p.σ) = fun w => m (w + z) + θ * p.σ := by
    funext w; rw [add_assoc, add_comm d, hθ]
  show HasLawOn P (fun x => (γ x, moveField (around U z) z (θ' * p.σ) (shift (h x) d)))
    (maximal p (around U z) fun w => m (w + z) + d + θ' * p.σ)
  rw [e1, e2]
  exact h1

/-- **The rule for two ordinary rays of two proper fields which differ by a constant.** -/
theorem helpers_shift (h275 : N28_4Fin.Frozen27_5) {W S₀ S₁ : Type} [MeasurableSpace W] [MeasurableSpace S₀]
    [MeasurableSpace S₁] {J : Measure W} [IsProbabilityMeasure J] {Λ₀ : Measure S₀}
    {Λ₁ : Measure S₁} {Y₀ : W → S₀} {Y₁ : W → S₁} (m₀ : Measurable Y₀) (m₁ : Measurable Y₁)
    (a₀ : J.map Y₀ ≪ Λ₀) (a₁ : J.map Y₁ ≪ Λ₁) {k : ℝ} {V V' : Window} {z₀ z₁ : ℕ → ℂ} {φ ψ c : ℝ}
    (hψ : ψ * (Seed.flow k 0 0).σ + c = φ * (Seed.flow k 0 0).σ)
    {g₀ : S₀ → Fld V} {g₁ : S₁ → Fld V'} {δ₀ : S₀ → ℕ → Ray} {δ₁ : S₁ → ℕ → Ray}
    (f₀ : OrdinaryFamily (.proper V 0) k Λ₀ z₀ (fun _ => φ) g₀ δ₀)
    (f₁ : OrdinaryFamily (.proper V' 0) k Λ₁ z₁ (fun _ => φ) g₁ δ₁) (gV : Greenian V') (hV : V' ≠ ⊤)
    {B : Window} (hB : B ≤ V) (hB' : B ≤ V') {j₀ j₁ : Sheet}
    {i₀ i₁ : ℕ} (e₀ : j₀.z = z₀ i₀) (e₁ : j₁.z = z₁ i₁) (o₀ : j₀.over B) (o₁ : j₁.over B) :
    ∀ᵐ w ∂J, restrictField B (g₀ (Y₀ w)) = shift (restrictField B (g₁ (Y₁ w))) c → ∀ s t : ℝ,
      (Passage.fromRay V (z₀ i₀) (δ₀ (Y₀ w) i₀) (.flow k 0 0) φ 0).freshAt
        (Passage.fromRay V' (z₁ i₁) (δ₁ (Y₁ w) i₁) (.flow k 0 0) ψ 0) s t →
      (Passage.fromRay V (z₀ i₀) (δ₀ (Y₀ w) i₀) (.flow k 0 0) φ 0).pos s ∈ points B →
      j₀.marked V (δ₀ (Y₀ w) i₀) s 0 → j₁.marked V' (δ₁ (Y₁ w) i₁) t 0 →
        LocalRule k (fun _ => univ) (restrictField B (g₀ (Y₀ w)))
          (Passage.fromRay V (z₀ i₀) (δ₀ (Y₀ w) i₀) (.flow k 0 0) φ 0)
          (Passage.fromRay V' (z₁ i₁) (δ₁ (Y₁ w) i₁) (.flow k 0 0) ψ 0) s t := by
  have hP₀ : IsProbabilityMeasure Λ₀ := f₀.2.2.1
  have hP₁ : IsProbabilityMeasure Λ₁ := f₁.2.2.1
  have hm : Measurable fun w => (Y₀ w, Y₁ w) := m₀.prodMk m₁
  refine ae_of_ae_map (p := fun e : S₀ × S₁ => restrictField B (g₀ e.1) = shift (restrictField B (g₁ e.2)) c →
    ∀ s t : ℝ, (Passage.fromRay V (z₀ i₀) (δ₀ e.1 i₀) (.flow k 0 0) φ 0).freshAt
        (Passage.fromRay V' (z₁ i₁) (δ₁ e.2 i₁) (.flow k 0 0) ψ 0) s t →
      (Passage.fromRay V (z₀ i₀) (δ₀ e.1 i₀) (.flow k 0 0) φ 0).pos s ∈ points B →
      j₀.marked V (δ₀ e.1 i₀) s 0 → j₁.marked V' (δ₁ e.2 i₁) t 0 →
        LocalRule k (fun _ => univ) (restrictField B (g₀ e.1))
          (Passage.fromRay V (z₀ i₀) (δ₀ e.1 i₀) (.flow k 0 0) φ 0)
          (Passage.fromRay V' (z₁ i₁) (δ₁ e.2 i₁) (.flow k 0 0) ψ 0) s t) hm.aemeasurable
    (ae_of_couplings Λ₀ Λ₁ _ ?_ ?_ fun Q hQ q0 q1 => ?_)
  · rw [Measure.map_map measurable_fst hm]; exact a₀
  · rw [Measure.map_map measurable_snd hm]; exact a₁
  · have hg := N26_1Fin.flow_good k f₀.1
    have s₀ : OnSheet Q k (.proper V 0) (.flow k 0 0) φ (fun e => g₀ e.1) (fun e => δ₀ e.1 i₀) B j₀ :=
      ⟨hg, rfl, f₀.2.1, hasLawOn_comp measurable_fst q0 f₀.2.2.2.1,
        by rw [e₀]; exact raySample_comp measurable_fst q0 (f₀.2.2.2.2.1 i₀), hB, o₀⟩
    have hsm : Measurable fun h : Fld V' => shift h c := N25_2.measurable_add_fld _
    have hh : HasLawOn Λ₁ g₁ (gffLaw V' 0) := by
      have h1 := f₁.2.2.2.1
      have h2 : (Background.proper V' 0).law = gffLaw V' 0 := ite_eq_right hV
      rwa [h2] at h1
    have hl : HasLawOn Q (fun e : S₀ × S₁ => shift (g₁ e.2) c) (Background.proper V' fun w => (0 : ℂ → ℝ) w + c).law := by
      have h1 := hasLawOn_comp measurable_snd q1 hh
      have h2 : (Background.proper V' fun w => (0 : ℂ → ℝ) w + c).law = gffLaw V' fun w => (0 : ℂ → ℝ) w + c :=
        ite_eq_right hV
      refine ⟨hsm.comp_aemeasurable h1.1, ?_⟩
      rw [h2, ← N29_8Prop.gffLaw_shift (m := (0 : ℂ → ℝ)) gV (continuousOn_const (c := (0 : ℝ))), ← show _ = gffLaw V' 0 from h1.2,
        AEMeasurable.map_map_of_aemeasurable hsm.aemeasurable h1.1]
      rfl
    have hfit : (Background.proper V' fun w => (0 : ℂ → ℝ) w + c).fits (.flow k 0 0) :=
      ⟨Or.inl ⟨gV, hV, fun x _ => InnerProductSpace.harmonicAt_const (0 + c), rfl⟩, f₁.2.1.2.1, fun h => absurd h hV⟩
    have s₁ : OnSheet Q k (.proper V' fun w => (0 : ℂ → ℝ) w + c) (.flow k 0 0) ψ (fun e => shift (g₁ e.2) c)
        (fun e => δ₁ e.2 i₁) B j₁ :=
      ⟨hg, rfl, hfit, hl, by
        rw [e₁]; exact raySample_shift hV hψ (raySample_comp measurable_snd q1 (f₁.2.2.2.2.1 i₁)), hB', o₁⟩
    have h1 := h275 Q k B _ _ _ _ j₀ j₁ φ ψ _ _ _ _ f₀.1 hQ s₀ s₁ (fun _ => univ)
      (fun _ _ => ae_of_all _ fun _ => trivial)
    filter_upwards [h1] with e he h2 s t h3 h4 h5 h6
    have u₀ := flow_field f₀.1.1 j₀ B (U := V) (g₀ e.1)
    have u₁ := (flow_field f₀.1.1 j₁ B (U := V') (shift (g₁ e.2) c)).trans (N29_12Fin.restrict_shift hB' _ c)
    have h7 : LocalRule k (fun _ => univ) (j₀.field B (.flow k 0 0) (U := V) (g₀ e.1))
        (Passage.fromRay V j₀.z (δ₀ e.1 i₀) (.flow k 0 0) φ 0)
        (Passage.fromRay V' j₁.z (δ₁ e.2 i₁) (.flow k 0 0) ψ 0) s t :=
      he (u₀.trans (h2.trans u₁.symm)) 0 0 s t (by rw [e₀, e₁]; exact h3) (by rw [e₀]; exact h4)
        h5 h6
    rw [u₀, e₀, e₁] at h7
    exact h7

end IGBlueprint.Lib.N29_13Fin
