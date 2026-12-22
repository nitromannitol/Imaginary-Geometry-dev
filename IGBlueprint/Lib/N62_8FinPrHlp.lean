import IGBlueprint.Lib.N62_8FinPrSim

/-!
# Node 62.8: two helpers at a fresh contact

`banked_up`: the flow line heights seen in a smaller window. `helpers_fresh`: `fresh_pair` for two rays of two lists, over any
space on which the two fields agree in a disc.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N62_8Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin

variable {k : ℝ}

theorem coord_id {O U : Window} (hO : O ≤ U) (h : Fld U) : coordField O id (fun _ => 0) (chi k) h = restrictField O h := by
  have e : (id : ℂ → ℂ) = fun w => w + 0 := by funext w; simp
  have e2 : (fun z : ℂ => -chi k * (fun _ : ℂ => (0 : ℝ)) z) = fun _ => 0 := by funext z; simp
  show pullAdd O id (fun z => -chi k * (fun _ : ℂ => (0 : ℝ)) z) h = _
  rw [e2, e]; exact move_zero hO h

/-- **The heights are local.** -/
theorem banked_up {O U : Window} (hO : O ≤ U) {h : Fld U} {a : Passage} {s : ℝ} (pa : IsPath a) (hs : s ∈ a.I)
    (hsO : a.pos s ∈ points O) (hb : Banked k (restrictField O h) a s) : Banked k h a s := by
  obtain ⟨d, hd, h1, h2, -⟩ := pa.arc s hs
  have hc : ContinuousAt a.pos s := h2.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have hN : Icc (s - d) (s + d) ∩ a.pos ⁻¹' points O ∈ 𝓝 s :=
    inter_mem (Icc_mem_nhds (by linarith) (by linarith)) (hc.preimage_mem_nhds (O.isOpen.mem_nhds hsO))
  refine banked_carry (V := O) (W := O) (f := id) (β := fun _ => 0) (T := fun _ _ => 0) (c := 0) (v := a) (u := s) (t := id)
    (I := Icc (s - d) (s + d) ∩ a.pos ⁻¹' points O) le_rfl differentiableOn_id (injOn_id _) (fun z hz => hO hz) continuousOn_const
    ⟨continuousOn_const, fun z _ w _ hzw => ⟨?_, rfl⟩⟩ (fun _ _ => tendsto_const_nhds) ?_ ⟨fun r hr => h1 hr.1, fun r hr => h1 hr.1,
      strictMonoOn_id, continuousOn_id, fun r hr => ⟨hr.2, rfl⟩, fun r _ w _ _ => ?_⟩ hN rfl hb
  · show ArgOf 0 ((w - z) / (w - z))
    rw [div_self (sub_ne_zero.2 (Ne.symm hzw))]
    exact ⟨one_ne_zero, by simp [cis]⟩
  · rw [N25_2Pin.shift_zero, coord_id hO, restrict_self]
  · simp

/-- **Two helpers at a fresh contact.** -/
theorem helpers_fresh (hk : flowing k) {W S₀ S₁ : Type} [MeasurableSpace W] [MeasurableSpace S₀] [MeasurableSpace S₁] {J : Measure W}
    [IsProbabilityMeasure J] {Λ₀ : Measure S₀} {Λ₁ : Measure S₁} [IsProbabilityMeasure Λ₀] [IsProbabilityMeasure Λ₁] {Y₀ : W → S₀}
    {Y₁ : W → S₁} (m₀ : Measurable Y₀) (m₁ : Measurable Y₁) (a₀ : J.map Y₀ ≪ Λ₀) (a₁ : J.map Y₁ ≪ Λ₁) {c₀ c₁ : Background}
    {z₀ z₁ : ℂ} {φ₀ φ₁ : ℝ} {g₀ : S₀ → Fld c₀.U} {g₁ : S₁ → Fld c₁.U} {δ₀ : S₀ → Ray} {δ₁ : S₁ → Ray} (f₀ : c₀.fits (sd k))
    (f₁ : c₁.fits (sd k)) (l₀ : HasLawOn Λ₀ g₀ c₀.law) (l₁ : HasLawOn Λ₁ g₁ c₁.law) (r₀ : RaySample c₀ (sd k) Λ₀ z₀ φ₀ g₀ δ₀)
    (r₁ : RaySample c₁ (sd k) Λ₁ z₁ φ₁ g₁ δ₁) {T : GraphTest} (hT : usualGraph k T) {B : Window} (hB₀ : B ≤ c₀.U) (hB₁ : B ≤ c₁.U)
    {j₀ j₁ : Sheet} (e₀ : j₀.z = z₀) (e₁ : j₁.z = z₁) (o₀ : j₀.over B) (o₁ : j₁.over B) :
    ∀ᵐ w ∂J, restrictField B (g₀ (Y₀ w)) = restrictField B (g₁ (Y₁ w)) → ∀ s t : ℝ,
      (Passage.ray c₀.U z₀ (δ₀ (Y₀ w)) k φ₀).freshAt (Passage.ray c₁.U z₁ (δ₁ (Y₁ w)) k φ₁) s t →
      (Passage.ray c₀.U z₀ (δ₀ (Y₀ w)) k φ₀).pos s ∈ points B → j₀.marked c₀.U (δ₀ (Y₀ w)) s 0 → j₁.marked c₁.U (δ₁ (Y₁ w)) t 0 →
      ¬ (Passage.ray c₀.U z₀ (δ₀ (Y₀ w)) k φ₀).sameIn (Passage.ray c₁.U z₁ (δ₁ (Y₁ w)) k φ₁) s t →
        (Passage.ray c₀.U z₀ (δ₀ (Y₀ w)) k φ₀).rule (Passage.ray c₁.U z₁ (δ₁ (Y₁ w)) k φ₁) k s t ∧
          (∀ᶠ r in 𝓝 s, Banked k (restrictField B (g₀ (Y₀ w))) (Passage.ray c₀.U z₀ (δ₀ (Y₀ w)) k φ₀) r) ∧
          (∀ᶠ r in 𝓝 t, Banked k (restrictField B (g₀ (Y₀ w))) (Passage.ray c₁.U z₁ (δ₁ (Y₁ w)) k φ₁) r) ∧
          LandBankE k T (restrictField B (g₀ (Y₀ w))) (Passage.ray c₀.U z₀ (δ₀ (Y₀ w)) k φ₀)
            (Passage.ray c₁.U z₁ (δ₁ (Y₁ w)) k φ₁) s t := by
  subst e₀ e₁
  have hm : Measurable fun w => (Y₀ w, Y₁ w) := m₀.prodMk m₁
  refine ae_of_ae_map (p := fun e : S₀ × S₁ => restrictField B (g₀ e.1) = restrictField B (g₁ e.2) → ∀ s t : ℝ,
      (Passage.ray c₀.U j₀.z (δ₀ e.1) k φ₀).freshAt (Passage.ray c₁.U j₁.z (δ₁ e.2) k φ₁) s t →
      (Passage.ray c₀.U j₀.z (δ₀ e.1) k φ₀).pos s ∈ points B → j₀.marked c₀.U (δ₀ e.1) s 0 → j₁.marked c₁.U (δ₁ e.2) t 0 →
      ¬ (Passage.ray c₀.U j₀.z (δ₀ e.1) k φ₀).sameIn (Passage.ray c₁.U j₁.z (δ₁ e.2) k φ₁) s t →
        (Passage.ray c₀.U j₀.z (δ₀ e.1) k φ₀).rule (Passage.ray c₁.U j₁.z (δ₁ e.2) k φ₁) k s t ∧
          (∀ᶠ r in 𝓝 s, Banked k (restrictField B (g₀ e.1)) (Passage.ray c₀.U j₀.z (δ₀ e.1) k φ₀) r) ∧
          (∀ᶠ r in 𝓝 t, Banked k (restrictField B (g₀ e.1)) (Passage.ray c₁.U j₁.z (δ₁ e.2) k φ₁) r) ∧
          LandBankE k T (restrictField B (g₀ e.1)) (Passage.ray c₀.U j₀.z (δ₀ e.1) k φ₀)
            (Passage.ray c₁.U j₁.z (δ₁ e.2) k φ₁) s t) hm.aemeasurable (ae_of_couplings Λ₀ Λ₁ _ ?_ ?_ fun Q hQ q0 q1 => ?_)
  · rw [Measure.map_map measurable_fst hm]; exact a₀
  · rw [Measure.map_map measurable_snd hm]; exact a₁
  · have s₀ : OnSheet Q k c₀ (sd k) φ₀ (fun e => g₀ e.1) (fun e => δ₀ e.1) B j₀ :=
      ⟨good hk, rfl, f₀, hasLawOn_comp measurable_fst q0 l₀, raySample_comp measurable_fst q0 r₀, hB₀, o₀⟩
    have s₁ : OnSheet Q k c₁ (sd k) φ₁ (fun e => g₁ e.2) (fun e => δ₁ e.2) B j₁ :=
      ⟨good hk, rfl, f₁, hasLawOn_comp measurable_snd q1 l₁, raySample_comp measurable_snd q1 r₁, hB₁, o₁⟩
    filter_upwards [fresh_pair hk hQ s₀ s₁ hT] with e he h2 s t h3 h4 h5 h6 h7
    have u₀ : j₀.field B (sd k) (g₀ e.1) = restrictField B (g₀ e.1) := flow_field hk.1 j₀ B _
    have u₁ : j₁.field B (sd k) (g₁ e.2) = restrictField B (g₁ e.2) := flow_field hk.1 j₁ B _
    have h8 := he (u₀.trans (h2.trans u₁.symm)) 0 0 s t h3 h4 h5 h6 h7
    rw [u₀] at h8
    exact h8

end IGBlueprint.Lib.N62_8Fin
