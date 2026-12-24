import IGBlueprint.Lib.N79_1FedPckStp

/-!
# Node 79.1, the pocket theorem: gates pass to a curve with a common arc

`part_iso`: the times of a common arc of two simple curves. `gates_transfer`: when the curve `C` has a common arc with `L` before the exit of `L` from a set, gates of the
stopped line `L` at a point of this arc are gates of `C`, in a small ball around the point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N79_1Fed

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Clk exists_clocked)

local notation "I" => unitInterval

variable {A B : Curve} {α α' β β' : ℝ}

theorem part_iso (hA : A.Simple) (hB : B.Simple) (h0 : 0 ≤ α) (h1 : α < α') (h2 : α' ≤ 1) (k0 : 0 ≤ β) (k1 : β < β') (k2 : β' ≤ 1) (e : A.part α α' = B.part β β') :
    ∃ θ : ℝ → ℝ, StrictMonoOn θ (Icc α α') ∧ MapsTo θ (Icc α α') (Icc β β') ∧ SurjOn θ (Icc α α') (Icc β β') ∧ ∀ s ∈ Icc α α', B.run (θ s) = A.run s := by
  have aff : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∀ u ∈ Icc (0:ℝ) 1, a + (b - a) * u ∈ Icc a b ∧ a + (b - a) * u ∈ I := fun a b g0 g1 g2 u hu => by
    have h3 : a + (b - a) * u ∈ Icc a b := ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
    exact ⟨h3, g0.trans h3.1, h3.2.trans g2⟩
  have inj : ∀ (C : Curve), C.Simple → ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → InjOn (fun u => C.run (a + (b - a) * u)) (Icc 0 1) := fun C hC a b g0 g1 g2 u hu v hv h => by
    have h3 := hC (aff a b g0 g1 g2 u hu).2 (aff a b g0 g1 g2 v hv).2 h
    have h4 : (b - a) * u = (b - a) * v := by linarith
    exact mul_left_cancel₀ (sub_pos.2 g1).ne' h4
  have iA := inj A hA α α' h0 h1 h2
  have iB := inj B hB β β' k0 k1 k2
  obtain ⟨φ, hφ⟩ := exists_clocked (F := fun u => A.run (α + (α' - α) * u)) ((N62_6Fin.run_c A).comp (by fun_prop)).continuousOn
  obtain ⟨χ, hχ⟩ := exists_clocked (F := fun u => B.run (β + (β' - β) * u)) ((N62_6Fin.run_c B).comp (by fun_prop)).continuousOn
  have sφ := clk_strict hφ.toClk hφ.run iA
  have sχ := clk_strict hχ.toClk hχ.run iB
  have e' : (Curve.ofFun fun u => A.run (α + (α' - α) * u)) = Curve.ofFun fun u => B.run (β + (β' - β) * u) := e
  have hex : ∀ u, ∃ w, u ∈ Icc (0:ℝ) 1 → w ∈ Icc (0:ℝ) 1 ∧ χ w = φ u := fun u => by
    by_cases hu : u ∈ Icc (0:ℝ) 1
    · obtain ⟨w, hw, h⟩ := hχ.surj (hφ.maps hu); exact ⟨w, fun _ => ⟨hw, h⟩⟩
    · exact ⟨0, fun h => absurd h hu⟩
  choose κ hκ using hex
  have hs : ∀ s ∈ Icc α α', (s - α) / (α' - α) ∈ Icc (0:ℝ) 1 := fun s hs =>
    ⟨div_nonneg (by linarith [hs.1]) (by linarith), (div_le_one (by linarith)).2 (by linarith [hs.2])⟩
  refine ⟨fun s => β + (β' - β) * κ ((s - α) / (α' - α)), fun s h3 t h4 h5 => ?_, fun s h3 => (aff β β' k0 k1 k2 _ (hκ _ (hs s h3)).1).1, fun t ht => ?_, fun s h3 => ?_⟩
  · have h6 : (s - α) / (α' - α) < (t - α) / (α' - α) := (div_lt_div_iff_of_pos_right (by linarith)).2 (by linarith)
    have h7 := sφ (hs s h3) (hs t h4) h6
    rw [← (hκ _ (hs s h3)).2, ← (hκ _ (hs t h4)).2] at h7
    have h8 := (sχ.lt_iff_lt (hκ _ (hs s h3)).1 (hκ _ (hs t h4)).1).1 h7
    have := mul_lt_mul_of_pos_left h8 (sub_pos.2 k1)
    show β + _ < β + _
    linarith
  · have hw : (t - β) / (β' - β) ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (by linarith [ht.1]) (by linarith), (div_le_one (by linarith)).2 (by linarith [ht.2])⟩
    obtain ⟨u, hu, h3⟩ := hφ.surj (hχ.maps hw)
    have h4 : κ u = (t - β) / (β' - β) := sχ.injOn (hκ u hu).1 hw ((hκ u hu).2.trans h3)
    have h5 : (α + (α' - α) * u - α) / (α' - α) = u := by
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (by linarith)]
    refine ⟨α + (α' - α) * u, (aff α α' h0 h1 h2 u hu).1, ?_⟩
    show β + (β' - β) * κ ((α + (α' - α) * u - α) / (α' - α)) = t
    rw [h5, h4, mul_div_cancel₀ _ (by linarith)]; ring
  · have h4 := (hκ _ (hs s h3))
    have h5 := hχ.run _ h4.1
    rw [h4.2, ← e', hφ.run _ (hs s h3)] at h5
    show B.run (β + (β' - β) * κ _) = _
    rw [← h5]; congr 1
    rw [mul_div_cancel₀ _ (by linarith)]; ring

/-- **The gates of the stopped line are gates of the curve.** -/
theorem gates_transfer {ι : Type} {C L : Curve} {M : ι → Curve} {N : Set ℝ} {K : Set Sph} (hC : C.Simple) (hL : L.Simple) (hloc : Loc (L.through K) (fun i => (M i).through K) N)
    (h0 : 0 ≤ α) (h2 : α' ≤ 1) (k0 : 0 ≤ β) (k1 : β < β') (k2 : β' ≤ L.firstTime K) (e : C.part α α' = L.part β β')
    {τ Y ρ : ℝ} (hτ : τ ∈ Ioo α α') (hY : C.run τ = realPt Y) (hρ : 0 < ρ) :
    (∀ τ₂ ∈ Ioc τ 1, (∀ u ∈ Ioo τ τ₂, C.run u ∈ half) → ∃ i f, f ∉ N ∧ HasGate C.trace (C.run '' Ioo τ τ₂) (M i).run Y ρ f) ∧
    (∀ τ₁ ∈ Ico 0 τ, (∀ u ∈ Ioo τ₁ τ, C.run u ∈ half) → ∃ i f, f ∉ N ∧ HasGate C.trace (C.run '' Ioo τ₁ τ) (M i).run Y ρ f) := by
  set F := L.firstTime K with hF
  have hFI := N37_3.firstTime_mem L K
  have hF0 : 0 < F := k0.trans_lt (k1.trans_le k2)
  have h1 : α < α' := hτ.1.trans hτ.2
  obtain ⟨θ, hθ, hθm, hθs, hθr⟩ := part_iso hC hL h0 h1 h2 k0 k1 (k2.trans hFI.2) e
  have hr : ∀ s ∈ I, (L.through K).run s = L.run (F * s) := fun s hs => N1_1.part_run L hFI hs
  have hτI := Ioo_subset_Icc_self hτ
  have hαI : α ∈ Icc α α' := ⟨le_rfl, h1.le⟩
  have hα'I : α' ∈ Icc α α' := ⟨h1.le, le_rfl⟩
  -- the times of the stopped line
  have hS : ∀ s ∈ Icc α α', θ s / F ∈ I ∧ (L.through K).run (θ s / F) = C.run s := fun s hs => by
    have h3 := hθm hs
    have h4 : θ s / F ∈ I := ⟨div_nonneg (k0.trans h3.1) hF0.le, (div_le_one hF0).2 (h3.2.trans k2)⟩
    exact ⟨h4, by rw [hr _ h4, mul_div_cancel₀ _ hF0.ne', hθr s hs]⟩
  have hlt : ∀ s ∈ Icc α α', ∀ t ∈ Icc α α', s < t → θ s / F < θ t / F := fun s hs t ht h => (div_lt_div_iff_of_pos_right hF0).2 (hθ hs ht h)
  have himg : ∀ a ∈ Icc α α', ∀ b ∈ Icc α α', (L.through K).run '' Ioo (θ a / F) (θ b / F) = C.run '' Ioo a b := by
    intro a ha b hb
    apply Subset.antisymm
    · rintro _ ⟨u, hu, rfl⟩
      have h3 : F * u ∈ Icc β β' := ⟨(hθm ha).1.trans (by have := hu.1; rw [div_lt_iff₀' hF0] at this; exact this.le),
        le_trans (by have := hu.2; rw [lt_div_iff₀' hF0] at this; exact this.le) (hθm hb).2⟩
      obtain ⟨s, hs, h4⟩ := hθs h3
      have h5 : θ s / F = u := by rw [h4, mul_div_cancel_left₀ _ hF0.ne']
      refine ⟨s, ⟨?_, ?_⟩, by rw [← (hS s hs).2, h5]⟩
      · by_contra hn
        have := (div_le_div_iff_of_pos_right hF0).2 (hθ.monotoneOn hs ha (not_lt.1 hn))
        rw [h5] at this; exact absurd hu.1 (not_lt.2 this)
      · by_contra hn
        have := (div_le_div_iff_of_pos_right hF0).2 (hθ.monotoneOn hb hs (not_lt.1 hn))
        rw [h5] at this; exact absurd hu.2 (not_lt.2 this)
    · rintro _ ⟨s, hs, rfl⟩
      have hsI : s ∈ Icc α α' := ⟨ha.1.trans hs.1.le, hs.2.le.trans hb.2⟩
      exact ⟨θ s / F, ⟨hlt a ha s hsI hs.1, hlt s hsI b hb hs.2⟩, (hS s hsI).2⟩
  -- a ball which `C` meets only on the common arc
  obtain ⟨ρ₁, hρ₁, hball⟩ : ∃ ρ₁ > 0, ∀ q ∈ pt '' ball (Y:ℂ) ρ₁, q ∈ C.trace → q ∈ (L.through K).trace := by
    have hK : IsClosed (C.run '' Icc 0 α ∪ C.run '' Icc α' 1) := ((isCompact_Icc.image (N62_6Fin.run_c C)).union (isCompact_Icc.image (N62_6Fin.run_c C))).isClosed
    have hYn : realPt Y ∈ (C.run '' Icc 0 α ∪ C.run '' Icc α' 1)ᶜ := by
      rw [← hY]
      have hτ1 : τ ∈ I := ⟨h0.trans hτ.1.le, hτ.2.le.trans h2⟩
      rintro (⟨s, hs, h3⟩ | ⟨s, hs, h3⟩)
      · have := hC ⟨hs.1, hs.2.trans (h1.le.trans h2)⟩ hτ1 h3; linarith [hs.2, hτ.1]
      · have := hC ⟨h0.trans (h1.le.trans hs.1), hs.2⟩ hτ1 h3; linarith [hs.1, hτ.2]
    obtain ⟨ρ₁, h3, h4⟩ := Metric.mem_nhds_iff.1 (OnePoint.continuous_coe.continuousAt.preimage_mem_nhds (x := (Y:ℂ)) (hK.isOpen_compl.mem_nhds hYn))
    refine ⟨ρ₁, h3, ?_⟩
    rintro _ ⟨ζ, hζ, rfl⟩ ⟨s, hs, h5⟩
    have h6 := h4 hζ
    have hsI : s ∈ Icc α α' := by
      refine ⟨?_, ?_⟩ <;> by_contra hn
      · exact h6 (.inl ⟨s, ⟨hs.1, (not_le.1 hn).le⟩, h5⟩)
      · exact h6 (.inr ⟨s, ⟨(not_le.1 hn).le, hs.2⟩, h5⟩)
    exact ⟨θ s / F, (hS s hsI).1, (hS s hsI).2.trans h5⟩
  have conv : ∀ i f T₀, HasGate (L.through K).trace T₀ ((M i).through K).run Y (min ρ ρ₁) f → HasGate C.trace T₀ (M i).run Y ρ f := fun i f T₀ g => by
    obtain ⟨a, t, g0, g1, g2, g3, g4, g5, g6, g7, g8⟩ := gate_unstop g
    have hb : ∀ u ∈ Icc 0 t, (M i).run u ∈ C.trace → (M i).run u ∈ (L.through K).trace := fun u hu => hball _ (image_mono (ball_subset_ball (min_le_right _ _)) (g8 u hu))
    exact ⟨a, t, g0, g1, g2, g3, fun h => g4 (hb a ⟨g0, g1.le⟩ h), fun u hu => ⟨(g5 u hu).1, fun h => (g5 u hu).2 (hb u ⟨g0.trans hu.1.le, hu.2.le⟩ h)⟩, g6, g7,
      fun u hu => image_mono (ball_subset_ball (min_le_left _ _)) (g8 u hu)⟩
  have hτS : θ τ / F ∈ Ioo (0:ℝ) 1 := ⟨(hS α hαI).1.1.trans_lt (hlt α hαI τ hτI hτ.1), (hlt τ hτI α' hα'I hτ.2).trans_le (hS α' hα'I).1.2⟩
  have hG := hloc _ hτS Y ((hS τ hτI).2.trans hY) (min ρ ρ₁) (lt_min hρ hρ₁)
  refine ⟨fun τ₂ hτ₂ hexc => ?_, fun τ₁ hτ₁ hexc => ?_⟩
  · set σ := min τ₂ α' with hσ
    have h3 : τ < σ := lt_min hτ₂.1 hτ.2
    have hσI : σ ∈ Icc α α' := ⟨(hτ.1.trans h3).le, min_le_right _ _⟩
    obtain ⟨i, f, hf, g⟩ := hG.1 (θ σ / F) ⟨hlt τ hτI σ hσI h3, (hS σ hσI).1.2⟩ fun u hu => by
      have : (L.through K).run u ∈ C.run '' Ioo τ σ := himg τ hτI σ hσI ▸ mem_image_of_mem _ hu
      obtain ⟨s, hs, h4⟩ := this
      rw [← h4]; exact hexc s ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩
    rw [himg τ hτI σ hσI] at g
    exact ⟨i, f, hf, (conv i f _ g).mono subset_rfl (image_mono (Ioo_subset_Ioo le_rfl (min_le_left _ _))) le_rfl⟩
  · set σ := max τ₁ α with hσ
    have h3 : σ < τ := max_lt hτ₁.2 hτ.1
    have hσI : σ ∈ Icc α α' := ⟨le_max_right _ _, (h3.trans hτ.2).le⟩
    obtain ⟨i, f, hf, g⟩ := hG.2 (θ σ / F) ⟨(hS σ hσI).1.1, hlt σ hσI τ hτI h3⟩ fun u hu => by
      have : (L.through K).run u ∈ C.run '' Ioo σ τ := himg σ hσI τ hτI ▸ mem_image_of_mem _ hu
      obtain ⟨s, hs, h4⟩ := this
      rw [← h4]; exact hexc s ⟨(le_max_left _ _).trans_lt hs.1, hs.2⟩
    rw [himg σ hσI τ hτI] at g
    exact ⟨i, f, hf, (conv i f _ g).mono subset_rfl (image_mono (Ioo_subset_Ioo (le_max_left _ _) le_rfl)) le_rfl⟩

end IGBlueprint.Lib.N79_1Fed
