import IGBlueprint.Lib.N62_6FinGst

/-!
# Node 62.6: following a line through a frame

`Upto γ δ s`: the path `γ` up to `s` runs along `δ`. `follow_steps`: `Upto` for all times from a start and steps. `Together.upto`: two lines which
run along each other in `B` can be exchanged as long as the image stays in `B`. `step_genuine`: the step at a genuine contact.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_3Fin (Good contacts)

def Upto (γ δ : ℝ → Sph) (s : ℝ) : Prop := ∃ t < 1, Lk γ δ 0 0 s t

variable {γ δ δ' : ℝ → Sph} {s t S : ℝ}

theorem Lk.tail {e u : ℝ} (h : Lk γ δ 0 0 s t) (h' : Lk γ δ 0 0 e u) (hse : s ≤ e) (hγ : ContinuousOn γ (Icc 0 e)) (iγ : InjOn γ (Icc 0 e))
    (hδ : ContinuousOn δ (Icc 0 1)) (iδ : InjOn δ (Icc 0 1)) (ht : t ≤ 1) (hu : u ≤ 1) : Lk γ δ s t e u := by
  obtain ⟨t', ht', h1, h2⟩ := h'.cut hγ iγ (hδ.mono (Icc_subset_Icc le_rfl hu)) (iδ.mono (Icc_subset_Icc le_rfl hu)) ⟨h.les, hse⟩
  rwa [h.top_unique h1 ht (ht'.2.trans hu) iδ]

theorem Upto.mono {e : ℝ} (h : Upto γ δ e) (hs : s ∈ Icc 0 e) (hγ : ContinuousOn γ (Icc 0 e)) (iγ : InjOn γ (Icc 0 e))
    (hδ : ContinuousOn δ (Icc 0 1)) (iδ : InjOn δ (Icc 0 1)) : Upto γ δ s := by
  obtain ⟨u, hu, h1⟩ := h
  obtain ⟨t, ht, h2, -⟩ := h1.cut hγ iγ (hδ.mono (Icc_subset_Icc le_rfl hu.le)) (iδ.mono (Icc_subset_Icc le_rfl hu.le)) hs
  exact ⟨t, ht.2.trans_lt hu, h2⟩

/-- **From a start and steps to all times.** -/
theorem follow_steps (hS : 0 < S) (hγ : ContinuousOn γ (Icc 0 S)) (iγ : InjOn γ (Icc 0 S)) (hδ : ContinuousOn δ (Icc 0 1))
    (iδ : InjOn δ (Icc 0 1)) (he : ∀ s ∈ Ioc 0 S, δ 1 ≠ γ s) (start : ∃ s > 0, Upto γ δ s)
    (step : ∀ s ∈ Ioo 0 S, Upto γ δ s → ∃ s' ∈ Ioc s S, Upto γ δ s') : Upto γ δ S := by
  obtain ⟨s₀, hs₀, t₀, ht₀, h0⟩ := start
  refine Lk.follow hS hγ iγ hδ (iδ.mono Ico_subset_Icc_self) he ⟨s₀, hs₀, t₀, ht₀, h0⟩ fun s hs t ht hl => ?_
  obtain ⟨s', hs', t', ht', h1⟩ := step s hs ⟨t, ht, hl⟩
  exact ⟨s', hs'.1, t', ht', hl.tail h1 hs'.1.le (hγ.mono (Icc_subset_Icc le_rfl hs'.2)) (iγ.mono (Icc_subset_Icc le_rfl hs'.2)) hδ iδ ht.le ht'.le⟩

/-- **Exchange of two lines which run along each other in `B`.** -/
theorem Together.upto {B : Set ℂ} {L V : Curve} (h : Together B L V) (hin : γ '' Icc 0 s ⊆ pt '' B) : Upto γ L.run s ↔ Upto γ V.run s := by
  constructor
  · rintro ⟨t, ht, hl⟩
    obtain ⟨u, hu, h1⟩ := h.1 t ⟨hl.let_, ht⟩ (by rw [← hl.image]; exact hin)
    exact ⟨u, hu.2, hl.trans' h1.symm⟩
  · rintro ⟨t, ht, hl⟩
    obtain ⟨u, hu, h1⟩ := h.2 t ⟨hl.let_, ht⟩ (by rw [← hl.image]; exact hin)
    exact ⟨u, hu.2, hl.trans' h1.symm⟩

/-- The change of the root of the second curve. -/
theorem Mv.upto {κ : ℝ → ℝ} {f : Sph → Sph} (h : Mv κ δ' δ f) (hu : Upto γ δ' s) : Upto (f ∘ γ) δ s := by
  obtain ⟨t, ht, hl⟩ := hu
  have h1 := h.lkR h01 ⟨hl.let_, ht.le⟩ hl
  rw [h.zero] at h1
  exact ⟨κ t, (h.lt_one ⟨hl.let_, ht.le⟩).2 ht, h1⟩

end IGBlueprint.Lib.N62_6Fin
