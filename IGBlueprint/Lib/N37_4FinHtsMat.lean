import IGBlueprint.Lib.N37_4FinPsI

/-!
# Node 37.4, heights at a tip: the mates of the second ray

`mate_second`: the second ray of a twin, turned to the right level, is a mate. `ae_mates`: almost surely the second ray has a mate at each
time at which it is alive.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Prop
  IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N25_6Fin

variable {U V : Window} {p : Seed} {h : Fld U} {x y : Ray} {e : PlaneRay} {B : Ray} {g : PlaneField} {M : ℤ} {T θ φ : ℝ}

/-- **The second ray of a twin is a mate.** -/
theorem mate_second (w : Twin p θ φ h x y V e B g M) (ha : Apart p θ φ e.sequence B) (hT : T ∈ Alive U y)
    (hV : ∀ u ≤ T, cexp (Ray.logPath U y u) ∈ points V) : ∃ e₂, Mate U y T e₂ := by
  obtain ⟨e₂, hf, hB, hP⟩ := ha
  have hP := hP e w.fine rfl
  have h0 : around U 0 = U := N25_6Fin.around_zero U
  have hc := w.snd T (by rw [h0]; exact hT) (by
    intro u hu; rw [h0]
    show cexp (deck 0 (Ray.logPath U y u)) ∈ _
    rw [N29_5Fin.exp_deck]; exact hV u hu)
  rw [h0, hB] at hc
  have hb : Below e₂.tipLog (deck 1 ∘ e₂.tipLog) := hP.below.2.trans (N29_9Fin.below_shift w.fine.line hf.line hP.below.1 1)
  have hl : ProperLine (deck 1 ∘ e₂.tipLog) := Ln.line' ⟨hf, hb⟩
  refine ⟨e₂.addIndex M, ⟨hf.addIndex M, ?_⟩, hT, fun t ht => ?_, fun j s t hst htT => ?_⟩
  · have h1 := N29_9Fin.below_shift hf.line hl hb M
    rw [← deck_swap, ← tipLog_turn] at h1
    exact h1
  · have h1 := hc.pos t ht
    rw [(sheet_line hf p φ 0).2.1] at h1
    have h2 : deck 0 (e₂.tipLog t) = deck 0 (Ray.logPath U y t) - tn M := h1
    rw [tipLog_turn]
    show _ = deck M (e₂.tipLog t)
    have h3 : Ray.logPath U y t = e₂.tipLog t + tn M := by
      simp only [deck, Int.cast_zero, mul_zero, zero_mul, add_zero] at h2
      rw [h2]; ring
    rw [h3]; unfold deck tn; ring
  · have h1 := hc.arg s t hst htT
    rw [(sheet_line hf p φ 0).2.2] at h1
    have h2 : logSecants {t | Ray.live U y t} (deck 0 ∘ Ray.logPath U y) s t = N29_7Fin.arc e₂ s t := h1.symm
    rw [N29_1.logSecants_deck] at h2 ⊢
    rw [h2]
    show logSecants univ e₂.tipLog s t = logSecants univ (e₂.addIndex M).tipLog s t
    rw [tipLog_turn, N29_1.logSecants_deck]

variable {Ω : Type} [MeasurableSpace Ω]

/-- **Almost surely the second ray has mates.** -/
theorem ae_mates (d : ConeSample p U Ω) (m : ℂ → ℝ) (P : Measure Ω) (hd : d.valid P m) :
    ∀ᵐ x ∂P, ∀ T ∈ Alive U (d.second x), ∃ e, Mate U (d.second x) T e := by
  have h1 := ae_pairs d m P hd
  obtain ⟨hp, hk, hU, h0, h01, h3, hg⟩ := hd
  have hdf : d.θ 1 - d.θ 0 ∈ Ioo 0 (p.r / p.σ) := ⟨by linarith, by linarith⟩
  have h4 : ∀ᵐ x ∂P, ∀ a b, Pr (cw a) (cw b) → insideCompactly (cw b) U →
      ∃ e B g M, Twin p (d.θ 0) (d.θ 1) (d.h x) (d.γ x 0) (d.γ x 1) (cw a) e B g M ∧ Apart p (d.θ 0) (d.θ 1) e.sequence B := by
    rw [ae_all_iff]; intro a
    rw [ae_all_iff]; intro b
    by_cases hc : Pr (cw a) (cw b) ∧ insideCompactly (cw b) U
    · exact (ae_twin_with hp hk.2 hU hg hdf hc.1 hc.2 (Q := fun a b _ => Apart p (d.θ 0) (d.θ 1) a b)
        fun P' h' γ' hg' => ae_apart hp hk.2 hdf P' h' γ' hg').mono fun _ hx _ _ => hx
    · exact ae_of_all _ fun _ h1 h2 => absurd ⟨h1, h2⟩ hc
  filter_upwards [h1, h4] with x a1 a3 T hT
  obtain ⟨K, hKU, hK, h1⟩ := past_compact (θ := 0) (a1.1 1).1 (a1.1 1).2.1 T hT
  obtain ⟨a, b, hab, hb, hKa⟩ := exists_window (a1.1 1).1.ex hK hKU
  obtain ⟨e, B, g, M, w, hA⟩ := a3 a b hab hb
  refine mate_second w hA hT fun u hu => hKa ?_
  have h2 := h1 u hu
  have h3 : (Passage.logLine U (d.γ x 1) p 0 0).pos u = deck 0 (Ray.logPath U (d.γ x 1) u) := rfl
  rwa [h3, N29_5Fin.exp_deck] at h2

end IGBlueprint.Lib.N37_4Fin
