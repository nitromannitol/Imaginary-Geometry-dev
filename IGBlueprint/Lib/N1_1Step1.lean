import IGBlueprint.Lib.MathlibAll
import InteractingSLE.Foundations.Loewner.YuanCharacterisationMarkov
import InteractingSLE.Spec.Sec7.R7Aux131Good

/-!
# Node 1.1, step 1: the Loewner chain (deterministic part)

"Stretching the preterminal interval to `[0, ∞)`, we now have exactly [Yuan, Thm. 1.1(ii)], giving
a continuous driver `W` up to the as yet unknown terminal capacity `2T`" (IG.tex 215-219).

For a path `γ` on `[0, ∞)` from `0` in `Hbar` whose fills grow strictly and which has
a continuous own future through every filled prefix (`HasContinuousOwnFuture`), Yuan's theorem on each
`[0, S]` gives local drivers in the capacity clock (`isDrivenCurve_of_ownFuture`). With infinite
terminal capacity, the capacity reparametrization is then a generating trace of the canonical driver
on `[0, ∞)` (`generating_of_ownFuture`, Leo's `R7Aux131.isGeneratingTrace_top_of_capLife_eq_top`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open QuantumZipper (H Hbar)

namespace IGBlueprint.Lib.N1_1

open InteractingSLE InteractingSLE.Sec7.Lemma71C InteractingSLE.Sec7.PocketTraversal

/-- **Yuan on every horizon**: strictly growing fills with continuous own futures give a driven
curve, in the capacity clock. -/
theorem isDrivenCurve_of_ownFuture {γ : ℝ → ℂ} (hc : ContinuousOn γ (Ici 0)) (h0 : γ 0 = 0)
    (hH : MapsTo γ (Ici 0) Hbar)
    (hmono : ∀ S : ℝ, 0 < S → StrictMonoOn (fun t => fillH (γ '' Icc 0 t)) (Icc 0 S))
    (hown : ∀ S : ℝ, 0 < S → YuanCharacterisation.HasContinuousOwnFuture γ S) :
    IsDrivenCurve γ := by
  refine ⟨hc, h0, fun S hS => ?_⟩
  have hsub : Icc 0 S ⊆ Ici (0 : ℝ) := Icc_subset_Ici_self
  obtain ⟨W, hW, hW0, σ, hσ0, hσm, hσc, hσ⟩ :=
    YuanCharacterisation.exists_loewner_of_hasContinuousOwnFuture hS (hc.mono hsub) h0
      (hH.mono_left hsub) (hmono S hS) (hown S hS)
  have hσnn : ∀ t ∈ Icc 0 S, 0 ≤ σ t := fun t ht => by
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h, hσ0]
    · have := hσm ⟨le_rfl, hS.le⟩ ht h
      rw [hσ0] at this
      exact this.le
  have heq : EqOn σ (capClock γ) (Icc 0 S) := fun t ht => by
    have := Sec7.Lemma71.hcapSet_eq_of_fwdHull_eq hW hW0 (hσnn t ht) (hσ t ht)
    simp only [capClock, this]
    ring
  refine ⟨W, hW, hW0, ?_, hσm.congr heq, hσc.congr heq.symm, fun t ht => ?_⟩
  · rw [← heq ⟨le_rfl, hS.le⟩, hσ0]
  · rw [← heq ht]
    exact ⟨hσnn t ht, hσ t ht⟩

/-- **Step 1, deterministic part.** With infinite terminal capacity, the capacity reparametrization
is a generating trace of the canonical driver on `[0, ∞)`. -/
theorem generating_of_ownFuture {γ : ℝ → ℂ} (hc : ContinuousOn γ (Ici 0)) (h0 : γ 0 = 0)
    (hH : MapsTo γ (Ici 0) Hbar)
    (hmono : ∀ S : ℝ, 0 < S → StrictMonoOn (fun t => fillH (γ '' Icc 0 t)) (Icc 0 S))
    (hown : ∀ S : ℝ, 0 < S → YuanCharacterisation.HasContinuousOwnFuture γ S)
    (hL : capLife γ = ⊤) :
    IsGeneratingTrace (segDriver γ) ⊤ (capTrace γ) ∧ Continuous (segDriver γ) := by
  have hγ := isDrivenCurve_of_ownFuture hc h0 hH hmono hown
  exact ⟨Sec7.R7Aux131.isGeneratingTrace_top_of_capLife_eq_top hγ hL,
    hγ.continuous_segDriver_of_capLife_eq_top hL⟩

end IGBlueprint.Lib.N1_1
