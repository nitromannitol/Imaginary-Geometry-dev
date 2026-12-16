import IGBlueprint.Lib.N1_1Dense
import InteractingSLE.Spec.Sec7.R7Aux131Good

/-!
# Node 1.1, step 1: the driven curve from lifts at left-dense cut times

The version of `N1_1Step1` that needs continuous own futures only after the cut times of a set that
is dense from the left (`OwnFutureFrom`), which is what the restart statement gives at rational
clock values (IG.tex 199-219).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open QuantumZipper (H Hbar)

namespace IGBlueprint.Lib.N1_1

open InteractingSLE InteractingSLE.Sec7.Lemma71C InteractingSLE.Sec7.PocketTraversal
  InteractingSLE.YuanCharacterisation

/-- A continuous own future after the cut time `r`, on all of `[r, ∞)`. -/
def OwnFutureFrom (γ : ℝ → ℂ) (r : ℝ) : Prop :=
  ∃ β : ℝ → ℂ, ContinuousOn β (Ici r) ∧ MapsTo β (Ici r) Hbar ∧
    ∀ u ∈ Ici r, invExt (fillH (γ '' Icc 0 r)) (β u) = γ u

theorem OwnFutureFrom.at {γ : ℝ → ℂ} {r S : ℝ} (h : OwnFutureFrom γ r) : OwnFutureAt γ S r := by
  obtain ⟨β, hβc, hβH, hβ⟩ := h
  exact ⟨β, hβc.mono Icc_subset_Ici_self, hβH.mono_left Icc_subset_Ici_self,
    fun u hu => hβ u hu.1⟩

/-- **Yuan on every horizon, from left-dense cut times.** -/
theorem isDrivenCurve_of_dense {γ : ℝ → ℂ} (hc : ContinuousOn γ (Ici 0)) (h0 : γ 0 = 0)
    (hH : MapsTo γ (Ici 0) Hbar)
    (hmono : ∀ S : ℝ, 0 < S → StrictMonoOn (fun t => fillH (γ '' Icc 0 t)) (Icc 0 S))
    (hD : ∀ s : ℝ, 0 ≤ s → ∀ δ > 0, ∃ r, 0 ≤ r ∧ r ≤ s ∧ s - r ≤ δ ∧ OwnFutureFrom γ r) :
    IsDrivenCurve γ := by
  refine ⟨hc, h0, fun S hS => ?_⟩
  have hsub : Icc 0 S ⊆ Ici (0 : ℝ) := Icc_subset_Ici_self
  obtain ⟨W, hW, hW0, σ, hσ0, hσm, hσc, hσ⟩ :=
    exists_loewner_of_dense hS (hc.mono hsub) h0 (hH.mono_left hsub) (hmono S hS)
      (fun s hs δ hδ => by
        obtain ⟨r, hr0, hrs, hsr, hown⟩ := hD s hs.1 δ hδ
        exact ⟨r, hr0, hrs, hsr, hown.at⟩)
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

/-- **Step 1, deterministic part, from left-dense cut times.** -/
theorem generating_of_dense {γ : ℝ → ℂ} (hc : ContinuousOn γ (Ici 0)) (h0 : γ 0 = 0)
    (hH : MapsTo γ (Ici 0) Hbar)
    (hmono : ∀ S : ℝ, 0 < S → StrictMonoOn (fun t => fillH (γ '' Icc 0 t)) (Icc 0 S))
    (hD : ∀ s : ℝ, 0 ≤ s → ∀ δ > 0, ∃ r, 0 ≤ r ∧ r ≤ s ∧ s - r ≤ δ ∧ OwnFutureFrom γ r)
    (hL : capLife γ = ⊤) :
    IsGeneratingTrace (segDriver γ) ⊤ (capTrace γ) ∧ Continuous (segDriver γ) := by
  have hγ := isDrivenCurve_of_dense hc h0 hH hmono hD
  exact ⟨Sec7.R7Aux131.isGeneratingTrace_top_of_capLife_eq_top hγ hL,
    hγ.continuous_segDriver_of_capLife_eq_top hL⟩

end IGBlueprint.Lib.N1_1
