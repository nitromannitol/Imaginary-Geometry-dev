import IGBlueprint.S25Bank
import IGBlueprint.Lib.N25_5BankComplete

/-!
# Node 27.4: the exposed bank for two independent readings

The proof of node 25.5 compares the split means of two observations on a common bank. It uses that each
observation records the chart, not that one observation contains the other. This file records that version.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped N25Bank

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib
open N25_5BankMoments N25_5BankRandomMoment N25_5BankRead N25_5BankWeak

theorem odd_two_reads_aux {Ω : Type} (G₁ G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (b : Background)
    (h M₁ M : Ω → Fld b.U) (A B : Ω → Window) (f : Ω → ℂ → ℂ) (r : ℝ)
    (hp : IsProbabilityMeasure P) (h₁ : G₁ ≤ mΩ) (ha : G ≤ mΩ)
    (hs : ∀ᵐ x ∂P, B x ≤ A x ∧ A x ≤ b.U)
    (hm₁ : letI := mΩ; SplitMean b P G₁ h A M₁) (hm : letI := mΩ; SplitMean b P G h B M)
    (hc₁ : letI := mΩ; Recorded P G₁ f) (hc : letI := mΩ; Recorded P G f)
    (hf : ∀ᵐ x ∂P, BankChartHyp[points (A x), r, f x]) :
    ∀ᵐ x ∂P, MapsTo (f x) (halfDisk r) (points (B x)) →
      ∀ u ∈ Ioo 0 r, OddAcrossHyp[u, hvalue (M x - M₁ x) ∘ f x] := by
  letI := mΩ
  letI := hp
  have hs₁ : ∀ᵐ x ∂P, A x ≤ A x ∧ A x ≤ b.U ∧ BankChartHyp[points (A x), r, f x] := by
    filter_upwards [hs, hf] with x h₁ h₂
    exact ⟨le_rfl, h₁.2, h₂⟩
  have hs₂ : ∀ᵐ x ∂P, B x ≤ A x ∧ A x ≤ b.U ∧ BankChartHyp[points (A x), r, f x] := hs.and hf |>.mono
    (fun _ h => ⟨h.1.1, h.1.2, h.2⟩)
  obtain ⟨R₁, hR₁, hR₁eq, hM₁⟩ := exists_pulled_residual h₁ hm₁.2.2.2.2 hc₁ hs₁
  obtain ⟨R, hR, hReq, hM⟩ := exists_pulled_residual ha hm.2.2.2.2 hc hs₂
  let D (ω : Ω) := R₁ ω - R ω
  have hD : AEMeasurable D P := aemeasurable_sub_field hR₁ hR
  have hMom : CollarMoment P D (4 * (2 * Real.pi)) := collarMoment_sub hR₁ hR (by positivity) hM₁ hM
  have hr : 0 < r := by
    obtain ⟨ω, hω⟩ := hf.exists
    exact hω.1
  let g (ω : Ω) := hvalue (M ω - M₁ ω) ∘ f ω
  have hOdd := ae_oddAcross_of_collarMoment hr (by positivity : 0 ≤ 4 * (2 * Real.pi)) hD hMom g
  filter_upwards [hs, hf, hm₁.2.2.2.1, hm.2.2.2.1, hR₁eq, hReq, hOdd] with ω hsub hchart hharm₁ hharm
    hR₁ω hRω hOddω
  intro havoid
  obtain ⟨hh, hrep⟩ := residual_difference_bank (h := h ω) hchart hsub.1 hsub.2 hharm₁ hharm havoid
  have hDrep (ψ : Test (hCap r)) : D ω ψ = ∫ z, g ω z * ψ z := by
    change R₁ ω ψ - R ω ψ = _
    rw [hR₁ω, hRω]
    exact hrep ψ
  obtain ⟨v, hv, hvEq, hvOdd⟩ := hOddω hh hDrep
  intro u hu
  have hsubD : halfDisk u ⊆ halfDisk r := fun z hz => ⟨hz.1, ball_subset_ball hu.2.le hz.2⟩
  exact ⟨v, hv.mono (ball_subset_ball hu.2.le), hvEq.mono hsubD,
    fun z hz => hvOdd z (ball_subset_ball hu.2.le hz)⟩

/-- The odd comparison across a bank that both observations record. -/
theorem odd_two_reads {Ω : Type} (G₁ G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (b : Background)
    (h M₁ M : Ω → Fld b.U) (A B : Ω → Window) (f : Ω → ℂ → ℂ) (r : ℝ)
    (h₁ : G₁ ≤ mΩ) (ha : G ≤ mΩ)
    (hs : ∀ᵐ x ∂P, B x ≤ A x ∧ A x ≤ b.U)
    (hm₁ : letI := mΩ; SplitMean b P G₁ h A M₁) (hm : letI := mΩ; SplitMean b P G h B M)
    (hc₁ : letI := mΩ; Recorded P G₁ f) (hc : letI := mΩ; Recorded P G f)
    (hf : ∀ᵐ x ∂P, bankChart (points (A x)) r (f x)) :
    ∀ᵐ x ∂P, MapsTo (f x) (halfDisk r) (points (B x)) →
      ∀ u ∈ Ioo 0 r, oddAcross u (hvalue (M x - M₁ x) ∘ f x) := by
  exact odd_two_reads_aux G₁ G P b h M₁ M A B f r inferInstance h₁ ha hs hm₁ hm hc₁ hc hf

end IGBlueprint.Lib.N27_4
