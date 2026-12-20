import IGBlueprint.Lib.N25_5BankWeak

/-! The exposed-bank comparison for the two actual frozen split means.
Both residuals are taken in the same ambient representative, so their
difference gives the prescribed harmonic mean difference on avoidance. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped N25Bank
open IGBlueprint

namespace IGBlueprint.Lib.N25_5BankComplete

open N25_5BankMoments N25_5BankRandomMoment N25_5BankRead N25_5BankWeak

/-- The full exposed-bank assertion in upstream form, definitionally
equal to node 25.5. -/
theorem splitMean_oddAcross {Ω : Type} (G₁ G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (b : Background) (h M₁ M : Ω → Fld b.U) (A B : Ω → Window)
    (f : Ω → ℂ → ℂ) (r : ℝ)
    (hp : IsProbabilityMeasure P) (hg : G₁ ≤ G) (ha : G ≤ mΩ)
    (hs : ∀ᵐ x ∂P, B x ≤ A x ∧ A x ≤ b.U)
    (hm₁ : letI := mΩ; SplitMean b P G₁ h A M₁) (hm : letI := mΩ; SplitMean b P G h B M)
    (hc : letI := mΩ; Recorded P G₁ f) (hf : ∀ᵐ x ∂P, BankChartHyp[points (A x), r, f x]) :
    ∀ᵐ x ∂P, MapsTo (f x) (halfDisk r) (points (B x)) →
      ∀ u ∈ Ioo 0 r, OddAcrossHyp[u, hvalue (M x - M₁ x) ∘ f x] := by
  letI := mΩ
  letI := hp
  have hcG : letI := mΩ; Recorded P G f := by
    refine ⟨hc.1,fun E hE => ?_⟩
    obtain ⟨F,hF,he⟩ := hc.2 E hE
    exact ⟨F,hg _ hF,he⟩
  have hs₁ : ∀ᵐ x ∂P, A x ≤ A x ∧ A x ≤ b.U ∧ BankChartHyp[points (A x), r, f x] := by
    filter_upwards [hs,hf] with x h₁ h₂
    exact ⟨le_rfl,h₁.2,h₂⟩
  have hs₂ : ∀ᵐ x ∂P, B x ≤ A x ∧ A x ≤ b.U ∧ BankChartHyp[points (A x), r, f x] := hs.and hf |>.mono
    (fun _ h => ⟨h.1.1,h.1.2,h.2⟩)
  obtain ⟨R₁,hR₁,hR₁eq,hM₁⟩ := exists_pulled_residual (hg.trans ha) hm₁.2.2.2.2 hc hs₁
  obtain ⟨R,hR,hReq,hM⟩ := exists_pulled_residual ha hm.2.2.2.2 hcG hs₂
  let D (ω : Ω) := R₁ ω-R ω
  have hD : AEMeasurable D P := aemeasurable_sub_field hR₁ hR
  have hMom : CollarMoment P D (4*(2*Real.pi)) := collarMoment_sub hR₁ hR (by positivity) hM₁ hM
  have hr : 0 < r := by
    obtain ⟨ω,hω⟩ := hf.exists
    exact hω.1
  let g (ω : Ω) := hvalue (M ω-M₁ ω) ∘ f ω
  have hOdd := ae_oddAcross_of_collarMoment hr (by positivity : 0 ≤ 4*(2*Real.pi)) hD hMom g
  filter_upwards [hs,hf,hm₁.2.2.2.1,hm.2.2.2.1,hR₁eq,hReq,hOdd] with ω hsub hchart hharm₁ hharm hR₁ω hRω hOddω
  intro havoid
  obtain ⟨hh,hrep⟩ := residual_difference_bank (h := h ω) hchart hsub.1 hsub.2 hharm₁ hharm havoid
  have hDrep (ψ : Test (hCap r)) : D ω ψ = ∫ z, g ω z*ψ z := by
    change R₁ ω ψ-R ω ψ = _
    rw [hR₁ω,hRω]
    exact hrep ψ
  obtain ⟨v,hv,hvEq,hvOdd⟩ := hOddω hh hDrep
  intro u hu
  have hsubD : halfDisk u ⊆ halfDisk r := fun z hz => ⟨hz.1,ball_subset_ball hu.2.le hz.2⟩
  exact ⟨v,hv.mono (ball_subset_ball hu.2.le),hvEq.mono hsubD,
    fun z hz => hvOdd z (ball_subset_ball hu.2.le hz)⟩

end IGBlueprint.Lib.N25_5BankComplete
