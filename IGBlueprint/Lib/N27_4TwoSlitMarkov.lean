import IGBlueprint.S27OrderData
import IGBlueprint.S25FieldsData
import IGBlueprint.S25Bank
import IGBlueprint.Lib.N25_5BankComplete
import IGBlueprint.Lib.N25_5BankWeak
import IGBlueprint.Lib.N25_5BankMoments
import IGBlueprint.Lib.N25_5BankRandomMoment
import IGBlueprint.Lib.N25_5BankRead
import IGBlueprint.Lib.N42_1WordField
import IGBlueprint.Lib.N1_1Stage
import InteractingSLE.GFF.Markov

/-!
# Node 27.4: oddness across an exposed bank

* `iIndepFun_dirac`: coordinate projections are independent under a Dirac probability measure.
* `independentOver_of_comp`: a deterministic measurable family composed with `h` satisfies
  `IndependentOver P h (F ∘ h)`.
* `splitMean_oddAcross_on_eq_chart`: `N25_5BankComplete.splitMean_oddAcross` without the inclusion
  `G₁ ≤ G₂`; it needs `Recorded P G₁ f₁` and `Recorded P G₂ f₂` only.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical N25Bank

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib

/-! ### Conditional independence of deterministic functions of `h` (`IndependentOver`) -/

theorem iIndepFun_dirac {ι X : Type} [MeasurableSpace X] (y : ι → X) :
    iIndepFun (fun (i : ι) (z : ι → X) => z i) (Measure.dirac y) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S s hs
  by_cases hall : ∀ i ∈ S, y i ∈ s i
  · have hL : y ∈ ⋂ i ∈ S, (fun z : ι → X => z i) ⁻¹' s i := by
      simp only [mem_iInter, mem_preimage]; exact hall
    have hmeasL : MeasurableSet (⋂ i ∈ S, (fun z : ι → X => z i) ⁻¹' s i) :=
      Finset.measurableSet_biInter S fun i hi => (measurable_pi_apply i) (hs i hi)
    rw [Measure.dirac_apply' y hmeasL, Set.indicator_of_mem hL]
    symm
    refine Finset.prod_eq_one fun i hi => ?_
    rw [Measure.dirac_apply' y ((measurable_pi_apply i) (hs i hi))]
    exact Set.indicator_of_mem (hall i hi) (f := (1 : X → ℝ≥0∞))
  · push_neg at hall
    obtain ⟨i₀, hi₀S, hi₀⟩ := hall
    have hnotL : y ∉ ⋂ i ∈ S, (fun z : ι → X => z i) ⁻¹' s i := by
      simp only [mem_iInter, mem_preimage, not_forall]; exact ⟨i₀, hi₀S, hi₀⟩
    have hmeasL : MeasurableSet (⋂ i ∈ S, (fun z : ι → X => z i) ⁻¹' s i) :=
      Finset.measurableSet_biInter S fun i hi => (measurable_pi_apply i) (hs i hi)
    rw [Measure.dirac_apply' y hmeasL, Set.indicator_of_notMem hnotL]
    symm
    refine Finset.prod_eq_zero hi₀S ?_
    rw [Measure.dirac_apply' y ((measurable_pi_apply i₀) (hs i₀ hi₀S))]
    exact Set.indicator_of_notMem hi₀ (f := (1 : X → ℝ≥0∞))

theorem independentOver_of_comp {Ω Y ι X : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Y} (hh : Measurable h)
    {F : Y → ι → X} (hF : Measurable F) :
    IndependentOver P h (F ∘ h) := by
  refine ⟨fun y => Measure.dirac (F y), ?_, ae_of_all _ fun y => iIndepFun_dirac (F y)⟩
  refine ⟨hh.aemeasurable, (hF.comp hh).aemeasurable, (Measure.measurable_dirac.comp hF).aemeasurable,
    ae_of_all _ fun _ => Measure.dirac.isProbabilityMeasure, fun A B hA hB => ?_⟩
  have hind : ∀ ω : Ω, Measure.dirac (F (h ω)) B = ((F ∘ h) ⁻¹' B).indicator (fun _ => (1 : ℝ≥0∞)) ω :=
    fun ω => by
      rw [Measure.dirac_apply' _ hB]
      by_cases hmem : F (h ω) ∈ B <;> simp [hmem]
  simp_rw [hind]
  rw [lintegral_indicator ((hF.comp hh) hB), Measure.restrict_restrict ((hF.comp hh) hB),
    setLIntegral_one, Set.inter_comm]
  rfl

/-! ### Generalized exposed-bank `oddAcross` WITHOUT requiring `G₁ ≤ G₂` -/

/-- If `SplitMean` holds for `(G₁, A₁, M₁)` and `(G₂, A₂, M₂)` on the same field `h`, and
`f₁` (resp. `f₂`) is `G₁`-recorded (resp. `G₂`-recorded) and a.s. a `bankChart` for `A₁`
(resp. `A₂`), then almost surely on `{ω | f₁ ω = f₂ ω ∧ A₂ ω ≤ A₁ ω ∧ MapsTo (f₁ ω) (halfDisk r) (points (A₂ ω))}`,
`M₂ ω - M₁ ω` is `oddAcross u` along `f₁ ω` for all `u ∈ Ioo 0 r`.
Crucially, this requires NO `G₁ ≤ G₂` inclusion (allowing `G₁` to be a single-slit observation
and `G₂` to be the union `LocalMean` observation). -/
theorem splitMean_oddAcross_on_eq_chart {Ω : Type} (G₁ G₂ : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (P : Measure Ω) [hp : IsProbabilityMeasure P]
    (b : Background) (h M₁ M₂ : Ω → Fld b.U) (A₁ A₂ : Ω → Window)
    (f₁ f₂ : Ω → ℂ → ℂ) (r : ℝ) (hr : 0 < r)
    (hG₁ : G₁ ≤ mΩ) (hG₂ : G₂ ≤ mΩ)
    (hA₁_le : ∀ᵐ x ∂P, A₁ x ≤ b.U) (hA₂_le : ∀ᵐ x ∂P, A₂ x ≤ b.U)
    (hm₁ : letI := mΩ; SplitMean b P G₁ h A₁ M₁)
    (hm₂ : letI := mΩ; SplitMean b P G₂ h A₂ M₂)
    (hc₁ : letI := mΩ; Recorded P G₁ f₁) (hc₂ : letI := mΩ; Recorded P G₂ f₂)
    (hf₁ : ∀ᵐ x ∂P, BankChartHyp[points (A₁ x), r, f₁ x])
    (hf₂ : ∀ᵐ x ∂P, BankChartHyp[points (A₂ x), r, f₂ x]) :
    ∀ᵐ x ∂P, f₁ x = f₂ x → A₂ x ≤ A₁ x →
      MapsTo (f₁ x) (halfDisk r) (points (A₂ x)) →
      ∀ u ∈ Ioo 0 r, oddAcross u (hvalue (M₂ x - M₁ x) ∘ f₁ x) := by
  letI := mΩ
  have hs₁ : ∀ᵐ x ∂P, A₁ x ≤ A₁ x ∧ A₁ x ≤ b.U ∧ BankChartHyp[points (A₁ x), r, f₁ x] := by
    filter_upwards [hA₁_le, hf₁] with x h₁ h₂
    exact ⟨le_rfl, h₁, h₂⟩
  have hs₂ : ∀ᵐ x ∂P, A₂ x ≤ A₂ x ∧ A₂ x ≤ b.U ∧ BankChartHyp[points (A₂ x), r, f₂ x] := by
    filter_upwards [hA₂_le, hf₂] with x h₁ h₂
    exact ⟨le_rfl, h₁, h₂⟩
  obtain ⟨R₁, hR₁, hR₁eq, hM₁⟩ := N25_5BankRandomMoment.exists_pulled_residual hG₁ hm₁.2.2.2.2 hc₁ hs₁
  obtain ⟨R₂, hR₂, hR₂eq, hM₂⟩ := N25_5BankRandomMoment.exists_pulled_residual hG₂ hm₂.2.2.2.2 hc₂ hs₂
  let D (ω : Ω) := R₁ ω - R₂ ω
  have hD : AEMeasurable D P := N25_5BankMoments.aemeasurable_sub_field hR₁ hR₂
  have hMom : N25_5BankMoments.CollarMoment P D (4 * (2 * Real.pi)) :=
    N25_5BankMoments.collarMoment_sub hR₁ hR₂ (by positivity) hM₁ hM₂
  let g (ω : Ω) := hvalue (M₂ ω - M₁ ω) ∘ f₁ ω
  have hOdd := N25_5BankWeak.ae_oddAcross_of_collarMoment hr (by positivity : 0 ≤ 4 * (2 * Real.pi))
    hD hMom g
  filter_upwards [hA₁_le, hA₂_le, hf₁, hm₁.2.2.2.1, hm₂.2.2.2.1, hR₁eq, hR₂eq, hOdd] with
      ω hle₁ hle₂ hchart₁ hharm₁ hharm₂ hR₁ω hR₂ω hOddω heq hsub havoid
  obtain ⟨hh, hrep⟩ := N25_5BankRead.residual_difference_bank (h := h ω) hchart₁ hsub hle₁
    hharm₁ hharm₂ havoid
  have hDrep (ψ : Test (hCap r)) : D ω ψ = ∫ z, g ω z * ψ z := by
    change R₁ ω ψ - R₂ ω ψ = _
    rw [hR₁ω, hR₂ω, ← heq]
    exact hrep ψ
  obtain ⟨v, hv, hvEq, hvOdd⟩ := hOddω hh hDrep
  intro u hu
  have hsubD : halfDisk u ⊆ halfDisk r := fun z hz => ⟨hz.1, Metric.ball_subset_ball hu.2.le hz.2⟩
  exact ⟨v, hv.mono (Metric.ball_subset_ball hu.2.le), hvEq.mono hsubD,
    fun z hz => hvOdd z (Metric.ball_subset_ball hu.2.le hz)⟩

end IGBlueprint.Lib.N27_4
