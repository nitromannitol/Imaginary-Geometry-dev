import MoT.S16RA
import MoT.S16RB

/-!
# Join of Section 16: 16.1 and 16.2 for a cone in any embedding (`anc_16_text_kernel`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT.Anc
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk16

/-- A fact which holds for almost every sample and does not depend on the chart holds for a cone in any embedding. No measurability is asked. -/
theorem transfer {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure (Dec ⊤ 1)} {x : Ω → Dec ⊤ 1}
    {κ : Kernel Ω (Dec ⊤ 1)} [IsMarkovKernel κ] (hκ : P.bind κ = μ) (hx : ∀ᵐ ω ∂P, ∀ᵐ q ∂κ ω, ∃ a : ℂ, a ≠ 0 ∧ q = mulDec γ a (x ω))
    {G : Set (Dec ⊤ 1)} (hG : ∀ᵐ q ∂μ, q ∈ G) (hi : ∀ q ∈ G, ∀ a : ℂ, a ≠ 0 → mulDec γ a q ∈ G) : ∀ᵐ ω ∂P, x ω ∈ G := by
  rw [← hκ] at hG
  filter_upwards [Measure.ae_ae_of_ae_bind κ.aemeasurable hG, hx] with ω h1 h2
  obtain ⟨q, h3, a, ha, rfl⟩ := (h1.and h2).exists
  have h4 := hi _ h3 a⁻¹ (inv_ne_zero ha)
  rwa [mulDec_mul γ ha (inv_ne_zero ha) (conf_mul_plane ha) (conf_mul_plane (inv_ne_zero ha)), mul_inv_cancel₀ ha, mulDec_one] at h4

/-- A random variable which does not depend on the chart has the same law for a cone in any embedding. -/
theorem transfer_law {γ : ℝ} {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} {μ : Measure (Dec ⊤ 1)}
    {x : Ω → Dec ⊤ 1} {κ : Kernel Ω (Dec ⊤ 1)} [IsMarkovKernel κ] (hκ : P.bind κ = μ)
    (hx : ∀ᵐ ω ∂P, ∀ᵐ q ∂κ ω, ∃ a : ℂ, a ≠ 0 ∧ q = mulDec γ a (x ω)) {G : Set (Dec ⊤ 1)} (hG : ∀ᵐ q ∂μ, q ∈ G)
    (hi : ∀ q ∈ G, ∀ a : ℂ, a ≠ 0 → mulDec γ a q ∈ G) {F : Dec ⊤ 1 → X} (hF : AEMeasurable F μ)
    (hFi : ∀ q ∈ G, ∀ a : ℂ, a ≠ 0 → F (mulDec γ a q) = F q) : HasLawOn P (fun ω => F (x ω)) (μ.map F) := by
  subst hκ
  have hF' : ∀ᵐ q ∂P.bind κ, F q = hF.mk F q := hF.ae_eq_mk
  -- off one null set the kernel sees the value of `F` at `x ω`
  have key : ∀ᵐ ω ∂P, ∀ᵐ q ∂κ ω, hF.mk F q = F (x ω) := by
    filter_upwards [Measure.ae_ae_of_ae_bind κ.aemeasurable hF', hx, transfer rfl hx hG hi] with ω h1 h2 h3
    filter_upwards [h1, h2] with q h4 h5
    obtain ⟨a, ha, rfl⟩ := h5
    rw [← h4, hFi _ h3 a ha]
  have val : ∀ᵐ ω ∂P, ∀ A : Set X, MeasurableSet A → κ ω (hF.mk F ⁻¹' A) = A.indicator 1 (F (x ω)) := by
    filter_upwards [key] with ω h A hA
    have h1 : (hF.mk F ⁻¹' A : Set _) =ᵐ[κ ω] {_q | F (x ω) ∈ A} := by
      filter_upwards [h] with q hq
      exact propext (by show hF.mk F q ∈ A ↔ _; rw [hq])
    rw [measure_congr h1]
    by_cases h2 : F (x ω) ∈ A <;> simp [h2]
  have hm : AEMeasurable (fun ω => F (x ω)) P := by
    obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 val)
    have hv : ∀ ω ∉ N, ∀ A : Set X, MeasurableSet A → κ ω (hF.mk F ⁻¹' A) = A.indicator 1 (F (x ω)) := fun ω h => by
      by_contra h'; exact h (hN h')
    by_cases hne : Nonempty Ω
    · obtain ⟨ω₀⟩ := hne
      refine ⟨fun ω => if ω ∈ N then F (x ω₀) else F (x ω), ?_, ?_⟩
      · intro A hA
        have e : (fun ω => if ω ∈ N then F (x ω₀) else F (x ω)) ⁻¹' A =
            (N ∩ {_ω | F (x ω₀) ∈ A}) ∪ (Nᶜ ∩ {ω | κ ω (hF.mk F ⁻¹' A) = 1}) := by
          ext ω
          by_cases h : ω ∈ N
          · simp [h]
          · have h1 := hv ω h A hA
            by_cases h2 : F (x ω) ∈ A <;> simp [h, h1, h2]
        rw [e]
        exact (hNm.inter (MeasurableSet.const _)).union (hNm.compl.inter
          ((κ.measurable_coe (hF.measurable_mk hA)) (measurableSet_singleton 1)))
      · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with ω h
        simp [h]
    · have : IsEmpty Ω := not_nonempty_iff.1 hne
      exact measurable_of_empty _ |>.aemeasurable
  refine ⟨hm, ?_⟩
  ext A hA
  rw [Measure.map_apply_of_aemeasurable hm hA, Measure.map_congr hF.ae_eq_mk, Measure.map_apply hF.measurable_mk hA,
    Measure.bind_apply (hF.measurable_mk hA) κ.aemeasurable, lintegral_congr_ae (val.mono fun ω h => h A hA)]
  have h1 : (fun ω => A.indicator (1 : X → ℝ≥0∞) (F (x ω))) = ((fun ω => F (x ω)) ⁻¹' A).indicator 1 := rfl
  rw [h1, lintegral_indicator_one₀ (hm.nullMeasurable hA)]

/-- **`anc_16_text_kernel`**, from 16.1 for the sample (`hS`, proved in `Sk16J`), 16.C1, 16.C4, 16.Ra, 16.Rb. -/
theorem kernel_of (γ W : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) (hS : ∀ᵐ q ∂coneSlit γ W, SlitGood γ q)
    (hO : ∀ᵐ q ∂coneSlit γ W, S13C0.OnceDense (q.2 0)) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (h : Ω → PlaneField) (c : Ω → Fin 1 → Curve)
    (hh : HasLawOn P (fun ω => DSphere.mk γ (h ω, (Fin.elim0 : Fin 0 → Curve))) (cone γ W))
    (hc : HasLawOn P (fun ω => (h ω, c ω)) ((P.map h).prod (oneCurve (wpTrace (γ ^ 2) (W - 2) 0)))) :
    let F := fun q : Dec ⊤ 1 => (DSphere.mk γ q, coneCut γ q)
    HasLawOn P (fun ω => F (h ω, c ω)) ((coneSlit γ W).map F) ∧
    ∀ᵐ ω ∂P, (∃ d, IsSlitCut γ (h ω, c ω) d) ∧ ∀ d, IsSlitCut γ (h ω, c ω) d → SlitMatches γ (c ω 0) d := by
  obtain ⟨κ, h0, h1, h2⟩ := MoT.S16RA.any_embedding hγ hW hh hc
  refine ⟨transfer_law h1 h2 (G := {q | S13C0.OnceDense (q.2 0)}) hO (fun q hq a ha => ((MoT.S16RB.slit_chart ha).2 hq).1)
    ((DSphere.measurable_mk γ 1).aemeasurable.prodMk (n16_C1 hγ hW).1) (fun q hq a ha => Prod.ext ?_ ((MoT.S16RB.slit_chart ha).2 hq).2),
    transfer h1 h2 (G := {q | SlitGood γ q}) hS fun q hq a ha => (MoT.S16RB.slit_chart ha).1 hq⟩
  exact ((DSphere.mk_eq_iff γ _ _).2 ⟨a, ha, rfl⟩).symm

end MoT.Sk16
