import IGBlueprint.Lib.N27_1RefGen
import IGBlueprint.Lib.N25_2GffLaw

/-! Node 27.1 (board draft, igc-c2): **Part B, the reference law on fields.**

better/27.1 step 6 under the half-plane field law `gffLaw hWin m` (for the boundary caps, `m` is
the constant bank mean):

* `nearFld D`: the σ-algebra on fields of the pairings with tests vanishing off `D`.
* `nearSigma_eq_nearFld`: subtracting the mean pairings does not change it, so for the canonical
  process `T φ - ∫ m φ` of `gffLaw hWin m` it is `RefGen.nearSigma`.
* **`ae_tsum_eq_top_gffLaw`**: success probabilities on fields that are measurable for the field
  near the late sets `D n`, with means at least `c > 0` under `gffLaw hWin m`, have divergent sum
  a.s. for every law `μ ≪ gffLaw hWin m`.
* **`ae_tsum_of_collar_gffLaw`**: the same pulled back along a collar map `col : Ω → Fld hWin`
  whose law on `E` is `≪ gffLaw hWin m` (step 4), for probabilities that agree with `p n ∘ col`
  on `E` (step 5). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N27_1

open IGBlueprint

namespace RefLaw

open LQGMetric RefGen

/-- the σ-algebra on fields of the field near `D`: pairings with tests vanishing off `D` -/
def nearFld (D : Set ℂ) : MeasurableSpace (Fld hWin) :=
  ⨆ (ψ : TestOn hWin) (_ : ∀ x, x ∉ D → ψ x = 0),
    MeasurableSpace.comap (fun T : Fld hWin => T ψ) inferInstance

theorem nearFld_le (D : Set ℂ) : nearFld D ≤ (inferInstance : MeasurableSpace (Fld hWin)) :=
  iSup₂_le fun ψ _ => (measurable_distOn_apply ψ).comap_le

/-- **Subtracting mean pairings does not change the field near `D`.** -/
theorem nearSigma_eq_nearFld {X : TestOn hWin → Fld hWin → ℝ} {c : TestOn hWin → ℝ}
    (hXc : ∀ φ T, X φ T = T φ - c φ) (D : Set ℂ) : nearSigma X D = nearFld D := by
  apply le_antisymm
  · refine iSup₂_le fun ψ hψ => ?_
    rintro _ ⟨A, hA, rfl⟩
    have hA' : MeasurableSet[MeasurableSpace.comap (fun T : Fld hWin => T ψ) inferInstance]
        (X ψ ⁻¹' A) := by
      refine ⟨(fun r : ℝ => r - c ψ) ⁻¹' A, (measurable_id.sub_const (c ψ)) hA, ?_⟩
      ext T
      simp only [mem_preimage, hXc]
    exact le_iSup₂_of_le (f := fun (ψ : TestOn hWin) (_ : ∀ x, x ∉ D → ψ x = 0) =>
      MeasurableSpace.comap (fun T : Fld hWin => T ψ) inferInstance) ψ hψ le_rfl _ hA'
  · refine iSup₂_le fun ψ hψ => ?_
    rintro _ ⟨A, hA, rfl⟩
    have hA' : MeasurableSet[MeasurableSpace.comap (X ψ) inferInstance]
        ((fun T : Fld hWin => T ψ) ⁻¹' A) := by
      refine ⟨(fun r : ℝ => r + c ψ) ⁻¹' A, (measurable_id.add_const (c ψ)) hA, ?_⟩
      ext T
      simp only [mem_preimage, hXc, id, sub_add_cancel]
    exact le_iSup₂_of_le (f := fun (ψ : TestOn hWin) (_ : ∀ x, x ∉ D → ψ x = 0) =>
      MeasurableSpace.comap (X ψ) inferInstance) ψ hψ le_rfl _ hA'

/-- **The reference divergence under the half-plane field law.** -/
theorem ae_tsum_eq_top_gffLaw {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points hWin))
    {D : ℕ → Set ℂ} (hDa : Antitone D) (hD : ∀ δ > 0, ∃ n, ∀ z ∈ D n, z.im < δ)
    {p : ℕ → Fld hWin → ℝ≥0∞} (hpm : ∀ n, Measurable[nearFld (D n)] (p n))
    (hp1 : ∀ n T, p n T ≤ 1) {c : ℝ≥0∞} (hc0 : c ≠ 0)
    (hc : ∀ n, c ≤ ∫⁻ T, p n T ∂gffLaw hWin m)
    {μ : Measure (Fld hWin)} (hac : μ ≪ gffLaw hWin m) :
    ∀ᵐ T ∂μ, ∑' n, p n T = ∞ := by
  obtain ⟨hP, -, hX⟩ := N25_2.gff_gffLaw RefTail.hWin_adm hm
  haveI := hP
  exact ae_tsum_eq_top_ref hX hDa hD
    (fun n => (hpm n).mono
      (nearSigma_eq_nearFld (c := fun φ => ∫ z, m z * φ z) (fun φ T => rfl) (D n)).ge le_rfl)
    hp1 hc0 hc hac

/-- **The divergence pulled back along a collar map** (steps 4 and 5 as premises). -/
theorem ae_tsum_of_collar_gffLaw {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {E : Set Ω}
    (hE : MeasurableSet E) {col : Ω → Fld hWin} (hcol : Measurable col)
    {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points hWin))
    (hac : (P.restrict E).map col ≪ gffLaw hWin m)
    {D : ℕ → Set ℂ} (hDa : Antitone D) (hD : ∀ δ > 0, ∃ n, ∀ z ∈ D n, z.im < δ)
    {p : ℕ → Fld hWin → ℝ≥0∞} (hpm : ∀ n, Measurable[nearFld (D n)] (p n))
    (hp1 : ∀ n T, p n T ≤ 1) {c : ℝ≥0∞} (hc0 : c ≠ 0)
    (hc : ∀ n, c ≤ ∫⁻ T, p n T ∂gffLaw hWin m)
    {q : ℕ → Ω → ℝ≥0∞} (hq : ∀ n, ∀ᵐ x ∂P, x ∈ E → q n x = p n (col x)) :
    ∀ᵐ x ∂P, x ∈ E → ∑' n, q n x = ∞ := by
  have hY := ae_tsum_eq_top_gffLaw hm hDa hD hpm hp1 hc0 hc hac
  have hS : MeasurableSet {T : Fld hWin | ∑' n, p n T = ∞} :=
    (Measurable.ennreal_tsum fun n => (hpm n).mono (nearFld_le (D n)) le_rfl)
      (measurableSet_singleton ∞)
  have hX : ∀ᵐ x ∂P.restrict E, ∑' n, p n (col x) = ∞ := (ae_map_iff hcol.aemeasurable hS).1 hY
  have hX' : ∀ᵐ x ∂P, x ∈ E → ∑' n, p n (col x) = ∞ := (ae_restrict_iff' hE).1 hX
  have hq' : ∀ᵐ x ∂P, ∀ n, x ∈ E → q n x = p n (col x) := ae_all_iff.2 hq
  filter_upwards [hX', hq'] with x hx hqx hxE
  rw [tsum_congr fun n => hqx n hxE]
  exact hx hxE

end RefLaw

end IGBlueprint.Lib.N27_1
