import IGBlueprint.Lib.N27_4_ReturnExclude
import IGBlueprint.Lib.N27_4_CoupleTrace
import IGBlueprint.Lib.N27_4_ReturnData
import IGBlueprint.Lib.N21_2AeDescendPred
import IGBlueprint.Lib.N4_6Kernel
import IGBlueprint.Lib.N23_1Chordal
import IGBlueprint.Lib.N2_5Stage

/-! The boundary point selected from the past is not hit later, for any random stage with the law of a
coupled one (Node 27.4, card 100). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N4_6 IGBlueprint.Lib.N2_3KK

theorem segment_congr_eta {a b : Stage} (h : a.η = b.η) (t : ℝ≥0) : a.segment t = b.segment t := by
  unfold Stage.segment
  rw [h]

theorem coupled_exclude {k m : ℝ} (hk : flowing k) (hm : -2 < m) (s : Side)
    {Ω : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {VL : Fin (Word.one s 0 m).left.length → ℝ≥0 → Ω → ℝ}
    {VR : Fin (Word.one s 0 m).right.length → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    {h : Ω → HField}
    (hC : IsOptionalHullCoupling k (Word.one s 0 m).xL (Word.one s 0 m).xR (Word.one s 0 m).ρL
      (Word.one s 0 m).ρR P 𝓕 W VL VR B ζ h)
    (hX : IsMeasurableKilledDriving W VL VR ζ) {sq : ℝ≥0} (hsq : 0 < sq)
    (hU : P.map (stageOfC (Word.one s 0 m) W VL VR ζ) = stageLaw k (Word.one s 0 m))
    {Ξ : Type} [MeasurableSpace Ξ] [StandardBorelSpace Ξ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {Q : Ξ → Stage}
    (hq : HasLawOn ν Q (stageLaw k (Word.one s 0 m)))
    (hcont : ∀ᵐ x ∂ν, Continuous (Q x).η) {E : Set Ξ} (he : MeasurableSet E)
    {z : Ξ → ℝ} (hz : Measurable z) (hc : ∀ a ∈ E, ∀ b ∈ E,
      (Q a).segment sq = (Q b).segment sq → z a = z b) :
    ∀ᵐ a ∂ν, a ∈ E → Function.Injective (Q a).η →
      ∀ tv : ℝ≥0, sq < tv → (Q a).η tv ≠ (z a : ℂ) := by
  have hw : (Word.one s 0 m).legal := N23_1.legal_one_of_side (mem_insert _ _) hm
  have hQe : Q =ᵐ[ν] hq.1.mk Q := hq.1.ae_eq_mk
  have hlaw : P.map (stageOfC (Word.one s 0 m) W VL VR ζ) = ν.map (hq.1.mk Q) :=
    hU.trans (hq.2.symm.trans (Measure.map_congr hQe))
  have hcU : ∀ᵐ ω ∂P, Continuous (stageOfC (Word.one s 0 m) W VL VR ζ ω).η :=
    (ae_goodSample hk.1 hw hC).mono fun ω h => N2_5.continuous_eta_of_generated h.1
  have hcQ : ∀ᵐ x ∂ν, Continuous (hq.1.mk Q x).η := by
    filter_upwards [hQe, hcont] with x h1 h2
    rw [← h1]
    exact h2
  obtain ⟨R, hR, hR1, hR2, hRe⟩ := couple_continuous_traces (N4_6.measurable_stageOfC hC)
    hq.1.measurable_mk hlaw hcU hcQ
  have hRQ : ∀ᵐ a ∂R, (stageOfC (Word.one s 0 m) W VL VR ζ a.1).η = (Q a.2).η := by
    have h1 : ∀ᵐ a ∂R, Q a.2 = hq.1.mk Q a.2 :=
      ae_of_ae_map (p := fun x => Q x = hq.1.mk Q x) measurable_snd.aemeasurable
        (by rw [hR2]; exact hQe)
    filter_upwards [hRe, h1] with a h2 h3
    rw [h3]
    exact h2
  -- a measurable exceptional set
  obtain ⟨N, hNs, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hRQ)
  have hE' : MeasurableSet (Nᶜ ∩ Prod.snd ⁻¹' E) := hNm.compl.inter (measurable_snd he)
  have hEq : ∀ a ∈ Nᶜ ∩ Prod.snd ⁻¹' E,
      (stageOfC (Word.one s 0 m) W VL VR ζ a.1).η = (Q a.2).η :=
    fun a ha => by_contra fun h => ha.1 (hNs h)
  have h91 := ae_return_exclude hk hm s hC hX hsq hR1 hE' (z := fun a => z a.2)
    (hz.comp measurable_snd) (fun a ha b hb hab => hc a.2 ha.2 b.2 hb.2
      ((segment_congr_eta (hEq a ha) sq).symm.trans (hab.trans (segment_congr_eta (hEq b hb) sq))))
  have hp : ∀ᵐ a ∂R, a.2 ∈ E → Function.Injective (Q a.2).η →
      ∀ tv : ℝ≥0, sq < tv → (Q a.2).η tv ≠ (z a.2 : ℂ) := by
    filter_upwards [h91, measure_eq_zero_iff_ae_notMem.1 hN0] with a h1 h2 hx hinj tv htv
    have haE : a ∈ Nᶜ ∩ Prod.snd ⁻¹' E := ⟨h2, hx⟩
    have h3 := hEq a haE
    rw [← h3] at hinj ⊢
    exact h1 haE hinj tv htv
  haveI : Nonempty (Ω × Ξ) := nonempty_of_isProbabilityMeasure R
  have h4 := N21_2.ae_map_pred_standard (P := R) measurable_snd
    (p := fun x => x ∈ E → Function.Injective (Q x).η →
      ∀ tv : ℝ≥0, sq < tv → (Q x).η tv ≠ (z x : ℂ)) hp
  rw [hR2] at h4
  exact h4

end IGBlueprint.Lib.N27_4
