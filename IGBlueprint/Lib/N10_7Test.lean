import IGBlueprint.Lib.N10_7OneBank
import IGBlueprint.Lib.N10_7Cap

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal Real

/-! The one-bank test for words with finitely many labels. The disk bounds are
replaced by a floor on the labels of the tested bank. -/

namespace IGBlueprint.Lib.N10_7

open IGBlueprint InteractingSLE LQGMetric

/-- The one-bank test with constants depending only on `k` and the labels. -/
theorem labelled_one_bank {k : ℝ} (hk : ordinary k) {V : Set ℝ} (hV : V.Finite) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
    ∀ w : Word, w.ready →
    (∀ z, 0 ≤ z → w.cum .left z ∈ V) → (∀ z, 0 ≤ z → w.cum .right z ∈ V) →
    ∀ (F : ℂ → ℂ) (U : Set ℂ) (t : Side) (h D : ℝ),
      DifferentiableOn ℂ F Sopen → InjOn F Sopen → MapsTo F Sopen Sopen →
      ContinuousOn F Sclosed → IsOpen U → U ⊆ Sopen →
      (∀ z ∈ closure U, z ∈ Sopen → z ∉ U → h + D ≤ (F z).re) →
      (∀ z ∈ closure U, z.im = bankCoord t.opp → h + D ≤ (F z).re) →
      (∃ B : ℝ, ∀ z ∈ closure U, B < |z.re| → h + D ≤ (F z).re) →
      (∀ x ∈ closure U, x.im = bankCoord t → (F x).re ≤ h + D / 2 →
        ∀ z ∈ Ico 0 (2 * Real.exp x.re), -2 < w.cum t z) →
      (chordal k w).real {γ | enters γ {z ∈ closure U | (F z).re ≤ h}}
        ≤ K * Real.exp (-c * D) := by
  obtain ⟨a, C, ha, hC, hdisk⟩ := labelled_disk hk hV
  obtain ⟨K, c, hK, hc, H⟩ := N10_7OneBank.one_bank C a hC ha
  refine ⟨K, c, hK, hc, fun w hw hL hR F U t h D hF hinj hmaps hcont hUo hU hroute hbank
    hfar hfloor => ?_⟩
  exact H k w hk hw F U t h D hF hinj hmaps hcont hUo hU hroute hbank hfar
    fun x hx him hlow ρ hρ => hdisk w hw hL hR t x him (hfloor x hx him hlow) ρ hρ

/-- The same test for visits above a level, obtained by reversing heights. -/
theorem labelled_one_bank_upper {k : ℝ} (hk : ordinary k) {V : Set ℝ} (hV : V.Finite) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
    ∀ w : Word, w.ready →
    (∀ z, 0 ≤ z → w.cum .left z ∈ V) → (∀ z, 0 ≤ z → w.cum .right z ∈ V) →
    ∀ (F : ℂ → ℂ) (U : Set ℂ) (t : Side) (h D : ℝ),
      DifferentiableOn ℂ F Sopen → InjOn F Sopen → MapsTo F Sopen Sopen →
      ContinuousOn F Sclosed → IsOpen U → U ⊆ Sopen →
      (∀ z ∈ closure U, z ∈ Sopen → z ∉ U → (F z).re ≤ h - D) →
      (∀ z ∈ closure U, z.im = bankCoord t.opp → (F z).re ≤ h - D) →
      (∃ B : ℝ, ∀ z ∈ closure U, B < |z.re| → (F z).re ≤ h - D) →
      (∀ x ∈ closure U, x.im = bankCoord t → h - D / 2 ≤ (F x).re →
        ∀ z ∈ Ico 0 (2 * Real.exp x.re), -2 < w.cum t z) →
      (chordal k w).real {γ | enters γ {z ∈ closure U | h ≤ (F z).re}}
        ≤ K * Real.exp (-c * D) := by
  obtain ⟨K, c, hK, hc, H⟩ := labelled_one_bank hk hV
  refine ⟨K, c, hK, hc, fun w hw hL hR F U t h D hF hinj hmaps hcont hUo hU hroute hbank
    ⟨B, hfar⟩ hfloor => ?_⟩
  set G : ℂ → ℂ := fun z => (π : ℂ) * Complex.I - F z with hG
  have hre : ∀ z, (G z).re = -(F z).re := fun z => by simp [hG]
  have him : ∀ z, (G z).im = π - (F z).im := fun z => by simp [hG]
  have hGmaps : MapsTo G Sopen Sopen := fun z hz => by
    have := hmaps hz
    exact ⟨by rw [him]; linarith [this.2], by rw [him]; linarith [this.1]⟩
  have key := H w hw hL hR G U t (-h) D (hF.const_sub _)
    (fun x hx y hy e => hinj hx hy (sub_right_injective e)) hGmaps
    (continuousOn_const.sub hcont) hUo hU
    (fun z hz h1 h2 => by rw [hre]; linarith [hroute z hz h1 h2])
    (fun z hz h1 => by rw [hre]; linarith [hbank z hz h1])
    ⟨B, fun z hz h1 => by rw [hre]; linarith [hfar z hz h1]⟩
    (fun x hx h1 h2 => hfloor x hx h1 (by rw [hre] at h2; linarith))
  have hset : {z ∈ closure U | (G z).re ≤ -h} = {z ∈ closure U | h ≤ (F z).re} := by
    ext z
    simp only [mem_setOf_eq, hre, neg_le_neg_iff]
  rwa [hset] at key

end IGBlueprint.Lib.N10_7
