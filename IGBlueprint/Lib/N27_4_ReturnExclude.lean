import IGBlueprint.Lib.N27_4_ReturnMiss

/-! The curve does not come back to the point read from its past (Node 27.4, card 91). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N4_6 IGBlueprint.Lib.N2_3KK

theorem ae_return_exclude {k m : ℝ} (hk : flowing k) (hm : -2 < m) (s : Side)
    {Ω : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {VL : Fin (Word.one s 0 m).left.length → ℝ≥0 → Ω → ℝ}
    {VR : Fin (Word.one s 0 m).right.length → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    {h : Ω → HField}
    (hC : IsOptionalHullCoupling k (Word.one s 0 m).xL (Word.one s 0 m).xR (Word.one s 0 m).ρL
      (Word.one s 0 m).ρR P 𝓕 W VL VR B ζ h)
    (hX : IsMeasurableKilledDriving W VL VR ζ) {sq : ℝ≥0} (hsq : 0 < sq)
    {Ξ : Type} [MeasurableSpace Ξ] [StandardBorelSpace Ξ]
    {R : Measure (Ω × Ξ)} [IsProbabilityMeasure R] (hf : R.map Prod.fst = P)
    {E : Set (Ω × Ξ)} (hE : MeasurableSet E)
    {z : Ω × Ξ → ℝ} (hz : Measurable z)
    (hc : ∀ a ∈ E, ∀ b ∈ E,
      (stageOfC (Word.one s 0 m) W VL VR ζ a.1).segment sq =
      (stageOfC (Word.one s 0 m) W VL VR ζ b.1).segment sq → z a = z b) :
    ∀ᵐ a ∂R, a ∈ E →
      let Q := stageOfC (Word.one s 0 m) W VL VR ζ a.1
      Function.Injective Q.η → ∀ tv : ℝ≥0, sq < tv → Q.η tv ≠ (z a : ℂ) := by
  have hmiss := ae_return_miss hk hm s hC hX hsq hf hE hz hc
  have hlegal : (Word.one s 0 m).legal := N23_1.legal_one_of_side (mem_insert _ _) hm
  have h1 := (ae_real_hit_of_return hk.1 hlegal hC hX hsq).and (ae_goodSample hk.1 hlegal hC)
  rw [← hf] at h1
  have h2 := ae_of_ae_map measurable_fst.aemeasurable h1
  filter_upwards [hmiss, h2] with a hm' h3 haE
  obtain ⟨hhit, hgood⟩ := h3
  intro Q hinj tv htv heq
  have hout : (z a : ℂ) ∉ Q.track sq := by
    rintro ⟨t, ht, he⟩
    have h4 : t = tv := hinj (he.trans heq.symm)
    exact absurd (h4 ▸ ht.2) (not_le.2 htv)
  obtain ⟨x, hx0, hzx, hmem⟩ := hhit hinj tv htv (z a) heq
  have hx : x = boundaryRead (Q.track sq) (Q.W sq) (z a) :=
    eq_boundaryRead hgood.1 hgood.2.1 hgood.2.2.1 hgood.2.2.2.1 hsq hout hzx
  have h5 := hm' haE
  change boundaryRead (Q.track sq) (Q.W sq) (z a) ≠ 0 →
    realPt (boundaryRead (Q.track sq) (Q.W sq) (z a)) ∉ (Q.liftedFuture sq).trace at h5
  rw [← hx] at h5
  exact h5 hx0 hmem

end IGBlueprint.Lib.N27_4
