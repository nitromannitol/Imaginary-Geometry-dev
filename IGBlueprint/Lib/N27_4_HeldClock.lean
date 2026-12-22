import IGBlueprint.Lib.N27_4_ChartCompare
import IGBlueprint.Lib.N27_4_ReadByCut
import IGBlueprint.Lib.N27_4_ReturnGap
import IGBlueprint.Lib.N27_4_StageExclude

/-! No contact at a clock determined by the trimmed prefix (Node 27.4, card 104). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem ae_held_clock {k m : ℝ} (hk : flowing k) (hm : -2 < m) (side : Side)
    {c : Curve} {p : Pocket} (hp : p.ofChord c) (h0 : p.first = 0) (h1 : p.last = 1)
    (hc : halfChord c) (hs : c.Simple) {Ξ : Type} [MeasurableSpace Ξ] [StandardBorelSpace Ξ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {Q B : Ξ → Stage}
    (hq : HasLawOn ν Q (stageLaw k (Word.one side 0 m)))
    (hcont : ∀ᵐ x ∂ν, Continuous (Q x).η) (hb : Measurable B)
    {G : Set Ξ} (hG : MeasurableSet G) (hbr : ∀ᵐ x ∂ν, x ∈ G → ReturnBranch p (B x) (Q x))
    (s : ℝ≥0) {T : Ξ → ℝ} (ht : Measurable T)
    (hdet : ∀ x ∈ G, ∀ y ∈ G, (B x).track s = (B y).track s → T x = T y) :
    ∀ᵐ x ∂ν, x ∈ G → T x ∈ Ioo (0 : ℝ) 1 → c.run (T x) ∈ (B x).path.trace →
      value (c.run (T x)) ∈ (B x).track s := by
  haveI := PathMeasurable.sph_borel
  have hg := isReadChart_of_pocket hp h0 h1 hc
  obtain ⟨L, hLm, hL⟩ := measurable_bank_reader hg
  have h1' : ∀ᵐ x ∂ν, (x ∈ G → ReturnBranch p (B x) (Q x)) ∧ Q x = hq.1.mk Q x :=
    hbr.and hq.1.ae_eq_mk
  obtain ⟨Z, hZs, hZm, hZ0⟩ := exists_measurable_superset_of_null (ae_iff.1 h1')
  have hG' : MeasurableSet (G ∩ Zᶜ) := hG.inter hZm.compl
  have hgood : ∀ x ∈ G ∩ Zᶜ, ReturnBranch p (B x) (Q x) ∧ Q x = hq.1.mk Q x := fun x hx => by
    have h2 : (x ∈ G → ReturnBranch p (B x) (Q x)) ∧ Q x = hq.1.mk Q x :=
      by_contra fun h => hx.2 (hZs h)
    exact ⟨h2.1 hx.1, h2.2⟩
  have hz : Measurable fun x => L (c.run (T x)) :=
    hLm.comp ((N17_2Window.continuous_run c).measurable.comp ht)
  have hmain : ∀ r : {r : ℚ // 0 < r}, ∀ᵐ x ∂ν,
      x ∈ {x | x ∈ G ∩ Zᶜ ∧ ∃ t ≤ ((r.1 : ℚ) : ℝ).toNNReal,
        (B x).η s = chartRead p.chart (hq.1.mk Q x) t} →
      Function.Injective (Q x).η → ∀ tv : ℝ≥0, ((r.1 : ℚ) : ℝ).toNNReal < tv →
        (Q x).η tv ≠ ((L (c.run (T x)) : ℝ) : ℂ) := by
    intro r
    have hr0 : (0 : ℝ) < ((r.1 : ℚ) : ℝ) := by exact_mod_cast r.2
    refine stage_exclude hk hm side (Real.toNNReal_pos.2 hr0) hq hcont
      (measurable_read_by_cut hG' hq.1.measurable_mk (fun x hx => ?_) hg
        ((PathMeasurable.measurable_eta_at s).comp hb) _) hz ?_
    · rw [← (hgood x hx).2]
      exact ⟨(hgood x hx).1.generated, (hgood x hx).1.life⟩
    · rintro x ⟨hx, t, htq, hte⟩ y ⟨hy, t', htq', hte'⟩ hxy
      have cx := (hgood x hx).1
      have cy := (hgood y hy).1
      rw [← (hgood x hx).2] at hte
      rw [← (hgood y hy).2] at hte'
      obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := cx.physical
      obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := cy.physical
      have h3 := (cut_eq_of_segment_eq hg a1 a2 a3 a4 a5 a6 a7 b1 b2 b3 b4 b5 b6 b7
        cx.generated cx.driver cx.start cx.life cy.generated cy.driver cy.start cy.life
        cx.inj cy.inj cx.inside cy.inside cx.read cy.read hxy htq htq' hte hte').2.2.1
      show L (c.run (T x)) = L (c.run (T y))
      rw [hdet x hx.1 y hy.1 h3]
  filter_upwards [ae_all_iff.2 hmain, measure_eq_zero_iff_ae_notMem.1 hZ0] with x h2 h3 hx hT hh
  by_contra hout
  have hxG : x ∈ G ∩ Zᶜ := ⟨hx, h3⟩
  have cx := (hgood x hxG).1
  obtain ⟨r, hr, ⟨t, ht1, ht2⟩, tv, htv, w, hw1, hw2⟩ :=
    return_gap hp h0 h1 hc hs cx hT hh hout
  have hw3 : L (c.run (T x)) = w := by
    rw [← hw2]
    exact hL w
  refine h2 ⟨r, hr⟩ ⟨hxG, t, ht1, ?_⟩ cx.inj tv htv ?_
  · rw [← (hgood x hxG).2]
    exact ht2
  · rw [hw1, hw3]

end IGBlueprint.Lib.N27_4
