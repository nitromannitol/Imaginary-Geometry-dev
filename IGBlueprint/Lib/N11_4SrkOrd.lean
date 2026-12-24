import IGBlueprint.Lib.N11_4ShmTop
import IGBlueprint.Lib.N11_4Shj

/-! # Node 11.4, `ProgStep`: a walk meets the flank in order

`InOrder t φ c`: the walk `c` comes to the points `fp t φ r` of the flank with increasing `r`. `ae_order`: so do almost all walks. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Srk
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Fin (realPt_mem map_facts)
open IGBlueprint.Lib.N12_2Fin (bp)
open IGBlueprint.Lib.N11_4Sch (fp)
open IGBlueprint.Lib.N11_4Sgl (ae_nice)
open IGBlueprint.Lib.N11_4Strokes (upLaw)

local notation "I" => unitInterval

variable {k : ℝ} {t : Side} {w : Wall} {φ : SphereMap} {c : Curve}

/-- The walk meets the flank in order. -/
def InOrder (t : Side) (φ : SphereMap) (c : Curve) : Prop := ∀ s ∈ I, ∀ u ∈ I, ∀ r r' : ℝ, 0 ≤ r → 0 ≤ r' → c.run s = fp t φ r → c.run u = fp t φ r' → s ≤ u → r ≤ r'

theorem order_of (hs : c.Simple) (hc : halfChord c) (cφ : ContinuousOn φ (closure half)) (iφ : InjOn φ (closure half)) (hm : (c.map φ).Simple) :
    InOrder t φ (c.map φ) := by
  intro s hsI u hu r r' h0 h0' e e' hle
  by_contra hlt
  have hlt : r' < r := not_le.1 hlt
  have sub : c.trace ⊆ closure half := hc.2.2
  obtain ⟨κ, hκ, hrun⟩ := N62_7Fin.map_clock hs (F := φ) (cφ.mono sub)
  have back : ∀ s ∈ I, ∀ r : ℝ, (c.map φ).run s = fp t φ r → ∃ v ∈ I, c.run v = realPt (t.sign * r) ∧ κ v = s := fun s hsI r e => by
    have h1 : fp t φ r ∈ (c.map φ).trace := e ▸ ⟨s, hsI, rfl⟩
    rw [(map_facts sub cφ).2.2] at h1
    obtain ⟨_, ⟨v, hv, rfl⟩, h2⟩ := h1
    have h3 : c.run v = realPt (t.sign * r) := iφ (sub ⟨v, hv, rfl⟩) (realPt_mem _) h2
    exact ⟨v, hv, h3, hm (hκ.maps hv) hsI ((hrun v hv).trans (h2.trans e.symm))⟩
  obtain ⟨v, hv, a1, a2⟩ := back s hsI r e
  obtain ⟨v', hv', b1, b2⟩ := back u hu r' e'
  have h4 : v' < v := by
    refine N4_5D.times_lt hs hc.1 hc.2.1 (N6_6Rec.rec_of_simple hs hc.1 hc.2.1 hc.2.2) hv' hv b1 a1 ?_ ?_
    · rw [N10_7Fin.abs_sgn, N10_7Fin.abs_sgn, abs_of_nonneg h0, abs_of_nonneg h0']; exact hlt
    · rw [show t.sign * r' * (t.sign * r) = (t.sign * t.sign) * (r' * r) by ring, N7_3Fin.sign_sq, one_mul]
      exact mul_nonneg h0' h0
  have h5 := hκ.mono hv' hv h4.le
  rw [a2, b2] at h5
  have h6 : v = v' := by
    have h7 : (c.map φ).run (κ v) = (c.map φ).run (κ v') := by rw [a2, b2, le_antisymm hle h5]
    rw [hrun v hv, hrun v' hv'] at h7
    exact hs hv hv' (iφ (sub ⟨v, hv, rfl⟩) (sub ⟨v', hv', rfl⟩) h7)
  exact h4.ne h6.symm

/-- **Almost every walk meets the flank in order.** -/
theorem ae_order (hk : ordinary k) (hw : w.valid) (cφ : ContinuousOn φ (closure half)) (iφ : InjOn φ (closure half)) :
    ∀ᵐ c ∂(upLaw k t w).map (fun c => c.map φ), c.Simple → InOrder t φ c := by
  have : IsProbabilityMeasure ((passWord k t w).field k) := N7_1F.isProb_word k _
  have hmeas := (N8_1Fin.dbl_of (N7_3Fin.base k hk t w hw)).meas
  have ma : AEMeasurable (fun h => (upPass k t w h).arc) ((passWord k t w).field k) := hmeas.fst
  have hup : upLaw k t w = ((passWord k t w).field k).map (fun h => (upPass k t w h).arc) := by
    unfold upLaw directWalkLaw
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hmeas]
    rfl
  have hsub : ∀ᵐ c ∂upLaw k t w, c.trace ⊆ closure half := by
    rw [hup]
    refine N11_4Strokes.ae_map_any ma ?_
    filter_upwards [ae_nice (t := t) hk hw] with h hN
    exact N11_4Sgl.arc_sub hN hk hw
  have : IsProbabilityMeasure (upLaw k t w) := by rw [hup]; exact (Measure.isProbabilityMeasure_map_iff ma).2 inferInstance
  have mm : AEMeasurable (fun c : Curve => c.map φ) (upLaw k t w) := N17_2Chart.aemeasurable_map isClosed_closure.isCompact cφ hsub
  obtain ⟨S, hP, hgood, -⟩ := N11_4Sge.h73 hk t w hw
  refine N11_4Strokes.ae_map_any mm ?_
  rw [hup]
  refine N11_4Strokes.ae_map_any ma ?_
  filter_upwards [hgood] with h hg hm
  obtain ⟨-, hc, hs, -⟩ := hg.1
  exact order_of hs hc cφ iφ hm

end IGBlueprint.Lib.N11_4Srk

end
