import IGBlueprint.Lib.N72_5FinTpf
import IGBlueprint.Lib.N61_3FinDsc

/-!
# Node 72.5, `TipStep`: the law of the landing for a turned word, read on the driver
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N24_1Fin
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N49_3Fin (Free)
open IGBlueprint.Lib.N61_2Fin (rotH)
open IGBlueprint.Lib.N40_2Rep (tw turnA)

/-- `Lands` for the driver `W`, with angles from `w₀`. -/
structure LandsW (W : Angle) (w₀ : ℝ) (s : Side) (g m ψ : ℝ) (T : ℝ≥0) : Prop where
  ge : s.sign * m ≤ s.sign * ψ
  lt : s.sign * ψ < s.sign * g
  mem : ψ ∈ Ioo 0 (2 * π)
  tip : radialTip W T = cis (w₀ + ψ)
  fresh : m ≠ ψ → ∃ η, s.sign * η < s.sign * ψ ∧ ∀ v < T, ∀ φ ∈ Ioo 0 (2 * π), s.sign * φ < s.sign * g → radialTip W v = cis (w₀ + φ) → s.sign * φ ≤ s.sign * η

/-- What the law of the landing says of a driver. -/
def LandP (K : ℝ) (b : CircleWord) (N : Set Sph) (W : Angle) : Prop := ∀ (T : ℝ≥0) (s : Side) (g m ψ : ℝ), 0 < T → g ∈ Ioo 0 (2 * π) →
  Free W T (b.w + g) → FarM b s g m → LandsW W b.w s g m ψ T → (m = ψ → b.total ≤ crit K) ∧ (m ≠ ψ → crit K < b.total ∧ cpt (b.w + ψ) ∉ N)

theorem ae_whole {K μ : ℝ} (hK : 0 < K) {b : CircleWord} (hb : b.legal) : ∀ᵐ r ∂radial K μ b, Whole r := by
  have ht : -2 < b.total := by
    have h := (hb.2 (2 * π) ⟨Real.two_pi_pos.le, le_rfl⟩).1
    rwa [Finset.sum_congr rfl fun i _ => ite_eq_left (hb.1.2 i).2] at h
  exact (N35_4FinRad.ae_fine (μ := μ) hK hb ht).mono fun r h => N72_2Fin.fine_whole h

/-- **The law of the landing.** -/
theorem land_ae {K μ : ℝ} (hK : 4 < K) {b : CircleWord} (hb : b.legal) {N : Set Sph} (hN : circleNull N) :
    ∀ᵐ r ∂radial K μ b, LandP K b N r.W := by
  have hK0 : 0 < K := by linarith
  set c := -b.w with hc
  have hb' : (tw c b).legal := N61_3Fin.legal_tw hb c
  have hw' : (tw c b).w = 0 := by show b.w + c = 0; rw [hc]; ring
  have h1 := land_law (μ := μ) hK hb' hw' (N61_2Fin.null_rot hN c)
  have h2 := ae_whole (μ := μ) hK0 hb'
  rw [N40_2Rep.radial_tw hK0 hb.1 c] at h1 h2
  have hm := (N40_2Rep.measurable_turnA b.data.length c).aemeasurable (μ := radial K μ b)
  filter_upwards [ae_of_ae_map hm h1, ae_of_ae_map hm h2, ae_whole (μ := μ) hK0 hb] with r h3 h4 hr T s g m ψ hT hg hfree hF hL
  have e0 : (turnA b.data.length c r).W = fun s => c + r.W s := funext fun s => add_comm _ _
  have et : ∀ v, (turnA b.data.length c r).tip v = cis c * r.tip v := fun v => by
    show radialTip (turnA b.data.length c r).W v = _
    rw [e0]; exact N61_2Fin.tip_rot hr.cont (hr.gen v) c
  have ec : ∀ x, cis c * cis (b.w + x) = cis x := fun x => by rw [← N61_2Fin.cis_add]; congr 1; rw [hc]; ring
  have hcn : cis c ≠ 0 := norm_pos_iff.1 (by rw [N61_2Fin.norm_cis]; exact zero_lt_one)
  have hback : ∀ v x, (turnA b.data.length c r).tip v = cis x → r.tip v = cis (b.w + x) := fun v x h => by
    rw [et, ← ec x] at h; exact mul_left_cancel₀ hcn h
  have hfr : cis g ∈ closure ((turnA b.data.length c r).dom T) \ (turnA b.data.length c r).trace T := by
    constructor
    · show cis g ∈ closure (radialDomain (turnA b.data.length c r).W T)
      rw [e0, N20_1.closure_radialDomain_rotate]
      exact ⟨_, hfree.2, ec g⟩
    · rintro ⟨v, hv, h⟩
      exact hfree.1 v hv.2 (hback v g h)
  have hF' : FarM (tw c b) s g m := by
    refine ⟨?_, fun i => ?_, hF.lt⟩
    · obtain ⟨i, hi⟩ := hF.mem
      exact ⟨(N40_2Rep.ix c b).symm i, by rw [N40_2Rep.gap_tw, Equiv.apply_symm_apply, hi]⟩
    · rw [N40_2Rep.gap_tw]; exact hF.last _
  have hL' : Lands (turnA b.data.length c r) s g m ψ T := by
    refine ⟨hL.ge, hL.lt, hL.mem, ?_, fun h => ?_⟩
    · rw [et, show r.tip T = _ from hL.tip, ec]
    · obtain ⟨η, h5, h6⟩ := hL.fresh h
      exact ⟨η, h5, fun v hv φ hφ h7 h8 => h6 v hv φ hφ h7 (hback v φ h8)⟩
  obtain ⟨h5, h6⟩ := h3 h4 T s g m ψ hT hg hfr hF' hL'
  rw [N40_2Rep.total_tw] at h5 h6
  refine ⟨h5, fun h => ⟨(h6 h).1, fun hn => (h6 h).2 ⟨_, hn, ?_⟩⟩⟩
  rw [N61_2Fin.rotH_cpt]; congr 1; rw [hc]; ring

/-- The same for each realization of the driver. -/
theorem land_real {K μ : ℝ} (hK : 4 < K) {b : CircleWord} (hb : b.legal) {N : Set Sph} (hN : circleNull N) {Ω : Type} [MeasurableSpace Ω]
    {J : Measure Ω} {Y : Ω → Angle} (hY : AEMeasurable Y J) (hl : J.map Y = (radial K μ b).map Radial.W) (hc : ∀ᵐ o ∂J, Continuous (Y o)) :
    ∀ᵐ o ∂J, LandP K b N (Y o) := by
  have hK0 : 0 < K := by linarith
  have hP : IsProbabilityMeasure (radial K μ b) := N24_2Fin.prob_radial hK0 hb.1
  have hcs : ∀ᵐ r ∂radial K μ b, r ∈ N21_3.Cset := RepDisk.ae_cont hK0 hb.1
  have hem : Measurable N21_1Pair.encodeRadial := N21_1Pair.measurable_encodeRadial
  have hdm : Measurable N21_1Pair.decodeRadial := N21_1Pair.measurable_decodeRadial
  set Q := (radial K μ b).map N21_1Pair.encodeRadial with hQ
  have hQp : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hem.aemeasurable).2 hP
  have hbk : Q.map N21_1Pair.decodeRadial = radial K μ b := by
    rw [hQ, Measure.map_map hdm hem]
    refine (Measure.map_congr ?_).trans Measure.map_id
    filter_upwards [hcs] with r hr using N21_1Pair.decodeRadial_encode hr
  have hX : Measurable fun c => (N21_1Pair.decodeRadial c).W := N61_2Fin.measurable_drv.comp hdm
  have hXl : Q.map (fun c => (N21_1Pair.decodeRadial c).W) = J.map Y := by
    rw [hl, ← hbk, Measure.map_map N61_2Fin.measurable_drv hdm]; rfl
  refine N61_2Fin.ae_move hX.aemeasurable hY hXl ?_ hc (p := LandP K b N) ?_
  · have h1 := (ae_whole (μ := μ) hK0 hb).mono fun r h => h.cont
    rw [← hbk] at h1
    exact ae_of_ae_map hdm.aemeasurable h1
  · have h1 := land_ae (μ := μ) hK hb hN
    rw [← hbk] at h1
    exact ae_of_ae_map hdm.aemeasurable h1

end IGBlueprint.Lib.N72_5Fin
