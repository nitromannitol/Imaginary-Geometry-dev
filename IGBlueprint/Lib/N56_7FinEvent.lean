import IGBlueprint.Lib.N56_7FinArc
import IGBlueprint.Lib.N56_7FinStart
import IGBlueprint.Lib.N56_7FinMark
import IGBlueprint.Lib.N20_1ForceFlow

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Real

/-! # Node 56.7: the assembly of the event

A short start with a small driver displacement, a hold which sends all living circle points near the
antipode, a short turn up to a visit of the antipodal gap, and a restarted path which misses its force
point (`exists_markAvoid`). On this event the tip is inside the disk after the start. -/

namespace IGBlueprint.Lib.N56_7Fin

open IGBlueprint IGBlueprint.Lib N20_1 N20_1X N20_1Z N20_1ForceEvent
open IGBlueprint.Lib.N23_1Fin (AllGen)

/-- The tip is inside the disk after a short time up to which the point opposite to the start lives. -/
def EarlyOnly : Set Radial :=
  {r | ∃ s : ℝ≥0, N38_3Fin.Live r.W (π + r.W 0) s ∧ ∀ t ≥ s, r.tip t ∈ D}

theorem pos_earlyOnly {q ρ μ w x : ℝ} (hq : 0 < q) (hρ : -2 < ρ) (hr : crit q < ρ)
    (hx : x ∈ Icc (0 : ℝ) (2 * π)) : 0 < OneRadial q ρ μ w x EarlyOnly := by
  let P := OneRadial q ρ μ w x
  obtain ⟨d, hd, p, hp, hscreen⟩ := exists_markAvoid (μ := μ) hq hρ hr
  obtain ⟨η₀, hη₀, B, hB, hBpos, hBspec⟩ := exists_turn_event (μ := μ) hq hρ
  let η := min η₀ (min (d / 2) (1 / 4))
  have hη : 0 < η := lt_min hη₀ (lt_min (half_pos hd) (by norm_num))
  have hη₁ : η ≤ η₀ := min_le_left _ _
  have hη₂ : 2 * η ≤ d := by linarith [(min_le_right η₀ (min (d / 2) (1 / 4))).trans (min_le_left _ _)]
  have hη₃ : η ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨s, hs, hs20, δ, hδ, c, hc, hstart⟩ := exists_pos_smallStart (μ := μ) (w := w) hq hρ hx
  obtain ⟨L, hL, hLnear, ε₁, hε₁, hhold⟩ := held_preimages_near_pi hδ hη
  obtain ⟨ε₂, hε₂, hctrl⟩ := held_arc_control (T := L) hδ
  let ε := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  let a := s + L
  let U : ℝ≥0 := 1 / 100
  let T := U + U
  let cap := a + T
  let τ := levelStop π a cap
  let H := heldStartEvent s L δ c ε η ∩ cut s ⁻¹' smallEvent s
  have hH : MeasurableSet H :=
    (measurableSet_heldStartEvent ..).inter ((measurable_cut s) (measurableSet_smallEvent s))
  have hHpos : 0 < P ((fun r => r.past a) ⁻¹' H) := pos_smallHeld hq hρ hx hδ hε hη hLnear hstart
  have hCpos : 0 < P {r | r.past a ∈ H ∧ r.rest a ∈ B} := by
    apply concat_pos hq hρ hx a hH hB hHpos
    intro r hr
    have hForce := (past_mem_heldStartEvent.1 hr.1).2.2
    have hForce' : |r.oneGap a - π| < η := by
      simpa [Radial.past, Radial.rest, Radial.oneGap, a] using hForce
    exact hBpos _ _ (hForce'.le.trans hη₁)
  let E : Set Hist := cut a ⁻¹' H ∩ turnHistory a T
  have hE : MeasurableSet E := ((measurable_cut a) hH).inter (measurableSet_turnHistory a T)
  have hac : a ≤ cap := le_self_add
  have hae := ae_force_regularity (μ := μ) (w := w) hq hρ hx
  have hcont : ∀ᵐ r ∂P, Continuous r.oneGap := hae.mono fun _ hr => hr.2.1
  have hgood := N20_1G.good hq (μ := μ) (w := w) hρ hx
  have hτpos : 0 < P {r | τ r < cap ∧ r.past (τ r) ∈ E} := by
    refine hCpos.trans_le (measure_mono_ae ?_)
    filter_upwards [hgood, hcont] with r hr hG hmem
    have hWr : Continuous (r.rest a).W := hr.2.2.1.comp (continuous_const.add continuous_id)
    have hGr : Continuous (r.rest a).oneGap := hG.comp (continuous_const.add continuous_id)
    obtain ⟨hspec, hlo, hhi⟩ := hBspec _ hmem.2 hWr hGr
    have hlt : τ r < cap := levelStop_lt_of_crossing hG le_self_add
      (show a + U ≤ cap from by dsimp [cap, T]; gcongr; exact le_self_add) hlo hhi
    have haτ : a ≤ τ r := le_levelStop hac π r
    refine ⟨hlt, ?_, turnHistory_of_turn haτ hlt.le (fun t ht => ?_)⟩
    · change cut a (r.past (τ r)) ∈ H
      rw [cut_past haτ]
      exact hmem.1
    · simpa only [Radial.rest, Radial.oneGap, add_zero] using hspec t ht
  have hpos : 0 < P {r | τ r < cap ∧ r.past (τ r) ∈ E ∧ r.rest (τ r) ∈ markAvoid d} :=
    (ENNReal.mul_pos hp.ne' hτpos.ne').trans_le
      (measure_screen_on_stopped_history hq hρ hx hac hcont (measurableSet_markAvoid d) hscreen hE)
  refine hpos.trans_le (measure_mono_ae ?_)
  filter_upwards [hgood, hae, N23_1Fin.ae_allGen (μ := μ) (w := w) hq hρ hx,
    ae_valid_rest_at_recordStop hq hρ hx (recordStop_levelStop hcont π hac)]
      with r hr hF hA hvalid hmem
  obtain ⟨hlife, -, hW, -⟩ := hr
  obtain ⟨-, hG, heq⟩ := hF
  obtain ⟨hτlt, ⟨hHτ, hturn⟩, hmem⟩ := hmem
  have haτ : a ≤ τ r := le_levelStop hac π r
  have hHa : r.past a ∈ H := by
    change cut a (r.past (τ r)) ∈ H at hHτ
    rwa [cut_past haτ] at hHτ
  have hsmall : ∀ t ≤ s, |r.W t - r.W 0| ≤ 1 / 2 := by
    refine (smallEvent_iff hW).1 ?_
    have h : cut s (r.past a) ∈ smallEvent s := hHa.2
    rwa [cut_past le_self_add] at h
  obtain ⟨hstart', hhold'⟩ := past_mem_heldStartEvent.1 hHa.1
  have hW' : Continuous (r.rest s).W := hW.comp (continuous_const.add continuous_id)
  obtain ⟨htube, hgap⟩ := holdEvent_spec hW' hhold'
  have htube' : ∀ u ≤ L, |r.W (s + u) - r.W s| ≤ ε := fun u hu => by
    simpa only [Radial.rest, add_zero] using htube u hu
  have hpre : ∀ z ∈ closure D, radialInv r.W s z ∉ D →
      ∃ y ∈ Icc δ (2 * π - δ), z = cis (y + r.W s) := fun z hz hbad => by
    obtain ⟨y, hy, he⟩ := (startEvent_spec hW (hA.gen0 s) hδ.1 hc hstart').2 z hz hbad
    exact ⟨y, hy, by simpa only [add_comm] using he⟩
  have hpre' := hhold r.W hW s (hA.gen0 s) (hA.gen s L)
    (fun u hu => (htube' u hu).trans (min_le_left _ _)) hpre
  -- the hold
  have hin₁ : ∀ t ≤ L, radialTip r.W (s + t) ∈ D := by
    refine tip_inside hA hpre (δ := δ / 2) ⟨half_pos hδ.1, by linarith [hδ.2, Real.pi_pos]⟩ ?_
    intro y hy
    obtain ⟨θ, h0, h1, h2⟩ := hctrl (RadSew.shiftW r.W s) (RadSew.continuous_shiftW hW s)
      (fun u hu => by
        simpa [RadSew.shiftW] using (htube' u hu).trans (min_le_right _ _)) y hy
    refine ⟨θ, by simpa [RadSew.shiftW] using h0, h1, fun u hu => ?_⟩
    have hu' : u.toNNReal ≤ L := Real.toNNReal_le_iff_le_coe.2 hu.2
    simpa only [Real.coe_toNNReal _ hu.1, RadSew.shiftW] using (h2 u.toNNReal hu').1
  -- the turn
  let v := τ r - a
  have hv : v ≤ T := tsub_le_iff_right.2 (by simpa [cap, add_comm] using hτlt.le)
  have hav : a + v = τ r := add_tsub_cancel_of_le haτ
  have hvreal : (v : ℝ) ≤ 1 / 20 := (NNReal.coe_le_coe.2 hv).trans (by norm_num [T, U])
  have hgeom := turnHistory_spec hW hG haτ hτlt.le hturn
  have hin₂ : ∀ t ≤ v, radialTip r.W (a + t) ∈ D := by
    refine tip_inside hA hpre' (δ := π / 2) ⟨half_pos Real.pi_pos, by linarith [Real.pi_pos]⟩ ?_
    intro y hy
    have hy' : |y - π| < η := abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
    obtain ⟨θ, h0, h1, h2⟩ := short_arc_control (RadSew.continuous_shiftW hW a) hvreal
      (fun t ht => by simpa [RadSew.shiftW] using (hgeom t ht).1) (hy'.le.trans hη₃)
    refine ⟨θ, by simpa [RadSew.shiftW, a] using h0, h1, fun u hu => ?_⟩
    simpa only [RadSew.shiftW, show 2 * π - π / 2 = 3 * π / 2 by ring] using h2 u hu
  have hinterior (t : ℝ≥0) (ht : t ≤ v) : r.oneGap (a + t) ∈ Ioo 0 (2 * π) := by
    have hb := (hgeom t ht).2
    exact ⟨by linarith [hb.1, Real.pi_pos], by linarith [hb.2, Real.pi_pos]⟩
  have ha : 0 < a := hs.trans_le le_self_add
  let ψ (u : ℝ) := r.V 0 (a + u.toNNReal)
  have hclos : |ψ 0 - r.W a - π| < η := by
    simpa only [ψ, Real.toNNReal_zero, add_zero, Radial.oneGap, Radial.rest] using hgap
  have hlast := controlled_preimages_near_force hW (hA.gen0 a) (hA.gen a v) hvreal
    (fun t ht => (hgeom t ht).1) (force_deriv_on_segment hG heq ha hinterior)
    (fun u hu => hinterior u.toNNReal ((Real.toNNReal_le_iff_le_coe).2 hu.2))
    hη hη₃ hη₂ hclos hpre'
  have hlast' : ∀ z ∈ closure D, radialInv r.W (τ r) z ∉ D → z ∈ ball (cis (r.V 0 (τ r))) d := by
    simpa only [ψ, Real.toNNReal_coe, hav] using hlast
  have hmiss : ∀ u, d ≤ ‖radialTip (RadSew.shiftW r.W (τ r)) u - cis (r.V 0 (τ r))‖ := by
    have h := (missAt_iff (RadSew.continuous_shiftW hW (τ r)) hvalid (by simp [Radial.rest, hlife])).1
      (show r.rest (τ r) ∈ missAt (cis ((r.rest (τ r)).V 0 0)) d from hmem)
    intro u
    have h' : d ≤ ‖radialTip (RadSew.shiftW r.W (τ r)) u - cis (r.V 0 (τ r + 0))‖ := h u
    rwa [add_zero] at h'
  refine ⟨s, live_opposite hW hs20 hsmall, fun t ht => ?_⟩
  rcases le_total t a with h1 | h1
  · obtain ⟨u, rfl⟩ := exists_add_of_le ht
    exact hin₁ u (le_of_add_le_add_left h1)
  rcases le_total t (τ r) with h2 | h2
  · obtain ⟨u, rfl⟩ := exists_add_of_le h1
    exact hin₂ u (le_of_add_le_add_left (hav.symm ▸ h2))
  · exact tip_inside_after hA hlast' hmiss t h2

end IGBlueprint.Lib.N56_7Fin
