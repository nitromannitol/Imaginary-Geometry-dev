import IGBlueprint.Lib.N20_1ArcEvent
import IGBlueprint.Lib.N20_1ControlledPreimages
import IGBlueprint.Lib.N20_1ForceFlow

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N20_1

open N20_1X N20_1Z N20_1ForceEvent

/-- The positive compact-tail event before taking a deterministic subdisc radius. -/
def CompactOutcome (domain : Prop) : Set Radial :=
  {r | (∃ b : ℝ, 0 ≤ b ∧ b < 1 ∧ ∀ᶠ t in atTop, ‖r.tip t‖ ≤ b) ∧
    (domain → ∃ t : ℝ≥0, closure (r.dom t) ⊆ D)}

/-- The interior cut, controlled arc and first antipodal visit yield a positive
probability of a compact tip tail and, in the colliding regime, a compact target. -/
theorem pos_compactOutcome {q ρ μ w x : ℝ} (hq : 0 < q) (hρ : -2 < ρ)
    (hx : x ∈ Icc (0 : ℝ) (2 * π)) : 0 < OneRadial q ρ μ w x (CompactOutcome (ρ < avoid q)) := by
  let P := OneRadial q ρ μ w x
  obtain ⟨n, p, hp, hscreen⟩ := exists_screeningEvent (μ := μ) hq hρ
  let d : ℝ := 1 / ((n : ℝ) + 1)
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨η₀, hη₀, B, hB, hBpos, hBspec⟩ := exists_turn_event (μ := μ) hq hρ
  let η := min η₀ (min (d / 2) (1 / 4))
  have hη : 0 < η := lt_min hη₀ (lt_min (half_pos hd) (by norm_num))
  have hη₁ : η ≤ η₀ := min_le_left _ _
  have hη₂ : 2 * η ≤ d := by linarith [(min_le_right η₀ (min (d / 2) (1 / 4))).trans (min_le_left _ _)]
  have hη₃ : η ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨s, hs, δ, hδ, c, hc, hstart⟩ := exists_pos_startEvent (μ := μ) (w := w) hq hρ hx
  obtain ⟨L, hL, hLnear, ε, hε, hhold⟩ := held_preimages_near_pi hδ hη
  let a := s + L
  let U : ℝ≥0 := 1 / 100
  let T := U + U
  let cap := a + T
  let τ := levelStop π a cap
  let H := heldStartEvent s L δ c ε η
  have hH : MeasurableSet H := measurableSet_heldStartEvent ..
  have hHpos : 0 < P ((fun r => r.past a) ⁻¹' H) :=
    pos_heldStartEvent hq hρ hx hδ hε hη hLnear hstart
  have hCpos : 0 < P {r | r.past a ∈ H ∧ r.rest a ∈ B} := by
    apply concat_pos hq hρ hx a hH hB hHpos
    intro r hr
    have hForce := (past_mem_heldStartEvent.1 hr).2.2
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
    have hlo' : r.oneGap (a + U) < π := hlo
    have hhi' : π < r.oneGap cap := hhi
    have hlt : τ r < cap := levelStop_lt_of_crossing hG le_self_add
      (show a + U ≤ cap from by dsimp [cap, T]; gcongr; exact le_self_add) hlo' hhi'
    have haτ : a ≤ τ r := le_levelStop hac π r
    refine ⟨hlt, ?_, turnHistory_of_turn haτ hlt.le (fun t ht => ?_)⟩
    · change cut a (r.past (τ r)) ∈ H
      rw [cut_past haτ]
      exact hmem.1
    · simpa only [Radial.rest, Radial.oneGap, add_zero] using hspec t ht
  let M := screeningEvent d (ρ < avoid q)
  have hM : MeasurableSet M := measurableSet_screeningEvent d _
  have hpos : 0 < P {r | τ r < cap ∧ r.past (τ r) ∈ E ∧ r.rest (τ r) ∈ M} :=
    (ENNReal.mul_pos hp.ne' hτpos.ne').trans_le
      (measure_screen_on_stopped_history hq hρ hx hac hcont hM hscreen hE)
  refine hpos.trans_le (measure_mono_ae ?_)
  filter_upwards [hgood, hae, ae_generated_rest_at_const hq hρ hx s,
    ae_generated_rest_at_const hq hρ hx a,
    ae_valid_rest_at_recordStop hq hρ hx (recordStop_levelStop hcont π hac)]
      with r hr hF hgenS hgenA hvalid hmem
  obtain ⟨hlife, hvalid₀, hW, -⟩ := hr
  obtain ⟨-, hG, heq⟩ := hF
  obtain ⟨hτlt, ⟨hHτ, hturn⟩, hmem⟩ := hmem
  have haτ : a ≤ τ r := le_levelStop hac π r
  have hHa : r.past a ∈ H := by
    change cut a (r.past (τ r)) ∈ H at hHτ
    rwa [cut_past haτ] at hHτ
  have hrGen (u : ℝ≥0) : diskGenerated r.W u :=
    hvalid₀.2 u (by rw [hlife]; exact ENNReal.coe_lt_top)
  obtain ⟨hstart', hhold'⟩ := past_mem_heldStartEvent.1 hHa
  have hW' : Continuous (r.rest s).W := hW.comp (continuous_const.add continuous_id)
  obtain ⟨htube, hgap⟩ := holdEvent_spec hW' hhold'
  have hpre := (startEvent_spec hW (hrGen s) hδ.1 hc hstart').2
  have hpre' := hhold r.W hW s (hrGen s) (hgenS L)
    (fun u hu => by simpa only [Radial.rest, add_zero] using htube u hu)
    (fun z hz hbad => by
      obtain ⟨y, hy, he⟩ := hpre z hz hbad
      exact ⟨y, hy, by simpa only [add_comm] using he⟩)
  let v := τ r - a
  have hv : v ≤ T := tsub_le_iff_right.2 (by simpa [cap, add_comm] using hτlt.le)
  have hav : a + v = τ r := add_tsub_cancel_of_le haτ
  have hvreal : (v : ℝ) ≤ 1 / 20 := (NNReal.coe_le_coe.2 hv).trans (by norm_num [T, U])
  have hgeom := turnHistory_spec hW hG haτ hτlt.le hturn
  have hinterior (t : ℝ≥0) (ht : t ≤ v) : r.oneGap (a + t) ∈ Ioo 0 (2 * π) := by
    have hb := (hgeom t ht).2
    exact ⟨by linarith [hb.1, Real.pi_pos], by linarith [hb.2, Real.pi_pos]⟩
  have ha : 0 < a := hs.trans_le le_self_add
  let ψ (u : ℝ) := r.V 0 (a + u.toNNReal)
  have hclos : |ψ 0 - r.W a - π| < η := by
    simpa only [ψ, Real.toNNReal_zero, add_zero, Radial.oneGap, Radial.rest] using hgap
  have hlast := controlled_preimages_near_force hW (hrGen a) (hgenA v) hvreal
    (fun t ht => (hgeom t ht).1) (force_deriv_on_segment hG heq ha hinterior)
    (fun u hu => hinterior u.toNNReal ((Real.toNNReal_le_iff_le_coe).2 hu.2))
    hη hη₃ hη₂ hclos hpre'
  have hlast' : ∀ z ∈ closure D, r.inv (τ r) z ∉ D → z ∈ ball (cis (r.V 0 (τ r))) d := by
    simpa only [ψ, Real.toNNReal_coe, hav, Radial.inv] using hlast
  have hWr : Continuous (r.rest (τ r)).W := RadSew.continuous_shiftW hW (τ r)
  have hlife' : (r.rest (τ r)).life = ⊤ := by simp [Radial.rest, hlife]
  have hrgen (u : ℝ≥0) : diskGenerated (RadSew.shiftW r.W (τ r)) u :=
    hvalid.2 u (by rw [hlife']; exact ENNReal.coe_lt_top)
  have htail := eventually_tip_avoid hWr hvalid hlife' hmem.1
  have htail' : ∀ᶠ u in atTop, radialTip (RadSew.shiftW r.W (τ r)) u ∉ ball (cis (r.V 0 (τ r))) d := by
    filter_upwards [htail] with u hu
    have huc : d ≤ ‖radialTip (RadSew.shiftW r.W (τ r)) u - cis (r.V 0 (τ r) + 0)‖ := by
      change d ≤ ‖radialTip (fun t => r.W (τ r + t)) u - cis (r.V 0 (τ r) + 0)‖
      simpa only [Radial.tip, Radial.rest, add_zero] using hu
    exact fun hh => (not_lt_of_ge (by simpa only [add_zero] using huc))
      (by simpa only [mem_ball, dist_eq_norm] using hh)
  refine ⟨eventually_tip_norm_le_of_screen hW (hrGen (τ r)).1 hrgen Metric.isOpen_ball hlast' htail',
    fun hρa => ?_⟩
  obtain ⟨t, ht⟩ := disjoint_of_domainAvoid hWr (hmem.2 hρa)
  have ht' : Disjoint (ball (cis (r.V 0 (τ r))) d)
      (closure (radialDomain (RadSew.shiftW r.W (τ r)) t)) := by
    change Disjoint (ball (cis (r.V 0 (τ r))) d)
      (closure (radialDomain (fun u => r.W (τ r + u)) t))
    simpa only [Radial.rest, Radial.dom, add_zero] using ht
  exact ⟨τ r + (t : ℝ≥0), (closure_radialDomain_add_subset_of_screen hW (hrGen (τ r)).1 hlast' ht').2⟩

end IGBlueprint.Lib.N20_1
