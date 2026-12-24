import IGBlueprint.Lib.N11_1FinCapRim
import IGBlueprint.Lib.N11_1WidLoc
import IGBlueprint.Lib.N11_1WidRail
import IGBlueprint.Lib.N11_1WidPole
import IGBlueprint.Lib.N11_1WidGDefs

/-! # Node 11.1 for wider gates, `CapDensity`: boundary points

A gate covers a neighborhood of its rails (`rail_nhds`). A bounded harmonic function with boundary value
zero near a real point has limit zero at the point too (`vanish`), also at the pole (`vanish_pole`). -/

set_option autoImplicit false

set_option linter.unusedSectionVars false
noncomputable section

open Filter
open Topology
open Set
open Function
open Metric
open InnerProductSpace
open IGBlueprint.Lib.N11_1FinMax (harm_max)
open IGBlueprint.Lib.N11_1FinDec hiding Van Van.casesOn Van.flip Van.grad Van.harm Van.le Van.mk
  Van.neg Van.nonneg Van.one_side Van.rail Van.rec Van.recOn Van.small hb_mb mb turn_mb
open IGBlueprint.Lib.Wid.N11_1FinDec
open IGBlueprint.Lib.N11_1FinCov hiding ball_cell cell_log cpt cpt_mem exists_inner exists_local
  exists_log_bound exists_unif exists_uniform slope_int volume_box_ccells wt wt_int wt_le wt_meas
  wt_nonneg
open IGBlueprint.Lib.Wid.N11_1FinCov
open IGBlueprint.Lib.N11_1FinRail hiding E E_deriv E_im E_top Gt Gt.Fd Gt.casesOn Gt.ch Gt.eq
  Gt.gated Gt.maps Gt.mk Gt.rail Gt.rec Gt.recOn Lft Lft.arg Lft.casesOn Lft.cont Lft.le Lft.low
  Lft.mk Lft.rail Lft.rec Lft.recOn Lft.top Pq_real Rail Rail.casesOn Rail.cont Rail.diff Rail.dpos
  Rail.flip Rail.inj Rail.mk Rail.mono Rail.nonneg Rail.rdiff Rail.real Rail.real0 Rail.rec
  Rail.recOn Rail.rf_neg Rail.rinj Rail.up Rails Rails.bv Rails.casesOn Rails.good Rails.mk
  Rails.rec Rails.recOn Rails.top ball_cell' ball_sub ball_wide be_lim be_rail bot_tall box_tall
  box_wide conj_low ct ct_inn deriv_turn duo_E exists_levels inn inn_box inn_convex lft_harm log_E
  lowBox low_tall mn_harm mn_rail neg_E q_box q_low rail_ne rail_ne_q real_box reg_bot reg_top
  rf_diff seg_low sp sp_acc sp_lim sp_lim' sp_mem tall top_path top_tall turn turn_box turn_diff
  turn_im turn_re turn_tall turn_turn turned_lim up_mem v2_rail
open IGBlueprint.Lib.Wid.N11_1FinRail
open QuantumZipper (H)

namespace IGBlueprint.Lib.Wid.N11_1FinCap

open IGBlueprint.Lib.N11_1FinCap

variable [Tall]

/-! ### Neighborhoods of the rails -/

theorem low_nhds {P : ℂ → ℂ} (h : Rail P) {p : ℂ} (hp : p.re ∈ J) (h0 : p.im = 0) :
    𝓝[H] (P p) ≤ map P (𝓝[box J 0 Hh] p) := by
  intro S hS
  rw [mem_map, mem_nhdsWithin] at hS
  obtain ⟨N, hN, hpN, hs⟩ := hS
  have hO : IsOpen (box J (-Hh) Hh) := isOpen_box isOpen_J _ _
  have hpO : p ∈ box J (-Hh) Hh := ⟨hp, by rw [h0]; norm_num⟩
  have h1 : rf P '' (N ∩ box J (-Hh) Hh) ∈ 𝓝 (P p) :=
    (QuantumZipper.CA.isOpen_image_of_injOn hO h.rdiff h.rinj (hN.inter hO) inter_subset_right).mem_nhds
      ⟨p, ⟨hpN, hpO⟩, rf_up h0.ge⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with v hv hvH
  obtain ⟨z, ⟨hzN, hzO⟩, rfl⟩ := hv
  have hvH' : 0 < (rf P z).im := hvH
  rcases lt_trichotomy z.im 0 with h2 | h2 | h2
  · exact absurd hvH' (not_lt.2 (h.rf_neg hzO h2).le)
  · rw [rf_up h2.ge, h.real0 z hzO.1 h2] at hvH'
    exact absurd hvH' (lt_irrefl 0)
  · rw [rf_up h2.le]
    exact hs ⟨hzN, hzO.1, h2, hzO.2.2⟩

/-- **A gate covers a neighborhood of its rails.** -/
theorem rail_nhds {P : ℂ → ℂ} (h : Rail P) {p : ℂ} (hp : p.re ∈ J) (h0 : p.im = 0 ∨ p.im = Hh) :
    𝓝[H] (P p) ≤ map P (𝓝[box J 0 Hh] p) := by
  rcases h0 with h0 | h0
  · exact low_nhds h hp h0
  have h1 := low_nhds h.flip (p := turn p) (by rw [turn_re, neg_J]; exact hp) (by rw [turn_im, h0, sub_self])
  simp only [turn_turn] at h1
  refine h1.trans ?_
  have h2 : Tendsto turn (𝓝[box J 0 Hh] (turn p)) (𝓝[box J 0 Hh] p) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (turn_diff.continuous.tendsto (turn p)).mono_left (nhdsWithin_le_nhds (s := box J 0 Hh))
      rwa [turn_turn] at this
    · filter_upwards [self_mem_nhdsWithin] with z hz using turn_box hz
  show map (P ∘ turn) _ ≤ _
  rw [← map_map]
  exact map_mono h2

end IGBlueprint.Lib.Wid.N11_1FinCap
