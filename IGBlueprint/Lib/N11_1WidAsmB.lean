import IGBlueprint.Lib.N11_1FinAsmB
import IGBlueprint.Lib.N11_1WidObs

/-! # Node 11.1 for wider gates: the frozen statement from the nine remaining ones -/

set_option autoImplicit false

set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory
open ProbabilityTheory
open Set
open Filter
open Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.Wid.N11_1FinDefs

open IGBlueprint.Lib.N11_1FinDefs

variable [Tall]

open IGBlueprint
open IGBlueprint.Lib.N11_1FinGeo hiding center_box ct_center gate_pt gate_rail gf gf_eq gf_mem gp
  gp_up mem_nearby nc_gf place_eq rect_eq withRails_eq zn
open IGBlueprint.Lib.Wid.N11_1FinGeo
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
open IGBlueprint.Lib.N11_1FinAff

variable {n : ℕ}

/-! ### Geometry -/

theorem nearby_congr {P P' : Partition n} (h : ∀ i, EqOn (P.place i) (P'.place i) withRails) (R : ℝ) :
    P.nearby R = P'.nearby R := by
  unfold Partition.nearby
  refine iUnion_congr fun i => ?_
  rw [h i (show rCenter ∈ withRails from ⟨by norm_num [rCenter], (half_pos Hh_pos).le, (half_lt_self Hh_pos).le⟩)]

end IGBlueprint.Lib.Wid.N11_1FinDefs
