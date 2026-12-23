import IGBlueprint.Lib.N11_1FinGeo
import IGBlueprint.Lib.N11_1WidClose

/-! # Node 11.1 for wider gates: the domains and the gates in the plane -/

set_option autoImplicit false

set_option linter.unusedSectionVars false
noncomputable section

open Filter
open Topology
open Set
open Function
open Metric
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
open QuantumZipper.K3 (IsConformalOnto)

namespace IGBlueprint.Lib.Wid.N11_1FinGeo

open IGBlueprint.Lib.N11_1FinGeo

variable [Tall]

variable {d : ChordData}

/-! ### Gates -/

variable {n : ℕ} {P : Partition n} {N : ℕ} {B δ : ℝ}

theorem withRails_eq : withRails = tall := by
  ext z
  simp [withRails, tall, mem_J]

theorem rect_eq : rect = box J 0 Hh := by
  ext z
  simp only [rect, box, mem_setOf_eq, mem_J]

/-- The gate in the half-plane. -/
def gp (P : Partition n) (i : Fin n) (z : ℂ) : ℂ := value (P.gate i z)

/-- The gate in the physical domain. -/
def gf (P : Partition n) (i : Fin n) (z : ℂ) : ℂ := value (P.place i z)

theorem gate_rail (h : P.valid N B δ) (i : Fin n) {z : ℂ} (hz : z.re ∈ J) (hr : z.im = 0 ∨ z.im = Hh) :
    ∃ s : Side, ∃ x ∈ s.ray, P.gate i z = realPt x ∧ x ∉ P.d.w.marks := by
  refine (h.2.2.1 i).2.2.2.2.1 z ⟨?_, ?_⟩
  · rw [withRails_eq]
    exact ⟨hz, by rcases hr with h | h <;> rw [h] <;> norm_num⟩
  · rw [rect_eq]
    rintro ⟨-, h1, h2⟩
    rcases hr with h | h
    · exact h1.ne' h
    · exact h2.ne h

theorem gate_pt (h : P.valid N B δ) (i : Fin n) {z : ℂ} (hz : z ∈ tall) : P.gate i z = pt (gp P i z) := by
  refine (pt_value ?_).symm
  by_cases h1 : z ∈ box J 0 Hh
  · rw [← rect_eq] at h1
    exact half_ne ((h.2.2.1 i).2.2.1 h1)
  · have h2 : z.im = 0 ∨ z.im = Hh := by
      by_contra h3
      push Not at h3
      exact h1 ⟨hz.1, lt_of_le_of_ne hz.2.1 (Ne.symm h3.1), lt_of_le_of_ne hz.2.2 h3.2⟩
    obtain ⟨s, x, -, e, -⟩ := gate_rail h i hz.1 h2
    rw [e]
    exact OnePoint.coe_ne_infty _

theorem gp_up (h : P.valid N B δ) (i : Fin n) {z : ℂ} (hz : z ∈ box J 0 Hh) : gp P i z ∈ H := by
  have h1 : P.gate i z ∈ half := (h.2.2.1 i).2.2.1 (rect_eq ▸ hz)
  rw [gate_pt h i (box_tall hz)] at h1
  obtain ⟨w, hw, e⟩ := h1
  rwa [← pt_inj e]

theorem gp_rail (h : P.valid N B δ) (i : Fin n) : Rail (gp P i) where
  cont z hz := by
    have h1 := (h.2.2.1 i).1 z (withRails_eq ▸ hz)
    rw [withRails_eq] at h1
    refine (N4_5.continuousAt_value ?_).comp_continuousWithinAt h1
    rw [gate_pt h i hz]
    exact OnePoint.coe_ne_infty _
  diff := by
    have := (h.2.2.1 i).2.2.2.1
    rwa [rect_eq] at this
  inj z hz w hw e := by
    refine (h.2.2.1 i).2.1 (withRails_eq ▸ hz) (withRails_eq ▸ hw) ?_
    rw [gate_pt h i hz, gate_pt h i hw, e]
  up z hz := gp_up h i hz
  real z hz hr := by
    obtain ⟨s, x, -, e, -⟩ := gate_rail h i hz hr
    show (value (P.gate i z)).im = 0
    rw [e]
    exact Complex.ofReal_im x

theorem gf_eq (h : P.valid N B δ) (i : Fin n) {z : ℂ} (hz : z ∈ tall) :
    gf P i z = fc P.d (gp P i z) := by
  show value (P.d.f (P.gate i z)) = _
  rw [gate_pt h i hz]
  rfl

theorem gf_mem (h : P.valid N B δ) (i : Fin n) {z : ℂ} (hz : z ∈ box J 0 Hh) : gf P i z ∈ dm P.d := by
  rw [gf_eq h i (box_tall hz)]
  exact mem_image_of_mem _ (gp_up h i hz)

theorem nc_gf (h : P.valid N B δ) (i : Fin n) {z : ℂ} (hz : z ∈ box J 0 Hh) :
    nc P.d (gf P i z) = gp P i z := by
  rw [gf_eq h i (box_tall hz), nc_fc h.1 (gp_up h i hz)]

theorem gf_diff (h : P.valid N B δ) (i : Fin n) : DifferentiableOn ℂ (gf P i) (box J 0 Hh) :=
  ((fc_diff h.1).comp (gp_rail h i).diff fun _ hz => gp_up h i hz).congr
    fun _ hz => gf_eq h i (box_tall hz)

theorem gate_gt (h : P.valid N B δ) (i : Fin n) : Gt (dm P.d) (nc P.d) (gf P i) (gp P i) where
  ch := nc_cht h.1
  maps _ hz := gf_mem h i hz
  Fd := gf_diff h i
  eq _ hz := (nc_gf h i hz).symm
  rail := gp_rail h i

theorem place_eq (h : P.valid N B δ) (i : Fin n) {z : ℂ} (hz : z ∈ box J 0 Hh) :
    P.place i z = pt (gf P i z) := by
  show P.d.f (P.gate i z) = _
  rw [gate_pt h i (box_tall hz), (fc_pt h.1 (gp_up h i hz)).1, gf_eq h i (box_tall hz)]

theorem center_box : rCenter ∈ box J 0 Hh := by
  simp only [rCenter, box, mem_setOf_eq, mem_J]
  norm_num

theorem ct_center : N11_1FinRail.ct = rCenter := by
  apply Complex.ext <;> simp [N11_1FinRail.ct, N11_1FinCov.cpt, rCenter]

theorem gate_size (h : P.valid N B δ) (i : Fin n) :
    δ ≤ ‖deriv (gf P i) rCenter‖ / ‖gf P i rCenter‖ := (h.2.2.1 i).2.2.2.2.2

/-- The union of the levels of the gates. -/
def zn (P : Partition n) (R : ℝ) : Set ℂ :=
  {z | ∃ i, |Real.log ‖z‖ - Real.log ‖gf P i rCenter‖| ≤ R}

theorem mem_nearby (h : P.valid N B δ) {R : ℝ} {z : ℂ} (hz : z ≠ 0) :
    pt z ∈ P.nearby R ↔ z ∈ zn P R := by
  simp only [Partition.nearby, mem_iUnion, mem_band hz, zn, mem_setOf_eq]
  refine exists_congr fun i => ?_
  rw [place_eq h i center_box]
  rfl

end IGBlueprint.Lib.Wid.N11_1FinGeo
