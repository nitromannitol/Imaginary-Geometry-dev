import IGBlueprint.Lib.N11_1FinCapTwn
import IGBlueprint.Lib.N11_1WidCapSpl
import IGBlueprint.Lib.N11_1WidSta
import IGBlueprint.Lib.N11_1WidObs

/-! # Node 11.1 for wider gates, `CapDensity`: the common side of a comparison in the plane

`Ph C s` maps the half-plane onto the common side `Us C s` of the two physical domains. The common side and the
row of gates have the shape that the energy estimates need (`shape`). -/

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
open IGBlueprint.Lib.N11_1FinGeo hiding center_box ct_center gate_pt gate_rail gf gf_eq gf_mem gp
  gp_up mem_nearby nc_gf place_eq rect_eq withRails_eq zn
open IGBlueprint.Lib.Wid.N11_1FinGeo
open IGBlueprint.Lib.N11_1FinDefs hiding CapDensity Finish Row Start Starts Starts.bij Starts.bij'
  Starts.casesOn Starts.cont Starts.gen Starts.map Starts.mk Starts.rec Starts.recOn Starts.wall
  Starts.word Starts.zero exists_lft gp_maps initial joint lf obs pushT slab slab_box
open IGBlueprint.Lib.Wid.N11_1FinDefs
open IGBlueprint.Lib.N11_1FinSta (half_iff real_mem real_not pole_mem pole_not closed_cases)
open IGBlueprint.Lib.Wid.N11_1FinSta (common_sub common_rel gate_half right_not core_half wall_ne core_maps core_inj core_cont core_zero closure_common left_mem gate_ne gate_cont gate_inj wall_iff wall_same rect_sub)

namespace IGBlueprint.Lib.Wid.N11_1FinCap

open IGBlueprint.Lib.N11_1FinCap

variable [Tall]

open IGBlueprint

variable {n : ℕ} {C : Comparison n} {s : Twin} {m : SphereMap} {N : ℕ} {B δ k : ℝ}

/-- The common side in the plane, as a map of the half-plane. -/
def Ph (C : Comparison n) (s : Twin) (ζ : ℂ) : ℂ := fc (C.A false).d (s.f false ζ)

/-- The common side. -/
def Us (C : Comparison n) (s : Twin) : Set ℂ := Ph C s '' IGBlueprint.H

section Side

variable (hC : C.valid N B δ) (h : s.Ok k) (hS : Starts C s m)

include hC h hS

theorem m_half {ζ : ℂ} (hζ : ζ ∈ IGBlueprint.H) : m (pt ζ) ∈ half := hS.bij.mapsTo (half_iff.2 hζ)

theorem ph_eq (t : Bool) {ζ : ℂ} (hζ : ζ ∈ IGBlueprint.H) : fc (C.A t).d (s.f t ζ) = Ph C s ζ := by
  have h1 : ∀ t, (C.A t).d.f ((C.A t).core (m (pt ζ))) = pt (fc (C.A t).d (s.f t ζ)) := fun t => by
    rw [← hS.map t ζ hζ]
    exact (fc_pt (hC.2.2.2.1 t).1 (h.maps t hζ)).1
  cases t with
  | false => rfl
  | true =>
    have h2 := hC.2.2.1.1 (subset_closure (m_half hC h hS hζ))
    have h3 : (C.A false).d.f ((C.A false).core (m (pt ζ))) = (C.A true).d.f ((C.A true).core (m (pt ζ))) := h2
    rw [h1, h1] at h3
    exact (pt_inj h3).symm

theorem ph_mem (t : Bool) {ζ : ℂ} (hζ : ζ ∈ IGBlueprint.H) : Ph C s ζ ∈ dm (C.A t).d := by
  rw [← ph_eq hC h hS t hζ]
  exact mem_image_of_mem _ (h.maps t hζ)

theorem nc_ph (t : Bool) {ζ : ℂ} (hζ : ζ ∈ IGBlueprint.H) : nc (C.A t).d (Ph C s ζ) = s.f t ζ := by
  rw [← ph_eq hC h hS t hζ, nc_fc (hC.2.2.2.1 t).1 (h.maps t hζ)]

theorem ph_diff : DifferentiableOn ℂ (Ph C s) IGBlueprint.H :=
  (fc_diff (hC.2.2.2.1 false).1).comp (h.diff false) (h.maps false)

theorem ph_inj : InjOn (Ph C s) IGBlueprint.H :=
  (fc_inj (hC.2.2.2.1 false).1).comp (h.inj false) (h.maps false)

theorem ph_up {ζ : ℂ} (hζ : ζ ∈ IGBlueprint.H) : Ph C s ζ ∈ IGBlueprint.H :=
  dm_H (hC.2.2.2.1 false).1 (ph_mem hC h hS false hζ)

theorem us_open : IsOpen (Us C s) :=
  QuantumZipper.CA.isOpen_image_of_injOn QuantumZipper.isOpen_H (ph_diff hC h hS) (ph_inj hC h hS)
    QuantumZipper.isOpen_H Subset.rfl

theorem common_iff (t : Bool) (v : ℂ) : pt v ∈ (C.A t).common ↔ ∃ ζ ∈ IGBlueprint.H, s.f t ζ = v := by
  constructor
  · rintro ⟨p, hp, e⟩
    obtain ⟨p', hp', rfl⟩ := hS.bij.surjOn hp
    obtain ⟨ζ, hζ, rfl⟩ := hp'
    exact ⟨ζ, hζ, pt_inj ((hS.map t ζ hζ).trans e)⟩
  · rintro ⟨ζ, hζ, rfl⟩
    rw [hS.map t ζ hζ]
    exact mem_image_of_mem _ (m_half hC h hS hζ)

theorem mem_us (t : Bool) {z : ℂ} (hz : z ∈ dm (C.A t).d) :
    z ∈ Us C s ↔ pt (nc (C.A t).d z) ∈ (C.A t).common := by
  rw [common_iff hC h hS]
  constructor
  · rintro ⟨ζ, hζ, rfl⟩
    exact ⟨ζ, hζ, (nc_ph hC h hS t hζ).symm⟩
  · rintro ⟨ζ, hζ, e⟩
    exact ⟨ζ, hζ, by rw [← ph_eq hC h hS t hζ, e, fc_nc hz]⟩

omit h hS in
theorem gf_same (t : Bool) (i : Fin n) {w : ℂ} (hw : w ∈ box J 0 Hh) :
    gf (C.A t) i w = gf (C.A false) i w := by
  cases t with
  | false => rfl
  | true => exact (gf_congr hC.2.2.2.2.1 i hw).symm

theorem gf_us (i : Fin n) {w : ℂ} (hw : w ∈ box J 0 Hh) : gf (C.A false) i w ∈ Us C s ↔ w.re < 0 := by
  have hv := hC.2.2.2.1 false
  rw [mem_us hC h hS false (gf_mem hv i hw), nc_gf hv i hw, ← gate_pt hv i (box_tall hw)]
  exact hv.2.2.2.2.2.2 i w (rect_eq ▸ hw)

/-- **The shape of the common side.** -/
theorem shape (t : Bool) : Shape n (Us C s) (rw' (C.A false)) (dm (C.A t).d) where
  gated := by
    refine Gated.congr (row_gated (hC.2.2.2.1 t) Subset.rfl fun i z hz => gf_mem (hC.2.2.2.1 t) i hz) ?_
    intro z hz
    obtain ⟨i, hi⟩ := mem_cells_box.1 hz
    rw [rw'_eq _ (sh_box.1 hi).1, rw'_eq _ (sh_box.1 hi).1, gf_same hC t i hi]
  openD := dm_open (hC.2.2.2.1 t).1
  openU := us_open hC h hS
  sub := by
    rintro _ ⟨ζ, hζ, rfl⟩
    exact ph_mem hC h hS t hζ
  bd := fun z hz hcl hn => by
    have hv := hC.2.2.2.1 t
    set v := nc (C.A t).d z with hvd
    have hvH : v ∈ IGBlueprint.H := nc_mem hz
    have h1 : pt v ∈ closure (C.A t).common := by
      have h2 : ContinuousWithinAt (nc (C.A t).d) (Us C s) z :=
        ((nc_cht hv.1).diff.continuousOn.continuousAt ((dm_open hv.1).mem_nhds hz)).continuousWithinAt
      have h3 : v ∈ closure (nc (C.A t).d '' Us C s) := h2.mem_closure_image hcl
      refine map_mem_closure OnePoint.continuous_coe h3 ?_
      rintro _ ⟨_, ⟨ζ, hζ, rfl⟩, rfl⟩
      rw [nc_ph hC h hS t hζ]
      exact (common_iff hC h hS t _).2 ⟨ζ, hζ, rfl⟩
    have h2 : pt v ∈ (C.A t).wall := by
      by_contra h3
      exact hn ((mem_us hC h hS t hz).2 (common_rel hv h1 (half_iff.2 hvH) h3))
    obtain ⟨i, w, hw, e⟩ := mem_iUnion.1 h2
    have hwt : w ∈ tall := withRails_eq ▸ hw.1
    have hwb : w ∈ box J 0 Hh := by
      by_contra h3
      have h4 : w.im = 0 ∨ w.im = Hh := by
        by_contra h5
        push Not at h5
        exact h3 ⟨hwt.1, lt_of_le_of_ne hwt.2.1 (Ne.symm h5.1), lt_of_le_of_ne hwt.2.2 h5.2⟩
      obtain ⟨sd, x, -, hx, -⟩ := gate_rail hv i hwt.1 h4
      exact real_not x (hx ▸ e ▸ half_iff.2 hvH)
    have h3 : gp (C.A t) i w = v := pt_inj (by rw [← gate_pt hv i hwt, e])
    have h4 : (w + ((10 * (i : ℝ) : ℝ) : ℂ)) - ((10 * (i : ℝ) : ℝ) : ℂ) ∈ box J 0 Hh := by
      rwa [add_sub_cancel_right]
    refine ⟨w + ((10 * (i : ℝ) : ℝ) : ℂ), mem_cells_box.2 ⟨i, h4⟩, ?_, i, ?_⟩
    · rw [rw'_eq _ (sh_box.1 h4).1, add_sub_cancel_right, ← gf_same hC t i hwb, gf_eq hv i hwt, h3, hvd,
        fc_nc hz]
    · rw [Complex.add_re, Complex.ofReal_re, hw.2, zero_add]
  side := fun ξ hξ i hi => by
    have h1 : ξ - ((10 * (i : ℝ) : ℝ) : ℂ) ∈ box J 0 Hh := sh_box.2 ⟨hi, hξ.2⟩
    rw [rw'_eq _ hi, gf_us hC h hS i h1, Complex.sub_re, Complex.ofReal_re, sub_neg]

end Side

end IGBlueprint.Lib.Wid.N11_1FinCap
