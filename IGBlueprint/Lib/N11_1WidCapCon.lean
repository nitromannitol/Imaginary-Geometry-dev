import IGBlueprint.Lib.N11_1FinCapCon
import IGBlueprint.Lib.N11_1WidCapDic

/-! # Node 11.1 for wider gates, `CapDensity`: the constants

The readings and the observations as pairings with moved tests (`read_mv`, `Dic.obs_eq`), and the difference of
the constants in the two experiments (`const_diff`). -/

set_option autoImplicit false

set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory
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

namespace IGBlueprint.Lib.Wid.N11_1FinCap

open IGBlueprint.Lib.N11_1FinCap

variable [Tall]

open IGBlueprint

variable {n : ℕ} {C : Comparison n} {s : Twin} {m : SphereMap} {N : ℕ} {B δ k : ℝ}

section One

variable (hC : C.valid N B δ)

include hC

theorem cht (t : Bool) : N11_1FinCap.Cht (dm (C.A t).d) (nc (C.A t).d) where
  op := dm_open (hC.2.2.2.1 t).1
  sub := dm_H (hC.2.2.2.1 t).1
  diff := (nc_cht (hC.2.2.2.1 t).1).diff
  inj := (nc_cht (hC.2.2.2.1 t).1).inj
  img := Subset.antisymm (by rintro _ ⟨z, hz, rfl⟩; exact nc_mem hz) fun ζ hζ =>
    ⟨fc (C.A t).d ζ, mem_image_of_mem _ hζ, nc_fc (hC.2.2.2.1 t).1 hζ⟩

theorem nc_ne (t : Bool) : ∀ z ∈ dm (C.A t).d, deriv (nc (C.A t).d) z ≠ 0 := fun _ hz =>
  QuantumZipper.CA.deriv_ne_zero_of_injOn (cht hC t).op (cht hC t).diff (cht hC t).inj hz

theorem gs_dm (t : Bool) (i : Fin n) : gf (C.A false) i '' points slab ⊆ dm (C.A t).d := by
  rintro _ ⟨w, hw, rfl⟩
  rw [← gf_same hC t i (slab_box hw)]
  exact gf_mem (hC.2.2.2.1 t) i (slab_box hw)

theorem push_mv (t : Bool) (i : Fin n) (φ : Test slab) :
    Mv (gp (C.A t) i) (points slab) (toH φ) (pushT (C.A t) i φ) := by
  obtain ⟨h1, h2⟩ := pushT_spec (hC.2.2.2.1 t) i φ
  exact ⟨φ.tsupport_subset, h1, h2⟩

/-- The moved test of a sum of tests of the gates. -/
theorem Dic.moved {c : Fin n → Test slab} {ψ : HTest} (h : Dic C c ψ) (t : Bool) {ψ' : HTest}
    (h' : Mv (nc (C.A t).d) (dm (C.A t).d) ψ ψ') : ψ' = ∑ i, pushT (C.A t) i (c i) := by
  obtain ⟨ψi, h1, rfl⟩ := h
  have h2 : ∀ i, Mv (nc (C.A t).d) (dm (C.A t).d) (ψi i) (pushT (C.A t) i (c i)) := fun i => by
    obtain ⟨χ, hχ⟩ := (cht hC t).exists (ρ := ψi i) ((h1 i).to_.trans (gs_dm hC t i))
    have h3 := (h1 i).comp slab.isOpen (gs_diff hC i) (cht hC t).op (cht hC t).diff (cht hC t).inj
      (gs_dm hC t i) hχ
    have h4 := h3.congr slab.isOpen (g := gp (C.A t) i) fun w hw => by
      rw [comp_apply, ← gf_same hC t i (slab_box hw), nc_gf (hC.2.2.2.1 t) i (slab_box hw)]
    rw [← h4.unique (gp_deriv (hC.2.2.2.1 t) i) (push_mv hC t i (c i))]
    exact hχ
  exact h'.unique (nc_ne hC t) (Mv.sum _ fun i _ => h2 i)

theorem sum_eval (u : HField) (ψ : Fin n → HTest) : u (∑ i, ψ i) = ∑ i, u (ψ i) := map_sum u _ _

/-- The observations are pairings. -/
theorem Dic.obs_eq {c : Fin n → Test slab} {ψ : HTest} (h : Dic C c ψ) (t : Bool) {ψ' : HTest}
    (h' : Mv (nc (C.A t).d) (dm (C.A t).d) ψ ψ') (u : HField) :
    ∑ i, obs k (C.A t) u i (c i) = u ψ' + -(chi k * ∑ i, ∫ z, lf (C.A t) i z * c i z) := by
  rw [h.moved hC t h', sum_eval hC]
  simp_rw [obs_apply (hC.2.2.2.1 t)]
  rw [Finset.sum_sub_distrib, Finset.mul_sum, sub_eq_add_neg]

/-- The mean of the observations. -/
theorem Dic.mean {c : Fin n → Test slab} {ψ : HTest} (h : Dic C c ψ) (t : Bool) {ψ' : HTest}
    (h' : Mv (nc (C.A t).d) (dm (C.A t).d) ψ ψ') :
    (∫ z, (C.A t).d.w.mean k z * ψ' z) - chi k * ∑ i, ∫ z, lf (C.A t) i z * c i z =
      ∑ i, ∫ w, mn (chi k) (gp (C.A t) i) ((C.A t).d.w.mean k) (lf (C.A t) i) w * c i w := by
  have hv := hC.2.2.2.1 t
  rw [h.moved hC t h']
  have h1 : ∫ z, (C.A t).d.w.mean k z * (∑ i, pushT (C.A t) i (c i)) z =
      ∑ i, ∫ z, (C.A t).d.w.mean k z * pushT (C.A t) i (c i) z := by
    rw [← integral_finsetSum _ fun i _ => int_mean _ _ _]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [sum_test, Finset.mul_sum]
  rw [h1, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hmc : ContinuousOn (fun w => (C.A t).d.w.mean k (gp (C.A t) i w)) (points slab) := fun w hw =>
    (((N4_1.mean_spec' k _).1 _ (gp_maps hv i hw)).1.continuousAt.comp
      ((gp_diff hv i).differentiableAt (slab.isOpen.mem_nhds hw)).continuousAt).continuousWithinAt
  rw [int_pushT hv, ← integral_const_mul, ← integral_sub
    (int_test slab.isOpen hmc (c i).contDiff.continuous (c i).hasCompactSupport (c i).tsupport_subset)
    ((int_test slab.isOpen (lf_cont hv i) (c i).contDiff.continuous (c i).hasCompactSupport
      (c i).tsupport_subset).const_mul _)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [mn]
  ring

end One

section Two

variable (hC : C.valid N B δ) (h : s.Ok k) (hS : Starts C s m)

include hC h hS

/-- The test of the common coordinate, moved to one of the half-planes. -/
theorem moved_mv (t : Bool) {φ₀ φ φ' : HTest} (h1 : Mv (Ph C s) IGBlueprint.H φ₀ φ)
    (h2 : Mv (nc (C.A t).d) (dm (C.A t).d) φ φ') : Mv (s.f t) IGBlueprint.H φ₀ φ' :=
  (h1.comp QuantumZipper.isOpen_H (ph_diff hC h hS) (cht hC t).op (cht hC t).diff (cht hC t).inj
    (by rintro _ ⟨ζ, hζ, rfl⟩; exact ph_mem hC h hS t hζ) h2).congr QuantumZipper.isOpen_H fun ζ hζ =>
      (nc_ph hC h hS t hζ).symm

/-- The readings are pairings. -/
theorem read_mv (t : Bool) {φ₀ φ φ' : HTest} (h1 : Mv (Ph C s) IGBlueprint.H φ₀ φ)
    (h2 : Mv (nc (C.A t).d) (dm (C.A t).d) φ φ') (u : HField) :
    s.read k t u φ₀ = u φ' + -(chi k * ∫ z, s.a t z * φ₀ z) := by
  have hne : ∀ z ∈ points hWin, deriv (s.f t) z ≠ 0 := fun z hz =>
    QuantumZipper.CA.deriv_ne_zero_of_injOn QuantumZipper.isOpen_H (h.diff t) (h.inj t) hz
  obtain ⟨P, p1, p2, -, p3⟩ := N4_1.pullAdd_eq (V := hWin) (g := fun z => -chi k * s.a t z) (h.diff t) (h.inj t)
    (h.maps t) hne (continuousOn_const.mul (h.lift t).1)
  have h3 : Mv (s.f t) IGBlueprint.H φ₀ (P φ₀) := ⟨φ₀.tsupport_subset, p1 φ₀, p3 φ₀⟩
  have e : P φ₀ = φ' := h3.unique hne (moved_mv hC h hS t h1 h2)
  have h4 : s.read k t u φ₀ = u (P φ₀) + ∫ z, -chi k * s.a t z * φ₀ z := p2 u φ₀
  rw [h4, e, ← integral_const_mul, ← integral_neg]
  congr 2
  funext z
  ring

/-- The mean of the readings. -/
theorem read_mean (t : Bool) {φ₀ φ φ' : HTest} (h1 : Mv (Ph C s) IGBlueprint.H φ₀ φ)
    (h2 : Mv (nc (C.A t).d) (dm (C.A t).d) φ φ') :
    (∫ z, (C.A t).d.w.mean k z * φ' z) - chi k * ∫ z, s.a t z * φ₀ z = ∫ z, mc s k t z * φ₀ z := by
  have hφ : tsupport φ₀ ⊆ IGBlueprint.H := φ₀.tsupport_subset
  have hmc : ContinuousOn (fun z => (C.A t).d.w.mean k (s.f t z)) IGBlueprint.H := fun z hz =>
    (((N4_1.mean_spec' k _).1 _ (h.maps t hz)).1.continuousAt.comp
      ((h.diff t).differentiableAt (QuantumZipper.isOpen_H.mem_nhds hz)).continuousAt).continuousWithinAt
  rw [(moved_mv hC h hS t h1 h2).int QuantumZipper.isOpen_H (h.diff t) (h.inj t) (h.maps t),
    ← integral_const_mul, ← integral_sub
    (int_test QuantumZipper.isOpen_H hmc φ₀.contDiff.continuous φ₀.hasCompactSupport hφ)
    ((int_test QuantumZipper.isOpen_H (h.lift t).1 φ₀.contDiff.continuous φ₀.hasCompactSupport hφ).const_mul _)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [mc, hS.word]
  ring

/-- **The difference of the constants.** -/
theorem const_diff {φ₀ φ : HTest} (h1 : Mv (Ph C s) IGBlueprint.H φ₀ φ) {c : Fin n → Test slab} {ψ : HTest}
    (h2 : Dic C c ψ) :
    ∫ z, dl C s k z * (φ - ψ) z =
      ((∫ z, mc s k true z * φ₀ z) - ∫ z, mc s k false z * φ₀ z) -
      ((∑ i, ∫ w, mn (chi k) (gp (C.A true) i) ((C.A true).d.w.mean k) (lf (C.A true) i) w * c i w) -
        ∑ i, ∫ w, mn (chi k) (gp (C.A false) i) ((C.A false).d.w.mean k) (lf (C.A false) i) w * c i w) := by
  have hRo : IsOpen (Rg n (Us C s) (rw' (C.A false)) 4) := (shape hC h hS false).open_Rg le_rfl
  have hdc : ContinuousOn (dl C s k) (Rg n (Us C s) (rw' (C.A false)) 4) := fun z hz =>
    ((dl_harm hC h hS) z hz).1.continuousAt.continuousWithinAt
  have hφR : tsupport φ ⊆ Rg n (Us C s) (rw' (C.A false)) 4 := h1.to_.trans subset_union_left
  have hψR : ∀ i, gf (C.A false) i '' points slab ⊆ Rg n (Us C s) (rw' (C.A false)) 4 := fun i => by
    rintro _ ⟨w, hw, rfl⟩
    exact gf_Rg hC h hS i le_rfl (slab_box hw)
  have hiφ := int_test hRo hdc φ.contDiff.continuous φ.hasCompactSupport hφR
  have hiψ := int_test hRo hdc ψ.contDiff.continuous ψ.hasCompactSupport
    ((h2.supp hC).trans fun z hz => by obtain ⟨i, hi⟩ := Vs_iff.1 hz; exact hψR i hi)
  have e1 : ∫ z, dl C s k z * (φ - ψ) z = (∫ z, dl C s k z * φ z) - ∫ z, dl C s k z * ψ z := by
    rw [← integral_sub hiφ hiψ]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show dl C s k z * (φ z - ψ z) = _
    ring
  have e2 : ∫ z, dl C s k z * φ z = (∫ z, mc s k true z * φ₀ z) - ∫ z, mc s k false z * φ₀ z := by
    rw [h1.int QuantumZipper.isOpen_H (ph_diff hC h hS) (ph_inj hC h hS) (fun ζ hζ => ph_up hC h hS hζ),
      int_eq (v := df s k) φ₀.tsupport_subset fun ζ hζ => dl_ph hC h hS hζ]
    have hc : ∀ t, ContinuousOn (mc s k t) IGBlueprint.H := fun t z hz =>
      (mc_harm h t z hz).1.continuousAt.continuousWithinAt
    rw [← integral_sub
      (int_test QuantumZipper.isOpen_H (hc true) φ₀.contDiff.continuous φ₀.hasCompactSupport φ₀.tsupport_subset)
      (int_test QuantumZipper.isOpen_H (hc false) φ₀.contDiff.continuous φ₀.hasCompactSupport φ₀.tsupport_subset)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [df]
    ring
  have e3 : ∫ z, dl C s k z * ψ z =
      (∑ i, ∫ w, mn (chi k) (gp (C.A true) i) ((C.A true).d.w.mean k) (lf (C.A true) i) w * c i w) -
        ∑ i, ∫ w, mn (chi k) (gp (C.A false) i) ((C.A false).d.w.mean k) (lf (C.A false) i) w * c i w := by
    obtain ⟨ψi, h3, rfl⟩ := h2
    have hi : ∀ i, Integrable fun z => dl C s k z * ψi i z := fun i =>
      int_test hRo hdc (ψi i).contDiff.continuous (ψi i).hasCompactSupport ((h3 i).to_.trans (hψR i))
    have e4 : ∫ z, dl C s k z * (∑ i, ψi i) z = ∑ i, ∫ z, dl C s k z * ψi i z := by
      rw [← integral_finsetSum _ fun i _ => hi i]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [sum_test, Finset.mul_sum]
    rw [e4, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(h3 i).int slab.isOpen (gs_diff hC i) (gs_inj hC i) (gs_up hC i)]
    have hcs : tsupport (c i) ⊆ points slab := (c i).tsupport_subset
    have hm : ∀ t, ContinuousOn (mn (chi k) (gp (C.A t) i) ((C.A t).d.w.mean k) (lf (C.A t) i)) (points slab) :=
      fun t w hw => by
        obtain ⟨M, d1, -⟩ := dat (C.A t).d.w (C.A t).d.w k
        exact (mn_harm (gp_rail (hC.2.2.2.1 t) i) (lf_spec (hC.2.2.2.1 t) i) d1 w
          (slab_box hw)).1.continuousAt.continuousWithinAt
    rw [← integral_sub
      (int_test slab.isOpen (hm true) (c i).contDiff.continuous (c i).hasCompactSupport hcs)
      (int_test slab.isOpen (hm false) (c i).contDiff.continuous (c i).hasCompactSupport hcs)]
    show ∫ z, dl C s k (gf (C.A false) i z) * c i z = _
    rw [int_eq (v := dg C k i) hcs fun w hw => dl_gf hC h hS i (slab_box hw)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [dg]
    ring
  rw [e1, e2, e3]

end Two

end IGBlueprint.Lib.Wid.N11_1FinCap
