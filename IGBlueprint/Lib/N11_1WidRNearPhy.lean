import IGBlueprint.Lib.N11_1RepNearPhy
import IGBlueprint.Lib.N11_1WidRNearMea
import IGBlueprint.Lib.N11_1WidGeo
import IGBlueprint.Lib.N11_1WidClose

/-! # Node 11.1 for wider gates, `Near`: the difference of the means in the physical domain -/

set_option autoImplicit false
noncomputable section

open MeasureTheory
open Filter
open Topology
open Set
open Metric
open InnerProductSpace
open scoped NNReal ENNReal
open QuantumZipper.CA.Koebe (koebeDistExp koebeDistExp_pos)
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
  Starts.word Starts.zero exists_lft gp_maps initial joint lf nearby_congr obs pushT slab slab_box
open IGBlueprint.Lib.Wid.N11_1FinDefs

namespace IGBlueprint.Lib.Wid.N11_1RepNear

open IGBlueprint.Lib.N11_1RepNear

variable [Tall]

open IGBlueprint
open IGBlueprint.Lib.N11_1Rep hiding Bank Law Law.casesOn Law.half Law.mk Law.off Law.prob Law.rec
  Law.recOn Law.run Near Read Unif bankMatch bankMeans bank_quiet core_closure core_cont core_half
  core_zero f_cont f_nc inj_f off_zero tr tr_bij tr_spec trace_core trace_phys trace_zero whole wn
  wn_H
open IGBlueprint.Lib.Wid.N11_1Rep

variable {n : ℕ} {P P' : Partition n} {N : ℕ} {B δ k R : ℝ} {e e' : Curve} {K K' : Measure HField} {m m' : ℂ → ℝ}

/-- Points in the open band. -/
theorem band_int (h : P.valid N B δ) (i : Fin n) {z : ℂ} (hz : z ≠ 0)
    (hl : |lv (Real.log ‖gf P i rCenter‖) z| < R) : pt z ∈ interior (P.nearby R) := by
  set l := Real.log ‖gf P i rCenter‖ with hl'
  have hc : ∀ w : ℂ, w ≠ 0 → ContinuousAt (fun w : ℂ => |lv l w|) w := fun w hw =>
    (((Real.continuousAt_log (norm_ne_zero_iff.2 hw)).comp continuous_norm.continuousAt).sub continuousAt_const).abs
  have ho : IsOpen {w : ℂ | w ≠ 0 ∧ |lv l w| < R} := isOpen_iff_mem_nhds.2 fun w hw =>
    inter_mem (isOpen_ne.mem_nhds hw.1) ((hc w hw.1).eventually (gt_mem_nhds hw.2))
  refine mem_interior.2 ⟨pt '' {w : ℂ | w ≠ 0 ∧ |lv l w| < R}, ?_, pt_open.isOpenMap _ ho, ⟨z, ⟨hz, hl⟩, rfl⟩⟩
  rintro _ ⟨w, hw, rfl⟩
  exact (mem_nearby h hw.1).2 ⟨i, hw.2.le⟩

/-- The points of the window. -/
def Wd (P : Partition n) (Z : Region) (e : Curve) : Set ℂ := wn P Z \ pt ⁻¹' (e.map P.core).trace

theorem nc_Wd (h : P.valid N B δ) {Z : Region} {z : ℂ} (hz : z ∈ Qd P e) (hZ : pt z ∈ interior Z) :
    nc P.d z ∈ Wd P Z e := by
  obtain ⟨w, hw, rfl⟩ := hz
  rw [nc_fc h.1 hw.1]
  refine ⟨⟨hw.1, mem_preimage.2 ?_⟩, hw.2⟩
  rw [Function.comp_apply, (fc_pt h.1 hw.1).1]; exact hZ

theorem fc_Wd (h : P.valid N B δ) {Z : Region} {w : ℂ} (hw : w ∈ Wd P Z e) :
    fc P.d w ∈ Qd P e ∧ pt (fc P.d w) ∈ interior Z :=
  ⟨⟨w, ⟨hw.1.1, hw.2⟩, rfl⟩, by have := hw.1.2; rwa [mem_preimage, Function.comp_apply, (fc_pt h.1 hw.1.1).1] at this⟩

/-- The change of the charts is the identity in the physical domain. -/
theorem fc_tr (h : P.valid N B δ) (h' : P'.valid N B δ) {Z : Region} (hr : P.d.region ∩ Z = P'.d.region ∩ Z)
    {w : ℂ} (hw : w ∈ wn P Z) : tr P P' w ∈ H ∧ fc P'.d (tr P P' w) = fc P.d w := by
  have h1 : P.d.f (pt w) ∈ P'.d.region :=
    (hr.subset ⟨mem_image_of_mem _ (mem_image_of_mem _ hw.1), interior_subset hw.2⟩).1
  obtain ⟨a, b⟩ := tr_spec h' h1
  refine ⟨a, pt_inj ?_⟩
  rw [← (fc_pt h'.1 a).1, b, (fc_pt h.1 hw.1).1]

theorem Qd_swap (h : P.valid N B δ) (h' : P'.valid N B δ) {Z : Region} (hr : P.d.region ∩ Z = P'.d.region ∩ Z)
    (hb : BijOn (tr P P') (Wd P Z e) (Wd P' Z e')) {z : ℂ} (hZ : pt z ∈ interior Z) :
    (z ∈ Qd P e → z ∈ Qd P' e' ∧ nc P'.d z = tr P P' (nc P.d z)) ∧ (z ∈ Qd P' e' → z ∈ Qd P e) := by
  constructor
  · intro hz
    have h1 := nc_Wd h hz hZ
    have h2 := hb.mapsTo h1
    have h3 := fc_tr h h' hr h1.1
    rw [fc_nc (Qd_dm e hz)] at h3
    refine ⟨h3.2 ▸ (fc_Wd h' h2).1, ?_⟩
    have h4 := nc_fc h'.1 h3.1
    rwa [h3.2] at h4
  · intro hz
    obtain ⟨w, hw, he⟩ := hb.surjOn (nc_Wd h' hz hZ)
    have h3 := fc_tr h h' hr hw.1
    rw [he, fc_nc (Qd_dm e' hz)] at h3
    exact h3.2 ▸ (fc_Wd h hw).1

theorem Qd_off (h : P.valid N B δ) {z : ℂ} (hz : z ∈ Qd P e) : nc P.d z ∈ off (e.map P.core) := by
  obtain ⟨w, hw, rfl⟩ := hz
  rwa [nc_fc h.1 hw.1]

/-- The components of the physical domain off the record are simply connected. -/
theorem Qd_comp (h : P.valid N B δ) (hL : Law k P e K m) {z : ℂ} (hz : z ∈ Qd P e) : ∃ Φ : ℂ → ℂ,
    DifferentiableOn ℂ Φ H ∧ InjOn Φ H ∧ Φ '' H = connectedComponentIn (Qd P e) z := by
  obtain ⟨st, T, -, -, hc, hm, -⟩ := hL.run
  have hw := Qd_off h hz
  have hwz : fc P.d (nc P.d z) = z := fc_nc (Qd_dm e hz)
  have hnd : DifferentiableOn ℂ (nc P.d) (Qd P e) := (inv_diff QuantumZipper.isOpen_H (fc_diff h.1) (fc_inj h.1)).mono
    (Qd_dm e)
  have hS := isOpen_ofc (e.map P.core)
  have hSd : DifferentiableOn ℂ (fc P.d) (off (e.map P.core)) := (fc_diff h.1).mono (off_H _)
  unfold Qd at hz hnd ⊢
  rw [hc] at hw hz hnd hS hSd ⊢
  set S := off (N11_1FinCur.cutE st T)
  obtain ⟨Y, b, l, Bad, g, hs⟩ := hm.side _ hw
  set O := connectedComponentIn S (nc P.d z) with hO
  have hOS : O ⊆ S := connectedComponentIn_subset _ _
  have hOo : IsOpen O := hS.connectedComponentIn
  have himg : fc P.d '' O = connectedComponentIn (fc P.d '' S) z := by
    refine Subset.antisymm ?_ ?_
    · refine (isPreconnected_connectedComponentIn.image _ (hSd.continuousOn.mono hOS)).subset_connectedComponentIn
        ⟨_, mem_connectedComponentIn hw, hwz⟩ (image_mono hOS)
    · have h1 : nc P.d '' connectedComponentIn (fc P.d '' S) z ⊆ O := by
        refine (isPreconnected_connectedComponentIn.image _ (hnd.continuousOn.mono
          (by have := connectedComponentIn_subset (fc P.d '' S) z; exact this))).subset_connectedComponentIn
          (mem_image_of_mem _ (mem_connectedComponentIn hz)) ?_
        rintro _ ⟨v, hv, rfl⟩
        obtain ⟨u, hu, rfl⟩ := connectedComponentIn_subset _ _ hv
        rwa [nc_fc h.1 hu.1]
      intro v hv
      refine ⟨nc P.d v, h1 (mem_image_of_mem _ hv), ?_⟩
      obtain ⟨u, hu, rfl⟩ := connectedComponentIn_subset _ _ hv
      rw [nc_fc h.1 hu.1]
  have hinv := inv_diff hOo hs.diff hs.bij.injOn
  rw [hs.bij.image_eq] at hinv
  have hmem : ∀ v ∈ H, Function.invFunOn Y O v ∈ O := fun v hv =>
    Function.invFunOn_mem (by have := hs.bij.surjOn hv; exact this)
  have heq : ∀ v ∈ H, Y (Function.invFunOn Y O v) = v := fun v hv =>
    Function.invFunOn_eq (by have := hs.bij.surjOn hv; exact this)
  refine ⟨fc P.d ∘ Function.invFunOn Y O, hSd.comp hinv fun v hv => hOS (hmem v hv), fun u hu v hv e => ?_, ?_⟩
  · have h1 := (fc_inj h.1) (hOS (hmem u hu)).1 (hOS (hmem v hv)).1 e
    rw [← heq u hu, h1, heq v hv]
  · rw [image_comp, ← himg]
    congr 1
    refine Subset.antisymm (by rintro _ ⟨v, hv, rfl⟩; exact hmem v hv) fun u hu => ⟨Y u, hs.bij.mapsTo hu, ?_⟩
    exact hs.bij.injOn (hmem _ (hs.bij.mapsTo hu)) hu (heq _ (hs.bij.mapsTo hu))

end IGBlueprint.Lib.Wid.N11_1RepNear
