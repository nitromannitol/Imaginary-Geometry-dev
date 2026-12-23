import IGBlueprint.Lib.N11_4RnoWin
import IGBlueprint.Lib.N11_4RnoEdg
import IGBlueprint.Lib.N11_1RepConvCut

/-! # Node 11.4, `NearOrd`: the chart of the component off the record which holds a gate

`Pk` collects the chart of `RimStep` for the component of the gate `i`, its extension to the rails and the clock of the record. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory
open scoped NNReal ENNReal
open Filter
open Topology
open Set
open Metric
open Function
open InnerProductSpace
open IGBlueprint.Lib.N11_1FinAff (af)
open IGBlueprint.Lib.N11_1FinCov (box isOpen_box box_mono cells mem_cells cells_mono Gated)
open IGBlueprint.Lib.Wid.N11_1FinCov (exists_local)
open IGBlueprint.Lib.N11_1FinRail hiding E E_deriv E_im E_top Gt Gt.Fd Gt.casesOn Gt.ch Gt.diff_bd
  Gt.diff_le Gt.eq Gt.far Gt.gated Gt.maps Gt.mk Gt.rail Gt.rec Gt.recOn Lft Lft.arg Lft.casesOn
  Lft.cont Lft.le Lft.low Lft.mk Lft.mv_arg Lft.rail Lft.rec Lft.recOn Lft.top Pq_real Rail
  Rail.casesOn Rail.cf_ne Rail.cf_pos Rail.cf_real Rail.cont Rail.deriv_log Rail.diff Rail.dpos
  Rail.ds_ne Rail.far Rail.far_box Rail.far_up Rail.flip Rail.inj Rail.low_log Rail.mk Rail.mono
  Rail.mv_deriv Rail.mv_le Rail.mv_low Rail.mv_real Rail.nonneg Rail.rdiff Rail.real Rail.real0
  Rail.rec Rail.recOn Rail.rf_neg Rail.rinj Rail.rs_diff Rail.rs_q Rail.rs_real Rail.size
  Rail.top_cont Rail.top_ne Rail.up Rails Rails.bv Rails.casesOn Rails.good Rails.mk Rails.rec
  Rails.recOn Rails.top arg_pi ball_cell' ball_q ball_sub ball_wide be_harm be_le be_lim be_rail
  bot_tall box_low box_tall box_wide conj_low ct ct_inn deriv_turn duo_E edge edge_one exists_levels
  im_small inn inn_box inn_convex ka ka_pos lft_harm lift_close log_E lowBox low_closure low_tall
  mb_J mn_bounded mn_close mn_harm mn_rail mv_im mv_im_nonneg mv_le' mv_small neg_E q_box q_low qb
  rail_ne rail_ne_q real_box reg_bot reg_top rf_diff rf_im rf_norm seg_low sp sp_acc sp_lim sp_lim'
  sp_mem tall thT thT_box thT_cont thT_diff thT_norm thT_real th_box th_deriv th_diff th_eq th_norm
  th_real th_small top_path top_tall turn turn_box turn_diff turn_im turn_low turn_re turn_tall
  turn_turn turned_lim up_mem v2_bd v2_rail
open IGBlueprint.Lib.Wid.N11_1FinRail
open IGBlueprint.Lib.N11_1FinGeo hiding center_box ct_center gate_pt gate_rail gf gf_eq gf_mem gp
  gp_up mem_nearby nc_gf place_eq rect_eq withRails_eq zn
open IGBlueprint.Lib.Wid.N11_1FinGeo
open IGBlueprint.Lib.N11_1FinDefs hiding CapDensity Finish Row Start Starts Starts.bij Starts.bij'
  Starts.casesOn Starts.cont Starts.gen Starts.map Starts.mk Starts.rec Starts.recOn Starts.wall
  Starts.word Starts.zero exists_lft finish gp_maps initial joint lf nearby_congr obs pushT slab
  slab_box
open IGBlueprint.Lib.Wid.N11_1FinDefs
open IGBlueprint.Lib.N11_1FinCyc
open IGBlueprint.Lib.Wid.N11_1FinDec (Van)

namespace IGBlueprint.Lib.Wid.N11_4Rno

open IGBlueprint.Lib.N11_4Rno

open IGBlueprint.Lib.N11_3Fin (Sg realPt_inj small_near real_cl sameReading_symm)
open IGBlueprint.Lib.Wid.N11_3Fin (heights_of)
open IGBlueprint.Lib.N11_1FinCur (cutE)

variable [Tall]

open IGBlueprint
open IGBlueprint.Lib.N11_1Rep hiding Bank Dec Dn Kc Keep Law Law.casesOn Law.half Law.mk Law.off
  Law.prob Law.rec Law.recOn Law.run Near Ot Read Unif agrees_refl bankMatch bankMeans bank_quiet
  char_one conf_iff const_core core_closure core_cont core_half core_zero dec_up dn_meas excluded_eq
  exists_past exists_rd f_cont f_nc inj_f into_back into_cont kc_compact keep_meas law_ae law_zero
  off_zero ot_iff ot_meas read read_cut tr tr_bij tr_spec trace_core trace_phys trace_zero whole wn
  wn_H
open IGBlueprint.Lib.Wid.N11_1Rep
open IGBlueprint.Lib.N11_1RepNear hiding Ei Qd Qd_H Qd_comp Qd_dm Qd_off Qd_open Qd_swap Wd af_row
  band_int bb beta_zb cpt_one exists_edge exists_rail fc_Wd fc_tr gate_Qd gate_miss gate_off
  gated_mono hb_box ix ix_meas lft_ext low_near mb_box measurable_vals nc_Wd offCov_lim rail_ext
  resid_lim side_on slab_J slab_cells tall_closure top_near turn_box turn_tend vals van_of
open IGBlueprint.Lib.Wid.N11_1RepNear

variable {n : ℕ} {P P' : Partition n} {N : ℕ} {B δ k R : ℝ}

/-- The chart of the component off the record which holds the gate `i`, with the order of its boundary. -/
structure Pk (k cL cR : ℝ) (P : Partition n) (e : Curve) (i : Fin n) (m : ℂ → ℝ) where
  a : Stage
  T : ℝ≥0∞
  Y : ℂ → ℂ
  b : ℂ → ℝ
  l : ℂ → ℝ
  Bad : Finset ℝ
  ht : ℝ → ℝ
  G : ℝ → Sph
  θ : ℝ → ℝ≥0
  L : Set ℝ
  R : Set ℝ
  Pt : ℂ → ℂ
  κ : ℝ≥0 → ℝ
  fine : Fine P.d.w a
  le : T ≤ a.life
  cut : e.map P.core = cutE a T
  cl : (cutE a T).trace ⊆ closure half
  miss : ∀ z ∈ tall, pt (gp P i z) ∉ (cutE a T).trace
  rim : Rim k cL cR P.d.w a T (connectedComponentIn (off (cutE a T)) (gp P i rCenter)) m Y b l Bad ht G θ L R
  rail : Rail Pt
  ext : EqOn Pt (Y ∘ gp P i) (box J 0 Hh)
  lft : Lft Pt fun z => l (gp P i z) + lf P i z
  vis : Visit (P.physical e) a T P.d.f κ

variable {e : Curve} {i : Fin n} {K : Measure HField} {m : ℂ → ℝ} {cL cR : ℝ}

/-- **The chart exists.** -/
theorem exists_pk (h : P.valid N B δ) (hL : Law k P e K m) (i : Fin n)
    (hR : ∀ (w : Word) (a : Stage) (T : ℝ≥0∞) (m : ℂ → ℝ), w.ready → Fine w a →
      T ≤ a.life → Mean k w a T m → ∀ z₀ ∈ off (cutE a T), ∃ Y b l Bad h G θ L R,
        Rim k cL cR w a T (connectedComponentIn (off (cutE a T)) z₀) m Y b l Bad h G θ L R) : Nonempty (Pk k cL cR P e i m) := by
  obtain ⟨a, T, hf, hT, hc, hm, -⟩ := hL.run
  have hR0 := gp_rail h i
  have hlf := lf_spec h i
  have hmiss : ∀ z ∈ tall, pt (gp P i z) ∉ (cutE a T).trace := fun z hz => by
    rw [← hc]; exact gate_miss h hL.off i hz
  have hSo : IsOpen (off (cutE a T)) := isOpen_ofc _
  have hgS : ∀ z ∈ box J 0 Hh, gp P i z ∈ off (cutE a T) := fun z hz => ⟨gp_up h i hz, hmiss z (box_tall hz)⟩
  obtain ⟨Y, b, l, Bad, ht, G, θ, L, R, hr⟩ := hR P.d.w a T m h.1.1 hf hT hm _ (hgS _ center_box)
  set O := connectedComponentIn (off (cutE a T)) (gp P i rCenter) with hO
  have hs := hr.side
  have hrt : ∀ p : ℂ, p.re ∈ J → (p.im = 0 ∨ p.im = Hh) → p ∈ tall := fun p h1 h2 =>
    ⟨h1, by rcases h2 with h | h <;> rw [h] <;> norm_num⟩
  have hreal : ∀ p : ℂ, p.re ∈ J → (p.im = 0 ∨ p.im = Hh) → gp P i p = (((gp P i p).re : ℝ) : ℂ) := fun p h1 h2 =>
    Complex.ext rfl (by rw [Complex.ofReal_im]; exact hR0.real p h1 h2)
  have hgO : ∀ z ∈ box J 0 Hh, gp P i z ∈ O := fun z hz => by
    have h1 : IsPreconnected (gp P i '' box J 0 Hh) :=
      (convex_box (convex_Ioo _ _) 0 Hh).isPreconnected.image _ hR0.diff.continuousOn
    exact h1.subset_connectedComponentIn (mem_image_of_mem _ center_box)
      (by rintro _ ⟨w, hw, rfl⟩; exact hgS w hw) (mem_image_of_mem _ hz)
  have hOo : IsOpen O := hSo.connectedComponentIn
  have hfree : ∀ p : ℂ, p.re ∈ J → (p.im = 0 ∨ p.im = Hh) → _ := fun p h1 h2 =>
    hs.free (gp P i p).re (by
      rw [← hreal p h1 h2]
      have h3 : gp P i p ∈ closure (gp P i '' box J 0 Hh) :=
        ((hR0.cont p (hrt p h1 h2)).mono box_tall).mem_closure_image (tall_closure (hrt p h1 h2))
      exact closure_mono (by rintro _ ⟨w, hw, rfl⟩; exact hgO w hw) h3) (by
        have := hmiss p (hrt p h1 h2)
        rwa [hreal p h1 h2] at this)
  obtain ⟨Pt, hPt, he⟩ := rail_ext (Y := Y) hR0 hgO hs.diff hs.bij.injOn (fun z hz => hs.bij.mapsTo hz)
    fun p h1 h2 => by
      obtain ⟨-, r, hr, h3, Yh, h4, h5, h6, h7⟩ := hfree p h1 h2
      exact ⟨r, Yh, ⟨hr, h4, h5, h6, h7, fun z hz => hs.bij.mapsTo (h3 hz)⟩, h3⟩
  have hLt := lft_ext (l := l) hR0 he hgO hOo hs.diff hs.lift.1 hs.lift.2 hlf fun p h1 h2 => (hfree p h1 (Or.inl h2)).1
  have hcl : (cutE a T).trace ⊆ closure half := by
    rw [← hc, trace_core h hL.half]
    rintro _ ⟨u, hu, rfl⟩
    exact core_closure h (hL.half hu)
  obtain ⟨κ, hκ⟩ := exists_visit hf hT (f_cont h) hcl
  have hph : P.physical e = (cutE a T).map P.d.f := by
    rw [← hc]
    exact (N17_2Chart.map_map isClosed_closure.isCompact isClosed_closure.isCompact hL.half (core_cont h) (core_closure h) (f_cont h)).symm
  exact ⟨⟨a, T, Y, b, l, Bad, ht, G, θ, L, R, Pt, κ, hf, hT, hc, hcl, hmiss, hr, hPt, he, hLt, hph ▸ hκ⟩⟩

namespace Pk

variable (A : Pk k cL cR P e i m)

/-- The component. -/
def S : Set ℂ := connectedComponentIn (off (cutE A.a A.T)) (gp P i rCenter)

/-- Its picture in the physical plane. -/
def Q : Set ℂ := fc P.d '' A.S

/-- The chart of the picture. -/
def M : ℂ → ℂ := A.Y ∘ nc P.d

/-- The boundary, with the short name of the component. -/
theorem rm : Rim k cL cR P.d.w A.a A.T A.S m A.Y A.b A.l A.Bad A.ht A.G A.θ A.L A.R := A.rim

theorem S_open : IsOpen A.S := (isOpen_ofc _).connectedComponentIn

theorem S_off : A.S ⊆ off (cutE A.a A.T) := connectedComponentIn_subset _ _

theorem S_H : A.S ⊆ H := A.S_off.trans (off_H _)

theorem gp_S (h : P.valid N B δ) {z : ℂ} (hz : z ∈ box J 0 Hh) : gp P i z ∈ A.S := by
  have h1 : IsPreconnected (gp P i '' box J 0 Hh) :=
    (convex_box (convex_Ioo _ _) 0 Hh).isPreconnected.image _ (gp_rail h i).diff.continuousOn
  exact h1.subset_connectedComponentIn (mem_image_of_mem _ center_box)
    (by rintro _ ⟨w, hw, rfl⟩; exact ⟨gp_up h i hw, A.miss w (box_tall hw)⟩) (mem_image_of_mem _ hz)

theorem Q_dm : A.Q ⊆ dm P.d := image_mono A.S_H

theorem Q_Qd : A.Q ⊆ Qd P e := by unfold Qd; rw [A.cut]; exact image_mono A.S_off

theorem nc_S (h : P.valid N B δ) {z : ℂ} (hz : z ∈ A.Q) : nc P.d z ∈ A.S := by
  obtain ⟨w, hw, rfl⟩ := hz
  rwa [nc_fc h.1 (A.S_H hw)]

theorem Q_cht (h : P.valid N B δ) : Cht A.Q A.M where
  op := (QuantumZipper.CA.univalentOPH A.S_open ((fc_diff h.1).mono A.S_H) ((fc_inj h.1).mono A.S_H)).open_target
  diff := A.rim.side.diff.comp ((nc_cht h.1).diff.mono A.Q_dm) fun z hz => A.nc_S h hz
  inj z hz w hw e := (nc_cht h.1).inj (A.Q_dm hz) (A.Q_dm hw) (A.rim.side.bij.injOn (A.nc_S h hz) (A.nc_S h hw) e)
  up z hz := A.rim.side.bij.mapsTo (A.nc_S h hz)
  prop K hK hKc := by
    have h1 : ∀ v ∈ K, invFunOn A.Y A.S v ∈ A.S := fun v hv => invFunOn_mem (A.rim.side.bij.surjOn (hK hv))
    have h2 := inv_diff A.S_open A.rim.side.diff A.rim.side.bij.injOn
    rw [show A.Y '' A.S = H from A.rim.side.bij.image_eq] at h2
    refine ⟨fc P.d '' (invFunOn A.Y A.S '' K), image_mono (by rintro _ ⟨v, hv, rfl⟩; exact h1 v hv), ?_, fun z hz hzK => ?_⟩
    · refine (hKc.image_of_continuousOn (h2.continuousOn.mono hK)).image_of_continuousOn ((fc_diff h.1).continuousOn.mono ?_)
      rintro _ ⟨v, hv, rfl⟩; exact A.S_H (h1 v hv)
    · exact ⟨_, mem_image_of_mem _ hzK, by
        rw [show invFunOn A.Y A.S (A.M z) = nc P.d z from inv_Y A.rm (A.nc_S h hz), fc_nc (A.Q_dm hz)]⟩

theorem gt (h : P.valid N B δ) : Gt A.Q A.M (gf P i) A.Pt where
  ch := A.Q_cht h
  maps z hz := ⟨_, A.gp_S h hz, (gf_eq h i (box_tall hz)).symm⟩
  Fd := gf_diff h i
  eq z hz := by rw [A.ext hz]; show A.Y (gp P i z) = A.Y (nc P.d (gf P i z)); rw [nc_gf h i hz]
  rail := A.rail

/-- The path is off the component. -/
theorem path_off {s : ℝ≥0} (hs : (s : ℝ≥0∞) ≤ A.T) : A.a.η s ∉ A.S := fun h => (A.S_off h).2 (by
  exact (N11_1Rep.pt_mem_cut A.fine A.le _).2 ⟨s, hs, rfl⟩)

/-- **The points of the rails are free**, with the heights of the word. -/
theorem rail_free (h : P.valid N B δ) {p : ℂ} (h1 : p.re ∈ J) (h2 : p.im = 0 ∨ p.im = Hh) :
    A.G (A.Pt p).re = realPt (gp P i p).re ∧ (A.Pt p).re ∉ A.Bad ∧ (A.Pt p).re ∉ A.L ∪ A.R ∧
      A.ht (A.Pt p).re = P.d.w.heights k (gp P i p).re := by
  have hpt := rail_tall h1 h2
  have hnb := rail_nb hpt
  have e1 : A.Pt p = (((A.Pt p).re : ℝ) : ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im]; exact A.rail.real p h1 h2)
  have e2 : gp P i p = (((gp P i p).re : ℝ) : ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im]; exact (gp_rail h i).real p h1 h2)
  have hG : A.G (A.Pt p).re = realPt (gp P i p).re := by
    have h3 : Tendsto A.Pt (𝓝[box J 0 Hh] p) (𝓝[H] (((A.Pt p).re : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with z hz using A.rail.up z hz⟩
      rw [← e1]
      exact (A.rail.cont p hpt).mono box_tall
    have h4 : Tendsto (gp P i) (𝓝[box J 0 Hh] p) (𝓝 (((gp P i p).re : ℝ) : ℂ)) := by
      rw [← e2]; exact ((gp_rail h i).cont p hpt).mono box_tall
    refine tendsto_nhds_unique ((A.rm.land _).comp h3) (Tendsto.congr' ?_ (pt_open.continuous.continuousAt.tendsto.comp h4))
    filter_upwards [self_mem_nhdsWithin] with z hz
    show pt (gp P i z) = pt (invFunOn A.Y A.S (A.Pt z))
    rw [A.ext hz, Function.comp_apply, inv_Y A.rm (A.gp_S h hz)]
  obtain ⟨s, a1, a2, a3⟩ := rail_pt h i h1 h2
  have hB : (A.Pt p).re ∉ A.Bad := fun hb => by
    rcases A.rim.bad _ hb _ hG with h3 | h3
    · exact a3 h3
    · refine A.miss p hpt ?_
      rw [e2]; exact h3
  have hLR : (A.Pt p).re ∉ A.L ∪ A.R := fun hs => by
    obtain ⟨-, h2, h3, -⟩ := A.rim.strand _ hB hs
    refine A.miss p hpt ((N11_1Rep.pt_mem_cut A.fine A.le _).2 ⟨_, h2.le, ?_⟩)
    refine pt_inj (h3.symm.trans (hG.trans ?_))
    exact congrArg pt e2.symm
  refine ⟨hG, hB, hLR, ?_⟩
  obtain ⟨v, b1, -, -, b4⟩ := A.rim.free _ hB (fun hh => hLR (Or.inl hh)) fun hh => hLR (Or.inr hh)
  rw [b4, realPt_inj (b1.symm.trans hG)]

end Pk

end IGBlueprint.Lib.Wid.N11_4Rno
