import IGBlueprint.Lib.N11_4SdmTwn
import IGBlueprint.Lib.N11_4SdmFld
import IGBlueprint.Lib.N11_4SdmPar
import IGBlueprint.Lib.N11_4GateFin
import IGBlueprint.Lib.N11_4RnoRim

/-! # Node 11.4, seen twins: `SeenNear` from three statements on one chord

`ReadWhole`, `ReadCut`: the boundary of the component of the gate, read in the chord itself or in the chord after a cut. `PieceStep`: the domain after a cut
is a component. `twin_van`: the means in the gate are close. -/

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

namespace IGBlueprint.Lib.Wid.N11_4Sdm

open IGBlueprint.Lib.N11_4Rno
open IGBlueprint.Lib.Wid.N11_4Rno
open IGBlueprint.Lib.N11_4Sdm (AfterPart CutAt Twn SeenNear grow lim_thin land_cont lim_pt mem_ballR SameRim SameSide seenOf)

open IGBlueprint.Lib.N11_3Fin (Sg realPt_inj small_near real_cl sameReading_symm)
open IGBlueprint.Lib.Wid.N11_3Fin (heights_of)
open IGBlueprint.Lib.N11_1FinCur (cutE)
open IGBlueprint.Lib.Wid.N11_1FinCov (pc pc_clop)
open IGBlueprint.Lib.N11_4Rno (cSide)
open IGBlueprint.Lib.N11_4Rdm2 (InOrder TwinTall NearOrd)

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

variable {k B B' cL cR l R δ : ℝ} {N : ℕ} {P P' : Partition 1} {e e' : Curve} {g g' : ChordData} {τ τ' : Curve} {O : Set ℂ} {c : Sph} {m m' : ℂ → ℝ}

/-! ### The three statements on one chord -/

/-- `g` is the chord `d` after a part of the stroke `σ` (possibly none), and `τ` is the rest of `σ`, by times. -/
def Rest (d : ChordData) (σ : Curve) (g : ChordData) (τ : Curve) : Prop :=
  (g = d ∧ τ = σ) ∨ ∃ (a : Stage) (t : ℝ≥0) (θ : ℝ), Fine d.w a ∧ 0 < t ∧ (t : ℝ≥0∞) ≤ a.life ∧ θ ∈ unitInterval ∧ σ.part 0 θ = (a.segment t).map d.f ∧
    σ.part θ 1 = τ ∧ g = ⟨a.reword d.w t, d.f ∘ a.zipChart t⟩

/-- The boundary of the component of the gate off the record is read in the chord `g` and in the rest `τ` of the record. -/
def Reads (k B : ℝ) (P : Partition 1) (e : Curve) (m : ℂ → ℝ) (g : ChordData) (τ : Curve) : Prop :=
  ∃ A : Rdr k (lam k * (1 + B)) (cSide k Real.pi) (cSide k 0) (gf P 0) (Ei k P m 0) g τ, A.Q = connectedComponentIn (Qd P e) (gf P 0 rCenter)

omit [Tall] in
/-- **(S1) The whole record.** -/
def ReadWhole : Prop := ∀ [Tall] (k δ B : ℝ) (N : ℕ) (P : Partition 1) (e : Curve) (K : Measure HField) (m : ℂ → ℝ), ordinary k → 0 < δ → 0 < B →
  P.valid N B δ → Law k P e K m → Reads k B P e m P.d (P.physical e)

omit [Tall] in
/-- **(S2) A cut record**, seen from the domain after the cut. -/
def ReadCut : Prop := ∀ [Tall] (k δ B : ℝ) (N : ℕ) (P : Partition 1) (e : Curve) (K : Measure HField) (m : ℂ → ℝ), ordinary k → 0 < δ → 0 < B →
  P.valid N B δ → Law k P e K m → ∀ (a : Stage) (t : ℝ≥0) (θ : ℝ), Fine P.d.w a → 0 < t → (t : ℝ≥0∞) ≤ a.life → θ ∈ unitInterval →
    (P.physical e).part 0 θ = (a.segment t).map P.d.f → P.place 0 rCenter ∈ (P.d.f ∘ a.zipChart t) '' half →
    Reads k B P e m ⟨a.reword P.d.w t, P.d.f ∘ a.zipChart t⟩ ((P.physical e).part θ 1)

omit [Tall] in
/-- **(S3) The domain after a cut** is a component. Up to the life of the stage; for `t < a.life` this is `left_sub`, `left_disj`, `left_absorb`. -/
def PieceStep : Prop := ∀ (d : ChordData) (a : Stage) (t : ℝ≥0), d.good → Fine d.w a → 0 < t → (t : ℝ≥0∞) ≤ a.life →
  (d.f ∘ a.zipChart t) '' half ⊆ d.region ∧ Disjoint ((d.f ∘ a.zipChart t) '' half) ((a.segment t).map d.f).trace ∧
    ∀ A : Set Sph, IsPreconnected A → A ⊆ d.region → Disjoint A ((a.segment t).map d.f).trace → (A ∩ (d.f ∘ a.zipChart t) '' half).Nonempty →
      A ⊆ (d.f ∘ a.zipChart t) '' half

/-! ### The two notions of a cut -/

omit [Tall] in
theorem part_all (c : Curve) : c.part 0 1 = c := by
  refine Eq.trans ?_ (N42_1Fin.ofFun_run c)
  unfold Curve.part
  congr 1; funext s; congr 1; ring

omit [Tall] in
theorem part_nil (c : Curve) : c.part 0 0 = Curve.const (c.run 0) := by
  unfold Curve.part Curve.const
  congr 1; funext s; congr 1; ring

omit [Tall] in
theorem part_end (c : Curve) : c.part 1 1 = Curve.const (c.run 1) := by
  unfold Curve.part Curve.const
  congr 1; funext s; congr 1; ring

omit [Tall] in
theorem eq_const {c : Curve} (h : ∀ x ∈ unitInterval, c.run x = c.run 0) : c = Curve.const (c.run 0) := by
  have h1 : ∀ u : unitInterval, c.rep u = c.run 0 := fun u => by rw [← N17_2Chart.run_coe]; exact h u u.2
  have h2 := N42_1Fin.ofRaw_trivial (p := c.rep) fun u => (h1 u).trans (h1 0).symm
  rw [N17_2Chart.ofRaw_rep, h1 0] at h2
  exact h2

omit [Tall] in
theorem trace_split {σ : Curve} {θ : ℝ} (h : θ ∈ unitInterval) : σ.trace = (σ.part 0 θ).trace ∪ (σ.part θ 1).trace := by
  rw [N15_1.trace_part σ le_rfl h.1 h.2, N15_1.trace_part σ h.1 h.2 le_rfl, ← image_union, Icc_union_Icc_eq_Icc h.1 h.2]; rfl

omit [Tall] in
theorem rest_of_part {d : ChordData} {σ : Curve} (h : AfterPart d σ g) : ∃ τ, Rest d σ g τ := by
  rcases h with h | ⟨a, t, h1, h2, h3, ⟨θ, h4, h5⟩, h6⟩
  · exact ⟨σ, Or.inl ⟨h, rfl⟩⟩
  · exact ⟨σ.part θ 1, Or.inr ⟨a, t, θ, h1, h2, h3, h4, h5, rfl, h6⟩⟩

omit [Tall] in
theorem rest_of_cut {d : ChordData} {σ : Curve} (h : CutAt d σ g τ) : Rest d σ g τ := by
  rcases h with h | ⟨a, t, h1, h2, h3, h4, h5, h6⟩
  · exact Or.inl h
  · refine Or.inr ⟨a, t, ?_⟩
    by_cases hc : ∃ y ∈ unitInterval, τ.run y ≠ τ.run 0
    · by_cases ha : ∃ x ∈ unitInterval, ((a.segment t).map d.f).run x ≠ ((a.segment t).map d.f).run 0
      · obtain ⟨θ, k1, k2, k3, k4⟩ := N11_4Gate.join_parts' h4 ha hc
        exact ⟨θ, h1, h2, h3, ⟨k1, k2⟩, h5 ▸ k3, h5 ▸ k4, h6⟩
      · -- the first part is constant
        push Not at ha
        have e0 : ((a.segment t).map d.f).run 0 = τ.start := (ha 1 ⟨zero_le_one, le_rfl⟩).symm.trans h4
        have e1 : (a.segment t).map d.f = Curve.const τ.start := by rw [← e0]; exact eq_const ha
        have e2 : σ = τ := by rw [h5, e1]; exact N7_4Fin.const_join_all τ
        refine ⟨0, h1, h2, h3, ⟨le_rfl, zero_le_one⟩, ?_, ?_, h6⟩
        · rw [e1, e2]; exact part_nil τ
        · rw [e2]; exact part_all τ
    · push Not at hc
      have e1 : τ = Curve.const ((a.segment t).map d.f).finish := by rw [h4]; exact eq_const hc
      have e2 : σ = (a.segment t).map d.f := by rw [h5]; nth_rw 1 [e1]; exact N8_4Fin.join_const _
      refine ⟨1, h1, h2, h3, ⟨zero_le_one, le_rfl⟩, ?_, ?_, h6⟩
      · rw [part_all, e2]
      · rw [e2, e1]; exact part_end _

/-- What a cut chord has: its domain is a component of the rest. -/
structure Facts (d : ChordData) (σ : Curve) (g : ChordData) (τ : Curve) : Prop where
  tr : τ.trace ⊆ σ.trace
  sub : g.region \ τ.trace ⊆ d.region \ σ.trace
  abs : ∀ A : Set Sph, IsPreconnected A → A ⊆ d.region \ σ.trace → (A ∩ g.region).Nonempty → A ⊆ g.region

omit [Tall] in
theorem facts_of (h3 : PieceStep) {d : ChordData} (hd : d.good) {σ : Curve} (h : Rest d σ g τ) : Facts d σ g τ := by
  rcases h with ⟨rfl, rfl⟩ | ⟨a, t, θ, h1, h2, h4, h5, h6, rfl, rfl⟩
  · exact ⟨subset_rfl, subset_rfl, fun A _ hA _ => hA.trans sdiff_subset⟩
  · obtain ⟨k1, k2, k3⟩ := h3 d a t hd h1 h2 h4
    have ht := trace_split (σ := σ) h5
    refine ⟨ht ▸ subset_union_right, fun p hp => ⟨k1 hp.1, ?_⟩, fun A hA hAs hAn => ?_⟩
    · rw [ht, h6]; exact fun h => h.elim (disjoint_left.1 k2 hp.1) hp.2
    · refine k3 A hA (hAs.trans sdiff_subset) (disjoint_left.2 fun p hp hp' => (hAs hp).2 ?_) hAn
      rw [ht, h6]; exact Or.inl hp'

theorem reads_of (h1 : ReadWhole) (h2 : ReadCut) {K : Measure HField} (hk : ordinary k) (hδ : 0 < δ) (hB : 0 < B) (h : P.valid N B δ)
    (hL : Law k P e K m) (hr : Rest P.d (P.physical e) g τ) (hc : P.place 0 rCenter ∈ g.region) : Reads k B P e m g τ := by
  rcases hr with ⟨rfl, rfl⟩ | ⟨a, t, θ, c1, c2, c3, c4, c5, rfl, rfl⟩
  · exact h1 k δ B N P e K m hk hδ hB h hL
  · exact h2 k δ B N P e K m hk hδ hB h hL a t θ c1 c2 c3 c4 c5 hc

/-! ### The pieces of the band -/

theorem pt_Qd (h : P.valid N B δ) (he : e.trace ⊆ closure half) : pt '' Qd P e = P.d.region \ (P.physical e).trace := by
  rw [trace_phys h he]
  ext p
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    have hzH : z ∈ H := off_H _ hz
    refine ⟨by rw [← (fc_pt h.1 hzH).1]; exact mem_image_of_mem _ (mem_image_of_mem _ hzH), ?_⟩
    rintro ⟨u, hu, e1⟩
    have hucl : u ∈ closure half := by
      rw [trace_core h he] at hu
      obtain ⟨v, hv, rfl⟩ := hu
      exact core_closure h (he hv)
    rw [← (fc_pt h.1 hzH).1] at e1
    have hur : u ∈ half := bd_region h.1 hucl (by rw [e1]; exact mem_image_of_mem _ (mem_image_of_mem _ hzH))
    have e2 : u = pt z := h.1.2.1.1.2.2.1.injOn hur (mem_image_of_mem _ hzH) e1
    rw [e2] at hu; exact hz.2 hu
  · rintro ⟨⟨_, ⟨z, hz, rfl⟩, rfl⟩, h2⟩
    exact ⟨fc P.d z, ⟨z, ⟨hz, fun h3 => h2 ⟨_, h3, rfl⟩⟩, rfl⟩, ((fc_pt h.1 hz).1).symm⟩

omit [Tall] in
theorem band_val {p : Sph} {l r : ℝ} (h : p ∈ band l r) : ∃ z : ℂ, p = pt z ∧ z ≠ 0 ∧ |Real.log ‖z‖ - l| ≤ r := by
  obtain ⟨h1, h2⟩ := h
  have hp : p ≠ pole := fun e => h1 (Or.inl e)
  obtain ⟨z, rfl⟩ : ∃ z, p = pt z := ⟨value p, (pt_value hp).symm⟩
  have h0 : pt z ≠ pt 0 := fun e => h2 (Or.inl e)
  refine ⟨z, rfl, fun e => h0 (by rw [e]), abs_le.2 ⟨?_, ?_⟩⟩
  · have := not_lt.1 fun h3 => h2 (Or.inr ⟨hp, h3⟩)
    change l - r ≤ Real.log ‖z‖ at this; linarith
  · have := not_lt.1 fun h3 => h1 (Or.inr ⟨h0, h3⟩)
    change Real.log ‖z‖ ≤ l + r at this; linarith

/-- A seat of a rail in the piece of the band. -/
theorem seat_of (h : P.valid N B δ) (hd : Disjoint (e.map P.core).trace P.excluded) {R₁ : ℝ} (hR : R₁ < R) {p : ℂ} (h1 : p.re ∈ N11_1FinRail.J)
    (h2 : p.im = 0 ∨ p.im = Hh) (h3 : P.place 0 p ∈ band (Real.log ‖gf P 0 rCenter‖) R₁) {V : Set ℂ} (b1 : V ⊆ box N11_1FinRail.J 0 Hh)
    (b2 : IsPreconnected V) (b3 : rCenter ∈ V) (b4 : p ∈ closure V) (b5 : ∀ z ∈ V, |Real.log ‖gf P 0 z‖ - Real.log ‖gf P 0 rCenter‖| < R₁) :
    RailSeat (gf P 0) (pc (Qd P e) R (gf P 0 rCenter)) (Real.log ‖gf P 0 rCenter‖) R p := by
  obtain ⟨g₀, e1, e2, e3⟩ := band_val h3
  have hpt := rail_tall h1 h2
  have hlim : Tendsto (gf P 0) (𝓝[box N11_1FinRail.J 0 Hh] p) (𝓝 g₀) := by
    refine lim_pt.1 (e1 ▸ (place_cont h 0 hpt).tendsto.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with z hz using place_eq h 0 hz
  refine ⟨h1, h2, ⟨g₀, e2, e3.trans_lt hR, hlim⟩, ?_⟩
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhdsWithin_iff.1 (hlim.eventually ((lvl_cont (l := Real.log ‖gf P 0 rCenter‖) e2).eventually (gt_mem_nhds (e3.trans_lt hR))))
  have hcv : Convex ℝ (ball p r ∩ box N11_1FinRail.J 0 Hh) := (convex_ball _ _).inter (convex_box (convex_Ioo _ _) 0 Hh)
  obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 b4 _ isOpen_ball (mem_ball_self hr)
  have hU : IsPreconnected (V ∪ ball p r ∩ box N11_1FinRail.J 0 Hh) := b2.union w hw2 ⟨hw1, b1 hw2⟩ hcv.isPreconnected
  have hUb : V ∪ ball p r ∩ box N11_1FinRail.J 0 Hh ⊆ box N11_1FinRail.J 0 Hh := union_subset b1 inter_subset_right
  filter_upwards [inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p hr)) self_mem_nhdsWithin] with z hz
  refine (hU.image _ ((gf_diff h 0).continuousOn.mono hUb)).subset_connectedComponentIn ⟨_, Or.inl b3, rfl⟩ ?_ (mem_image_of_mem _ (Or.inr hz))
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨gate_Qd h hd 0 (hUb hv), hv.elim (fun hv => (b5 v hv).trans hR) fun hv => hb hv⟩

/-! ### The assembly -/

/-- **The means in the gate are close**, for two readings which agree. -/
theorem twin_van (k : ℝ) {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) (cL cR : ℝ) : ∃ R₀ : ℝ, 0 < R₀ ∧
    ∀ (R : ℝ) (F F' : ℂ → ℂ) (E E' : ℂ → ℝ) (g g' : ChordData) (τ τ' : Curve) (A : Rdr k B cL cR F E g τ) (A' : Rdr k B cL cR F' E' g' τ') (O : Set ℂ)
      (Ob : Region), R₀ ≤ R → EqOn F F' (box N11_1FinRail.J 0 Hh) → Ctx A A' O Ob (pt (F rCenter)) R → F '' box N11_1FinRail.J 0 Hh ⊆ A.Q →
      F rCenter ∈ O → (∃ p, RailSeat F O (Real.log ‖F rCenter‖) R p ∧ p.im = 0) → (∃ p, RailSeat F O (Real.log ‖F rCenter‖) R p ∧ p.im = Hh) →
      Van ε fun z => E z - E' z := by
  obtain ⟨η, hη, hη1, τ₀, hτ, R₁, hR₁, hcl⟩ := mn_close (chi k) hB hε
  obtain ⟨M, hM, hlev⟩ := exists_levels hη hη1
  refine ⟨max R₁ M, by positivity, fun R F F' E E' g g' τ τ' A A' O Ob hR hF h hFQ hc hp hr => ?_⟩
  obtain ⟨p₀, hp, hp0⟩ := hp
  obtain ⟨r₀, hr, hr0⟩ := hr
  have hinn : ∀ z ∈ inn η, z ∈ box N11_1FinRail.J 0 Hh := fun z hz => inn_box hη hη1 hz
  have hct := ct_inn (η := η) hη1
  have hFO : F '' inn η ⊆ O := by
    refine h.com.abs _ ((inn_convex η).isPreconnected.image _ (A.gt.Fd.continuousOn.mono hinn)) ((image_mono hinn).trans hFQ) ?_
      ⟨F rCenter, ⟨_, hct, by rw [ct_center]⟩, hc⟩
    rintro _ ⟨z, hz, rfl⟩
    have h1 := hlev F A.Q A.gt.gated A.QH z hz
    rw [ct_center] at h1
    exact h1.trans_le ((le_max_right _ _).trans hR)
  have hg' : Gt A'.Q A'.M F A'.Pt := ⟨A'.gt.ch, fun z hz => by rw [hF hz]; exact A'.gt.maps hz, A.gt.Fd, fun z hz => by rw [hF hz]; exact A'.gt.eq z hz, A'.gt.rail⟩
  have key := hcl A.Q A'.Q A.M A'.M F A.Pt A'.Pt A.la A'.la A.b A'.b A.Bad A'.Bad A.ht A'.ht O R 0 A.gt hg' A.lft A'.lft A.dat A'.dat A.QH
    (h.rails hF hp hp0 hr hr0) h.com.op (fun z hz => ⟨h.com.sub hz, h.com.sub' hz⟩) ((le_max_left _ _).trans hR)
    (fun z hz => by rw [ct_center]; exact h.com.lv z hz) hFO (fun z _ => harmonicAt_const (0 : ℝ))
    (fun _ _ => le_rfl) (fun _ _ => hτ.le) fun p hpf hpl => Or.inr (h.all_match hF hp hp0 hpf (by rwa [ct_center] at hpl) ?_)
  · refine van_congr key fun z hz => ?_
    show mn _ _ _ _ z - mn _ _ _ _ z = _
    rw [A.mean z hz, A'.mean z hz]
  · rintro rfl
    have h1 : closure O ⊆ {z : ℂ | Real.exp (Real.log ‖F rCenter‖ - R) ≤ ‖z‖} := by
      refine closure_minimal (fun z hz => ?_) (isClosed_le continuous_const continuous_norm)
      have h2 := abs_lt.1 (h.com.lv z hz)
      have h3 : 0 < ‖z‖ := norm_pos_iff.2 fun e => by
        have h4 := A.QH (h.com.sub hz)
        rw [e] at h4; exact lt_irrefl (0 : ℝ) h4
      rw [mem_ofPred_eq, ← Real.le_log_iff_exp_le h3]
      have h5 : Real.log ‖F rCenter‖ - R < Real.log ‖z‖ := by
        have : level (pt (F rCenter)) = Real.log ‖F rCenter‖ := rfl
        rw [this] at h2; linarith [h2.1]
      exact h5.le
    have h2 := h1 (frontier_subset_closure hpf)
    rw [mem_ofPred_eq, norm_zero] at h2
    exact absurd h2 (Real.exp_pos _).not_ge

/-- What the two kinds of twins have in common. `Ob` is the part of the domains which is seen. -/
structure Pair (k R : ℝ) (P P' : Partition 1) (e e' : Curve) (g g' : ChordData) (τ τ' : Curve) (Ob : Region) : Prop where
  rs : Rest P.d (P.physical e) g τ
  rs' : Rest P'.d (P'.physical e') g' τ'
  mem : P.place 0 rCenter ∈ Ob
  conn : IsPreconnected Ob
  sub : Ob ⊆ g.region \ (P.physical e).trace
  sub' : Ob ⊆ g'.region \ (P'.physical e').trace
  max : ∀ A : Set Sph, IsPreconnected A → A ⊆ g.region \ (P.physical e).trace → A ⊆ band (level (P.place 0 rCenter)) R → P.place 0 rCenter ∈ A → A ⊆ Ob
  max' : ∀ A : Set Sph, IsPreconnected A → A ⊆ g'.region \ (P'.physical e').trace → A ⊆ band (level (P.place 0 rCenter)) R → P.place 0 rCenter ∈ A → A ⊆ Ob
  rim : SameRim k (P.place 0 rCenter) R Ob g g'
  mode : (Ob = seenOf g.region (P.place 0 rCenter) R ∧ Ob = seenOf g'.region (P.place 0 rCenter) R) ∨
    (SameSide (P.place 0 rCenter) R Ob g g' ∧ OrderedMatch (closure Ob) τ τ')

omit [Tall] in
theorem seen_max {U : Region} {c : Sph} {R : ℝ} {A : Set Sph} (hA : IsPreconnected A) (h1 : A ⊆ U) (h2 : A ⊆ band (level c) R) (h3 : c ∈ A) : A ⊆ seenOf U c R :=
  hA.subset_connectedComponentIn h3 (subset_inter h1 h2)

omit [Tall] in
theorem seen_sub {U : Region} {c : Sph} {R : ℝ} : seenOf U c R ⊆ U := (connectedComponentIn_subset _ _).trans inter_subset_left

theorem pair_of (h3 : PieceStep) (h : P.valid N B δ) (h' : P'.valid N B δ) (ht : Twn k (P.place 0 rCenter) R P.d (P.physical e) P'.d (P'.physical e')) :
    ∃ g g' τ τ' Ob, Pair k R P P' e e' g g' τ τ' Ob := by
  cases ht with
  | rest g g' a a' mem same off off' rim =>
    obtain ⟨τ, hr⟩ := rest_of_part a
    obtain ⟨τ', hr'⟩ := rest_of_part a'
    refine ⟨g, g', τ, τ', _, hr, hr', mem, isPreconnected_connectedComponentIn, fun p hp => ⟨seen_sub hp, disjoint_left.1 off hp⟩,
      fun p hp => ⟨seen_sub (same ▸ hp), disjoint_left.1 off' hp⟩, fun A hA h1 h2 h3 => seen_max hA (h1.trans sdiff_subset) h2 h3,
      fun A hA h1 h2 h3 => same ▸ seen_max hA (h1.trans sdiff_subset) h2 h3, rim, Or.inl ⟨rfl, same⟩⟩
  | strands g g' τ τ' a a' mem same rim side arcs =>
    have hr := rest_of_cut a
    have hr' := rest_of_cut a'
    have f := facts_of h3 h.1 hr
    have f' := facts_of h3 h'.1 hr'
    refine ⟨g, g', τ, τ', _, hr, hr', mem, isPreconnected_connectedComponentIn, fun p hp => ⟨(seen_sub hp).1, (f.sub (seen_sub hp)).2⟩, fun p hp => ?_,
      fun A hA h1 h2 h3 => seen_max hA (h1.trans (sdiff_subset_sdiff_right f.tr)) h2 h3,
      fun A hA h1 h2 h3 => same ▸ seen_max hA (h1.trans (sdiff_subset_sdiff_right f'.tr)) h2 h3, rim, Or.inr ⟨side, arcs⟩⟩
    have hp' := seen_sub (same ▸ hp)
    exact ⟨hp'.1, (f'.sub hp').2⟩

/-- The piece of the band and what is seen. -/
theorem piece_in (h3 : PieceStep) (h : P.valid N B δ) (he : e.trace ⊆ closure half) (hR : 0 < R) {Ob : Region} (hr : Rest P.d (P.physical e) g τ)
    (hc : P.place 0 rCenter ∈ g.region) (hcQ : gf P 0 rCenter ∈ Qd P e)
    (hmax : ∀ A : Set Sph, IsPreconnected A → A ⊆ g.region \ (P.physical e).trace → A ⊆ band (level (P.place 0 rCenter)) R → P.place 0 rCenter ∈ A → A ⊆ Ob) :
    pt '' pc (Qd P e) R (gf P 0 rCenter) ⊆ Ob ∧ gf P 0 rCenter ∈ pc (Qd P e) R (gf P 0 rCenter) := by
  have f := facts_of h3 h.1 hr
  have e0 := place_eq h 0 center_box
  have hm : gf P 0 rCenter ∈ pc (Qd P e) R (gf P 0 rCenter) := mem_connectedComponentIn ⟨hcQ, by simpa using hR⟩
  have h1 : pt '' pc (Qd P e) R (gf P 0 rCenter) ⊆ P.d.region \ (P.physical e).trace := by
    rw [← pt_Qd h he]; exact image_mono fun z hz => (connectedComponentIn_subset _ _ hz).1
  have h2 : IsPreconnected (pt '' pc (Qd P e) R (gf P 0 rCenter)) := isPreconnected_connectedComponentIn.image _ pt_open.continuous.continuousOn
  have h4 := f.abs _ h2 h1 ⟨_, mem_image_of_mem _ hm, e0 ▸ hc⟩
  refine ⟨hmax _ h2 (fun p hp => ⟨h4 hp, (h1 hp).2⟩) ?_ (e0 ▸ mem_image_of_mem _ hm), hm⟩
  rintro _ ⟨z, hz, rfl⟩
  have h5 := connectedComponentIn_subset _ _ hz
  rw [e0]
  exact Wid.N11_3Fin.mem_band (fun e => by have := Qd_H h _ h5.1; rw [e] at this; exact lt_irrefl (0 : ℝ) this) h5.2

/-- A point of the closure of the piece which lies in the cut domain, if nothing of the stroke is seen. -/
theorem piece_cl (h : P.valid N B δ) (hgo : IsOpen g.region) {Ob : Region} (hOb : Ob = seenOf g.region (P.place 0 rCenter) R)
    (hs : Ob ⊆ pt '' Qd P e) {O : Set ℂ} (hO : O = pc (Qd P e) R (gf P 0 rCenter)) (hOO : pt '' O ⊆ Ob) {z : ℂ} (hz : z ∈ closure O) (h0 : z ≠ 0)
    (hl : |Real.log ‖z‖ - Real.log ‖gf P 0 rCenter‖| < R) (hg : pt z ∈ g.region) : z ∈ O := by
  have e0 := place_eq h 0 center_box
  have hl' : level (P.place 0 rCenter) = Real.log ‖gf P 0 rCenter‖ := by rw [e0]; rfl
  have h1 : {w : ℂ | pt w ∈ g.region ∧ w ≠ 0 ∧ |Real.log ‖w‖ - Real.log ‖gf P 0 rCenter‖| < R} ∈ 𝓝 z :=
    inter_mem (pt_open.continuous.continuousAt.eventually (hgo.mem_nhds hg)) (inter_mem (isOpen_ne.mem_nhds h0)
      ((lvl_cont (l := Real.log ‖gf P 0 rCenter‖) h0).eventually (gt_mem_nhds hl)))
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1 h1
  obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 hz _ isOpen_ball (mem_ball_self hr)
  have h2 : pt '' ball z r ⊆ g.region ∩ band (level (P.place 0 rCenter)) R := by
    rintro _ ⟨u, hu, rfl⟩
    rw [hl']
    exact ⟨(hb hu).1, Wid.N11_3Fin.mem_band (hb hu).2.1 (hb hu).2.2⟩
  have h3 : pt w ∈ seenOf g.region (P.place 0 rCenter) R := hOb ▸ hOO (mem_image_of_mem _ hw2)
  have h4 : pt z ∈ Ob := by
    rw [hOb]; unfold seenOf at h3 ⊢
    rw [connectedComponentIn_eq h3]
    exact ((convex_ball z r).isPreconnected.image _ pt_open.continuous.continuousOn).subset_connectedComponentIn (mem_image_of_mem _ hw1) h2
      (mem_image_of_mem _ (mem_ball_self hr))
  obtain ⟨z', h5, h6⟩ := hs h4
  rw [pt_inj h6] at h5
  rw [hO] at hz ⊢
  exact (pc_clop (Qd_open h e) (Qd_H h e)).cl z h5 hl hz

omit [Tall] in
/-- **`SeenNear` from the three statements on one chord.** -/
theorem seenNear_of (h1 : ReadWhole) (h2 : ReadCut) (h3 : PieceStep) : SeenNear := by
  intro hTall k δ B N hk hδ hB ε hε
  obtain ⟨η, R₀, hη, hR₀, hF⟩ := fld_near k δ B 1 N hδ hε
  have hlam : 0 < lam k := div_pos Real.pi_pos (Real.sqrt_pos.2 hk.1)
  obtain ⟨R₂, hR₂, hvan⟩ := twin_van k (B := lam k * (1 + B)) (by positivity) hη (cSide k Real.pi) (cSide k 0)
  obtain ⟨R₃, hR₃, hseat⟩ := exists_seats 1
  set R := max (max R₀ R₂) (R₃ + 1) with hRd
  have hR : 0 < R := by positivity
  have hRR : R₀ ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hRR2 : R₂ ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hR3 : R₃ < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  -- every radius `R' ≥ R`
  have main : ∀ R' : ℝ, R ≤ R' → ∀ P P' : Partition 1, P.valid N B δ → P'.valid N B δ → EqOn (P.place 0) (P'.place 0) withRails →
      ∀ e e' : Curve, Twn k (P.place 0 rCenter) R' P.d (P.physical e) P'.d (P'.physical e') → ∀ K K' m m', Law k P e K m → Law k P' e' K' m' →
        1 - ε ≤ af (K.map (obs k P)) (K'.map (obs k P')) := by
    intro R' hR' P P' h h' hpl e e' ht K K' m m' hL hL'
    replace hRR := hRR.trans hR'
    replace hRR2 := hRR2.trans hR'
    replace hR3 := hR3.trans_le hR'
    replace hR := hR.trans_le hR'
    clear_value R
    clear hRd
    generalize R' = R at *
    obtain ⟨g, g', τ, τ', Ob, T⟩ := pair_of h3 h h' ht
    have hpl' : ∀ i, EqOn (P.place i) (P'.place i) withRails := fun i => by rw [Subsingleton.elim i 0]; exact hpl
    have hgf : EqOn (gf P 0) (gf P' 0) (box N11_1FinRail.J 0 Hh) := fun z hz => gf_congr hpl' 0 hz
    have ec := hgf center_box
    have e0 := place_eq h 0 center_box
    have e0' : P'.place 0 rCenter = P.place 0 rCenter := by rw [place_eq h' 0 center_box, e0, ec]
    have hf := facts_of h3 h.1 T.rs
    have hf' := facts_of h3 h'.1 T.rs'
    have hcQ := gate_Qd h hL.off 0 center_box
    have hcQ' := gate_Qd h' hL'.off 0 center_box
    obtain ⟨p1, p2⟩ := piece_in h3 h hL.half hR T.rs (T.sub T.mem).1 hcQ T.max
    obtain ⟨p1', p2'⟩ := piece_in h3 h' hL'.half hR T.rs' (e0' ▸ (T.sub' T.mem).1) hcQ' (e0' ▸ T.max')
    have s1 : Ob ⊆ pt '' Qd P e := by
      rw [pt_Qd h hL.half]; exact fun p hp => hf.sub ⟨(T.sub hp).1, fun h => (T.sub hp).2 (hf.tr h)⟩
    have s1' : Ob ⊆ pt '' Qd P' e' := by
      rw [pt_Qd h' hL'.half]; exact fun p hp => hf'.sub ⟨(T.sub' hp).1, fun h => (T.sub' hp).2 (hf'.tr h)⟩
    have un : ∀ {S : Set ℂ} {z : ℂ}, pt z ∈ pt '' S → z ∈ S := fun {S z} ⟨w, hw, e⟩ => pt_inj e ▸ hw
    -- the pieces are equal
    have hpc : pc (Qd P e) R (gf P 0 rCenter) = pc (Qd P' e') R (gf P 0 rCenter) := by
      refine subset_antisymm ?_ ?_
      · refine isPreconnected_connectedComponentIn.subset_connectedComponentIn p2 fun z hz => ⟨un (s1' (p1 (mem_image_of_mem _ hz))), (connectedComponentIn_subset _ _ hz).2⟩
      · rw [ec]
        refine isPreconnected_connectedComponentIn.subset_connectedComponentIn p2' fun z hz => ⟨un (s1 (p1' (mem_image_of_mem _ hz))), (connectedComponentIn_subset _ _ hz).2⟩
    refine hF R P P' e e' K K' m m' hRR h h' hpl' hL hL' (fun i => by rw [Subsingleton.elim i 0]; exact hpc) fun i => ?_
    rw [Subsingleton.elim i 0]
    obtain ⟨A, hA⟩ := reads_of h1 h2 hk hδ hB h hL T.rs (T.sub T.mem).1
    obtain ⟨A', hA'⟩ := reads_of h1 h2 hk hδ hB h' hL' T.rs' (e0' ▸ (T.sub' T.mem).1)
    set O := pc (Qd P e) R (gf P 0 rCenter) with hO
    have hO' : O = pc (Qd P' e') R (gf P' 0 rCenter) := by rw [← ec]; exact hpc
    have hl : level (P.place 0 rCenter) = Real.log ‖gf P 0 rCenter‖ := by rw [e0]; rfl
    have hsub : O ⊆ A.Q := by rw [hA]; exact connectedComponentIn_mono _ inter_subset_left
    have hsub' : O ⊆ A'.Q := by rw [hA', hO']; exact connectedComponentIn_mono _ inter_subset_left
    have hAQ : A.Q ⊆ Qd P e := hA ▸ connectedComponentIn_subset _ _
    have hAQ' : A'.Q ⊆ Qd P' e' := hA' ▸ connectedComponentIn_subset _ _
    have hbig : Ob ⊆ pt '' A.Q := by
      have h5 : IsPreconnected (value '' Ob) := T.conn.image _ fun p hp => by
        obtain ⟨z, -, rfl⟩ := s1 hp
        exact (N4_5.continuousAt_value (OnePoint.coe_ne_infty z)).continuousWithinAt
      have h6 : value '' Ob ⊆ A.Q := by
        rw [hA]
        refine h5.subset_connectedComponentIn ⟨_, T.mem, by rw [e0]; rfl⟩ ?_
        rintro _ ⟨p, hp, rfl⟩
        obtain ⟨z, hz, rfl⟩ := s1 hp
        exact hz
      intro p hp
      obtain ⟨z, hz, rfl⟩ := s1 hp
      exact mem_image_of_mem _ (h6 ⟨_, hp, rfl⟩)
    have hcom : Com O A.Q A'.Q (level (P.place 0 rCenter)) R := by
      rw [hl]
      refine ⟨(pc_clop (Qd_open h e) (Qd_H h e)).op, isPreconnected_connectedComponentIn, hsub, hsub', fun z hz => (connectedComponentIn_subset _ _ hz).2,
        fun S hS hSQ hSl hSO => ?_, fun S hS hSQ hSl hSO => ?_⟩
      · obtain ⟨w, hw1, hw2⟩ := hSO
        rw [hO] at hw2 ⊢
        unfold pc at hw2 ⊢
        rw [connectedComponentIn_eq hw2]
        exact hS.subset_connectedComponentIn hw1 fun z hz => ⟨hAQ (hSQ hz), hSl z hz⟩
      · obtain ⟨w, hw1, hw2⟩ := hSO
        rw [hpc] at hw2 ⊢
        unfold pc at hw2 ⊢
        rw [connectedComponentIn_eq hw2]
        exact hS.subset_connectedComponentIn hw1 fun z hz => ⟨hAQ' (hSQ hz), hSl z hz⟩
    have ctx : Ctx A A' O Ob (pt (gf P 0 rCenter)) R := by
      rw [← e0]
      refine ⟨hcom, p1, hbig, T.rim, ?_⟩
      rcases T.mode with ⟨m1, m2⟩ | ⟨m1, u, hu⟩
      · refine Or.inl ⟨fun z hz h0 hzl hzg => piece_cl h A.gop m1 s1 hO p1 hz h0 (by rwa [← hl]) hzg,
          fun z hz h0 hzl hzg => piece_cl h' A'.gop (e0' ▸ m2) s1' hO' p1 hz h0 (by rwa [← ec, ← hl]) hzg, ?_, ?_⟩
        · exact disjoint_left.2 fun p hp hp' => (T.sub (p1 hp)).2 (hf.tr hp')
        · exact disjoint_left.2 fun p hp hp' => (T.sub' (p1 hp)).2 (hf'.tr hp')
      · exact Or.inr ⟨m1, u, fun t ht => hu t (ht.imp (fun h => closure_mono p1 h) fun h => closure_mono p1 h)⟩
    have seats : ∀ s : ℝ, (s = 0 ∨ s = Hh) → ∃ p, RailSeat (gf P 0) O (Real.log ‖gf P 0 rCenter‖) R p ∧ p.im = s := fun s hs => by
      obtain ⟨p, a1, a2, a3, V, b1, b2, b3, b4, b5⟩ := hseat P N B δ h 0 s hs
      exact ⟨p, seat_of h hL.off hR3 a1 (a2 ▸ hs) a3 b1 b2 b3 b4 b5, a2⟩
    have hFQ : gf P 0 '' box N11_1FinRail.J 0 Hh ⊆ A.Q := by rintro _ ⟨z, hz, rfl⟩; exact A.gt.maps hz
    exact hvan R _ _ _ _ g g' τ τ' A A' O Ob hRR2 hgf ctx hFQ p2 (seats 0 (Or.inl rfl)) (seats Hh (Or.inr rfl))
  exact ⟨R, hR, main⟩

end IGBlueprint.Lib.Wid.N11_4Sdm
