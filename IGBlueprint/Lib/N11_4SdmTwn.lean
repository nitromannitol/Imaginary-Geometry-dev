import IGBlueprint.Lib.N11_4SdmAcc

/-! # Node 11.4, seen twins: the two readings agree

`Ctx`: two chords whose components of the gate have a common piece `O` of the band, with the same readings on its rim (`SameRim`), and either the rests of
the strokes do not touch `O`, or they match on it. `Ctx.rails`, `Ctx.all_match`: what `mn_close` asks. -/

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
open IGBlueprint.Lib.N11_4Sdm (grow lim_thin land_cont lim_pt mem_ballR SameRim SameSide seenOf)

open IGBlueprint.Lib.N11_3Fin (Sg realPt_inj small_near real_cl sameReading_symm)
open IGBlueprint.Lib.Wid.N11_3Fin (heights_of)
open IGBlueprint.Lib.N11_1FinCur (cutE)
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

variable {k B B' cL cR l R : ℝ} {F F' : ℂ → ℂ} {E E' : ℂ → ℝ} {g g' : ChordData} {τ τ' : Curve} {O : Set ℂ} {c : Sph}

variable {A : Rdr k B cL cR F E g τ} {A' : Rdr k B' cL cR F' E' g' τ'} {x y : ℝ}

/-! ### The rails of a chart -/

section
variable {W : ℂ → ℂ} (hW : Rail W)
include hW

theorem rail_cont {t : ℝ} (ht : t = 0 ∨ t = Hh) : Continuous fun x : N11_1FinRail.J => (W ⟨x, t⟩).re := by
  refine Complex.continuous_re.comp (hW.cont.comp_continuous ?_ fun x => rail_tall x.2 ht)
  have : (fun x : N11_1FinRail.J => (⟨(x : ℝ), t⟩ : ℂ)) = fun x : N11_1FinRail.J => ((x : ℝ) : ℂ) + t * Complex.I := by
    funext x; apply Complex.ext <;> simp
  rw [this]; fun_prop

theorem rail_re {p : ℂ} (h1 : p.re ∈ N11_1FinRail.J) (h2 : p.im = 0 ∨ p.im = Hh) : W p = (((W p).re : ℝ) : ℂ) :=
  Complex.ext rfl (by rw [Complex.ofReal_im]; exact hW.real p h1 h2)

theorem rail_inj {p p' : ℂ} (h1 : p.re ∈ N11_1FinRail.J) (h2 : p.im = 0 ∨ p.im = Hh) (h1' : p'.re ∈ N11_1FinRail.J) (h2' : p'.im = 0 ∨ p'.im = Hh)
    (e : (W p).re = (W p').re) : p = p' :=
  hW.inj (rail_tall h1 h2) (rail_tall h1' h2') (by rw [rail_re hW h1 h2, rail_re hW h1' h2', e])

theorem low_or {v : ℝ} (hv : ∀ p : ℂ, p.re ∈ N11_1FinRail.J → p.im = 0 → v ≠ (W p).re) {p p' : ℂ} (h1 : p.re ∈ N11_1FinRail.J)
    (h2 : p.im = 0) (h1' : p'.re ∈ N11_1FinRail.J) (h2' : p'.im = 0) : v < (W p).re ↔ v < (W p').re := by
  have := Jconn
  have key := sgn_const (g := fun x : N11_1FinRail.J => (W ⟨x, 0⟩).re - v) ((rail_cont hW (Or.inl rfl)).sub continuous_const)
    (fun x => sub_ne_zero.2 (hv ⟨x, 0⟩ x.2 rfl).symm) ⟨p.re, h1⟩ ⟨p'.re, h1'⟩
  simp only [pt_eta h2, pt_eta h2', sub_pos] at key
  exact key

theorem top_or {p p' r r' : ℂ} (h1 : p.re ∈ N11_1FinRail.J) (h2 : p.im = 0) (h1' : p'.re ∈ N11_1FinRail.J) (h2' : p'.im = 0)
    (h3 : r.re ∈ N11_1FinRail.J) (h4 : r.im = Hh) (h3' : r'.re ∈ N11_1FinRail.J) (h4' : r'.im = Hh) :
    (W r).re < (W p).re ↔ (W r').re < (W p').re := by
  have := Jconn
  have key := sgn_const (g := fun x : N11_1FinRail.J × N11_1FinRail.J => (W ⟨x.1, 0⟩).re - (W ⟨x.2, Hh⟩).re)
    (((rail_cont hW (Or.inl rfl)).comp continuous_fst).sub ((rail_cont hW (Or.inr rfl)).comp continuous_snd))
    (fun x => sub_ne_zero.2 fun e => by
      have := congrArg Complex.im (rail_inj hW (p := ⟨x.1, 0⟩) (p' := ⟨x.2, Hh⟩) x.1.2 (Or.inl rfl) x.2.2 (Or.inr rfl) e)
      exact Hh_pos.ne this) (⟨p.re, h1⟩, ⟨r.re, h3⟩) (⟨p'.re, h1'⟩, ⟨r'.re, h3'⟩)
  simp only [pt_eta h2, pt_eta h2', pt_eta h4, pt_eta h4', sub_pos] at key
  exact key

theorem low_mono {p p' : ℂ} (h1 : p.re ∈ N11_1FinRail.J) (h2 : p.im = 0) (h1' : p'.re ∈ N11_1FinRail.J) (h2' : p'.im = 0) :
    (W p).re < (W p').re ↔ p.re < p'.re := by
  have e : ∀ {p : ℂ}, p.im = 0 → p = ((p.re : ℝ) : ℂ) := fun {p} h => Complex.ext rfl (by simpa using h)
  rw [e h2, e h2']
  simp only [Complex.ofReal_re]
  constructor
  · intro hh
    by_contra hn
    rcases eq_or_lt_of_le (not_lt.1 hn) with h | h
    · rw [h] at hh; exact lt_irrefl _ hh
    · exact absurd hh (hW.mono h1' h1 h).not_gt
  · exact fun hh => hW.mono h1 h1' hh

end

/-- What the two cut chords have in common at `O`. The readings are compared on the boundary of a set `Ob` round `O` (the closed band). -/
structure Ctx (A : Rdr k B cL cR F E g τ) (A' : Rdr k B' cL cR F' E' g' τ') (O : Set ℂ) (Ob : Region) (c : Sph) (R : ℝ) : Prop where
  com : Com O A.Q A'.Q (level c) R
  big : pt '' O ⊆ Ob
  bigQ : Ob ⊆ pt '' A.Q
  rim : SameRim k c R Ob g g'
  mode : ((∀ z ∈ closure O, z ≠ 0 → |Real.log ‖z‖ - level c| < R → pt z ∈ g.region → z ∈ O) ∧
      (∀ z ∈ closure O, z ≠ 0 → |Real.log ‖z‖ - level c| < R → pt z ∈ g'.region → z ∈ O) ∧ Disjoint (pt '' O) τ.trace ∧ Disjoint (pt '' O) τ'.trace) ∨
    (SameSide c R Ob g g' ∧ OrderedMatch (closure (pt '' O)) τ τ')

namespace Ctx

variable {Ob : Region} (h : Ctx A A' O Ob c R)
include h

/-- The kinds of the two points agree. -/
theorem kinds (a : Ac A A' O (level c) R x y) (hx : x ∉ A.Bad) (hy : y ∉ A'.Bad) : (x ∈ A.S ∧ y ∈ A'.S) ∨
    (SameSide c R Ob g g' ∧ ((x ∈ A.L ∧ y ∈ A'.L) ∨ (x ∈ A.R ∧ y ∈ A'.R))) := by
  have cx := A.cover x hx
  have cy := A'.cover y hy
  rcases h.mode with ⟨m1, m2, m3, m4⟩ | ⟨m1, m2⟩
  · exact Or.inl ⟨cx.resolve_right (none_of h.com m1 m3 a hx), cy.resolve_right (none_of h.com.symm m2 m4 a.symm hy)⟩
  · by_cases hs : x ∈ A.S
    · exact Or.inl ⟨hs, cy.resolve_right (no_cross h.com m2 a hx hs)⟩
    · have hs' : y ∉ A'.S := fun hs' => no_cross h.com.symm (match_symm m2) a.symm hy hs' (cx.resolve_left hs)
      refine Or.inr ⟨m1, ?_⟩
      rcases cx.resolve_left hs with h1 | h1 <;> rcases cy.resolve_left hs' with h2 | h2
      · exact Or.inl ⟨h1, h2⟩
      · exact absurd h2 (no_swap h.com m2 a h1)
      · exact absurd h1 (no_swap h.com.symm (match_symm m2) a.symm h2)
      · exact Or.inr ⟨h1, h2⟩

/-- A point which both chords see: the change of the cut charts there. -/
theorem seen (a : Ac A A' O (level c) R x y) (hx : x ∉ A.Bad) (hy : y ∉ A'.Bad) (hs : x ∈ A.S) (hs' : y ∈ A'.S) :
    (𝓝[half ∩ g.f ⁻¹' Ob] realPt (A.v x)).NeBot ∧ g.f (realPt (A.v x)) ∈ interior (band (level c) R) ∧
      Tendsto (InverseOn g'.f half ∘ g.f) (𝓝[half ∩ g.f ⁻¹' Ob] realPt (A.v x)) (𝓝 (realPt (A'.v y))) := by
  obtain ⟨-, -, ρ, hρ, f, f1, -, -, f4, f5⟩ := a.core h.com
  have hx₀ : x ∈ Ioo (x - ρ) (x + ρ) := ⟨by linarith, by linarith⟩
  obtain ⟨b1, -, z, b2, -, b3, b4⟩ := f5 x hx₀
  have hnb : (𝓝[H] (x : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot x
  have hinv : ∀ {z : ℂ}, z ∈ A.Q → InverseOn g.f half (pt z) ∈ half ∧ g.f (InverseOn g.f half (pt z)) = pt z := fun {z} hz => by
    obtain ⟨ξ, h1, h2⟩ := A.subg z hz
    exact Classical.epsilon_spec (p := fun ξ => ξ ∈ half ∧ g.f ξ = pt z) ⟨ξ, h1, h2⟩
  refine ⟨?_, ?_, ?_⟩
  · refine Filter.NeBot.mono (f := map (fun ζ => InverseOn g.f half (pt (A.Z ζ))) (𝓝[H] (x : ℂ))) inferInstance ?_
    refine tendsto_nhdsWithin_iff.2 ⟨A.vb x hx hs, ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hρ)] with ζ h1 h2
    have h3 := hinv (A.Zm ζ h1).1
    exact ⟨h3.1, by show g.f _ ∈ Ob; rw [h3.2]; exact h.big (mem_image_of_mem _ (f4 ζ ⟨h2, h1⟩))⟩
  · rw [A.vG x hx hs, b2]; exact pt_int b4 b3
  · have h1 : Tendsto (fun ξ => A.M (value (g.f ξ))) (𝓝[half ∩ g.f ⁻¹' Ob] realPt (A.v x)) (𝓝[H] (x : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(A.vf x hx hs).mono_left (nhdsWithin_mono _ ?_), ?_⟩
      · rintro ξ ⟨h1, h2⟩
        obtain ⟨z, hz, e⟩ := h.bigQ h2
        exact ⟨h1, z, hz, e.symm⟩
      · filter_upwards [self_mem_nhdsWithin] with ξ hξ
        obtain ⟨z, hz, e⟩ := h.bigQ hξ.2
        rw [← e]; exact A.up hz
    refine ((A'.vb y hy hs').comp ((f1 ▸ b1).comp h1)).congr' ?_
    filter_upwards [self_mem_nhdsWithin, h1.eventually (inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hρ)) self_mem_nhdsWithin)] with ξ hξ h2
    obtain ⟨z, hz, e⟩ := h.bigQ hξ.2
    have hzO : z ∈ O := by
      have h3 := f4 _ h2
      rw [← e] at h3
      rwa [show value (pt z) = z from rfl, A.Zi z hz] at h3
    show InverseOn g'.f half (pt (A'.Z (A'.M (A.Z (A.M (value (g.f ξ))))))) = InverseOn g'.f half (g.f ξ)
    rw [← e]
    show InverseOn g'.f half (pt (A'.Z (A'.M (A.Z (A.M z))))) = _
    rw [A.Zi z hz, A'.Zi z (h.com.sub' hzO)]

/-- **Equal heights at a common boundary point.** -/
theorem ht_eq (a : Ac A A' O (level c) R x y) (hx : x ∉ A.Bad) (hy : y ∉ A'.Bad) : A.ht x = A'.ht y := by
  rcases h.kinds a hx hy with ⟨h1, h2⟩ | ⟨-, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · obtain ⟨b1, b2, b3⟩ := h.seen a hx hy h1 h2
    rw [A.vh x hx h1, A'.vh y hy h2]
    exact h.rim.1 _ _ b1 b2 b3 (A.vm x hx h1) (A'.vm y hy h2)
  · rw [A.hL x hx h1, A'.hL y hy h2]
  · rw [A.hR x hx h1, A'.hR y hy h2]

/-- **Equal order**, against a point which both chords see. -/
theorem ord (a : Ac A A' O (level c) R x y) (hx : x ∉ A.Bad) (hy : y ∉ A'.Bad) {x₂ y₂ : ℝ} (a₂ : Ac A A' O (level c) R x₂ y₂) (hx₂ : x₂ ∉ A.Bad)
    (hy₂ : y₂ ∉ A'.Bad) (s : x₂ ∈ A.S) (s' : y₂ ∈ A'.S) (hne : x ≠ x₂) : x < x₂ ↔ y < y₂ := by
  obtain ⟨c1, c2, c3⟩ := h.seen a₂ hx₂ hy₂ s s'
  rcases h.kinds a hx hy with ⟨h1, h2⟩ | ⟨m, h1⟩
  · obtain ⟨b1, b2, b3⟩ := h.seen a hx hy h1 h2
    have k1 : x < x₂ → y < y₂ := fun hlt => by
      have h3 := h.rim.2 _ _ _ _ b1 c1 b2 c2 b3 c3 (A.vo x hx x₂ hx₂ h1 s hlt)
      rcases lt_trichotomy y y₂ with h4 | h4 | h4
      · exact h4
      · rw [h4] at h3; exact absurd h3 (lt_irrefl _)
      · exact absurd h3 (A'.vo y₂ hy₂ y hy s' h2 h4).not_gt
    have k2 : x₂ < x → y₂ < y := fun hlt => by
      have h3 := h.rim.2 _ _ _ _ c1 b1 c2 b2 c3 b3 (A.vo x₂ hx₂ x hx s h1 hlt)
      rcases lt_trichotomy y y₂ with h4 | h4 | h4
      · exact absurd h3 (A'.vo y hy y₂ hy₂ h2 s' h4).not_gt
      · rw [h4] at h3; exact absurd h3 (lt_irrefl _)
      · exact h4
    refine ⟨k1, fun h4 => ?_⟩
    by_contra hn
    exact absurd (k2 (lt_of_le_of_ne (not_lt.1 hn) hne.symm)) h4.not_gt
  · have e1 : x ∈ A.L ∪ A.R := h1.imp And.left And.left
    have e2 : y ∈ A'.L ∪ A'.R := h1.imp And.right And.right
    have d1 := A.sgn x₂ hx₂ x hx s e1
    have d2 := A'.sgn y₂ hy₂ y hy s' e2
    have n1 := A.v0 x₂ hx₂ s
    have n2 := A'.v0 y₂ hy₂ s'
    have k := m _ _ c1 c2 c3 n1 n2
    rcases lt_or_gt_of_ne n1 with h3 | h3
    · exact iff_of_false (d1.1 h3).not_gt (d2.1 (k.1 h3)).not_gt
    · exact iff_of_true (d1.2 h3) (d2.2 (lt_of_le_of_ne (not_lt.1 fun h4 => absurd (k.2 h4) h3.not_gt) n2.symm))

end Ctx

/-- A point of a rail where the gate comes to the window. -/
structure RailSeat (F : ℂ → ℂ) (O : Set ℂ) (l R : ℝ) (p : ℂ) : Prop where
  re : p.re ∈ N11_1FinRail.J
  im : p.im = 0 ∨ p.im = Hh
  lim : ∃ g₀ : ℂ, g₀ ≠ 0 ∧ |Real.log ‖g₀‖ - l| < R ∧ Tendsto F (𝓝[box N11_1FinRail.J 0 Hh] p) (𝓝 g₀)
  ev : ∀ᶠ z in 𝓝[box N11_1FinRail.J 0 Hh] p, F z ∈ O

theorem Rdr.at_rail (A : Rdr k B cL cR F E g τ) {p : ℂ} (h1 : p.re ∈ N11_1FinRail.J) (h2 : p.im = 0 ∨ p.im = Hh) :
    Tendsto (fun z => A.M (F z)) (𝓝[box N11_1FinRail.J 0 Hh] p) (𝓝[H] (((A.Pt p).re : ℝ) : ℂ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with z hz using A.up (A.gt.maps hz)⟩
  rw [← rail_re A.gt.rail h1 h2]
  refine ((A.gt.rail.cont p (rail_tall h1 h2)).mono box_tall).tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz using A.gt.eq z hz

theorem RailSeat.ac {p : ℂ} (h : RailSeat F O l R p) (hF : EqOn F F' (box N11_1FinRail.J 0 Hh)) : Ac A A' O l R (A.Pt p).re (A'.Pt p).re := by
  obtain ⟨g₀, h1, h2, h3⟩ := h.lim
  have := rail_nb (rail_tall h.re h.im)
  obtain ⟨𝒱, h𝒱⟩ := Ultrafilter.exists_le (𝓝[box N11_1FinRail.J 0 Hh] p)
  have hb : ∀ᶠ z in (𝒱 : Filter ℂ), z ∈ box N11_1FinRail.J 0 Hh := h𝒱 self_mem_nhdsWithin
  refine ⟨g₀, 𝒱.map F, h2, h1, tendsto_nhdsWithin_iff.2 ⟨h3.mono_left h𝒱, h𝒱 h.ev⟩, ?_, ?_⟩
  · exact Filter.tendsto_map'_iff.2 (((A.at_rail h.re h.im).mono_left h𝒱).mono_right nhdsWithin_le_nhds)
  · refine Filter.tendsto_map'_iff.2 ((((A'.at_rail h.re h.im).mono_left h𝒱).mono_right nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [hb] with z hz
    show A'.M (F' z) = A'.M (F z); rw [hF hz]

/-- A common boundary point on a rail is the same point of the rail for both. -/
theorem thru (hc : Com O A.Q A'.Q l R) (hF : EqOn F F' (box N11_1FinRail.J 0 Hh)) (a : Ac A A' O l R x y) {p : ℂ} (h1 : p.re ∈ N11_1FinRail.J)
    (h2 : p.im = 0 ∨ p.im = Hh) (e : x = (A.Pt p).re) : y = (A'.Pt p).re := by
  obtain ⟨-, -, ρ, hρ, f, f1, -, -, -, f5⟩ := a.core hc
  obtain ⟨b1, -⟩ := f5 x ⟨by linarith, by linarith⟩
  rw [f1, e] at b1
  have := rail_nb (rail_tall h1 h2)
  have h3 := tendsto_nhds_of_tendsto_nhdsWithin (b1.comp (A.at_rail h1 h2))
  have h4 := tendsto_nhds_of_tendsto_nhdsWithin (A'.at_rail h1 h2)
  have := tendsto_nhds_unique h3 (h4.congr' (by
    filter_upwards [self_mem_nhdsWithin] with z hz
    show A'.M (F' z) = A'.M (A.Z (A.M (F z))); rw [A.Zi _ (A.gt.maps hz), hF hz]))
  exact_mod_cast this

namespace Ctx

variable {Ob : Region} (h : Ctx A A' O Ob c R) (hF : EqOn F F' (box N11_1FinRail.J 0 Hh)) {p₀ r₀ : ℂ} (hp : RailSeat F O (level c) R p₀) (hp0 : p₀.im = 0)
  (hr : RailSeat F O (level c) R r₀) (hr0 : r₀.im = Hh)
include h hF hp hp0 hr hr0

/-- **The rails match.** -/
theorem rails : Rails A.Pt A'.Pt A.Bad A'.Bad A.ht A'.ht (chi k) where
  good p h1 h2 := by
    refine ⟨(A.rail p h1 h2).1, (A'.rail p h1 h2).1, ?_⟩
    have key : ∀ {s : ℂ}, RailSeat F O (level c) R s → p.im = s.im → A.ht (A.Pt p).re = A'.ht (A'.Pt p).re := fun {s} hs e => by
      rw [A.railh p s h1 hs.re h2 e, A'.railh p s h1 hs.re h2 e]
      exact h.ht_eq (hs.ac hF) (A.rail s hs.re hs.im).1 (A'.rail s hs.re hs.im).1
    rcases h2 with h2 | h2
    · exact key hp (h2.trans hp0.symm)
    · exact key hr (h2.trans hr0.symm)
  top _ x hx := by
    have h1 : ((x : ℂ) + iH).re ∈ N11_1FinRail.J := by simpa using hx
    have h2 : ((x : ℂ) + iH).im = Hh := by simp
    rw [top_or A.gt.rail q_rail.1 q_rail.2 hp.re hp0 h1 h2 hr.re hr0, top_or A'.gt.rail q_rail.1 q_rail.2 hp.re hp0 h1 h2 hr.re hr0]
    refine h.ord (hr.ac hF) (A.rail _ hr.re hr.im).1 (A'.rail _ hr.re hr.im).1 (hp.ac hF) (A.rail _ hp.re hp.im).1 (A'.rail _ hp.re hp.im).1
      (A.rail _ hp.re hp.im).2 (A'.rail _ hp.re hp.im).2 fun e => ?_
    have := congrArg Complex.im (rail_inj A.gt.rail hr.re hr.im hp.re hp.im e)
    rw [hr0, hp0] at this
    exact Hh_pos.ne' this

omit hr hr0 in
/-- **The rims match.** -/
theorem all_match {p : ℂ} (hfr : p ∈ frontier O) (hl : |Real.log ‖p‖ - level c| < R) (h0 : p ≠ 0) :
    p ∉ A.Q ∧ p ∉ A'.Q ∧ Match O A.M A'.M A.Pt A'.Pt (chi k) A.Bad A'.Bad A.ht A'.ht p := by
  have hnO : p ∉ O := by rw [h.com.op.frontier_eq] at hfr; exact hfr.2
  refine ⟨fun hQ => hnO (h.com.symm.pull A.gt.ch.op hQ h0 hl (frontier_subset_closure hfr)),
    fun hQ => hnO (h.com.pull A'.gt.ch.op hQ h0 hl (frontier_subset_closure hfr)), fun 𝒰 h𝒰 x y hx hy hxb hyb hxq hyq => ?_⟩
  have a : Ac A A' O (level c) R x y := ⟨p, 𝒰, hl, h0, h𝒰, hx, hy⟩
  refine ⟨h.ht_eq a hxb hyb, fun _ => ?_⟩
  have key : ∀ s : ℂ, s.re ∈ N11_1FinRail.J → s.im = 0 → x = (A.Pt s).re → y = (A'.Pt s).re → (x < (A.Pt q).re ↔ y < (A'.Pt q).re) := fun s h1 h2 e e' => by
    rw [e, e', low_mono A.gt.rail h1 h2 q_rail.1 q_rail.2, low_mono A'.gt.rail h1 h2 q_rail.1 q_rail.2]
  by_cases h1 : ∃ s : ℂ, s.re ∈ N11_1FinRail.J ∧ s.im = 0 ∧ x = (A.Pt s).re
  · obtain ⟨s, h1, h2, e⟩ := h1
    exact key s h1 h2 e (thru h.com hF a h1 (Or.inl h2) e)
  by_cases h1' : ∃ s : ℂ, s.re ∈ N11_1FinRail.J ∧ s.im = 0 ∧ y = (A'.Pt s).re
  · obtain ⟨s, h1, h2, e⟩ := h1'
    exact key s h1 h2 (thru h.com.symm hF.symm a.symm h1 (Or.inl h2) e) e
  push Not at h1 h1'
  rw [low_or A.gt.rail h1 q_rail.1 q_rail.2 hp.re hp0, low_or A'.gt.rail h1' q_rail.1 q_rail.2 hp.re hp0]
  exact h.ord a hxb hyb (hp.ac hF) (A.rail _ hp.re hp.im).1 (A'.rail _ hp.re hp.im).1 (A.rail _ hp.re hp.im).2 (A'.rail _ hp.re hp.im).2 (h1 _ hp.re hp0)

end Ctx

end IGBlueprint.Lib.Wid.N11_4Sdm
