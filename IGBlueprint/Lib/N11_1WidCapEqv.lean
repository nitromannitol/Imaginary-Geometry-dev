import IGBlueprint.Lib.N11_1FinCapLaw
import IGBlueprint.Lib.N11_1FinCapRim
import IGBlueprint.Lib.N11_1WidCapLaw
import IGBlueprint.Lib.N11_1WidCapRim

/-! # Node 11.1 for wider gates, `CapDensity`: the laws of the gates are equivalent (`obs_equiv`) -/

set_option autoImplicit false

set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory
open ProbabilityTheory
open Filter
open Topology
open Set
open Function
open Metric
open InnerProductSpace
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
open LQGMetric
open IGBlueprint.Lib.N25_2 (equivalent_map equivalent_trans gff_gffLaw isProbabilityMeasure_gffLaw measurable_restrictField)

namespace IGBlueprint.Lib.Wid.N11_1FinCap

open IGBlueprint.Lib.N11_1FinCap

variable [Tall]

open IGBlueprint

variable {n : ℕ} {C : Comparison n} {s : Twin} {m : SphereMap} {N : ℕ} {B δ k : ℝ}

/-- The closed observed part. -/
def cslab : Set ℂ := Icc (1 : ℝ) 3 ×ℂ Icc (0 : ℝ) Hh

theorem cslab_compact : IsCompact cslab := isCompact_Icc.reProdIm isCompact_Icc

theorem slab_c : points slab ⊆ cslab := fun _ hz =>
  Complex.mem_reProdIm.2 ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩

theorem cslab_re {p : ℂ} (hp : p ∈ cslab) : |p.re| ≤ 3 := by
  have h := (Complex.mem_reProdIm.1 hp).1
  exact abs_le.2 ⟨by linarith [h.1], h.2⟩

theorem cslab_tall : cslab ⊆ tall := fun p hp =>
  ⟨mem_J.2 ((cslab_re hp).trans_lt (by norm_num)), (Complex.mem_reProdIm.1 hp).2⟩

theorem cslab_cases {p : ℂ} (hp : p ∈ cslab) : p ∈ box J 0 Hh ∨ p.im = 0 ∨ p.im = Hh := by
  by_cases hr : p.im = 0 ∨ p.im = Hh
  · exact Or.inr hr
  · push Not at hr
    have h := cslab_tall hp
    exact Or.inl ⟨h.1, lt_of_le_of_ne h.2.1 (Ne.symm hr.1), lt_of_le_of_ne h.2.2 hr.2⟩

section Row

variable (hC : C.valid N B δ)

include hC

/-- The closure of the observed parts. -/
theorem ob_closure (t : Bool) : closure (points (Obw hC t)) ⊆ ⋃ i, gp (C.A t) i '' cslab := by
  have hcomp : IsCompact (⋃ i, gp (C.A t) i '' cslab) := isCompact_iUnion fun i =>
    cslab_compact.image_of_continuousOn ((gp_rail (hC.2.2.2.1 t) i).cont.mono cslab_tall)
  refine closure_minimal ?_ hcomp.isClosed
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨i, w, hw, rfl⟩ := Vs_iff.1 hz
  refine mem_iUnion.2 ⟨i, w, slab_c hw, ?_⟩
  rw [← gf_same hC t i (slab_box hw), nc_gf (hC.2.2.2.1 t) i (slab_box hw)]

theorem ob_compact (t : Bool) : IsCompact (closure (points (Obw hC t))) :=
  (isCompact_iUnion fun i => cslab_compact.image_of_continuousOn
    ((gp_rail (hC.2.2.2.1 t) i).cont.mono cslab_tall)).of_isClosed_subset isClosed_closure (ob_closure hC t)

theorem gp_o (t : Bool) (i : Fin n) {w : ℂ} (hw : w ∈ box J 0 Hh) : gp (C.A t) i w ∈ points (Ow hC t) :=
  ⟨gf (C.A false) i w, mem_iUnion.2 ⟨i, w, hw, rfl⟩, by rw [← gf_same hC t i hw, nc_gf (hC.2.2.2.1 t) i hw]⟩

theorem ob_cl_o (t : Bool) : closure (points (Obw hC t)) ∩ IGBlueprint.H ⊆ points (Ow hC t) := by
  rintro v ⟨hv, hvH⟩
  obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 (ob_closure hC t hv)
  rcases cslab_cases hp with h | h
  · exact gp_o hC t i h
  · have h1 := (gp_rail (hC.2.2.2.1 t) i).real p (cslab_tall hp).1 h
    have h2 : 0 < (gp (C.A t) i p).im := hvH
    rw [h1] at h2
    exact absurd h2 (lt_irrefl _)

/-- Real points of the closure are on the rails, and a gate covers their neighborhoods. -/
theorem ob_real (t : Bool) {x : ℝ} (hx : (x : ℂ) ∈ closure (points (Obw hC t))) :
    ∃ i, ∃ r > 0, ball (x : ℂ) r ∩ QuantumZipper.H ⊆ gp (C.A t) i '' box (Ioo (-(34 / 10)) (34 / 10)) 0 Hh := by
  obtain ⟨i, p, hp, e⟩ := mem_iUnion.1 (ob_closure hC t hx)
  have hR := gp_rail (hC.2.2.2.1 t) i
  have hr : p.im = 0 ∨ p.im = Hh := by
    rcases cslab_cases hp with h | h
    · have h2 := hR.up p h
      rw [e, Complex.ofReal_im] at h2
      exact absurd h2 (lt_irrefl _)
    · exact h
  have h1 : gp (C.A t) i '' box (Ioo (-(34 / 10)) (34 / 10)) 0 Hh ∈ 𝓝[QuantumZipper.H] (x : ℂ) := by
    rw [← e]
    refine rail_nhds hR (cslab_tall hp).1 hr (image_mem_map ?_)
    have h7 : {v : ℂ | |v.re| < 34 / 10} ∈ 𝓝 p :=
      (isOpen_lt Complex.continuous_re.abs continuous_const).mem_nhds ((cslab_re hp).trans_lt (by norm_num))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h7] with v hv1 hv2 using ⟨abs_lt.1 hv2, hv1.2⟩
  obtain ⟨r, hr0, hrs⟩ := Metric.mem_nhdsWithin_iff.1 h1
  exact ⟨i, r, hr0, hrs⟩

theorem box34 : box (Ioo (-(34 / 10)) (34 / 10)) 0 Hh ⊆ box J 0 Hh :=
  box_mono (Ioo_subset_Ioo (by norm_num) (by norm_num)) 0 Hh

theorem ob_con (t : Bool) {x : ℝ} (hx : (x : ℂ) ∈ closure (points (Obw hC t))) :
    ∃ r : ℝ, 0 < r ∧ ball (x : ℂ) r ∩ QuantumZipper.H ⊆ points (Ow hC t) := by
  obtain ⟨i, r, hr, h⟩ := ob_real hC t hx
  refine ⟨r, hr, fun z hz => ?_⟩
  obtain ⟨w, hw, rfl⟩ := h hz
  exact gp_o hC t i (box34 hC hw)

theorem ob_ne (hn : 0 < n) (t : Bool) : (points (Obw hC t)).Nonempty := by
  refine ⟨_, gp_ob hC t ⟨0, hn⟩ (x := (2 : ℝ) + (1 / 2 : ℝ) * Complex.I) ?_⟩
  constructor
  · show ((2 : ℝ) + (1 / 2 : ℝ) * Complex.I : ℂ).re ∈ Ioo (1 : ℝ) 3
    simp; norm_num
  · show ((2 : ℝ) + (1 / 2 : ℝ) * Complex.I : ℂ).im ∈ Ioo (0 : ℝ) Hh
    have := one_le_Hh
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, Complex.I_re, Complex.ofReal_re, mem_Ioo]
    constructor <;> linarith

theorem mean_ob (t : Bool) : ContinuousOn ((C.A t).d.w.mean k) (points (Obw hC t)) := fun z hz =>
  ((N4_1.mean_spec' k _).1 z (o_h hC t (ob_o hC t hz))).1.continuousAt.continuousWithinAt

/-- The law of the observations, up to equivalence, is that of a field in the gates. -/
theorem obs_ref (hn : 0 < n) (t : Bool) : Equivalent (((C.A t).d.w.field k).map (obs k (C.A t)))
    ((N4_1.ref (Ow hC t) (Obw hC t) ((C.A t).d.w.mean k)).map (Th hC k t)) := by
  have hle : Obw hC t ≤ hWin := (ob_o hC t).trans (o_h' hC t)
  have h1 := N4_1.equivalent_restrict_half (O := Ow hC t) (Ob := Obw hC t) (N4_1.locInt_mean' k (C.A t).d.w)
    (o_h hC t) (ob_o hC t) (ob_compact hC t) (ob_cl_o hC t) (ob_ne hC hn t) fun x hx => ob_con hC t hx
  have h2 := equivalent_map (measurable_Th hC (k := k) t) h1
  rw [Measure.map_map (measurable_Th hC t) (measurable_restrictField hle)] at h2
  have e : Th hC k t ∘ restrictField (Obw hC t) = obs k (C.A t) := funext fun u => (obs_Th hC t u).symm
  rw [e] at h2
  exact h2

end Row

section Two

variable (hC : C.valid N B δ) (h : s.Ok k) (hS : Starts C s m)

include hC h hS

/-- The difference of the means vanishes on the rails, in the half-plane. -/
theorem dl_real (i : Fin n) {x r : ℝ} (hr : ball (x : ℂ) r ∩ QuantumZipper.H ⊆
      gp (C.A false) i '' box (Ioo (-(34 / 10)) (34 / 10)) 0 Hh) {t : ℝ} (ht : t ∈ Ioo (x - r) (x + r)) :
    Tendsto (fun v => dl C s k (fc (C.A false).d v)) (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 0) := by
  have hv := hC.2.2.2.1 false
  have hR := gp_rail hv i
  set Q : Set ℂ := box (Ioo (-(34 / 10)) (34 / 10)) 0 Hh with hQ
  have hQJ : Q ⊆ box J 0 Hh := box34 hC
  rw [tendsto_iff_ultrafilter]
  intro u hu
  have hball : ball (x : ℂ) r ∩ QuantumZipper.H ∈ 𝓝[QuantumZipper.H] (t : ℂ) := by
    refine inter_mem (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds ?_)) self_mem_nhdsWithin
    rw [mem_ball, Complex.dist_of_im_eq (by simp), Complex.ofReal_re, Complex.ofReal_re, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have h1 : ∀ᶠ v in (u : Filter ℂ), invFunOn (gp (C.A false) i) Q v ∈ Q ∧
      gp (C.A false) i (invFunOn (gp (C.A false) i) Q v) = v := by
    filter_upwards [hu hball] with v hv' using ⟨invFunOn_mem (hr hv'), invFunOn_eq (hr hv')⟩
  set K : Set ℂ := Icc (-(34 / 10)) (34 / 10) ×ℂ Icc 0 Hh with hK
  have h2 : K ∈ u.map (invFunOn (gp (C.A false) i) Q) := mem_map.2 (h1.mono fun z hz =>
    Complex.mem_reProdIm.2 ⟨Ioo_subset_Icc_self hz.1.1, Ioo_subset_Icc_self hz.1.2⟩)
  obtain ⟨p, hp, hle⟩ := (isCompact_Icc.reProdIm isCompact_Icc : IsCompact K).ultrafilter_le_nhds _
    (le_principal_iff.2 h2)
  obtain ⟨hp1, hp2⟩ := Complex.mem_reProdIm.1 hp
  have hle' : Tendsto (invFunOn (gp (C.A false) i) Q) u (𝓝[box J 0 Hh] p) :=
    tendsto_nhdsWithin_iff.2 ⟨hle, h1.mono fun z hz => hQJ hz.1⟩
  have hpa : |p.re| < 7 / 2 := (abs_le.2 hp1).trans_lt (by norm_num)
  have hpt : p ∈ tall := ⟨mem_J.2 (hpa.trans (by norm_num)), hp2⟩
  have h3 : gp (C.A false) i p = (t : ℂ) := by
    have h4 := ((hR.cont p hpt).mono box_tall).tendsto.comp hle'
    have h5 : Tendsto id (u : Filter ℂ) (𝓝 (gp (C.A false) i p)) := h4.congr' (h1.mono fun z hz => hz.2)
    exact tendsto_nhds_unique h5 (hu.trans nhdsWithin_le_nhds)
  have hr' : p.im = 0 ∨ p.im = Hh := by
    by_contra h4
    push Not at h4
    have h5 := hR.up p ⟨hpt.1, lt_of_le_of_ne hp2.1 (Ne.symm h4.1), lt_of_le_of_ne hp2.2 h4.2⟩
    rw [h3, Complex.ofReal_im] at h5
    exact lt_irrefl _ h5
  refine ((dg_rail hC h hS i hpa hr').comp hle').congr' ?_
  filter_upwards [h1] with v hv'
  rw [comp_apply, ← dl_gf hC h hS i (hQJ hv'.1), gf_eq hv i (box_tall (hQJ hv'.1)), hv'.2]

/-- The mean of the second experiment in the half-plane of the first. -/
def s₁ (C : Comparison n) (s : Twin) (k : ℝ) (v : ℂ) : ℝ :=
  (C.A false).d.w.mean k v + dl C s k (fc (C.A false).d v)

theorem fc_o {v : ℂ} (hv : v ∈ points (Ow hC false)) : fc (C.A false).d v ∈ Ga C := by
  obtain ⟨z, hz, rfl⟩ := hv
  rw [fc_nc (ga_dm hC false hz)]
  exact hz

theorem dl_o : HarmonicOnNhd (fun v => dl C s k (fc (C.A false).d v)) (points (Ow hC false)) := fun v hv => by
  have hvH := o_h hC false hv
  refine N4_1.harmonicAt_comp (dl_harm hC h hS _ ?_)
    ((fc_diff (hC.2.2.2.1 false).1).analyticAt (QuantumZipper.isOpen_H.mem_nhds hvH))
  obtain ⟨i, w, hw, e⟩ := mem_iUnion.1 (fc_o hC h hS hv)
  rw [← e]
  exact gf_Rg hC h hS i le_rfl hw

theorem s1_cont : ContinuousOn (s₁ C s k) (points (Obw hC false)) := fun v hv =>
  ((mean_ob hC false v hv).add
    ((dl_o hC h hS v (ob_o hC false hv)).1.continuousAt.continuousWithinAt))

/-- **The laws of the observations are equivalent.** -/
theorem obs_equiv (hn : 0 < n) : Equivalent (((C.A true).d.w.field k).map (obs k (C.A true)))
    (((C.A false).d.w.field k).map (obs k (C.A false))) := by
  have hv := hC.2.2.2.1
  refine equivalent_trans (obs_ref hC hn true) (equivalent_trans ?_ ⟨(obs_ref hC hn false).2, (obs_ref hC hn false).1⟩)
  -- the law of the second experiment in the half-plane of the first
  have hpr : ∀ t, ∀ σ : ℂ → ℝ, IsProbabilityMeasure ((N4_1.ref (Ow hC t) (Obw hC t) σ).map (Th hC k t)) :=
    fun t σ => by
      have := isProbabilityMeasure_gffLaw (adm_o hC t) (m := fun _ => 0) locallyIntegrableOn_zero
      have hm1 : Measurable fun T : Fld (Ow hC t) => restrictField (Obw hC t) T + regular (Obw hC t) σ := by
        have := N25_2.measurableAdd₂_fld (U := Obw hC t)
        exact (measurable_restrictField (ob_o hC t)).add_const _
      have h1 : IsProbabilityMeasure (N4_1.ref (Ow hC t) (Obw hC t) σ) :=
        (Measure.isProbabilityMeasure_map_iff hm1.aemeasurable).2 inferInstance
      exact (Measure.isProbabilityMeasure_map_iff (measurable_Th hC t).aemeasurable).2 inferInstance
  have e : (N4_1.ref (Ow hC true) (Obw hC true) ((C.A true).d.w.mean k)).map (Th hC k true) =
      (N4_1.ref (Ow hC false) (Obw hC false) (s₁ C s k)).map (Th hC k false) := by
    have := hpr true ((C.A true).d.w.mean k)
    have := hpr false (s₁ C s k)
    refine one_ext (reads_row n) fun c => ?_
    obtain ⟨ψ, hψ⟩ := exists_dic hC c
    rw [ref_char hC true (mean_ob hC true) hψ, ref_char hC false (s1_cont hC h hS) hψ]
    congr 3
    refine congrArg _ (Finset.sum_congr rfl fun i _ => int_eq (c i).tsupport_subset fun w hw => ?_)
    have hwb := slab_box hw
    rw [mn, mn, s₁, ← gf_eq (hv false) i (box_tall hwb), dl_gf hC h hS i hwb, dg, mn, mn]
    ring
  rw [e]
  refine equivalent_map (measurable_Th hC false) (N4_1.equivalent_ref_shift (o_h hC false) (ob_o hC false)
    (ob_compact hC false) (ob_cl_o hC false) ((ob_ne hC hn false).mono (ob_o hC false)) (s1_cont hC h hS)
    (mean_ob hC false) ?_ fun x hx => ?_)
  · have e2 : (fun v => s₁ C s k v - (C.A false).d.w.mean k v) = fun v => dl C s k (fc (C.A false).d v) := by
      funext v; simp [s₁]
    exact e2 ▸ dl_o hC h hS (k := k)
  · obtain ⟨i, r, hr, hb⟩ := ob_real hC false hx
    refine ⟨r, hr, fun z hz => ?_, fun t ht => ?_⟩
    · obtain ⟨w, hw, rfl⟩ := hb hz
      exact gp_o hC false i (box34 hC hw)
    · refine (dl_real hC h hS (k := k) i hb ht).congr fun v => ?_
      simp [s₁]

end Two

end IGBlueprint.Lib.Wid.N11_1FinCap
