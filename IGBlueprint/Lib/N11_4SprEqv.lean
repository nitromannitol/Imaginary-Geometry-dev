import IGBlueprint.Lib.N11_4SprLaw
import IGBlueprint.Lib.N11_1WidRNearGat

/-! # Node 11.4, `PairStep`: the laws in one gate are equivalent

`law_ref`: the law of the reading in the gates under `Law` is that of a zero boundary field off the record plus the mean. `ref_big`: this field may be taken
in the gates only. `equiv_laws`: if the two means in the gate have the same limits at the rails, the two laws are equivalent. -/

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
open IGBlueprint.Lib.N25_2 (measurable_fld_iff measurable_eval regular_apply restrictField_eq measurable_add_fld equivalent_map equivalent_trans gff_gffLaw isProbabilityMeasure_gffLaw measurable_restrictField)

open IGBlueprint.Lib.N11_1FinCap hiding Dic Ga Vs cht nc_ne slab_H toH reads_row gs_up
open IGBlueprint.Lib.Wid.N11_1FinCap
open InteractingSLE.GFF

open IGBlueprint.Lib.N11_1Rep (off)
open IGBlueprint.Lib.Wid.N11_1Rep (Law)
open IGBlueprint.Lib.Wid.N11_1RepNear (Qd Qd_open Qd_dm gate_Qd gate_off Ei exists_phys law_vals vals measurable_vals)
open IGBlueprint.Lib.N11_1RepNear (Lam Lam_apply)

namespace IGBlueprint.Lib.Wid.N11_4Spr

variable [Tall]

open IGBlueprint

variable {n : ℕ} {A : Bool → Partition n} {N : ℕ} {B δ k : ℝ}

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

variable (hC : Duo A N B δ)

include hC in
theorem big_ga (t : Bool) : Big A t (Ga A) := ⟨ga_open hC, Subset.rfl, ga_dm hC t⟩

/-- The gates in the half-plane of one of the chords. -/
abbrev Ow (t : Bool) : Window := Oww hC (big_ga hC t)

include hC

/-- The closure of the observed parts. -/
theorem ob_closure (t : Bool) : closure (points (Obw hC t)) ⊆ ⋃ i, gp (A t) i '' cslab := by
  have hcomp : IsCompact (⋃ i, gp (A t) i '' cslab) := isCompact_iUnion fun i =>
    cslab_compact.image_of_continuousOn ((gp_rail (hC.1 t) i).cont.mono cslab_tall)
  refine closure_minimal ?_ hcomp.isClosed
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨i, w, hw, rfl⟩ := Vs_iff.1 hz
  refine mem_iUnion.2 ⟨i, w, slab_c hw, ?_⟩
  rw [← gf_same hC t i (slab_box hw), nc_gf (hC.1 t) i (slab_box hw)]

theorem ob_compact (t : Bool) : IsCompact (closure (points (Obw hC t))) :=
  (isCompact_iUnion fun i => cslab_compact.image_of_continuousOn
    ((gp_rail (hC.1 t) i).cont.mono cslab_tall)).of_isClosed_subset isClosed_closure (ob_closure hC t)

theorem gp_o (t : Bool) (i : Fin n) {w : ℂ} (hw : w ∈ box J 0 Hh) : gp (A t) i w ∈ points (Ow hC t) :=
  ⟨gf (A false) i w, mem_iUnion.2 ⟨i, w, hw, rfl⟩, by rw [← gf_same hC t i hw, nc_gf (hC.1 t) i hw]⟩

theorem ob_cl_o (t : Bool) : closure (points (Obw hC t)) ∩ IGBlueprint.H ⊆ points (Ow hC t) := by
  rintro v ⟨hv, hvH⟩
  obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 (ob_closure hC t hv)
  rcases cslab_cases hp with h | h
  · exact gp_o hC t i h
  · have h1 := (gp_rail (hC.1 t) i).real p (cslab_tall hp).1 h
    have h2 : 0 < (gp (A t) i p).im := hvH
    rw [h1] at h2
    exact absurd h2 (lt_irrefl _)

/-- Real points of the closure are on the rails, and a gate covers their neighborhoods. -/
theorem ob_real (t : Bool) {x : ℝ} (hx : (x : ℂ) ∈ closure (points (Obw hC t))) :
    ∃ i, ∃ r > 0, ball (x : ℂ) r ∩ QuantumZipper.H ⊆ gp (A t) i '' box (Ioo (-(34 / 10)) (34 / 10)) 0 Hh := by
  obtain ⟨i, p, hp, e⟩ := mem_iUnion.1 (ob_closure hC t hx)
  have hR := gp_rail (hC.1 t) i
  have hr : p.im = 0 ∨ p.im = Hh := by
    rcases cslab_cases hp with h | h
    · have h2 := hR.up p h
      rw [e, Complex.ofReal_im] at h2
      exact absurd h2 (lt_irrefl _)
    · exact h
  have h1 : gp (A t) i '' box (Ioo (-(34 / 10)) (34 / 10)) 0 Hh ∈ 𝓝[QuantumZipper.H] (x : ℂ) := by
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

theorem reg_zero (t : Bool) : regular (Obw hC t) (fun _ => (0 : ℝ)) = 0 := by
  refine N25_2.fld_ext fun φ => ?_
  rw [regular_apply locallyIntegrableOn_zero]
  simp

/-- The field in a larger domain, read in the gates, is equivalent to the field in the gates. -/
theorem ref_big (hn : 0 < n) {t : Bool} {G : Set ℂ} (hG : Big A t G) (s : ℂ → ℝ) :
    Equivalent (N4_1.ref (Oww hC hG) (Obw hC t) s) (N4_1.ref (Ow hC t) (Obw hC t) s) := by
  have hsub : points (Ow hC t) ⊆ points (Oww hC hG) := image_mono hG.ga
  have key : ∀ {G' : Set ℂ} (hG' : Big A t G'), points (Ow hC t) ⊆ points (Oww hC hG') →
      Equivalent (((gffLaw hWin fun _ => 0).map (restrictField (Obw hC t))).map (· + regular (Obw hC t) s))
        (N4_1.ref (Oww hC hG') (Obw hC t) s) := fun {G'} hG' hs => by
    have h1 := N4_1.equivalent_restrict_half (O := Oww hC hG') (Ob := Obw hC t) (M := fun _ => 0) locallyIntegrableOn_zero
      (o_h hC hG') (ob_o hC hG') (ob_compact hC t) ((ob_cl_o hC t).trans hs) (ob_ne hC hn t) fun x hx => by
        obtain ⟨r, hr, hb⟩ := ob_con hC t hx
        exact ⟨r, hr, hb.trans hs⟩
    have h2 := equivalent_map (measurable_add_fld (regular (Obw hC t) s)) h1
    have hm1 : Measurable fun T : Fld (Oww hC hG') => restrictField (Obw hC t) T + regular (Obw hC t) (fun _ => 0) :=
      (measurable_add_fld _).comp (measurable_restrictField (ob_o hC hG'))
    rw [Measure.map_map (measurable_add_fld _) hm1] at h2
    have e : ((· + regular (Obw hC t) s) ∘ fun T : Fld (Oww hC hG') => restrictField (Obw hC t) T + regular (Obw hC t) fun _ => 0) =
        fun T => restrictField (Obw hC t) T + regular (Obw hC t) s := by
      funext T
      simp only [comp_apply, reg_zero, add_zero]
    rw [e] at h2
    exact h2
  have a := key hG hsub
  have b := key (big_ga hC t) Subset.rfl
  exact equivalent_trans ⟨a.2, a.1⟩ b

omit hC in
theorem big_qd (hC : Duo A N B δ) {t : Bool} {e : Curve} {K : Measure HField} {m : ℂ → ℝ} (hL : Law k (A t) e K m) : Big A t (Qd (A t) e) where
  op := Qd_open (hC.1 t) e
  ga := iUnion_subset fun i => by
    rintro _ ⟨w, hw, rfl⟩
    rw [← gf_same hC t i hw]
    exact gate_Qd (hC.1 t) hL.off i hw
  dm := Qd_dm e

theorem mean_cont {t : Bool} {e : Curve} {K : Measure HField} {m : ℂ → ℝ} (hL : Law k (A t) e K m) :
    ContinuousOn m (points (Obw hC t)) := by
  obtain ⟨st, T, -, -, hc, hm, -⟩ := hL.run
  have h1 : ContinuousOn m (off (e.map (A t).core)) := by rw [hc]; exact hm.harm.continuousOn
  refine h1.mono ?_
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨i, w, hw, rfl⟩ := Vs_iff.1 hz
  rw [← gf_same hC t i (slab_box hw), nc_gf (hC.1 t) i (slab_box hw)]
  exact gate_off (hC.1 t) hL.off i (slab_box hw)

theorem prob_ref {t : Bool} {G : Set ℂ} (hG : Big A t G) (s : ℂ → ℝ) :
    IsProbabilityMeasure ((N4_1.ref (Oww hC hG) (Obw hC t) s).map (Th hC k t)) := by
  have := isProbabilityMeasure_gffLaw (adm_o hC hG) (m := fun _ => 0) locallyIntegrableOn_zero
  have hm1 : Measurable fun T : Fld (Oww hC hG) => restrictField (Obw hC t) T + regular (Obw hC t) s :=
    (measurable_add_fld _).comp (measurable_restrictField (ob_o hC hG))
  have h1 : IsProbabilityMeasure (N4_1.ref (Oww hC hG) (Obw hC t) s) :=
    (Measure.isProbabilityMeasure_map_iff hm1.aemeasurable).2 inferInstance
  exact (Measure.isProbabilityMeasure_map_iff (measurable_Th hC t).aemeasurable).2 inferInstance

/-- **The law of the reading in the gates**, as that of a field off the record. -/
theorem law_ref {t : Bool} {e : Curve} {K : Measure HField} {m : ℂ → ℝ} (hL : Law k (A t) e K m) :
    K.map (obs k (A t)) = (N4_1.ref (Oww hC (big_qd hC hL)) (Obw hC t) m).map (Th hC k t) := by
  have hv := hC.1 t
  have := hL.prob
  have := prob_ref (k := k) hC (big_qd hC hL) m
  have hmo := measurable_obs (k := k) hv
  have : IsProbabilityMeasure (K.map (obs k (A t))) := (Measure.isProbabilityMeasure_map_iff hmo.aemeasurable).2 inferInstance
  refine one_ext (reads_row n) fun c => ?_
  choose g hg1 hg2 hg3 using fun a => exists_phys hv hL.off a (c a)
  have hD : Dic A c (∑ a, g a) := ⟨g, fun a => by
    have h1 : Mv (gf (A t) a) (points slab) (toH (c a)) (g a) := ⟨(c a).tsupport_subset, hg2 a, hg3 a⟩
    exact h1.congr slab.isOpen fun w hw => (gf_same hC t a (slab_box hw)).symm, rfl⟩
  rw [ref_char hC (big_qd hC hL) (mean_cont hC hL) hD]
  have hG := (law_vals hv hL (fun a => (a, c a)) hg1).2 fun _ => 1
  have hvm := measurable_vals (n := n) fun a : Fin n => (a, c a)
  rw [integral_map hvm.aemeasurable (N11_1FinAff.measurable_cis _).aestronglyMeasurable] at hG
  have hs : Lam g (fun _ => 1) = ∑ a, g a := by
    rw [Lam_apply]
    simp
  beta_reduce at hG
  rw [hs] at hG
  have e1 : ∀ y : Row n, Complex.exp (Complex.I * ((∑ i, y i (c i) : ℝ) : ℂ)) =
      Complex.exp (((∑ j, 1 * vals (fun a => (a, c a)) y j : ℝ) : ℂ) * Complex.I) := fun y => by
    simp only [one_mul, vals]
    rw [mul_comm]
  simp only [e1]
  rw [hG, ← Complex.exp_add]
  congr 1
  simp only [one_mul]
  have e2 : ∀ i, ∫ w, mn (chi k) (gp (A t) i) m (lf (A t) i) w * c i w = ∫ z, Ei k (A t) m i z * c i z := fun i => rfl
  simp only [e2]
  push_cast
  ring

end Row

/-! ### One gate -/

section One

variable {A : Bool → Partition 1} (hC : Duo A N B δ)

/-- The difference of the means, in the half-plane of the first chord. -/
def dlt (A : Bool → Partition 1) (d : ℂ → ℝ) (v : ℂ) : ℝ := d (invFunOn (gp (A false) 0) (box J 0 Hh) v)

include hC

theorem gp_injb : InjOn (gp (A false) 0) (box J 0 Hh) := (gp_rail (hC.1 false) 0).inj.mono box_tall

theorem dlt_gp {d : ℂ → ℝ} {w : ℂ} (hw : w ∈ box J 0 Hh) : dlt A d (gp (A false) 0 w) = d w := by
  unfold dlt
  have h : gp (A false) 0 w ∈ gp (A false) 0 '' box J 0 Hh := mem_image_of_mem _ hw
  rw [gp_injb hC (invFunOn_mem h) hw (invFunOn_eq h)]

theorem ow_box : points (Ow hC false) = gp (A false) 0 '' box J 0 Hh := by
  have hv := hC.1 false
  ext v
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 hz
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact ⟨w, hw, (nc_gf hv 0 hw).symm⟩
  · rintro ⟨w, hw, rfl⟩
    exact gp_o hC false 0 hw

theorem dlt_harm {d : ℂ → ℝ} (hd : HarmonicOnNhd d (box J 0 Hh)) : HarmonicOnNhd (dlt A d) (points (Ow hC false)) := fun v hv => by
  have hR := gp_rail (hC.1 false) 0
  have hv' := hv
  rw [ow_box hC] at hv'
  have hbo := isOpen_box isOpen_J 0 Hh
  refine N4_1.harmonicAt_comp (hd _ (invFunOn_mem hv')) ?_
  have ho : IsOpen (gp (A false) 0 '' box J 0 Hh) := by rw [← ow_box hC]; exact (Ow hC false).isOpen
  exact (inv_diff hbo hR.diff (gp_injb hC)).analyticAt (ho.mem_nhds hv')

/-- The difference of the means vanishes at the rails. -/
theorem dlt_real {d : ℂ → ℝ} (h0 : ∀ p : ℂ, |p.re| < 7 / 2 → (p.im = 0 ∨ p.im = Hh) → Tendsto d (𝓝[box J 0 Hh] p) (𝓝 0)) {x r : ℝ}
    (hr : ball (x : ℂ) r ∩ QuantumZipper.H ⊆ gp (A false) 0 '' box (Ioo (-(34 / 10)) (34 / 10)) 0 Hh) {t : ℝ} (ht : t ∈ Ioo (x - r) (x + r)) :
    Tendsto (dlt A d) (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 0) := by
  have hR := gp_rail (hC.1 false) 0
  set K : Set ℂ := Icc (-(34 / 10)) (34 / 10) ×ℂ Icc 0 Hh with hK
  have hKc : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hKt : ∀ p ∈ K, |p.re| < 7 / 2 ∧ p ∈ tall := fun p hp => by
    obtain ⟨h1, h2⟩ := Complex.mem_reProdIm.1 hp
    have h3 : |p.re| < 7 / 2 := (abs_le.2 h1).trans_lt (by norm_num)
    exact ⟨h3, mem_J.2 (h3.trans (by norm_num)), h2⟩
  have hcl : IsClosed (gp (A false) 0 '' K) := (hKc.image_of_continuousOn (hR.cont.mono fun p hp => (hKt p hp).2)).isClosed
  have hsub : ball (x : ℂ) r ∩ QuantumZipper.H ⊆ gp (A false) 0 '' K := hr.trans (image_mono fun p hp =>
    Complex.mem_reProdIm.2 ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩)
  have htc : (t : ℂ) ∈ closure (ball (x : ℂ) r ∩ QuantumZipper.H) := by
    have hb : (t : ℂ) ∈ ball (x : ℂ) r := by
      rw [mem_ball, Complex.dist_of_im_eq (by simp), Complex.ofReal_re, Complex.ofReal_re, Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    exact isOpen_ball.inter_closure ⟨hb, frontier_subset_closure (N4_1.mem_frontier_H t)⟩
  obtain ⟨p, hp, e⟩ := closure_minimal hsub hcl htc
  obtain ⟨h1, h2⟩ := hKt p hp
  have hr' : p.im = 0 ∨ p.im = Hh := by
    by_contra h4
    push Not at h4
    have h5 := hR.up p ⟨h2.1, lt_of_le_of_ne h2.2.1 (Ne.symm h4.1), lt_of_le_of_ne h2.2.2 h4.2⟩
    rw [e, Complex.ofReal_im] at h5
    exact lt_irrefl _ h5
  have h6 : Tendsto (dlt A d ∘ gp (A false) 0) (𝓝[box J 0 Hh] p) (𝓝 0) := (h0 p h1 hr').congr' (by
    filter_upwards [self_mem_nhdsWithin] with w hw using (dlt_gp hC hw).symm)
  have h7 : (𝓝[QuantumZipper.H] (t : ℂ)) ≤ map (gp (A false) 0) (𝓝[box J 0 Hh] p) := by
    rw [← e]; exact rail_nhds hR h2.1 hr'
  exact (tendsto_map'_iff.2 h6).mono_left h7

/-- **The two laws are equivalent.** -/
theorem equiv_laws {e : Bool → Curve} {K : Bool → Measure HField} {m : Bool → ℂ → ℝ} (hL : ∀ t, Law k (A t) (e t) (K t) (m t))
    (hd : HarmonicOnNhd (fun z => Ei k (A true) (m true) 0 z - Ei k (A false) (m false) 0 z) (box J 0 Hh))
    (h0 : ∀ p : ℂ, |p.re| < 7 / 2 → (p.im = 0 ∨ p.im = Hh) →
      Tendsto (fun z => Ei k (A true) (m true) 0 z - Ei k (A false) (m false) 0 z) (𝓝[box J 0 Hh] p) (𝓝 0)) :
    Equivalent ((K true).map (obs k (A true))) ((K false).map (obs k (A false))) := by
  have hn : 0 < 1 := one_pos
  have big : ∀ t, Equivalent ((K t).map (obs k (A t))) ((N4_1.ref (Ow hC t) (Obw hC t) (m t)).map (Th hC k t)) := fun t => by
    rw [law_ref hC (hL t)]
    exact equivalent_map (measurable_Th hC t) (ref_big hC hn _ _)
  refine equivalent_trans (big true) (equivalent_trans ?_ ⟨(big false).2, (big false).1⟩)
  set d : ℂ → ℝ := fun z => Ei k (A true) (m true) 0 z - Ei k (A false) (m false) 0 z with hdd
  set s₁ : ℂ → ℝ := fun v => m false v + dlt A d v with hs
  have hH := dlt_harm hC hd
  have hc : ContinuousOn s₁ (points (Obw hC false)) := (mean_cont hC (hL false)).add fun v hv =>
    (hH v (ob_o hC (big_ga hC false) hv)).1.continuousAt.continuousWithinAt
  have e1 : (N4_1.ref (Ow hC true) (Obw hC true) (m true)).map (Th hC k true) =
      (N4_1.ref (Ow hC false) (Obw hC false) s₁).map (Th hC k false) := by
    have := prob_ref (k := k) hC (big_ga hC true) (m true)
    have := prob_ref (k := k) hC (big_ga hC false) s₁
    refine one_ext (reads_row 1) fun c => ?_
    obtain ⟨ψ, hψ⟩ := exists_dic hC c
    rw [ref_char hC _ (mean_cont hC (hL true)) hψ, ref_char hC _ hc hψ]
    congr 3
    refine congrArg _ (Finset.sum_congr rfl fun i _ => int_eq (c i).tsupport_subset fun w hw => ?_)
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have hwb := slab_box hw
    rw [mn, mn, hs]
    simp only [dlt_gp hC hwb, hdd, Ei]
    ring
  rw [e1]
  have ed : (fun v => s₁ v - m false v) = dlt A d := by funext v; simp [hs]
  refine equivalent_map (measurable_Th hC false) (N4_1.equivalent_ref_shift (o_h hC (big_ga hC false)) (ob_o hC (big_ga hC false))
    (ob_compact hC false) (ob_cl_o hC false) ((ob_ne hC hn false).mono (ob_o hC (big_ga hC false))) hc
    (mean_cont hC (hL false)) (by rw [ed]; exact hH) fun x hx => ?_)
  obtain ⟨i, r, hr, hb⟩ := ob_real hC false hx
  obtain rfl : i = 0 := Subsingleton.elim _ _
  refine ⟨r, hr, fun z hz => ?_, fun t ht => ?_⟩
  · obtain ⟨w, hw, rfl⟩ := hb hz
    exact gp_o hC false 0 (box34 hC hw)
  · rw [ed]
    exact dlt_real hC h0 hb ht

end One

end IGBlueprint.Lib.Wid.N11_4Spr
