import IGBlueprint.Lib.N11_1WidCapEqv

/-! # Node 11.4, `PairStep`: two chords with the same gates

`Duo`: two partitions with the same places. The lemmas of `N11_1WidCapDic`, `N11_1WidCapCon`, `N11_1WidCapLaw`, which are stated there for the two
partitions of a comparison, use only this; they are repeated for `Duo` with the same proofs. The window of the field (`Oww`) is any open set between the
gates and the domain. `ref_char`: the characteristic function of the reading of a field in the gates. -/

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
open IGBlueprint.Lib.N25_2 (measurable_fld_iff measurable_eval regular_apply restrictField_eq equivalent_map equivalent_trans gff_gffLaw isProbabilityMeasure_gffLaw measurable_restrictField)

open IGBlueprint.Lib.N11_1FinCap hiding Dic Ga Vs cht nc_ne slab_H toH reads_row gs_up
open IGBlueprint.Lib.Wid.N11_1FinCap
open InteractingSLE.GFF

namespace IGBlueprint.Lib.Wid.N11_4Spr

variable [Tall]

open IGBlueprint

variable {n : ℕ} {A : Bool → Partition n} {N : ℕ} {B δ k : ℝ}

/-- Two partitions with the same places. -/
def Duo (A : Bool → Partition n) (N : ℕ) (B δ : ℝ) : Prop :=
  (∀ t, (A t).valid N B δ) ∧ ∀ i, EqOn ((A false).place i) ((A true).place i) withRails

/-- `ψ` is the sum of the tests `c i` of the gates. -/
def Dic (A : Bool → Partition n) (c : Fin n → Test slab) (ψ : HTest) : Prop :=
  ∃ ψi : Fin n → HTest, (∀ i, Mv (gf (A false) i) (points slab) (toH (c i)) (ψi i)) ∧ ψ = ∑ i, ψi i

section Row

variable (hC : Duo A N B δ)

include hC

theorem gf_same (t : Bool) (i : Fin n) {w : ℂ} (hw : w ∈ box J 0 Hh) :
    gf (A t) i w = gf (A false) i w := by
  cases t with
  | false => rfl
  | true => exact (gf_congr hC.2 i hw).symm

theorem gs_diff (i : Fin n) : DifferentiableOn ℂ (gf (A false) i) (points slab) :=
  (gf_diff (hC.1 false) i).mono slab_box

theorem gs_inj (i : Fin n) : InjOn (gf (A false) i) (points slab) := fun v hv v' hv' e => by
  have hv0 := hC.1 false
  have h2 := congrArg (nc (A false).d) e
  rw [nc_gf hv0 _ (slab_box hv), nc_gf hv0 _ (slab_box hv')] at h2
  exact (gp_rail hv0 i).inj (box_tall (slab_box hv)) (box_tall (slab_box hv')) h2

theorem gs_up (i : Fin n) : MapsTo (gf (A false) i) (points slab) IGBlueprint.H := fun _ hv =>
  dm_H (hC.1 false).1 (gf_mem (hC.1 false) i (slab_box hv))

omit hC in
theorem Vs_iff {z : ℂ} : z ∈ Vs n (rw' (A false)) ↔ ∃ i, z ∈ gf (A false) i '' points slab := by
  constructor
  · rintro ⟨ξ, hξ, rfl⟩
    obtain ⟨i, hi⟩ := mem_sl.1 hξ.1
    have h1 : |ξ.re - 10 * i| < 4 := abs_lt.2 ⟨by linarith [hi.1], by linarith [hi.2]⟩
    refine ⟨i, ξ - ((10 * (i : ℝ) : ℝ) : ℂ), ⟨?_, ?_⟩, (rw'_eq _ h1).symm⟩
    · rw [Complex.sub_re, Complex.ofReal_re]
      exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
    · rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact hξ.2
  · rintro ⟨i, w, hw, rfl⟩
    have h4 : (w + ((10 * (i : ℝ) : ℝ) : ℂ)) - ((10 * (i : ℝ) : ℝ) : ℂ) ∈ box J 0 Hh := by
      rw [add_sub_cancel_right]; exact slab_box hw
    refine ⟨w + ((10 * (i : ℝ) : ℝ) : ℂ), ⟨mem_sl.2 ⟨i, ?_⟩, (sh_box.1 h4).2⟩, ?_⟩
    · rw [Complex.add_re, Complex.ofReal_re]
      have h1 : 1 < w.re ∧ w.re < 3 := hw.1
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
    · rw [rw'_eq _ (sh_box.1 h4).1, add_sub_cancel_right]

theorem Dic.supp {c : Fin n → Test slab} {ψ : HTest} (h : Dic A c ψ) : tsupport ψ ⊆ Vs n (rw' (A false)) := by
  obtain ⟨ψi, h1, rfl⟩ := h
  exact tsupport_sum _ fun i _ => (h1 i).to_.trans fun z hz => Vs_iff.2 ⟨i, hz⟩

theorem exists_dic (c : Fin n → Test slab) : ∃ ψ, Dic A c ψ := by
  choose ψi h using fun i => mv_exists slab.isOpen (gs_diff hC i) (gs_inj hC i) (gs_up hC i)
    (φ := toH (c i)) (c i).tsupport_subset
  exact ⟨_, ψi, h, rfl⟩

theorem cht (t : Bool) : N11_1FinCap.Cht (dm (A t).d) (nc (A t).d) where
  op := dm_open (hC.1 t).1
  sub := dm_H (hC.1 t).1
  diff := (nc_cht (hC.1 t).1).diff
  inj := (nc_cht (hC.1 t).1).inj
  img := Subset.antisymm (by rintro _ ⟨z, hz, rfl⟩; exact nc_mem hz) fun ζ hζ =>
    ⟨fc (A t).d ζ, mem_image_of_mem _ hζ, nc_fc (hC.1 t).1 hζ⟩

theorem nc_ne (t : Bool) : ∀ z ∈ dm (A t).d, deriv (nc (A t).d) z ≠ 0 := fun _ hz =>
  QuantumZipper.CA.deriv_ne_zero_of_injOn (cht hC t).op (cht hC t).diff (cht hC t).inj hz

theorem gs_dm (t : Bool) (i : Fin n) : gf (A false) i '' points slab ⊆ dm (A t).d := by
  rintro _ ⟨w, hw, rfl⟩
  rw [← gf_same hC t i (slab_box hw)]
  exact gf_mem (hC.1 t) i (slab_box hw)

theorem push_mv (t : Bool) (i : Fin n) (φ : Test slab) :
    Mv (gp (A t) i) (points slab) (toH φ) (pushT (A t) i φ) := by
  obtain ⟨h1, h2⟩ := pushT_spec (hC.1 t) i φ
  exact ⟨φ.tsupport_subset, h1, h2⟩

/-- The moved test of a sum of tests of the gates. -/
theorem Dic.moved {c : Fin n → Test slab} {ψ : HTest} (h : Dic A c ψ) (t : Bool) {ψ' : HTest}
    (h' : Mv (nc (A t).d) (dm (A t).d) ψ ψ') : ψ' = ∑ i, pushT (A t) i (c i) := by
  obtain ⟨ψi, h1, rfl⟩ := h
  have h2 : ∀ i, Mv (nc (A t).d) (dm (A t).d) (ψi i) (pushT (A t) i (c i)) := fun i => by
    obtain ⟨χ, hχ⟩ := (cht hC t).exists (ρ := ψi i) ((h1 i).to_.trans (gs_dm hC t i))
    have h3 := (h1 i).comp slab.isOpen (gs_diff hC i) (cht hC t).op (cht hC t).diff (cht hC t).inj
      (gs_dm hC t i) hχ
    have h4 := h3.congr slab.isOpen (g := gp (A t) i) fun w hw => by
      rw [comp_apply, ← gf_same hC t i (slab_box hw), nc_gf (hC.1 t) i (slab_box hw)]
    rw [← h4.unique (gp_deriv (hC.1 t) i) (push_mv hC t i (c i))]
    exact hχ
  exact h'.unique (nc_ne hC t) (Mv.sum _ fun i _ => h2 i)

/-- All gates in the plane. -/
def Ga (A : Bool → Partition n) : Set ℂ := ⋃ i, gf (A false) i '' box J 0 Hh

theorem gJ_inj (i : Fin n) : InjOn (gf (A false) i) (box J 0 Hh) := fun v hv v' hv' e => by
  have hv0 := hC.1 false
  have h2 := congrArg (nc (A false).d) e
  rw [nc_gf hv0 _ hv, nc_gf hv0 _ hv'] at h2
  exact (gp_rail hv0 i).inj (box_tall hv) (box_tall hv') h2

theorem ga_open : IsOpen (Ga A) := isOpen_iUnion fun i =>
  QuantumZipper.CA.isOpen_image_of_injOn (isOpen_box isOpen_J 0 Hh) (gf_diff (hC.1 false) i) (gJ_inj hC i)
    (isOpen_box isOpen_J 0 Hh) Subset.rfl

theorem ga_dm (t : Bool) : Ga A ⊆ dm (A t).d := by
  rintro z hz
  obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 hz
  rw [← gf_same hC t i hw]
  exact gf_mem (hC.1 t) i hw

omit hC in
theorem vs_ga : Vs n (rw' (A false)) ⊆ Ga A := fun z hz => by
  obtain ⟨i, w, hw, rfl⟩ := Vs_iff.1 hz
  exact mem_iUnion.2 ⟨i, w, slab_box hw, rfl⟩

theorem vs_open : IsOpen (Vs n (rw' (A false))) := by
  have e : Vs n (rw' (A false)) = ⋃ i, gf (A false) i '' points slab := by
    ext z; rw [Vs_iff, mem_iUnion]
  rw [e]
  exact isOpen_iUnion fun i => QuantumZipper.CA.isOpen_image_of_injOn slab.isOpen (gs_diff hC i) (gs_inj hC i)
    slab.isOpen Subset.rfl

/-- A domain between the gates and the domain of the chord. -/
structure Big (A : Bool → Partition n) (t : Bool) (G : Set ℂ) : Prop where
  op : IsOpen G
  ga : Ga A ⊆ G
  dm : G ⊆ dm (A t).d

variable {t : Bool} {G : Set ℂ} (hG : Big A t G)

/-- The domain in the half-plane of one of the chords. -/
def Oww (hC : Duo A N B δ) {t : Bool} {G : Set ℂ} (hG : Big A t G) : Window := ⟨nc (A t).d '' G, QuantumZipper.CA.isOpen_image_of_injOn (cht hC t).op
  (cht hC t).diff (cht hC t).inj hG.op hG.dm⟩

/-- The observed parts of one of the experiments, in its half-plane. -/
def Obw (t : Bool) : Window := ⟨nc (A t).d '' Vs n (rw' (A false)), QuantumZipper.CA.isOpen_image_of_injOn
  (cht hC t).op (cht hC t).diff (cht hC t).inj (vs_open hC) (vs_ga.trans (ga_dm hC t))⟩

include hG in
theorem ob_o : Obw hC t ≤ Oww hC hG := image_mono (vs_ga.trans hG.ga)

include hG in
theorem o_h : points (Oww hC hG) ⊆ IGBlueprint.H := by
  rintro _ ⟨z, hz, rfl⟩
  exact nc_mem (hG.dm hz)

include hG in
theorem o_h' : Oww hC hG ≤ hWin := o_h hC hG

theorem gp_ob (t : Bool) (i : Fin n) : MapsTo (gp (A t) i) (points slab) (points (Obw hC t)) := fun w hw =>
  ⟨gf (A false) i w, Vs_iff.2 ⟨i, w, hw, rfl⟩, by
    rw [← gf_same hC t i (slab_box hw), nc_gf (hC.1 t) i (slab_box hw)]⟩

/-- The reading of a field in the observed parts in the coordinates of the gates. -/
def Th (k : ℝ) (t : Bool) (v : Fld (Obw hC t)) : Row n := fun i =>
  coordField slab (gp (A t) i) (lf (A t) i) (chi k) v

theorem th_eval (t : Bool) (i : Fin n) (φ : Test slab) : ∃ p : Test (Obw hC t),
    (∀ z, p z = pushT (A t) i φ z) ∧
    ∀ v, Th hC k t v i φ = v p - chi k * ∫ z, lf (A t) i z * φ z := by
  have hv := hC.1 t
  obtain ⟨P, p1, p2, -, p3⟩ := N4_6FieldCompose.pullAdd_rule (U := Obw hC t) (gp_diff hv i) (gp_inj hv i)
    (gp_ob hC t i) (continuousOn_const.mul (lf_cont hv i) : ContinuousOn (fun z => -chi k * lf (A t) i z) _)
  refine ⟨P φ, fun w => ?_, fun v => ?_⟩
  · obtain ⟨q1, q2⟩ := pushT_spec hv i φ
    by_cases hw : w ∈ gp (A t) i '' points slab
    · obtain ⟨z, hz, rfl⟩ := hw
      have h0 : ‖deriv (gp (A t) i) z‖ ^ 2 ≠ 0 := by have := gp_deriv hv i z hz; positivity
      exact mul_right_cancel₀ h0 ((p3 φ z hz).trans (q2 z hz).symm)
    · rw [image_eq_zero_of_notMem_tsupport fun hh => hw (p1 φ hh),
        image_eq_zero_of_notMem_tsupport fun hh => hw (q1 hh)]
  · have h1 : Th hC k t v i φ = v (P φ) + ∫ z, -chi k * lf (A t) i z * φ z := p2 v φ
    rw [h1, ← integral_const_mul, sub_eq_add_neg, ← integral_neg]
    congr 2
    funext z
    ring

theorem measurable_Th (t : Bool) : Measurable (Th hC k t) := measurable_pi_iff.2 fun i =>
  measurable_fld_iff.2 fun φ => by
    obtain ⟨p, -, hp⟩ := th_eval hC (k := k) t i φ
    simp only [hp]
    exact (measurable_eval p).sub_const _

include hG in
/-- The observation reads the field in the observed parts only. -/
theorem obs_Th (u : HField) : obs k (A t) u = Th hC k t (restrictField (Obw hC t) u) := by
  have hv := hC.1 t
  have hle : Obw hC t ≤ hWin := (ob_o hC hG).trans (o_h' hC hG)
  funext i
  refine N25_2.fld_ext fun φ => ?_
  obtain ⟨p, hp0, hp⟩ := th_eval hC (k := k) t i φ
  rw [obs_apply hv, hp, restrictField_eq hle, restrictDist_apply]
  congr 2
  ext z
  rw [coe_testIncl hle, hp0]

theorem ob_cont_loc {t : Bool} {s : ℂ → ℝ} (hs : ContinuousOn s (points (Obw hC t))) :
    LocallyIntegrableOn s (points (Obw hC t)) := hs.locallyIntegrableOn (Obw hC t).isOpen.measurableSet

include hG in
theorem adm_o : ZBAdmissible (Oww hC hG) := zbAdmissible_of_subset_H (o_h hC hG)

include hG in
/-- **The law of the reading of a field in the gates.** -/
theorem ref_char {s : ℂ → ℝ} (hs : ContinuousOn s (points (Obw hC t))) {e : Fin n → Test slab}
    {ψ : HTest} (hψ : Dic A e ψ) :
    ∫ y, Complex.exp (Complex.I * ((∑ i, y i (e i) : ℝ) : ℂ)) ∂(N4_1.ref (Oww hC hG) (Obw hC t) s).map (Th hC k t) =
      Complex.exp (Complex.I * ((∑ i, ∫ w, mn (chi k) (gp (A t) i) s (lf (A t) i) w * e i w : ℝ) : ℂ)) *
        Complex.exp (-(QuantumZipper.zeroGFFTestCov (G) ψ ψ / 2 : ℝ)) := by
  have hv := hC.1 t
  have hN := cht hC t
  have hψG : tsupport ψ ⊆ G := (hψ.supp hC).trans (vs_ga.trans hG.ga)
  obtain ⟨ψ', hψ'⟩ := hN.exists (hψG.trans (hG.dm))
  have hψr := hψ'.restr (hG.dm) hN.diff (nc_ne hC t) hψG
  -- the test in the gates
  set χ : Test (Oww hC hG) := ⟨ψ', ψ'.contDiff, ψ'.hasCompactSupport, hψr.to_⟩ with hχ
  choose p hp0 hp using fun i => th_eval hC (k := k) t i (e i)
  set c : ℝ := ∑ i, ∫ w, mn (chi k) (gp (A t) i) s (lf (A t) i) w * e i w with hc
  have hsum : ∀ T : Fld (Oww hC hG), ∑ i, Th hC k t (restrictField (Obw hC t) T + regular (Obw hC t) s) i (e i) =
      T χ + c := fun T => by
    have hsc : ∀ i, ContinuousOn (fun w => s (gp (A t) i w)) (points slab) := fun i =>
      hs.comp (gp_diff hv i).continuousOn (gp_ob hC t i)
    have e1 : ∀ i, Th hC k t (restrictField (Obw hC t) T + regular (Obw hC t) s) i (e i) =
        T (testIncl (Obw hC t) (Oww hC hG) (p i)) + ∫ w, mn (chi k) (gp (A t) i) s (lf (A t) i) w * e i w := fun i => by
      rw [hp i, show ∀ a b : Fld (Obw hC t), (a + b) (p i) = a (p i) + b (p i) from fun _ _ => rfl,
        restrictField_eq (ob_o hC hG), restrictDist_apply,
        regular_apply (ob_cont_loc hC hs), add_sub_assoc]
      congr 1
      have e2 : ∫ z, s z * p i z = ∫ z, s z * pushT (A t) i (e i) z := by simp only [hp0]
      rw [e2, int_pushT hv, ← integral_const_mul, ← integral_sub
        (int_test slab.isOpen (hsc i) (e i).contDiff.continuous
          (e i).hasCompactSupport (e i).tsupport_subset)
        ((int_test slab.isOpen (lf_cont hv i) (e i).contDiff.continuous (e i).hasCompactSupport
          (e i).tsupport_subset).const_mul _)]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [mn]
      ring
    simp_rw [e1]
    rw [Finset.sum_add_distrib, ← hc, ← map_sum]
    congr 2
    ext z
    rw [sum_testU]
    simp_rw [coe_testIncl (ob_o hC hG), hp0]
    show _ = ψ' z
    rw [hψ.moved hC t hψ', sum_test]
  have hm1 : Measurable fun T : Fld (Oww hC hG) => restrictField (Obw hC t) T + regular (Obw hC t) s := by
    have := N25_2.measurableAdd₂_fld (U := Obw hC t)
    exact (measurable_restrictField (ob_o hC hG)).add_const _
  have hcm : Measurable fun y : Row n => Complex.exp (Complex.I * ((∑ i, y i (e i) : ℝ) : ℂ)) :=
    (by fun_prop : Continuous fun x : ℝ => Complex.exp (Complex.I * (x : ℂ))).measurable.comp ((reads_row n).meas e)
  have hcm' : Measurable fun x : Fld (Obw hC t) =>
      Complex.exp (Complex.I * ((∑ i, Th hC k t x i (e i) : ℝ) : ℂ)) := hcm.comp (measurable_Th hC t)
  rw [integral_map (measurable_Th hC t).aemeasurable hcm.aestronglyMeasurable, N4_1.ref,
    integral_map hm1.aemeasurable hcm'.aestronglyMeasurable]
  simp only [hsum]
  have h1 := N26_1Fin.gff_char (adm_o hC hG) (gff_gffLaw (adm_o hC hG) (m := fun _ => 0) locallyIntegrableOn_zero) χ
  have h2 : greenCov (points (Oww hC hG)) χ χ = QuantumZipper.zeroGFFTestCov (G) ψ ψ :=
    hψr.cov (hG.op) (hN.diff.mono (hG.dm)) (hN.inj.mono (hG.dm)) hψr
  rw [h2] at h1
  simp only [N26_1Fin.cis_eq_exp, id, zero_mul, integral_zero] at h1
  have h3 : ∀ T : Fld (Oww hC hG), Complex.exp (Complex.I * ((T χ + c : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (c : ℂ)) * Complex.exp ((T χ : ℂ) * Complex.I) := fun T => by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [h3]
  rw [integral_const_mul, h1]
  congr 1
  unfold charGaussian
  congr 1
  push_cast
  ring

end Row

end IGBlueprint.Lib.Wid.N11_4Spr
