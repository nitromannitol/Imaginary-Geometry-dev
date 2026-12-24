import IGBlueprint.Lib.N11_1RepNearGat
import IGBlueprint.Lib.N11_1WidRNearLaw
import IGBlueprint.Lib.N11_1WidHar
import IGBlueprint.Lib.N11_1WidVan

/-! # Node 11.1 for wider gates, `Near`: the affinity of the laws in the gates from the means and the traces -/

set_option autoImplicit false
noncomputable section

open MeasureTheory
open Filter
open Topology
open Set
open scoped NNReal ENNReal
open IGBlueprint.Lib.N11_1FinAff (Gs af)
open IGBlueprint.Lib.N11_1FinCov (box box_mono cells ccells mem_cells isOpen_box isOpen_cells cells_mono Gated HCut push push_apply cell_unique exists_hcut exists_stepF)
open IGBlueprint.Lib.Wid.N11_1FinCov (pair_small)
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
open IGBlueprint.Lib.Wid.N11_1FinDec (Van mb)
open IGBlueprint.Lib.N11_1FinCap (Mv)

namespace IGBlueprint.Lib.Wid.N11_1RepNear

open IGBlueprint.Lib.N11_1RepNear

variable [Tall]

open IGBlueprint
open IGBlueprint.Lib.N11_1Rep hiding Bank Law Law.casesOn Law.half Law.mk Law.off Law.prob Law.rec
  Law.recOn Law.run Near Read Unif bankMatch bankMeans bank_quiet core_closure core_cont core_half
  core_zero f_cont f_nc inj_f off_zero tr tr_bij tr_spec trace_core trace_phys trace_zero whole wn
  wn_H
open IGBlueprint.Lib.Wid.N11_1Rep

variable {n : ℕ} {P P' : Partition n} {N : ℕ} {B δ k : ℝ} {e e' : Curve} {K K' : Measure HField} {m m' : ℂ → ℝ}

theorem Ei_cont (h : P.valid N B δ) (hL : Law k P e K m) (i : Fin n) : ContinuousOn (Ei k P m i) (points slab) := by
  obtain ⟨st, T, -, -, hc, hm, -⟩ := hL.run
  have h1 : ContinuousOn m (off (e.map P.core)) := by rw [hc]; exact hm.harm.continuousOn
  exact (h1.comp (gp_diff h _).continuousOn fun z hz => gate_off h hL.off _ (slab_box hz)).sub
    (continuousOn_const.mul (lf_cont h i))

theorem slab_cells (i : Fin n) {z : ℂ} (hz : z ∈ points slab) :
    z + ((10 * (i : ℝ) : ℝ) : ℂ) ∈ box (cells n (31 / 10)) 0 Hh := by
  have h1 : 1 < z.re ∧ z.re < 3 := hz.1
  refine ⟨mem_cells.2 ⟨i, ?_⟩, ?_⟩
  · rw [Complex.add_re, Complex.ofReal_re, add_sub_cancel_right, abs_lt]
    constructor <;> linarith [h1.1, h1.2]
  · rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hz.2

theorem rw'_slab (P : Partition n) (i : Fin n) {z : ℂ} (hz : z ∈ points slab) :
    rw' P (z + ((10 * (i : ℝ) : ℝ) : ℂ)) = gf P i z := by
  have h1 := (slab_box hz).1
  rw [mem_J] at h1
  rw [rw'_eq P (i := i) (by simpa using h1), add_sub_cancel_right]

/-- The bound of the traces. -/
def TrB (P : Partition n) (D V : Set ℂ) (τ : ℝ) : Prop :=
  ∀ (r : ℕ) (Φ : Fin r → HTest), (∀ i z, Φ i z ≠ 0 → z ∈ rw' P '' box (cells n (31 / 10)) 0 Hh) →
    (∀ i j, greenCov V (Φ i) (Φ j) = if i = j then 1 else 0) →
    ∑ i, (greenCov D (Φ i) (Φ i) - greenCov V (Φ i) (Φ i)) ≤ τ

/-- **The affinity of the laws in the gates.** -/
theorem exists_af (n : ℕ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ (P P' : Partition n) (N : ℕ) (B δ k : ℝ) (e e' : Curve)
    (K K' : Measure HField) (m m' : ℂ → ℝ) (η τ : ℝ), P.valid N B δ → P'.valid N B δ →
    (∀ i, EqOn (P.place i) (P'.place i) withRails) → Law k P e K m → Law k P' e' K' m' → 0 < η →
    (∀ i, Van η fun z => Ei k P m i z - Ei k P' m' i z) →
    TrB P (Qd P e) (Qd P e ∩ Qd P' e') τ → TrB P (Qd P' e') (Qd P e ∩ Qd P' e') τ →
    Real.exp (-(τ + τ + c * η ^ 2) / 8) ≤ af (K.map (obs k P)) (K'.map (obs k P')) := by
  obtain ⟨L, hL, hcut⟩ := exists_hcut
  obtain ⟨θ, hθ, hθ1⟩ := hcut n
  obtain ⟨L', hL', hs⟩ := exists_stepF
  refine ⟨(2 * Real.pi)⁻¹ * (((L * Hh + 2 * L' + 1) * 13440) ^ 2 * volume.real (box (ccells n (33 / 10)) 0 Hh)),
    by positivity, fun P P' N B δ k e e' K K' m m' η τ h h' hpl hK hK' hη hv ht ht' => ?_⟩
  have := hK.prob
  have := hK'.prob
  have i1 : IsProbabilityMeasure (K.map (obs k P)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_obs h).aemeasurable).2 inferInstance
  have i2 : IsProbabilityMeasure (K'.map (obs k P')) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_obs h').aemeasurable).2 inferInstance
  refine af_row fun M x => ?_
  choose g hg1 hg2 hg3 using fun a => exists_phys h hK.off (x a).1 (x a).2
  choose g' hg1' hg2' hg3' using fun a => exists_phys h' hK'.off (x a).1 (x a).2
  have hgg : g' = g := funext fun a => by
    have hEq : EqOn (gf P (x a).1) (gf P' (x a).1) (points slab) := fun z hz => gf_congr hpl _ (slab_box hz)
    refine test_ext (f := gf P (x a).1) (D := points slab) (φ := (x a).2) (fun z hz => ?_) ?_ (hg2 a) (fun z hz => ?_)
      (hg3 a)
    · exact QuantumZipper.CA.deriv_ne_zero_of_injOn (isOpen_box isOpen_J 0 Hh) (gf_diff h _) (fun z hz w hw e => by
        have := congrArg (nc P.d) e
        rw [nc_gf h _ hz, nc_gf h _ hw] at this
        exact (gp_rail h _).inj (box_tall hz) (box_tall hw) this) (slab_box hz)
    · rw [hEq.image_eq]; exact hg2' a
    · have e1 : gf P (x a).1 =ᶠ[𝓝 z] gf P' (x a).1 := by
        filter_upwards [slab.isOpen.mem_nhds hz] with w hw using hEq hw
      rw [e1.deriv_eq, hEq hz]; exact hg3' a z hz
  subst hgg
  set V := Qd P e ∩ Qd P' e' with hV
  have hDo := Qd_open h e
  have hDo' := Qd_open h' e'
  have hVo : IsOpen V := hDo.inter hDo'
  have hgV : ∀ a, tsupport (g' a) ⊆ V := fun a => (hg2 a).trans (by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨gate_Qd h hK.off _ (slab_box hz), ?_⟩
    rw [gf_congr hpl _ (slab_box hz)]
    exact gate_Qd h' hK'.off _ (slab_box hz))
  have hgc : ∀ a, tsupport (g' a) ⊆ rw' P '' box (cells n (31 / 10)) 0 Hh := fun a => (hg2 a).trans (by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, slab_cells _ hz, rw'_slab P _ hz⟩)
  have hsp : ∀ v z, Lam g' v z ≠ 0 → z ∈ rw' P '' box (cells n (31 / 10)) 0 Hh := fun v z hz =>
    Lam_supp hgc v (subset_tsupport _ hz)
  refine af_span hVo hDo hDo' (Qd_H h e) (Qd_H h' e') inter_subset_left inter_subset_right hgV
    (law_vals h hK x hg1) (law_vals h' hK' x hg1') (by positivity)
    (fun r Φ hΦ ho => ht r Φ (fun i z hz => ?_) ho) (fun r Φ hΦ ho => ht' r Φ (fun i z hz => ?_) ho) fun v => ?_
  · obtain ⟨v, hv⟩ := hΦ i; rw [hv] at hz; exact hsp v z hz
  · obtain ⟨v, hv⟩ := hΦ i; rw [hv] at hz; exact hsp v z hz
  set d : Fin n → ℂ → ℝ := fun i z => Ei k P m i z - Ei k P' m' i z with hd
  set F := rw' P with hF
  set A := cells n (17 / 5) with hA
  have hFG : Gated (cells n 4) Hh F (dm P.d) := row_gated h Subset.rfl fun i z hz => gf_mem h i hz
  have hA4 : box A 0 Hh ⊆ box (cells n 4) 0 Hh := box_mono (cells_mono n (by norm_num)) 0 Hh
  have hFd := hFG.diff.mono hA4
  have hFi := hFG.inj.mono hA4
  have hSo : IsOpen (box A 0 Hh) := isOpen_box (isOpen_cells _ _) 0 Hh
  have hsh : ∀ {a : ℝ} {z : ℂ}, z ∈ box (cells n a) 0 Hh → ∃ i : Fin n, |z.re - 10 * i| < a ∧ z.im ∈ Ioo 0 Hh := fun hz => by
    obtain ⟨i, hi⟩ := mem_cells.1 hz.1; exact ⟨i, hi, hz.2⟩
  have hmb : ∀ {i : Fin n} {z : ℂ}, |z.re - 10 * i| < 17 / 5 → z.im ∈ Ioo 0 Hh → z - ((10 * (i : ℝ) : ℝ) : ℂ) ∈ mb :=
    fun h1 h2 => ⟨by simpa [abs_lt] using abs_lt.1 h1, by simpa using h2⟩
  have hdc : ∀ i, ∀ z ∈ mb, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (d i) z := fun i z hz =>
    (HarmonicAt.analyticAt ((hv i).harm z hz)).contDiffAt
  have huc : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (uu d) (box A 0 Hh) := fun z hz => by
    obtain ⟨i, h1, h2⟩ := hsh hz
    refine ContDiffAt.contDiffWithinAt ?_
    refine ContDiffAt.congr_of_eventuallyEq ?_ (uu_near d (h1.trans (by norm_num)))
    exact (hdc i _ (hmb h1 h2)).comp z (contDiffAt_id.sub contDiffAt_const)
  set U := push (box A 0 Hh) F (uu d) with hU
  have hθ' : HCut A (ccells n (33 / 10)) θ L :=
    ⟨hθ.compact, N11_1FinCov.ccells_sub n (by norm_num), hθ.smooth, hθ.le, hθ.zero, hθ.slope⟩
  have hcc : ∀ {z : ℂ}, z ∈ box (ccells n (33 / 10)) 0 Hh → ∃ i : Fin n, |z.re - 10 * i| ≤ 33 / 10 ∧ z.im ∈ Ioo 0 Hh :=
    fun hz => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hz.1
      exact ⟨i, abs_le.2 ⟨by linarith [hi.1], by linarith [hi.2]⟩, hz.2⟩
  have hFb : F '' box A 0 Hh ⊆ V := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨i, h1, h2⟩ := hsh hz
    have h3 : z - ((10 * (i : ℝ) : ℝ) : ℂ) ∈ box J 0 Hh := sh_box.2 ⟨h1.trans (by norm_num), h2⟩
    rw [hF, rw'_eq P (h1.trans (by norm_num))]
    refine ⟨gate_Qd h hK.off _ h3, ?_⟩
    rw [gf_congr hpl _ h3]
    exact gate_Qd h' hK'.off _ h3
  have key := pair_small (C := 13440 * η) hs (isOpen_cells n (17 / 5)) hθ' hFd hFi hVo
    (inter_subset_left.trans (Qd_H h e)) ((image_mono (box_mono hθ'.sub 0 Hh)).trans hFb) (by positivity) huc
    (fun z hz => ?_) (fun z hz => ?_) (Lam g' v) (U := U) (fun z hz => push_apply hFi hz)
    (push_meas hSo hFd hFi huc.continuousOn) (fun w hw => ?_)
  · have e1 : ∑ j, v j * ((∫ z, Ei k P m (x j).1 z * (x j).2 z) - ∫ z, Ei k P' m' (x j).1 z * (x j).2 z) =
        ∫ w, U w * Lam g' v w := by
      have a1 : ∀ w, U w * Lam g' v w = ∑ j, v j * (U w * g' j w) := fun w => by
        rw [Lam_val, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring
      simp only [a1]
      rw [integral_finsetSum _ fun j _ => ((int_test (push_cont hSo hFd hFi huc.continuousOn)
        (g' j).contDiff.continuous (g' j).hasCompactSupport ((hgc j).trans (image_mono
          (box_mono (cells_mono n (by norm_num)) 0 Hh)))).const_mul _)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul, (hg1 j).int (isOpen_ofc _) ((fc_diff h.1).mono (off_H _)) ((fc_inj h.1).mono (off_H _))
        (fun z hz => (fc_pt h.1 hz.1).2), int_pushT h, ← integral_sub]
      · congr 1
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        show Ei k P m (x j).1 z * (x j).2 z - Ei k P' m' (x j).1 z * (x j).2 z = U (fc P.d (gp P (x j).1 z)) * (x j).2 z
        by_cases hz : z ∈ points slab
        · have hz' := slab_cells (x j).1 hz
          rw [← gf_eq h _ (box_tall (slab_box hz)), ← rw'_slab P _ hz, hU,
            push_apply hFi (box_mono (cells_mono n (by norm_num)) 0 Hh hz'), uu_eq d (i := (x j).1),
            add_sub_cancel_right, hd, sub_mul]
          have := (slab_box hz).1
          rw [mem_J] at this
          simpa using this
        · have : (x j).2 z = 0 := by
            by_contra h0
            exact hz ((x j).2.tsupport_subset (subset_tsupport _ h0))
          rw [this]; simp
      · exact int_test (Ei_cont h hK _) (x j).2.contDiff.continuous (x j).2.hasCompactSupport (x j).2.tsupport_subset
      · exact int_test (Ei_cont h' hK' _) (x j).2.contDiff.continuous (x j).2.hasCompactSupport (x j).2.tsupport_subset
    rw [e1]
    refine key.trans (le_of_eq ?_)
    ring
  · obtain ⟨i, h1, h2⟩ := hcc hz
    rw [uu_eq d (h1.trans_lt (by norm_num))]
    refine ((hv i).small (by simpa using h1.trans (by norm_num)) (by simpa using h2)).trans ?_
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
    have : 0 ≤ min z.im (Hh - z.im) := le_min h2.1.le (by linarith [h2.2])
    gcongr
    norm_num
  · obtain ⟨i, h1, h2⟩ := hcc hz
    rw [(uu_near d (h1.trans_lt (by norm_num))).fderiv_eq, fderiv_comp_sub]
    exact (hv i).grad hη (by simpa using h1) (by simpa using h2)
  · obtain ⟨z, hz, rfl⟩ := hsp v w hw
    exact ⟨z, box_mono (cells_mono n (by norm_num)) 0 Hh hz, rfl, hθ1 _ hz.1⟩

end IGBlueprint.Lib.Wid.N11_1RepNear
