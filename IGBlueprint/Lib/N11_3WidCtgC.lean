import IGBlueprint.Lib.N11_3FinCtgC
import IGBlueprint.Lib.N11_1WidRTop

/-! # Node 11.3 for wider gates: contiguity of the laws in the gates

`ctg_row`: finitely many tests are enough. `exists_ctg`: the version of `N11_1RepNear.exists_af` for `Ctg`. `contig`: the law of
the field in the gates given a record is contiguous to the law before the curve, with a constant which depends only on
the parameters. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory
open Filter
open Topology
open Set
open scoped NNReal ENNReal
open InteractingSLE.LocalExt
open IGBlueprint.Lib.N11_1FinAff (Gs)
open IGBlueprint.Lib.N11_1FinCov hiding ball_cell cell_log cpt cpt_mem exists_inner exists_local
  exists_log_bound exists_unif exists_uniform pair_small slope_int volume_box_ccells wt wt_int wt_le
  wt_meas wt_nonneg
open IGBlueprint.Lib.Wid.N11_1FinCov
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
open IGBlueprint.Lib.Wid.N11_1FinDec (Van mb)
open IGBlueprint.Lib.N11_1FinCap (Mv)

namespace IGBlueprint.Lib.Wid.N11_3Fin

open IGBlueprint.Lib.N11_3Fin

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

variable {n : ℕ}

/-- **It is enough to look at finitely many tests.** -/
theorem ctg_row {Q Q' : Measure (Row n)} [IsProbabilityMeasure Q] [IsProbabilityMeasure Q'] {c : ℝ}
    (h : ∀ (N : ℕ) (x : Fin N → Fin n × Test slab), Ctg c (Q.map (vals x)) (Q'.map (vals x))) : Ctg c Q Q' := by
  intro L K hL hK A hA
  set F : ℕ → MeasurableSpace (Row n) := fun m => MeasurableSpace.comap (vals (ix n m)) inferInstance with hF
  set C : Set (Set (Row n)) := {s | ∃ m, MeasurableSet[F m] s} with hC
  have hmono : Monotone F := fun m m' hm => by
    refine measurable_iff_comap_le.1 ?_
    exact @measurable_pi_iff _ _ _ (MeasurableSpace.comap (vals (ix n m')) inferInstance) _ _ |>.2
      fun a => ix_meas (n := n) (m := m') _ _ ((finProdFinEquiv.symm a).2.2.trans_le hm)
  have hsup : ⨆ m, F m = (inferInstance : MeasurableSpace (Row n)) := by
    refine le_antisymm (iSup_le fun m => (measurable_vals _).comap_le) ?_
    refine iSup_le fun i => ?_
    rw [LQGMetric.distOn_measurableSpace_eq_comap, MeasurableSpace.comap_comp]
    refine measurable_iff_comap_le.1 ?_
    refine @measurable_pi_iff _ _ _ (⨆ m, MeasurableSpace.comap (vals (ix n m)) inferInstance) _ _ |>.2
      fun j => ?_
    have h3 := ix_meas (n := n) (m := Nat.pair j.1 j.2 + 1) i (Nat.pair j.1 j.2) (Nat.lt_succ_self _)
    rw [Nat.unpair_pair] at h3
    exact h3.mono (le_iSup (fun m => MeasurableSpace.comap (vals (ix n m)) inferInstance) _) le_rfl
  have hle : ∀ m, F m ≤ (inferInstance : MeasurableSpace (Row n)) := fun m => (measurable_vals _).comap_le
  have hgen : (inferInstance : MeasurableSpace (Row n)) = MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun s ⟨m, hs⟩ => hle m s hs)
    rw [← hsup]
    exact iSup_le fun m s hs => MeasurableSpace.measurableSet_generateFrom ⟨m, hs⟩
  have hring : IsSetRing C := by
    refine ⟨⟨0, @MeasurableSet.empty _ (F 0)⟩, fun s t ⟨a, ha⟩ ⟨b, hb⟩ => ?_, fun s t ⟨a, ha⟩ ⟨b, hb⟩ => ?_⟩
    · exact ⟨max a b, @MeasurableSet.union _ (F (max a b)) _ _ (hmono (le_max_left a b) _ ha) (hmono (le_max_right a b) _ hb)⟩
    · exact ⟨max a b, @MeasurableSet.diff _ (F (max a b)) _ _ (hmono (le_max_left a b) _ ha) (hmono (le_max_right a b) _ hb)⟩
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hK1 : 0 < 1 + K := by linarith
  have hd : (0 : ℝ≥0∞) < ε / ENNReal.ofReal (1 + K) :=
    ENNReal.div_pos (ENNReal.coe_pos.2 hε).ne' ENNReal.ofReal_ne_top
  obtain ⟨B, ⟨m, hB⟩, hAB⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := Q + Q') hring
    ⟨{univ}, countable_singleton _, singleton_subset_iff.2 ⟨0, @MeasurableSet.univ _ (F 0)⟩, by simp⟩ hgen hA hd
  obtain ⟨B', hB', rfl⟩ := hB
  set D := symmDiff (vals (ix n m) ⁻¹' B') A with hD
  have h1 := h _ (ix n m) L K hL hK B' hB'
  rw [Measure.map_apply (measurable_vals _) hB', Measure.map_apply (measurable_vals _) hB'] at h1
  have h2 : Q' A ≤ Q' (vals (ix n m) ⁻¹' B') + Q' D := (measure_mono fun x hx => by
    by_cases hx' : x ∈ vals (ix n m) ⁻¹' B'
    · exact Or.inl hx'
    · exact Or.inr (Or.inr ⟨hx, hx'⟩)).trans (measure_union_le _ _)
  have h3 : Q (vals (ix n m) ⁻¹' B') ≤ Q A + Q D := (measure_mono fun x hx => by
    by_cases hx' : x ∈ A
    · exact Or.inl hx'
    · exact Or.inr (Or.inl ⟨hx, hx'⟩)).trans (measure_union_le _ _)
  have h4 : ENNReal.ofReal K * Q D + Q' D ≤ ε := by
    have h5 : ENNReal.ofReal K * Q D + Q' D ≤ ENNReal.ofReal (1 + K) * (Q + Q') D := by
      rw [Measure.add_apply, mul_add]
      refine add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _) (le_mul_of_one_le_left (zero_le) ?_)
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    refine h5.trans ((mul_le_mul_right hAB.le _).trans ?_)
    rw [ENNReal.mul_div_cancel (ENNReal.ofReal_pos.2 hK1).ne' ENNReal.ofReal_ne_top]
  calc Q' A ≤ _ := h2.trans (add_le_add_left h1 _)
    _ ≤ ENNReal.ofReal (c / L) + ENNReal.ofReal (Real.exp L / K) + ENNReal.ofReal K * (Q A + Q D) + Q' D := by gcongr
    _ = ENNReal.ofReal (c / L) + ENNReal.ofReal (Real.exp L / K) + ENNReal.ofReal K * Q A + (ENNReal.ofReal K * Q D + Q' D) := by
        rw [mul_add]; ring
    _ ≤ _ := by gcongr

variable {N : ℕ} {D D' V : Set ℂ}

variable {P P' : Partition n} {B δ k : ℝ} {e e' : Curve} {K K' : Measure HField} {m m' : ℂ → ℝ}

/-- **Contiguity of the laws in the gates.** -/
theorem exists_ctg (n : ℕ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ (P P' : Partition n) (N : ℕ) (B δ k : ℝ) (e e' : Curve)
    (K K' : Measure HField) (m m' : ℂ → ℝ) (η τ : ℝ), P.valid N B δ → P'.valid N B δ →
    (∀ i, EqOn (P.place i) (P'.place i) withRails) → Law k P e K m → Law k P' e' K' m' → 0 < η →
    (∀ i, Van η fun z => Ei k P m i z - Ei k P' m' i z) →
    TrB P (Qd P e) (Qd P e ∩ Qd P' e') τ → TrB P (Qd P' e') (Qd P e ∩ Qd P' e') τ →
    Ctg (τ + τ + c * η ^ 2) (K.map (obs k P)) (K'.map (obs k P')) := by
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
  refine ctg_row fun M x => ?_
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
  refine ctg_span hVo hDo hDo' (Qd_H h e) (Qd_H h' e') inter_subset_left inter_subset_right hgV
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

/-- **The law given a record is contiguous to the initial law, uniformly.** -/
theorem contig (k δ B : ℝ) (n N : ℕ) (hk : ordinary k) (hδ : 0 < δ) (hB : 0 < B) : ∃ c : ℝ, 0 ≤ c ∧
    ∀ P : Partition n, P.valid N B δ → ∀ e K m, Law k P e K m → Ctg c (initial k P) (K.map (obs k P)) := by
  obtain ⟨c, hc, hctg⟩ := exists_ctg n
  obtain ⟨τ₀, hτ₀, huni⟩ := exists_uniform n
  have hlam : 0 < lam k := div_pos Real.pi_pos (Real.sqrt_pos.2 hk.1)
  have hKR := KW_pos
  have hCE : 0 < 2 * CE k B := by unfold CE; positivity
  refine ⟨τ₀ + τ₀ + c * (2 * CE k B) ^ 2, by positivity, fun P h e K m hL => ?_⟩
  have hL0 : Law k P (Curve.const (pt 0)) (P.d.w.field k) (P.d.w.mean k) :=
    (all.read all.conv k δ B n N hk hδ P ⟨∅, id⟩ h ⟨MeasurableSet.empty, measurable_id, fun _ hc => absurd hc (notMem_empty _)⟩).2.2.1
  set e₀ := Curve.const (pt 0) with he₀
  have hpl : ∀ i, EqOn (P.place i) (P.place i) withRails := fun i => eqOn_refl _ _
  have hVo : IsOpen (Qd P e₀ ∩ Qd P e) := (Qd_open h e₀).inter (Qd_open h e)
  have hVg : ∀ {a : ℝ}, a ≤ 4 → rw' P '' box (cells n a) 0 Hh ⊆ Qd P e₀ ∩ Qd P e := fun ha =>
    subset_inter (row_Qd h hL0 ha) (row_Qd h hL ha)
  have t1 : TrB P (Qd P e₀) (Qd P e₀ ∩ Qd P e) τ₀ :=
    huni (rw' P) (Qd P e₀) _ (row_gated h (Qd_dm e₀) fun i z hz => gate_Qd h hL0.off i hz)
      (Qd_open h e₀) (Qd_H h e₀) hVo inter_subset_left (hVg (by norm_num))
  have t2 : TrB P (Qd P e) (Qd P e₀ ∩ Qd P e) τ₀ :=
    huni (rw' P) (Qd P e) _ (row_gated h (Qd_dm e) fun i z hz => gate_Qd h hL.off i hz)
      (Qd_open h e) (Qd_H h e) hVo inter_subset_right (hVg (by norm_num))
  refine hctg P P N B δ k e₀ e _ K _ m (2 * CE k B) τ₀ h h hpl hL0 hL hCE (fun i => ?_) t1 t2
  obtain ⟨τ, _, hτl⟩ := exists_top h i
  have g1 := gate_mean h hL0 i hτl
  have g2 := gate_mean h hL i hτl
  have hJ : ∀ {p : ℂ}, |p.re| < 7 / 2 → p.re ∈ J := fun hp => mem_J.2 (hp.trans (by norm_num))
  refine van_of (fun z hz => (g1.harm z hz).sub (g2.harm z hz)) (fun z hz => ?_) fun p hp hp' => ?_
  · obtain ⟨hzb, hzx⟩ := mb_box hz
    refine (abs_sub _ _).trans ?_
    linarith [g1.le z hzb (hzx.le.trans (by norm_num)), g2.le z hzb (hzx.le.trans (by norm_num))]
  · rcases hp' with h0 | h0
    · have h1 := (g1.low p (hJ hp) h0).sub (g2.low p (hJ hp) h0)
      rwa [sub_self] at h1
    · have h1 := (g1.top p (hJ hp) h0).sub (g2.top p (hJ hp) h0)
      rwa [sub_self] at h1

end IGBlueprint.Lib.Wid.N11_3Fin
