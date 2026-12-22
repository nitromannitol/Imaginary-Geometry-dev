import IGBlueprint.Lib.N7_3GeomTermArc

/-! # Node 7.3, Module 3: the terminal active factorization

Split from `N7_3Geometry`, same namespace and statements. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N7_3Geometry

open IGBlueprint InteractingSLE LQGMetric
open IGBlueprint.Lib IGBlueprint.Lib.N7_3Base IGBlueprint.Lib.N7_2Algebra

local notation "QH" => QuantumZipper.H


/-- The argument of a product of two derivatives and a positive real factor. -/
theorem argOf_mul_mul {a b l : ℝ} {d₁ d₂ : ℂ} (hl : 0 < l) (h1 : ArgOf a d₁) (h2 : ArgOf b d₂) :
    ArgOf (a + b) (d₁ * (d₂ * (l : ℂ))) := by
  refine ⟨mul_ne_zero h1.1 (mul_ne_zero h2.1 (Complex.ofReal_ne_zero.2 hl.ne')), ?_⟩
  have hcis : cis (a + b) = cis a * cis b := by
    unfold cis; push_cast; rw [add_mul, Complex.exp_add]
  rw [hcis, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl,
    Complex.ofReal_mul, Complex.ofReal_mul]
  calc d₁ * (d₂ * (l : ℂ)) = ((‖d₁‖ : ℂ) * cis a) * (((‖d₂‖ : ℂ) * cis b) * (l : ℂ)) :=
        congrArg₂ (fun x y : ℂ => x * (y * (l : ℂ))) h1.2 h2.2
    _ = _ := by ring

/-- A regular path of infinite life meets the open half-plane during every interval of its times. -/
theorem path_leaves_half {a : Stage} (hgen : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    (hasimp : a.path.Simple) (htop : a.life = ⊤) {r₁ r₂ : ℝ} (hr1 : r₁ ∈ Ioo (0 : ℝ) 1)
    (hr2 : r₂ ∈ Ioo (0 : ℝ) 1) (hr12 : r₁ < r₂) (hnot_half : ∀ r ∈ Icc r₁ r₂, a.path.run r ∉ half) :
    False := by
  have hgood := PathMeasurable.good_of_generated hgen
  have hpath_raw : a.path = Curve.ofRaw (PathMeasurable.raw a) := PathMeasurable.path_eq_raw hgood
  have hLpos : 0 < Curve.clock (PathMeasurable.raw a) 1 := by
    refine N5_2.clock_pos_of_ne (PathMeasurable.raw a) (a := (0 : unitInterval)) (b := (1 : unitInterval)) fun h01 => (zero_ne_one (α := ℝ)) ?_
    refine hasimp unitInterval.zero_mem unitInterval.one_mem ?_
    have hst : a.path.start = PathMeasurable.raw a 0 := hpath_raw ▸ N4_3Rep.start_ofRaw _
    have hfn : a.path.finish = PathMeasurable.raw a 1 := hpath_raw ▸ N4_3Rep.finish_ofRaw _
    exact hst.trans (h01.trans hfn.symm)
  obtain ⟨v₁, hv₁⟩ := N4_3Rep.Phi_surj (PathMeasurable.raw a) hLpos ⟨r₁, hr1.1.le, hr1.2.le⟩
  obtain ⟨v₂, hv₂⟩ := N4_3Rep.Phi_surj (PathMeasurable.raw a) hLpos ⟨r₂, hr2.1.le, hr2.2.le⟩
  have hv12 : v₁ < v₂ := by
    by_contra hle; push_neg at hle
    have hmono := N4_3Rep.Phi_mono (PathMeasurable.raw a) hle
    rw [hv₁, hv₂] at hmono
    exact (not_le.2 hr12) hmono
  have hv2_lt1 : (v₂ : ℝ) < 1 := lt_of_le_of_ne v₂.2.2 fun h1 => by
    have hv2eq : v₂ = 1 := Subtype.ext h1
    rw [hv2eq, N4_3Rep.Phi_one _ hLpos] at hv₂
    exact hr2.2.ne (congrArg Subtype.val hv₂).symm
  let t₁ : ℝ≥0 := ((v₁ : ℝ) / (1 - (v₁ : ℝ))).toNNReal
  let t₂ : ℝ≥0 := ((v₂ : ℝ) / (1 - (v₂ : ℝ))).toNNReal
  have hv1_lt1 : (v₁ : ℝ) < 1 := lt_trans (show (v₁ : ℝ) < v₂ from hv12) hv2_lt1
  have ht12 : t₁ < t₂ := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (div_nonneg v₁.2.1 (sub_pos.2 hv1_lt1).le),
        Real.coe_toNNReal _ (div_nonneg v₂.2.1 (sub_pos.2 hv2_lt1).le),
        div_lt_div_iff₀ (sub_pos.2 hv1_lt1) (sub_pos.2 hv2_lt1)]
    nlinarith [show (v₁ : ℝ) < v₂ from hv12]
  have ht2l : (t₂ : ℝ≥0∞) < a.life := by rw [htop]; exact ENNReal.coe_lt_top
  obtain ⟨u', hu', hu'_pos⟩ := not_real_interval_of_generated hgen hW hW0 ht12 ht2l
  let vu : unitInterval := ⟨(u' : ℝ) / (1 + (u' : ℝ)), div_nonneg u'.coe_nonneg (by positivity),
    (div_le_one (by positivity)).2 (by linarith)⟩
  have hvu_eq : ((vu : ℝ) / (1 - (vu : ℝ))).toNNReal = u' := by
    have h1 : 1 - (vu : ℝ) = 1 / (1 + (u' : ℝ)) := by
      dsimp only [vu]; field_simp [show (1 : ℝ) + u' ≠ 0 by positivity]; ring
    rw [h1]; dsimp only [vu]; rw [div_div_eq_mul_div, div_one, div_mul_cancel₀ _ (by positivity), Real.toNNReal_coe]
  have hvu1 : v₁ ≤ vu := by
    show (v₁ : ℝ) ≤ (u' : ℝ) / (1 + (u' : ℝ)); rw [le_div_iff₀ (by positivity)]
    have : (v₁ : ℝ) / (1 - (v₁ : ℝ)) ≤ (u' : ℝ) := by
      rw [← Real.coe_toNNReal _ (div_nonneg v₁.2.1 (sub_pos.2 hv1_lt1).le)]
      exact NNReal.coe_le_coe.2 hu'.1.le
    rw [div_le_iff₀ (sub_pos.2 hv1_lt1)] at this; nlinarith
  have hvu2 : vu ≤ v₂ := by
    show (u' : ℝ) / (1 + (u' : ℝ)) ≤ (v₂ : ℝ); rw [div_le_iff₀ (by positivity)]
    have : (u' : ℝ) ≤ (v₂ : ℝ) / (1 - (v₂ : ℝ)) := by
      rw [← Real.coe_toNNReal _ (div_nonneg v₂.2.1 (sub_pos.2 hv2_lt1).le)]
      exact NNReal.coe_le_coe.2 hu'.2.le
    rw [le_div_iff₀ (sub_pos.2 hv2_lt1)] at this; nlinarith
  have hrun_eq : a.path.run (N4_3Rep.Phi (PathMeasurable.raw a) vu) = pt (a.η u') := by
    rw [hpath_raw, N61_1.run_of_mem (N4_3Rep.Phi (PathMeasurable.raw a) vu).2,
      N1_1.rep_ofRaw_Phi hLpos vu,
      PathMeasurable.raw_apply, if_pos hgood]
    have hvu_lt1 : (vu : ℝ) < 1 := (div_lt_one (by positivity)).2 (by linarith)
    unfold Stage.fromTime; rw [if_pos hvu_lt1, hvu_eq]
  exact hnot_half _ ⟨(congrArg Subtype.val hv₁).symm.trans_le (show (N4_3Rep.Phi (PathMeasurable.raw a) v₁ : ℝ) ≤ (N4_3Rep.Phi (PathMeasurable.raw a) vu : ℝ) from N4_3Rep.Phi_mono _ hvu1),
    (show (N4_3Rep.Phi (PathMeasurable.raw a) vu : ℝ) ≤ (N4_3Rep.Phi (PathMeasurable.raw a) v₂ : ℝ) from N4_3Rep.Phi_mono _ hvu2).trans_eq (congrArg Subtype.val hv₂)⟩ (hrun_eq.symm ▸ ⟨a.η u', hu'_pos, rfl⟩)

set_option maxHeartbeats 3200000 in
/-- The core of `terminal_active_affine_of_cursor` for a variable `TermArc` whose arc is the
terminal active join. -/
theorem terminal_active_affine_aux {k : ℝ} (hk : ordinary k) {p : TermArc} (hpk : p.k = k)
    {cN : Cursor} (hgeomN : CursorGeom k p.side p.data p.field cN) (hndN : cN.done = false)
    {aN : Stage} (haN_top : aN.life = ⊤)
    (haN : aN.generated ∧ Continuous aN.W ∧ aN.W 0 = 0 ∧
      aN.path.Simple ∧ halfChord aN.path ∧ Disjoint aN.path.trace p.side.opp.physicalRay)
    (harc : p.arc = cN.past.join (aN.path.map cN.chart))
    (hpiece_done : PieceSpec p.side p.data p.arc)
    {qN : Pocket} (hqN : incident aN.path p.side.opp.sign = qN) {qN_mean : ℂ → ℝ}
    (hqN_bhe : InteractingSLE.IsBoundedHarmonicExtension
      (qN.pocketHeights cN.w k) (qN.changes cN.w) qN_mean) :
    ∃ (lam_s y₀ : ℝ), 0 < lam_s ∧
      (∀ z ∈ QH, localCoord p.retained.chart z =
        localCoord (cN.chart ∘ qN.chart) ((lam_s : ℂ) * z + (y₀ : ℂ))) ∧
      p.noise = pullAdd hWin (fun z => (lam_s : ℂ) * z + (y₀ : ℂ)) (fun _ => 0) (qN.inPocket k cN.h) ∧
      (∀ z ∈ QH, qN_mean ((lam_s : ℂ) * z + (y₀ : ℂ)) =
        (passWord k p.side p.remaining).mean k z) := by
  obtain ⟨y_star, α, hy_star, hcont, hmaps, hdiff, hinj, hdom, hpole, h0_eq,
    hopp_ray, hopp_cum, hs_ray, hs_disj, hs_mono, hs_cum, hside_past, hlift, hα0, hh_eq⟩ :=
    hgeomN.chart_spec hndN
  obtain ⟨hgenN, hWN, hW0N, haN_simp, haN_chord, haN_disj⟩ := haN
  -- The mapped terminal path: endpoints and trace (its `run` uses its own clock).
  have hfin_c : cN.past.finish = cN.chart (pt 0) := by simpa [hndN] using hgeomN.finish_eq
  have ha_cl : aN.path.trace ⊆ closure half := path_in_closure_half hgenN
  let pAct : RawCurve := ⟨fun r : unitInterval => cN.chart (aN.path.run r),
    hcont.comp_continuous ((N17_2Window.continuous_run aN.path).comp continuous_subtype_val)
      fun r => ha_cl ⟨r, r.2, rfl⟩⟩
  have hd_raw : aN.path.map cN.chart = Curve.ofRaw pAct := by
    unfold Curve.map; exact N1_2.ofFun_eq_ofRaw (fun _ => rfl)
  have hd_start : (aN.path.map cN.chart).start = cN.chart (pt 0) := by
    rw [hd_raw, N4_3Rep.start_ofRaw]; change cN.chart (aN.path.start) = _
    rw [N4_3Start.path_start hgenN]; rfl
  have hd_fin : (aN.path.map cN.chart).finish = pole := by
    rw [hd_raw, N4_3Rep.finish_ofRaw]; change cN.chart (aN.path.finish) = pole
    rw [haN_chord.2.1, hpole]
  have hd_tr : (aN.path.map cN.chart).trace = cN.chart '' aN.path.trace :=
    N7_3Base.curve_trace_map isClosed_closure.isCompact hcont ha_cl
  have hjoin : cN.past.finish = (aN.path.map cN.chart).start := hfin_c.trans hd_start.symm
  have hfin_p : p.arc.finish = pole := by
    rw [harc]; exact (N7_3Base.curve_finish_join hjoin).trans hd_fin
  have hgood := termArc_good_of_pieceSpec hk hfin_p hpiece_done
  have hret := hgood.2.2.2.2.1
  have hpf := N4_5J.pocket_facts hret
  have hfp := N7_3ActiveStep.full_ray_pocket_ext hgood.2.2.1 hgood.2.1 hgood.2.2.2.1
  have hqfp : True ∧ qN.ofChord aN.path ∧ qN.side = p.side.opp ∧ qN.base = p.side.opp.physicalRay ∧
      qN.first = 0 ∧ qN.last = 1 ∧ qN.entry = pt 0 ∧ qN.exit = pole := by
    rw [← hqN]
    exact ⟨trivial, (N7_3ActiveStep.full_ray_pocket_ext haN_simp haN_chord haN_disj).2⟩
  have hqof : qN.ofChord aN.path := hqfp.2.1
  have hqside : qN.side = p.side.opp := hqfp.2.2.1
  have hqpf := N4_5J.pocket_facts hqof
  have hq_dom : localCoord qN.chart '' QH = (qN.dom : Set ℂ) := hqpf.2.2.2.1
  have hq_cont : ContinuousOn qN.chart (closure half) := hqof.2.2.2.2.1.1.1.2
  have hq_inj_cl : InjOn qN.chart (closure half) := hqof.2.2.2.2.1.2
  have hq_pole : qN.chart pole = pole := hqfp.2.2.2.2.2.2.2
  have hbank_q : bank qN.chart p.side = aN.path.openTrace := by
    rw [← hqN]; exact retained_bank haN_simp haN_chord haN_disj
  have hbase_q : qN.chart '' p.side.opp.physicalRay = p.side.opp.physicalRay := by
    have h1 : qN.base = p.side.opp.physicalRay := hqfp.2.2.2.1
    have hb : qN.base = qN.chart '' qN.side.physicalRay := rfl
    rw [hb, hqside] at h1; exact h1
  have hbase_ret : p.retained.chart '' p.side.opp.physicalRay = p.side.opp.physicalRay := by
    have h1 : p.retained.base = p.side.opp.physicalRay := hfp.2.2.2.1
    have h2 : p.retained.side = p.side.opp := hfp.2.2.1
    have hb : p.retained.base = p.retained.chart '' p.retained.side.physicalRay := rfl
    rw [hb, h2] at h1; exact h1
  have hq_opp_pt : ∀ r ∈ p.side.opp.ray, ∃ y ∈ p.side.opp.ray,
      qN.chart (realPt r) = realPt y ∧ qN.atReal r = y := fun r hr => by
    have hm : qN.chart (realPt r) ∈ p.side.opp.physicalRay := by
      rw [← hbase_q]; exact ⟨realPt r, ⟨r, hr, rfl⟩, rfl⟩
    obtain ⟨y, hy, hye⟩ := hm
    exact ⟨y, hy, hye.symm, by unfold Pocket.atReal; rw [← hye]; simp [realPt, value, pt]⟩
  have hret_opp_mem : ∀ r ∈ p.side.opp.ray, p.retained.chart (realPt r) ∈ p.side.opp.physicalRay :=
    fun r hr => by rw [← hbase_ret]; exact ⟨realPt r, ⟨r, hr, rfl⟩, rfl⟩
  -- A point of `p.side.opp.ray` mapped by `cN.chart` into `p.side.opp.physicalRay` lies beyond `y_star`.
  have hy_beyond : ∀ y ∈ p.side.opp.ray, cN.chart (realPt y) ∈ p.side.opp.physicalRay →
      p.side.opp.sign * (y - y_star) > 0 := fun y hyr hc => by
    by_contra hle; push_neg at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hy_eq : y = y_star := sub_eq_zero.1 ((mul_eq_zero.1 heq).resolve_left (N4_5G.sign_ne _))
      rw [hy_eq, h0_eq] at hc
      obtain ⟨r', hr', h0r'⟩ := hc
      have h0' : r' = 0 := Complex.ofReal_injective (OnePoint.coe_injective h0r')
      rw [h0'] at hr'; simp [Side.ray] at hr'
    · exact Set.disjoint_left.1 hgeomN.piece.disj_opp
        (hside_past y hyr (by rw [mul_sub] at hlt; linarith)).1 hc
  have hq_maps : MapsTo qN.chart (closure half) (closure half) := by
    have hm : MapsTo qN.chart half half := by
      rintro _ ⟨z, hz, rfl⟩
      have hne : qN.chart (pt z) ≠ pole := fun hp =>
        OnePoint.coe_ne_infty z (hq_inj_cl (N1_1.pt_mem_cl (le_of_lt hz)) N1_1.pole_mem_closure_half (hp.trans hq_pole.symm))
      exact ⟨localCoord qN.chart z, hqpf.2.1 hz, N17_2Chart.pt_value hne⟩
    exact hm.closure_of_continuousOn hq_cont
  have hq_fin : ∀ z : ℂ, 0 ≤ z.im → qN.chart (pt z) ≠ pole := fun z hzim hp =>
    OnePoint.coe_ne_infty z (hq_inj_cl (N1_1.pt_mem_cl hzim) N1_1.pole_mem_closure_half (hp.trans hq_pole.symm))
  -- Composition `f := cN.chart ∘ qN.chart` on `closure half`:
  let f : SphereMap := cN.chart ∘ qN.chart
  have hf_cont : ContinuousOn f (closure half) := hcont.comp hq_cont hq_maps
  have hf_fin : ∀ z : ℂ, 0 ≤ z.im → f (pt z) ≠ pole := fun z hzim => by
    have h1 := hq_fin z hzim
    have h2 : qN.chart (pt z) = pt (value (qN.chart (pt z))) := (N17_2Chart.pt_value h1).symm
    have hcl := hq_maps (N1_1.pt_mem_cl hzim)
    have him : 0 ≤ (value (qN.chart (pt z))).im := by
      by_contra hneg; push_neg at hneg
      have hmem_cl := mem_closure_iff.1 hcl _
        (isOpen_iff_mem_nhds.2 fun w (hw : w ≠ pole ∧ (value w).im < 0) =>
          Filter.inter_mem (isOpen_ne.mem_nhds hw.1) ((Complex.continuous_im.continuousAt.comp
            (N4_5.continuousAt_value hw.1)).preimage_mem_nhds (isOpen_Iio.mem_nhds hw.2)))
        ⟨h1, hneg⟩
      obtain ⟨w, ⟨hwne, hwim⟩, ⟨u, huH, rfl⟩⟩ := hmem_cl
      simp [value, pt] at hwim; linarith [show (0 : ℝ) < u.im from huH]
    show cN.chart (qN.chart (pt z)) ≠ pole
    rw [h2]; exact hgeomN.finite_on_cl hndN _ him
  have hf_lc : ∀ z ∈ QH, localCoord f z = localCoord cN.chart (localCoord qN.chart z) := fun z hz => by
    have h1 : qN.chart (pt z) = pt (localCoord qN.chart z) := (N17_2Chart.pt_value (hq_fin z (le_of_lt hz))).symm
    show value (cN.chart (qN.chart (pt z))) = value (cN.chart (pt (localCoord qN.chart z)))
    rw [← h1]
  have hf_diff : DifferentiableOn ℂ (localCoord f) QH :=
    (hdiff.comp hqpf.1 hqpf.2.1).congr fun z hz => hf_lc z hz
  have hf_inj : InjOn (localCoord f) QH := fun z₁ h1 z₂ h2 he => by
    rw [hf_lc z₁ h1, hf_lc z₂ h2] at he
    exact hqpf.2.2.1 h1 h2 (hinj (hqpf.2.1 h1) (hqpf.2.1 h2) he)
  -- Domain equality `localCoord f '' QH = p.retained.dom` by matching components of `QH \ p.arc.finiteTrace`.
  have hf_dom : localCoord f '' QH = (p.retained.dom : Set ℂ) := by
    have htr_join : p.arc.finiteTrace = cN.past.finiteTrace ∪ (aN.path.map cN.chart).finiteTrace := by
      rw [harc]; exact N7_3Base.curve_finiteTrace_join hjoin
    have hA_sub : localCoord f '' QH ⊆ QH \ p.arc.finiteTrace := by
      rintro _ ⟨z, hz, rfl⟩
      rw [hf_lc z hz]
      have hqH : localCoord qN.chart z ∈ QH := hqpf.2.1 hz
      have hq_not_a : localCoord qN.chart z ∉ aN.path.finiteTrace := fun hm => by
        obtain ⟨w_q, _, hw_q⟩ := hqof.2.2.2.1
        have h3 : (qN.dom : Set ℂ) = connectedComponentIn (QH \ aN.path.finiteTrace) w_q := hw_q
        have h1 : localCoord qN.chart z ∈ (qN.dom : Set ℂ) := by
          rw [← hq_dom]; exact mem_image_of_mem _ hz
        rw [h3] at h1
        exact (connectedComponentIn_subset _ _ h1).2 hm
      have hcH : localCoord cN.chart (localCoord qN.chart z) ∈ QH \ InteractingSLE.fillH cN.past.finiteTrace := by
        rw [← hdom]; exact mem_image_of_mem _ hqH
      refine ⟨hcH.1, fun hm => ?_⟩
      rw [htr_join] at hm
      rcases hm with h1 | h2'
      · exact hcH.2 (N7_3Base.mem_fillH_of_mem ⟨hcH.1, h1⟩)
      · have h2'' : pt (localCoord cN.chart (localCoord qN.chart z)) ∈ cN.chart '' aN.path.trace := by
          rw [← hd_tr]; exact h2'
        obtain ⟨_, ⟨r, hr, rfl⟩, h2⟩ := h2''
        have hcl_a := ha_cl ⟨r, hr, rfl⟩
        by_cases hp : aN.path.run r = pole
        · rw [hp, hpole] at h2
          exact OnePoint.coe_ne_infty _ h2.symm
        · have hv : aN.path.run r = pt (value (aN.path.run r)) := (N17_2Chart.pt_value hp).symm
          have him : 0 ≤ (value (aN.path.run r)).im := by
            by_contra hneg; push_neg at hneg
            have hmem_cl := mem_closure_iff.1 hcl_a _
              (isOpen_iff_mem_nhds.2 fun w (hw : w ≠ pole ∧ (value w).im < 0) =>
                Filter.inter_mem (isOpen_ne.mem_nhds hw.1) ((Complex.continuous_im.continuousAt.comp
                  (N4_5.continuousAt_value hw.1)).preimage_mem_nhds (isOpen_Iio.mem_nhds hw.2)))
              ⟨hp, hneg⟩
            obtain ⟨w, ⟨hwne, hwim⟩, ⟨u, huH, rfl⟩⟩ := hmem_cl
            simp [value, pt] at hwim; linarith [show (0 : ℝ) < u.im from huH]
          rcases eq_or_lt_of_le him with him0 | himpos
          · -- Real points of `aN.path` go to `cN.past.finish` or `p.side.physicalRay`, never into `QH \ fillH`.
            have hre : aN.path.run r = realPt (value (aN.path.run r)).re := by
              rw [hv]; congr 1; exact Complex.ext rfl (by simp [him0])
            rcases lt_trichotomy (p.side.sign * (value (aN.path.run r)).re) 0 with hneg | hz0 | hpos
            · have hopp : (value (aN.path.run r)).re ∈ p.side.opp.ray := by
                show 0 < p.side.opp.sign * (value (aN.path.run r)).re; rw [Side.opp_sign, neg_mul]; linarith
              exact Set.disjoint_left.1 haN_disj ⟨r, hr, rfl⟩ ⟨_, hopp, hre.symm⟩
            · have hr0 : (value (aN.path.run r)).re = 0 :=
                (mul_eq_zero.1 hz0).resolve_left (N4_5G.sign_ne _)
              rw [hr0] at hre
              rw [hre] at h2
              exact hcH.2 (N7_3Base.mem_fillH_of_mem ⟨hcH.1, ⟨1, ⟨zero_le_one, le_rfl⟩,
                hfin_c.trans (by simpa [realPt] using h2)⟩⟩)
            · obtain ⟨y, _, hy⟩ := hs_ray _ hpos
              have h3 : cN.chart (aN.path.run r) = realPt y := (congrArg cN.chart hre).trans hy.symm
              have h4 : (y : ℂ) = localCoord cN.chart (localCoord qN.chart z) :=
                OnePoint.coe_injective (h3.symm.trans h2)
              have h5 := hcH.1
              rw [← h4] at h5; simp [QuantumZipper.H] at h5
          · have hpt_a : cN.chart (pt (value (aN.path.run r))) = pt (localCoord cN.chart (value (aN.path.run r))) :=
              (N17_2Chart.pt_value (hgeomN.finite_on_cl hndN _ him)).symm
            have h3 := (hpt_a.symm.trans (congrArg cN.chart hv).symm).trans h2
            have heq_w := hinj himpos hqH (OnePoint.coe_injective h3)
            exact hq_not_a ⟨r, hr, hv.trans (congrArg pt heq_w)⟩
    have hA_conn : IsPreconnected (localCoord f '' QH) :=
      (InteractingSLE.convex_H.isPreconnected).image _ hf_diff.continuousOn
    obtain ⟨w₀, _, hw₀_eq'⟩ := hret.2.2.2.1
    have hw₀_eq : (p.retained.dom : Set ℂ) = connectedComponentIn (QH \ p.arc.finiteTrace) w₀ := hw₀_eq'
    have hA_meets : ((localCoord f '' QH) ∩ (p.retained.dom : Set ℂ)).Nonempty := by
      -- Near a point of `p.side.opp.physicalRay` both domains contain the same small half disk.
      have hx_ex : ∃ x ∈ p.side.opp.ray, p.side.opp.sign * (qN.atReal x - y_star) > 0 := by
        have hy₁_ray : y_star + p.side.opp.sign ∈ p.side.opp.ray := by
          show 0 < p.side.opp.sign * (y_star + p.side.opp.sign)
          rw [mul_add, Side.sign_sq]
          rcases hy_star.1 with h | h
          · rw [h, mul_zero, zero_add]; exact one_pos
          · have h' : 0 < p.side.opp.sign * y_star := h
            linarith
        obtain ⟨_, ⟨x, hxr, rfl⟩, hx_eq⟩ : realPt (y_star + p.side.opp.sign) ∈ qN.chart '' p.side.opp.physicalRay := by
          rw [hbase_q]; exact ⟨_, hy₁_ray, rfl⟩
        refine ⟨x, hxr, ?_⟩
        have hat : qN.atReal x = y_star + p.side.opp.sign := by
          unfold Pocket.atReal; rw [hx_eq]; simp [realPt, value, pt]
        rw [hat, add_sub_cancel_left, Side.sign_sq]; exact one_pos
      obtain ⟨x, hxr, hx_gt⟩ := hx_ex
      have hf_ray : f (realPt x) ∈ p.side.opp.physicalRay := by
        obtain ⟨y, _, hye, hya⟩ := hq_opp_pt x hxr
        rw [hya] at hx_gt
        show cN.chart (qN.chart (realPt x)) ∈ p.side.opp.physicalRay
        rw [hye]; exact hopp_ray _ hx_gt
      obtain ⟨r_phys, hr_phys, hfr_eq⟩ := hf_ray
      have hr_not_arc : realPt r_phys ∉ p.arc.trace :=
        fun hm => Set.disjoint_left.1 hgood.2.2.2.1 hm ⟨r_phys, hr_phys, rfl⟩
      have hcl_arc : IsClosed p.arc.finiteTrace :=
        (isCompact_Icc.image (N17_2Window.continuous_run p.arc)).isClosed.preimage OnePoint.continuous_coe
      obtain ⟨δ, hδ, hball_disj⟩ := Metric.isOpen_iff.1 hcl_arc.isOpen_compl (r_phys : ℂ) hr_not_arc
      have hball_conn : IsPreconnected (Metric.ball (r_phys : ℂ) δ ∩ QH) :=
        ((convex_ball (r_phys : ℂ) δ).inter InteractingSLE.convex_H).isPreconnected
      have hr_in_ret : realPt r_phys ∈ p.retained.chart '' p.side.opp.physicalRay :=
        hbase_ret.symm ▸ ⟨r_phys, hr_phys, rfl⟩
      obtain ⟨_, ⟨x', hx'r, rfl⟩, hx'_eq⟩ := hr_in_ret
      have hret_tend : Tendsto (fun n : ℕ => localCoord p.retained.chart ((x' : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I))
          atTop (𝓝 (r_phys : ℂ)) := by
        have h1 : Tendsto (fun n : ℕ => p.retained.chart (pt ((x' : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I)))
            atTop (𝓝 (realPt r_phys)) := by
          rw [← hx'_eq]
          refine (hret.2.2.2.2.1.1.1.2 (realPt x') (N4_5J.realPt_mem_closure x')).tendsto.comp ?_
          refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => N1_1.pt_mem_cl (by rw [im_vert]; positivity)⟩
          have ht0 : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I) atTop (𝓝 0) := by
            simpa using (Complex.continuous_ofReal.tendsto 0 |>.comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).mul_const Complex.I
          exact OnePoint.continuous_coe.continuousAt.tendsto.comp (by simpa using tendsto_const_nhds.add ht0)
        exact ((N4_5.continuousAt_value (OnePoint.coe_ne_infty (r_phys : ℂ))).tendsto.comp h1).congr fun _ => rfl
      obtain ⟨n₁, hn₁⟩ := (hret_tend.eventually (Metric.ball_mem_nhds (r_phys : ℂ) hδ)).exists
      have hball_sub_ret : Metric.ball (r_phys : ℂ) δ ∩ QH ⊆ (p.retained.dom : Set ℂ) := by
        rw [hw₀_eq]
        have hmem_dom : localCoord p.retained.chart ((x' : ℂ) + ((1 / ((n₁ : ℝ) + 1) : ℝ) : ℂ) * Complex.I) ∈
            connectedComponentIn (QH \ p.arc.finiteTrace) w₀ := by
          have h2 : localCoord p.retained.chart '' QH = (p.retained.dom : Set ℂ) := hpf.2.2.2.1
          rw [← hw₀_eq, ← h2]; exact mem_image_of_mem _ (mem_H_vert _ (by positivity))
        rw [connectedComponentIn_eq hmem_dom]
        exact hball_conn.subset_connectedComponentIn ⟨hn₁, hpf.2.1 (mem_H_vert _ (by positivity))⟩
          fun w hw => ⟨hw.2, hball_disj hw.1⟩
      have hf_tend : Tendsto (fun n : ℕ => localCoord f ((x : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I))
          atTop (𝓝 (r_phys : ℂ)) := by
        have h1 : Tendsto (fun n : ℕ => f (pt ((x : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I)))
            atTop (𝓝 (realPt r_phys)) := by
          rw [hfr_eq]
          refine (hf_cont (realPt x) (N4_5J.realPt_mem_closure x)).tendsto.comp ?_
          refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => N1_1.pt_mem_cl (by rw [im_vert]; positivity)⟩
          have ht0 : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I) atTop (𝓝 0) := by
            simpa using (Complex.continuous_ofReal.tendsto 0 |>.comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).mul_const Complex.I
          exact OnePoint.continuous_coe.continuousAt.tendsto.comp (by simpa using tendsto_const_nhds.add ht0)
        exact ((N4_5.continuousAt_value (OnePoint.coe_ne_infty (r_phys : ℂ))).tendsto.comp h1).congr fun _ => rfl
      obtain ⟨n₂, hn₂⟩ := (hf_tend.eventually (Metric.ball_mem_nhds (r_phys : ℂ) hδ)).exists
      have hz₂H : (x : ℂ) + ((1 / ((n₂ : ℝ) + 1) : ℝ) : ℂ) * Complex.I ∈ QH := mem_H_vert _ (by positivity)
      exact ⟨localCoord f ((x : ℂ) + ((1 / ((n₂ : ℝ) + 1) : ℝ) : ℂ) * Complex.I),
        mem_image_of_mem _ hz₂H, hball_sub_ret ⟨hn₂, (hA_sub (mem_image_of_mem _ hz₂H)).1⟩⟩
    obtain ⟨w₁, hw₁A, hw₁B⟩ := hA_meets
    have hw₁C : w₁ ∈ connectedComponentIn (QH \ p.arc.finiteTrace) w₀ := by rw [← hw₀_eq]; exact hw₁B
    have hA_sub_B : localCoord f '' QH ⊆ (p.retained.dom : Set ℂ) := by
      rw [hw₀_eq, connectedComponentIn_eq hw₁C]
      exact hA_conn.subset_connectedComponentIn hw₁A hA_sub
    have hB_sub_A : (p.retained.dom : Set ℂ) ⊆ localCoord f '' QH := by
      have hB_conn : IsPreconnected (p.retained.dom : Set ℂ) := by
        rw [hw₀_eq]; exact isPreconnected_connectedComponentIn
      have hB_in : ∀ w ∈ (p.retained.dom : Set ℂ), w ∈ QH \ p.arc.finiteTrace := fun w hw => by
        rw [hw₀_eq] at hw; exact connectedComponentIn_subset _ _ hw
      have hB_sub_U : (p.retained.dom : Set ℂ) ⊆ localCoord cN.chart '' QH := by
        have hcomp_U : IsComp (QH \ cN.past.finiteTrace) (localCoord cN.chart '' QH) := by
          rw [hdom]
          have h1 : IsCompact cN.past.trace := isCompact_Icc.image (N17_2Window.continuous_run cN.past)
          have hcl : IsClosed cN.past.finiteTrace := h1.isClosed.preimage OnePoint.continuous_coe
          have hbd : Bornology.IsBounded cN.past.finiteTrace := by
            have hU_p : (cN.past.trace)ᶜ ∈ 𝓝 pole := h1.isClosed.isOpen_compl.mem_nhds (hgeomN.pole_not_mem hndN)
            obtain ⟨V, hVsub, hVo, hpV⟩ := mem_nhds_iff.1 hU_p
            have hKcV : IsCompact (pt ⁻¹' V)ᶜ := ((OnePoint.isOpen_iff_of_mem hpV).1 hVo).2
            exact hKcV.isBounded.subset fun z hz hzV => hVsub hzV hz
          exact N7_3Base.isComp_H_diff_fillH hcl hbd
        obtain ⟨u₀, _, hu₀'⟩ := hcomp_U
        have hu₀ : localCoord cN.chart '' QH = connectedComponentIn (QH \ cN.past.finiteTrace) u₀ := hu₀'
        have hw₁U : w₁ ∈ connectedComponentIn (QH \ cN.past.finiteTrace) u₀ := by
          rw [← hu₀]; obtain ⟨z, hz, hzw⟩ := hw₁A
          rw [← hzw, hf_lc z hz]; exact mem_image_of_mem _ (hqpf.2.1 hz)
        rw [hu₀, connectedComponentIn_eq hw₁U]
        exact hB_conn.subset_connectedComponentIn hw₁B fun w hw =>
          ⟨(hB_in w hw).1, fun hm => (hB_in w hw).2 (by rw [htr_join]; exact Or.inl hm)⟩
      -- Pull `p.retained.dom` back through `localCoord cN.chart` into `qN.dom`.
      have hc_bij : SupercriticalConformalCovariance.IsConformalBijection (localCoord cN.chart) QH (localCoord cN.chart '' QH) :=
        ⟨hdiff, fun _ h => mem_image_of_mem _ h, hinj, subset_rfl⟩
      have hc_inv := InteractingSLE.isConformalBijection_invFunOn N1_1.isOpen_H hc_bij
      let invC := Function.invFunOn (localCoord cN.chart) QH
      have hinvB_conn : IsPreconnected (invC '' (p.retained.dom : Set ℂ)) :=
        hB_conn.image invC (hc_inv.1.continuousOn.mono hB_sub_U)
      have hinvB_sub : invC '' (p.retained.dom : Set ℂ) ⊆ QH \ aN.path.finiteTrace := by
        rintro _ ⟨w, hwB, rfl⟩
        have hwU := hB_sub_U hwB
        have huH : invC w ∈ QH := hc_inv.2.mapsTo hwU
        refine ⟨huH, fun ⟨r, hr, hr_eq⟩ => ?_⟩
        have hw_eq : localCoord cN.chart (invC w) = w := hc_bij.2.surjOn.rightInvOn_invFunOn hwU
        have hpt_c : cN.chart (pt (invC w)) = pt w :=
          (N17_2Chart.pt_value (hgeomN.finite_on_cl hndN _ (le_of_lt huH))).symm.trans (congrArg pt hw_eq)
        refine (hB_in w hwB).2 ?_
        rw [htr_join]
        refine Or.inr ?_
        show pt w ∈ (aN.path.map cN.chart).trace
        rw [hd_tr]
        exact ⟨aN.path.run r, ⟨r, hr, rfl⟩, (congrArg cN.chart hr_eq).trans hpt_c⟩
      obtain ⟨z₁, hz₁, rfl⟩ := hw₁A
      have hinv_w1 : invC (localCoord f z₁) = localCoord qN.chart z₁ := by
        rw [hf_lc z₁ hz₁]; exact hinj.leftInvOn_invFunOn (hqpf.2.1 hz₁)
      obtain ⟨q₀, _, hq₀'⟩ := hqof.2.2.2.1
      have hq₀ : (qN.dom : Set ℂ) = connectedComponentIn (QH \ aN.path.finiteTrace) q₀ := hq₀'
      have hw1_q : invC (localCoord f z₁) ∈ connectedComponentIn (QH \ aN.path.finiteTrace) q₀ := by
        rw [← hq₀, hinv_w1, ← hq_dom]; exact mem_image_of_mem _ hz₁
      have hinvB_sub_q : invC '' (p.retained.dom : Set ℂ) ⊆ (qN.dom : Set ℂ) := by
        rw [hq₀, connectedComponentIn_eq hw1_q]
        exact hinvB_conn.subset_connectedComponentIn ⟨localCoord f z₁, hw₁B, rfl⟩ hinvB_sub
      intro w hwB
      have hmem_q : invC w ∈ localCoord qN.chart '' QH := by
        rw [hq_dom]; exact hinvB_sub_q ⟨w, hwB, rfl⟩
      obtain ⟨z, hz, hzq⟩ := hmem_q
      refine ⟨z, hz, ?_⟩
      rw [hf_lc z hz, hzq]
      exact hc_bij.2.surjOn.rightInvOn_invFunOn (hB_sub_U hwB)
    exact Subset.antisymm hA_sub_B hB_sub_A
  -- Step 2: apply `conformal_factor_of_same_dom` to `f := cN.chart ∘ qN.chart` and `p.retained.chart`.
  have hret_pole : p.retained.chart pole = pole := hfp.2.2.2.2.2.2.2
  have hD_sub : (p.retained.dom : Set ℂ) ⊆ QH := fun w hw => by
    obtain ⟨w_r, _, hw_r'⟩ := hret.2.2.2.1
    have hw_r : (p.retained.dom : Set ℂ) = connectedComponentIn (QH \ p.arc.finiteTrace) w_r := hw_r'
    rw [hw_r] at hw
    exact (connectedComponentIn_subset _ _ hw).1
  obtain ⟨lam_s, y₀, hlam, hfac⟩ := conformal_factor_of_same_dom p.retained.dom.isOpen hD_sub
    hf_cont hf_fin hf_diff hf_inj hf_dom
    hret.2.2.2.2.1.1.1.2 hret_pole hpf.1 hpf.2.2.1 hpf.2.2.2.1
  have haff_c : Continuous (fun z : ℂ => (lam_s : ℂ) * z + (y₀ : ℂ)) :=
    (continuous_const.mul continuous_id).add continuous_const
  have haff_d : DifferentiableOn ℂ (fun z : ℂ => (lam_s : ℂ) * z + (y₀ : ℂ)) QH :=
    (differentiableOn_const _ |>.mul differentiableOn_id).add (differentiableOn_const _)
  have haff_i : InjOn (fun z : ℂ => (lam_s : ℂ) * z + (y₀ : ℂ)) QH := fun z₁ _ z₂ _ he =>
    mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hlam.ne') (add_right_cancel he)
  have haff_m : MapsTo (fun z : ℂ => (lam_s : ℂ) * z + (y₀ : ℂ)) QH QH := fun z hz => by
    show 0 < ((lam_s : ℂ) * z + (y₀ : ℂ)).im
    simp [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re]; exact mul_pos hlam hz
  have haff_real : ∀ x : ℝ, Tendsto (fun z : ℂ => (lam_s : ℂ) * z + (y₀ : ℂ)) (𝓝[QH] (x : ℂ))
      (𝓝[QH] ((lam_s * x + y₀ : ℝ) : ℂ)) := fun x => tendsto_nhdsWithin_iff.2
    ⟨by simpa [Complex.ofReal_add, Complex.ofReal_mul] using
        (haff_c.continuousAt (x := (x : ℂ))).tendsto.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall haff_m⟩
  -- Boundary extension of the conformal factor identity.
  have hfac_cl : ∀ x : ℝ, p.retained.chart (realPt x) = f (realPt (lam_s * x + y₀)) := fun x => by
    have heq : EqOn p.retained.chart (fun w => f (OnePoint.map (fun z : ℂ => (lam_s : ℂ) * z + (y₀ : ℂ)) w)) (closure half) := by
      have haff_tend : Tendsto (fun z : ℂ => (lam_s : ℂ) * z + (y₀ : ℂ)) (Filter.coclosedCompact ℂ) (Filter.coclosedCompact ℂ) := by
        rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded, Filter.tendsto_atTop]
        intro R
        have hcb : (Metric.closedBall (0 : ℂ) ((max R 0 + |y₀|) / lam_s))ᶜ ∈ Bornology.cobounded ℂ := by
          rw [Metric.cobounded_eq_cocompact]; exact (isCompact_closedBall (0 : ℂ) _).compl_mem_cocompact
        filter_upwards [hcb] with z hz_c
        have hz : (max R 0 + |y₀|) / lam_s ≤ ‖z‖ := by
          by_contra hlt; push_neg at hlt
          exact hz_c (by rw [Metric.mem_closedBall, dist_zero_right]; exact hlt.le)
        have h1 : lam_s * ‖z‖ - |y₀| ≤ ‖(lam_s : ℂ) * z + (y₀ : ℂ)‖ := by
          have := norm_sub_norm_le ((lam_s : ℂ) * z) (-(y₀ : ℂ))
          simp only [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam] at this
          exact this
        have h2 : max R 0 + |y₀| ≤ lam_s * ‖z‖ := by
          have := mul_le_mul_of_nonneg_left hz hlam.le
          rwa [mul_div_cancel₀ _ hlam.ne'] at this
        linarith [le_max_left R 0]
      have haff_cont : Continuous (OnePoint.map (fun z : ℂ => (lam_s : ℂ) * z + (y₀ : ℂ))) :=
        OnePoint.continuous_map ((continuous_const.mul continuous_id).add continuous_const) haff_tend
      have haff_maps : MapsTo (OnePoint.map (fun z : ℂ => (lam_s : ℂ) * z + (y₀ : ℂ))) half half := by
        rintro _ ⟨z, hz, rfl⟩
        exact ⟨(lam_s : ℂ) * z + (y₀ : ℂ), by
          show 0 < ((lam_s : ℂ) * z + (y₀ : ℂ)).im
          simp [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re]
          exact mul_pos hlam hz, rfl⟩
      refine EqOn.of_subset_closure (s := half) ?_ hret.2.2.2.2.1.1.1.2
        (hf_cont.comp haff_cont.continuousOn (haff_maps.closure_of_continuousOn haff_cont.continuousOn))
        subset_closure le_rfl
      rintro _ ⟨z, hz, rfl⟩
      have h1 : p.retained.chart (pt z) = pt (localCoord p.retained.chart z) := by
        have hne : p.retained.chart (pt z) ≠ pole := fun hp => by
          have : localCoord p.retained.chart z = 0 := by
            show value (p.retained.chart (pt z)) = 0
            rw [hp]; rfl
          have hm : localCoord p.retained.chart z ∈ QH := hpf.2.1 hz
          rw [this] at hm; simp [QuantumZipper.H] at hm
        exact (N17_2Chart.pt_value hne).symm
      have hz' : (lam_s : ℂ) * z + (y₀ : ℂ) ∈ QH := by
        show 0 < ((lam_s : ℂ) * z + (y₀ : ℂ)).im
        simp [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re]; exact mul_pos hlam hz
      have h2 : f (pt ((lam_s : ℂ) * z + (y₀ : ℂ))) = pt (localCoord f ((lam_s : ℂ) * z + (y₀ : ℂ))) :=
        (N17_2Chart.pt_value (hf_fin _ (le_of_lt hz'))).symm
      rw [h1, hfac z hz, ← h2]; rfl
    have := heq (N4_5J.realPt_mem_closure x)
    have h3 : p.retained.chart (realPt x) = f (pt ((lam_s : ℂ) * (x : ℂ) + (y₀ : ℂ))) := this
    rw [h3, show realPt (lam_s * x + y₀) = pt ((lam_s : ℂ) * (x : ℂ) + (y₀ : ℂ)) by simp [realPt]]
  refine ⟨lam_s, y₀, hlam, hfac, ?_, ?_⟩
  · -- Step 3: the noise identity via `N4_6FieldCompose.pullAdd_comp` and `lift_eqOn_of_tendsto_zero`.
    rw [hh_eq]
    have hmapsH : MapsTo (localCoord cN.chart) (points hWin) (points hWin) := fun z hz => (hdom ▸ mem_image_of_mem _ hz).1
    let α_comp : ℂ → ℝ := fun z => α (localCoord qN.chart ((lam_s : ℂ) * z + (y₀ : ℂ))) + qN.arg ((lam_s : ℂ) * z + (y₀ : ℂ))
    have hlift_comp : Lift QH (localCoord p.retained.chart) α_comp := by
      have hc1 : ContinuousOn (fun z : ℂ => α (localCoord qN.chart ((lam_s : ℂ) * z + (y₀ : ℂ)))) QH :=
        hlift.1.comp (hqpf.1.continuousOn.comp haff_c.continuousOn haff_m)
          (fun z hz => hqpf.2.1 (haff_m hz))
      have hc2 : ContinuousOn (fun z : ℂ => qN.arg ((lam_s : ℂ) * z + (y₀ : ℂ))) QH :=
        hqpf.2.2.2.2.comp haff_c.continuousOn haff_m
      refine ⟨hc1.add hc2, fun z hz => ?_⟩
      have hev : localCoord p.retained.chart =ᶠ[𝓝 z] fun w => localCoord cN.chart (localCoord qN.chart ((lam_s : ℂ) * w + (y₀ : ℂ))) :=
        Filter.eventuallyEq_of_mem (N1_1.isOpen_H.mem_nhds hz) fun w hw => (hfac w hw).trans (hf_lc _ (haff_m hw))
      rw [hev.deriv_eq]
      have hz' := haff_m hz
      have hqz := hqpf.2.1 hz'
      have hda : HasDerivAt (fun w : ℂ => (lam_s : ℂ) * w + (y₀ : ℂ)) (lam_s : ℂ) z := by
        simpa using ((hasDerivAt_id z).const_mul (lam_s : ℂ)).add_const (y₀ : ℂ)
      have hdq := ((hqpf.1 _ hz').differentiableAt (N1_1.isOpen_H.mem_nhds hz')).hasDerivAt
      have hdc := ((hdiff _ hqz).differentiableAt (N1_1.isOpen_H.mem_nhds hqz)).hasDerivAt
      have hD1 : HasDerivAt (fun w : ℂ => localCoord qN.chart ((lam_s : ℂ) * w + (y₀ : ℂ)))
          (deriv (localCoord qN.chart) ((lam_s : ℂ) * z + (y₀ : ℂ)) * (lam_s : ℂ)) z :=
        HasDerivAt.comp z (h₂ := localCoord qN.chart)
          (h := fun w : ℂ => (lam_s : ℂ) * w + (y₀ : ℂ)) hdq hda
      have hD : HasDerivAt (fun w : ℂ => localCoord cN.chart (localCoord qN.chart ((lam_s : ℂ) * w + (y₀ : ℂ))))
          (deriv (localCoord cN.chart) (localCoord qN.chart ((lam_s : ℂ) * z + (y₀ : ℂ))) *
            (deriv (localCoord qN.chart) ((lam_s : ℂ) * z + (y₀ : ℂ)) * (lam_s : ℂ))) z :=
        HasDerivAt.comp z (h₂ := localCoord cN.chart)
          (h := fun w : ℂ => localCoord qN.chart ((lam_s : ℂ) * w + (y₀ : ℂ))) hdc hD1
      rw [hD.deriv]
      have ha1 := hlift.2 _ hqz
      have ha2 := hqof.2.2.2.2.2.2.2.2.2.1.2 _ hz'
      exact argOf_mul_mul hlam ha1 ha2
    -- A point of `p.side.opp.ray` sent beyond `y_star` calibrates both lifts.
    have hr₀_ex : ∃ r₀ : ℝ, r₀ ∈ p.side.opp.ray ∧ lam_s * r₀ + y₀ ∈ p.side.opp.ray ∧
        p.side.opp.sign * (qN.atReal (lam_s * r₀ + y₀) - y_star) > 0 := by
      obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (|y₀| + 1) / lam_s + 1 := ⟨_, rfl⟩
      have hMpos : 0 < M := by rw [hM]; positivity
      have hlM : lam_s * M = |y₀| + 1 + lam_s := by
        rw [hM, mul_add, mul_one, mul_div_cancel₀ _ hlam.ne']
      have hr₀ : p.side.opp.sign * M ∈ p.side.opp.ray := by
        show 0 < p.side.opp.sign * (p.side.opp.sign * M)
        rw [← mul_assoc, Side.sign_sq, one_mul]; exact hMpos
      have hr₁ : lam_s * (p.side.opp.sign * M) + y₀ ∈ p.side.opp.ray := by
        show 0 < p.side.opp.sign * (lam_s * (p.side.opp.sign * M) + y₀)
        have e : p.side.opp.sign * (lam_s * (p.side.opp.sign * M) + y₀) = lam_s * M + p.side.opp.sign * y₀ := by
          have hsq := Side.sign_sq p.side.opp; linear_combination lam_s * M * hsq
        have h2 : -|y₀| ≤ p.side.opp.sign * y₀ := by
          have h := neg_abs_le (p.side.opp.sign * y₀)
          rwa [abs_mul, Side.abs_sign, one_mul] at h
        rw [e, hlM]; linarith
      refine ⟨p.side.opp.sign * M, hr₀, hr₁, ?_⟩
      obtain ⟨y_q, hy_qr, hqe, hat⟩ := hq_opp_pt _ hr₁
      have h := hret_opp_mem _ hr₀
      rw [(hfac_cl (p.side.opp.sign * M)).trans (congrArg cN.chart hqe)] at h
      rw [hat]; exact hy_beyond y_q hy_qr h
    obtain ⟨r₀, hr₀, hr₁, hr₁_gt⟩ := hr₀_ex
    have harg_eq : EqOn p.retained.arg α_comp QH := by
      refine lift_eqOn_of_tendsto_zero (r := r₀) hpf.1 hpf.2.2.1 hret.2.2.2.2.2.2.2.2.2.1 hlift_comp ?_ ?_
      · exact hret.2.2.2.2.2.2.2.2.2.2 r₀ (by
          change r₀ ∈ p.retained.side.ray
          rw [show p.retained.side = p.side.opp from hfp.2.2.1]; exact hr₀)
      · have hq_tend : Tendsto (localCoord qN.chart) (𝓝[QH] ((lam_s * r₀ + y₀ : ℝ) : ℂ)) (𝓝[QH] ((qN.atReal (lam_s * r₀ + y₀) : ℝ) : ℂ)) := by
          obtain ⟨y_q, _, hqe, hat⟩ := hq_opp_pt _ hr₁
          rw [hat]
          refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall hqpf.2.1⟩
          have h1 : Tendsto (fun w : ℂ => qN.chart (pt w)) (𝓝[QH] ((lam_s * r₀ + y₀ : ℝ) : ℂ)) (𝓝 (realPt y_q)) := by
            rw [← hqe]
            exact (hq_cont _ (N4_5J.realPt_mem_closure _)).tendsto.comp (tendsto_nhdsWithin_iff.2
              ⟨OnePoint.continuous_coe.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
               eventually_nhdsWithin_of_forall fun w hw => N1_1.pt_mem_cl (le_of_lt hw)⟩)
          exact ((N4_5.continuousAt_value (OnePoint.coe_ne_infty (y_q : ℂ))).tendsto.comp h1).congr fun _ => rfl
        have ht1 := (hα0 _ hr₁_gt).comp (hq_tend.comp (haff_real r₀))
        have ht2 := (hqof.2.2.2.2.2.2.2.2.2.2 (lam_s * r₀ + y₀) (by
          change lam_s * r₀ + y₀ ∈ qN.side.ray
          rw [hqside]; exact hr₁)).comp (haff_real r₀)
        have ht := ht1.add ht2
        rw [add_zero] at ht
        exact ht
    show p.retained.inPocket p.k p.field = _
    rw [hpk]
    unfold Pocket.inPocket coordField
    rw [N4_6FieldCompose.pullAdd_comp hdiff hinj hmapsH (hlift.1.const_mul (-chi k))
      hqpf.1 hqpf.2.2.1 hqpf.2.1 (hqpf.2.2.2.2.const_mul (-chi k))]
    rw [N4_6FieldCompose.pullAdd_comp (hdiff.comp hqpf.1 hqpf.2.1) (hinj.comp hqpf.2.2.1 hqpf.2.1)
      (hmapsH.comp hqpf.2.1)
      (((hlift.1.comp hqpf.1.continuousOn hqpf.2.1).const_mul (-chi k)).add (hqpf.2.2.2.2.const_mul (-chi k)))
      haff_d haff_i haff_m continuousOn_const]
    exact N4_6FieldRead.pullAdd_congr_on p.field (fun z hz => (hfac z hz).trans (hf_lc _ (haff_m hz))) fun z hz => by
      have h : p.retained.arg z = α (localCoord qN.chart ((lam_s : ℂ) * z + (y₀ : ℂ))) +
          qN.arg ((lam_s : ℂ) * z + (y₀ : ℂ)) := harg_eq hz
      simp only [h, Function.comp_apply, add_zero]; ring
  · -- Step 4: both means are bounded harmonic functions with the same boundary limits off a finite set.
    intro z hz
    obtain ⟨hh1, ⟨C1, hC1⟩, hlim1⟩ := hqN_bhe
    obtain ⟨hh2, ⟨C2, hC2⟩, hlim2⟩ := N4_1.mean_spec' k (passWord k p.side p.remaining)
    have hh1' : InnerProductSpace.HarmonicOnNhd (fun w : ℂ => qN_mean ((lam_s : ℂ) * w + (y₀ : ℂ))) QH :=
      harmonicOnNhd_comp_holo N1_1.isOpen_H N1_1.isOpen_H hh1 haff_d haff_m
    have hb1' : Bornology.IsBounded ((fun w : ℂ => qN_mean ((lam_s : ℂ) * w + (y₀ : ℂ))) '' QH) :=
      Metric.isBounded_iff_subset_closedBall 0 |>.2 ⟨C1, by
        rintro _ ⟨w, hw, rfl⟩; simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
        exact hC1 _ (haff_m hw)⟩
    have hb2 : Bornology.IsBounded ((passWord k p.side p.remaining).mean k '' QH) :=
      Metric.isBounded_iff_subset_closedBall 0 |>.2 ⟨C2, by
        rintro _ ⟨w, hw, rfl⟩; simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
        exact hC2 _ hw⟩
    have hfin_qchg : (qN.changes cN.w).Finite := N4_5J.changes_finite hqof cN.w
    have hbank_ret : bank p.retained.chart p.side = p.arc.openTrace :=
      retained_bank hgood.2.2.1 hgood.2.1 hgood.2.2.2.1
    have hfin_desc : ({x : ℝ | 0 < p.side.sign * x ∧ p.remaining.val |x| ≠ p.exposed |x|}).Finite := by
      obtain ⟨m_b, b_b, v_b, hbm_b, hbpos_b, h0_b, hmid_b⟩ :=
        exposed_piecewise_const_of_pieces_termArc (p := p) hret hgood.2.2.1 hbank_ret
          (by
            have h0' : (incident p.arc p.side.opp.sign).first = 0 := hfp.2.2.2.2.1
            have := hfp.2.1.2.2.2.2.1.1.2.1; rwa [h0'] at this)
          (by
            have h1' : (incident p.arc p.side.opp.sign).last = 1 := hfp.2.2.2.2.2.1
            have := hfp.2.1.2.2.2.2.1.1.2.2; rwa [h1'] at this)
          hpiece_done.finite_pieces
      refine Set.Finite.subset (s := (fun r => p.side.sign * r) '' (Set.range b_b ∪ Set.range p.remaining.pos))
        (((Set.finite_range b_b).union (Set.finite_range p.remaining.pos)).image _) ?_
      intro x ⟨hxs, hne⟩
      by_contra hnot
      have hxabs : |x| = p.side.sign * x := abs_eq_sign_mul hxs
      have hx_not_b : |x| ∉ Set.range b_b := fun hm => hnot ⟨|x|, Or.inl hm, by
        show p.side.sign * |x| = x
        rw [hxabs, ← mul_assoc, Side.sign_sq, one_mul]⟩
      have hx_not_p : |x| ∉ Set.range p.remaining.pos := fun hm => hnot ⟨|x|, Or.inr hm, by
        show p.side.sign * |x| = x
        rw [hxabs, ← mul_assoc, Side.sign_sq, one_mul]⟩
      -- Both `p.remaining.val` and `p.exposed` are locally constant near `|x| > 0`, so if they differed at `|x|`
      -- they would differ on an open interval `( |x| - δ, |x| + δ ) ⊆ Ioi 0` of positive Lebesgue measure, contradicting `p.describes`!
      have hopen_b : IsOpen (Ioi (0 : ℝ) \ (Set.range b_b ∪ Set.range p.remaining.pos)) :=
        isOpen_Ioi.sdiff ((Set.finite_range b_b).union (Set.finite_range p.remaining.pos)).isClosed
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen_b |x| ⟨hxabs ▸ hxs, fun h => h.elim hx_not_b hx_not_p⟩
      have hconst_rem : ∀ r ∈ Metric.ball |x| δ, p.remaining.val r = p.remaining.val |x| := fun r hr => by
        unfold Wall.val; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
        have hiff : p.remaining.pos i ≤ r ↔ p.remaining.pos i ≤ |x| := by
          constructor <;> intro hle <;> by_contra hgt <;> push_neg at hgt
          · have hmem_b : p.remaining.pos i ∈ Metric.ball |x| δ := by
              rw [Metric.mem_ball, Real.dist_eq, abs_lt]
              have hr' := abs_lt.1 (Metric.mem_ball.1 hr |> fun h => by rwa [Real.dist_eq] at h)
              constructor <;> linarith
            exact (hball hmem_b).2 (Or.inr ⟨i, rfl⟩)
          · have hmem_b : p.remaining.pos i ∈ Metric.ball |x| δ := by
              rw [Metric.mem_ball, Real.dist_eq, abs_lt]
              have hr' := abs_lt.1 (Metric.mem_ball.1 hr |> fun h => by rwa [Real.dist_eq] at h)
              constructor <;> linarith
            exact (hball hmem_b).2 (Or.inr ⟨i, rfl⟩)
        simp [hiff]
      have hconst_exp : ∀ r ∈ Metric.ball |x| δ, p.exposed r = p.exposed |x| := fun r hr => by
        -- Neither `r` nor `|x|` crosses any breakpoint `b_b i` inside `Metric.ball |x| δ`!
        have hsame_side : ∀ i : Fin m_b, b_b i < r ↔ b_b i < |x| := fun i => by
          constructor <;> intro hlt <;> by_contra hge <;> push_neg at hge
          · have hmem_b : b_b i ∈ Metric.ball |x| δ := by
              rw [Metric.mem_ball, Real.dist_eq, abs_lt]
              have hr' := abs_lt.1 (Metric.mem_ball.1 hr |> fun h => by rwa [Real.dist_eq] at h)
              constructor <;> linarith
            exact (hball hmem_b).2 (Or.inl ⟨i, rfl⟩)
          · have hmem_b : b_b i ∈ Metric.ball |x| δ := by
              rw [Metric.mem_ball, Real.dist_eq, abs_lt]
              have hr' := abs_lt.1 (Metric.mem_ball.1 hr |> fun h => by rwa [Real.dist_eq] at h)
              constructor <;> linarith
            exact (hball hmem_b).2 (Or.inl ⟨i, rfl⟩)
        by_cases hlt0 : ∀ i : Fin m_b, |x| < b_b i
        · have h1 := h0_b |x| (by refine ⟨hxabs ▸ hxs, ?_⟩; split_ifs with hm; exact hlt0 ⟨0, hm⟩; exact lt_add_one _)
          have h2 := h0_b r (by
            refine ⟨(hball hr).1, ?_⟩; split_ifs with hm
            · exact lt_of_le_of_ne (not_lt.1 fun h => (not_lt.2 (hlt0 ⟨0, hm⟩).le) ((hsame_side ⟨0, hm⟩).1 h))
                (fun heq => (hball hr).2 (Or.inl ⟨⟨0, hm⟩, heq.symm⟩))
            · exact lt_add_one _)
          exact h2.trans h1.symm
        · push_neg at hlt0
          -- Take the largest `i` with `b_b i < |x|`!
          let S_lt : Finset (Fin m_b) := Finset.univ.filter fun i => b_b i < |x|
          have hSne : S_lt.Nonempty := by
            obtain ⟨i, hi⟩ := hlt0
            exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, lt_of_le_of_ne hi fun heq => hx_not_b ⟨i, heq⟩⟩⟩
          let i₀ := S_lt.max' hSne
          have hi₀_lt : b_b i₀ < |x| := (Finset.mem_filter.1 (Finset.max'_mem S_lt hSne)).2
          have hi₀_gt : ∀ j : Fin m_b, i₀ < j → |x| < b_b j := fun j hj => by
            by_contra hle; push_neg at hle
            have hj_lt : b_b j < |x| := lt_of_le_of_ne hle fun heq => hx_not_b ⟨j, heq⟩
            exact (not_le.2 hj) (Finset.le_max' S_lt j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj_lt⟩))
          have h1 := hmid_b i₀ |x| hi₀_lt hi₀_gt
          have h2 := hmid_b i₀ r ((hsame_side i₀).2 hi₀_lt) fun j hj =>
            lt_of_le_of_ne (not_lt.1 fun h => (not_lt.2 (hi₀_gt j hj).le) ((hsame_side j).1 h))
              (fun heq => (hball hr).2 (Or.inl ⟨j, heq.symm⟩))
          exact h2.trans h1.symm
      have hdesc_ae := hgood.2.2.2.2.2.2.1.2.2
      have hpos_m : (volume.restrict (Ioi (0 : ℝ))) (Metric.ball |x| δ) > 0 := by
        rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet,
          inter_eq_left.2 (fun r hr => (hball hr).1), Real.volume_ball]
        exact ENNReal.ofReal_pos.2 (by linarith)
      have hne_ae : (volume.restrict (Ioi (0 : ℝ))) {r | p.remaining.val r ≠ p.exposed r} = 0 := ae_iff.1 hdesc_ae
      have hsub_ne : Metric.ball |x| δ ⊆ {r | p.remaining.val r ≠ p.exposed r} := fun r hr => by
        rw [mem_setOf_eq, hconst_rem r hr, hconst_exp r hr]; exact hne
      exact hpos_m.ne' (measure_mono_null hsub_ne hne_ae)
    have hfin_u : ({x : ℝ | |(value (p.retained.chart (realPt x))).re| ∈ (p.data.steps.map Prod.fst).toFinset ∧
        p.retained.chart (realPt x) ∈ p.side.physicalRay}).Finite := by
      refine Set.Finite.subset (s := (fun x : ℝ => p.retained.chart (realPt x)) ⁻¹'
          (realPt '' (((p.data.steps.map Prod.fst).toFinset : Set ℝ) ∪
            (Neg.neg '' ((p.data.steps.map Prod.fst).toFinset : Set ℝ))))) ?_ ?_
      · refine Set.Finite.preimage (fun a _ b _ hab => ?_)
          (((Finset.finite_toSet _).union ((Finset.finite_toSet _).image _)).image _)
        exact Complex.ofReal_injective (OnePoint.coe_injective
          (hret.2.2.2.2.1.2 (N4_5J.realPt_mem_closure a) (N4_5J.realPt_mem_closure b) hab))
      · rintro x ⟨hmem, y, _, hy⟩
        have hv : (value (p.retained.chart (realPt x))).re = y := by rw [← hy]; simp [realPt, value, pt]
        rw [hv] at hmem
        refine ⟨y, ?_, hy⟩
        rcases le_or_gt 0 y with h0 | h0
        · left; rwa [abs_of_nonneg h0] at hmem
        · right; exact ⟨-y, by rwa [abs_of_neg h0] at hmem, neg_neg y⟩
    let E : Set ℝ := {0, -y₀ / lam_s} ∪ ((fun r => (r - y₀) / lam_s) '' qN.changes cN.w) ∪
      (passWord k p.side p.remaining).marks ∪ hfin_u.toFinset ∪ hfin_desc.toFinset
    have hEfin : E.Finite :=
      ((((Set.toFinite _).union (hfin_qchg.image _)).union (N4_5J.marks_fin _)).union (Finset.finite_toSet _)).union (Finset.finite_toSet _)
    have hEq := InteractingSLE.eqOn_of_tendsto_sub_H hEfin.toFinset hh1' hh2 hb1' hb2 fun x hx => ?_
    · exact hEq hz
    · have hxE : x ∉ E := fun h => hx (hEfin.mem_toFinset.2 h)
      have hx0 : x ≠ 0 := fun h => hxE (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))
      have hxy : lam_s * x + y₀ ≠ 0 := fun h => hxE (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (show x = -y₀ / lam_s from
        eq_div_of_mul_eq hlam.ne' (by linarith)))))))
      have hxm1 : lam_s * x + y₀ ∉ qN.changes cN.w := fun hm =>
        hxE (Or.inl (Or.inl (Or.inl (Or.inr ⟨lam_s * x + y₀, hm, by
          show (lam_s * x + y₀ - y₀) / lam_s = x
          rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hlam.ne']⟩))))
      have hxm2 : x ∉ (passWord k p.side p.remaining).marks := fun hm => hxE (Or.inl (Or.inl (Or.inr hm)))
      have hlim_lhs : Tendsto (fun w : ℂ => qN_mean ((lam_s : ℂ) * w + (y₀ : ℂ))) (𝓝[QH] (x : ℂ))
          (𝓝 (qN.pocketHeights cN.w k (lam_s * x + y₀))) :=
        (hlim1 (lam_s * x + y₀) hxm1).comp (haff_real x)
      have hlim_rhs : Tendsto ((passWord k p.side p.remaining).mean k) (𝓝[QH] (x : ℂ))
          (𝓝 ((passWord k p.side p.remaining).heights k x)) := hlim2 x hxm2
      have hht_eq : qN.pocketHeights cN.w k (lam_s * x + y₀) = (passWord k p.side p.remaining).heights k x := by
        have hrem_valid : p.remaining.valid := hgood.2.2.2.2.2.2.1.1
        have hpw_ord : (passWord k p.side p.remaining).ordered := (passWord_ok hk p.side hrem_valid).1
        have hnot_opp : ¬ lam_s * x + y₀ ∈ p.side.opp.ray → lam_s * x + y₀ ∈ p.side.ray := fun hnot => by
          show 0 < p.side.sign * (lam_s * x + y₀)
          have hnot' : ¬ 0 < p.side.opp.sign * (lam_s * x + y₀) := hnot
          have hneg : p.side.opp.sign * (lam_s * x + y₀) < 0 :=
            lt_of_le_of_ne (not_lt.1 hnot') (mul_ne_zero (N4_5G.sign_ne _) hxy)
          rw [Side.opp_sign, neg_mul] at hneg; linarith
        rcases lt_or_gt_of_ne (show p.side.sign * x ≠ 0 from mul_ne_zero (N4_5G.sign_ne _) hx0) with hx_opp | hx_s
        · -- Case 1: `x ∈ p.side.opp.ray`.
          have hxopp_ray : 0 < p.side.opp.sign * x := by rw [Side.opp_sign, neg_mul]; linarith
          have hret_opp : p.retained.chart (realPt x) ∈ p.side.opp.physicalRay := hret_opp_mem x hxopp_ray
          have hr1_opp : lam_s * x + y₀ ∈ p.side.opp.ray := by
            by_contra hnot
            have hmem_a : qN.chart (realPt (lam_s * x + y₀)) ∈ aN.path.openTrace := by
              rw [← hbank_q]; exact ⟨realPt _, ⟨_, hnot_opp hnot, rfl⟩, rfl⟩
            have hmem_arc : p.retained.chart (realPt x) ∈ p.arc.trace := by
              rw [harc, N7_3Pocket.trace_join hjoin]
              refine Or.inr ?_
              rw [hd_tr]
              exact ⟨_, N7_3Base.curve_openTrace_subset_trace _ hmem_a, (hfac_cl x).symm⟩
            exact Set.disjoint_left.1 hgood.2.2.2.1 hmem_arc hret_opp
          have hr1_q : lam_s * x + y₀ ∈ qN.side.ray := by rw [hqside]; exact hr1_opp
          obtain ⟨y_q, hy_qr, hqe, hat⟩ := hq_opp_pt _ hr1_opp
          have hy_not_m : y_q ∉ cN.w.marks := fun hm => hxm1 (Or.inr ⟨hr1_q, by
            show qN.atReal (lam_s * x + y₀) ∈ cN.w.marks
            rw [hat]; exact hm⟩)
          have hc_x : p.retained.chart (realPt x) = cN.chart (realPt y_q) :=
            (hfac_cl x).trans (congrArg cN.chart hqe)
          have hy_gt : p.side.opp.sign * (y_q - y_star) > 0 :=
            hy_beyond y_q hy_qr (by rw [← hc_x]; exact hret_opp)
          have hcum1 : cN.w.cum p.side.opp |y_q| = avoid k := hopp_cum y_q hy_gt
          have hcum2 : (passWord k p.side p.remaining).cum p.side.opp |x| = avoid k := by
            have hat : (passWord k p.side p.remaining).atSide p.side.opp = [(0, avoid k)] := by cases p.side <;> rfl
            unfold Word.cum; rw [hat]; simp [abs_nonneg x]
          unfold Pocket.pocketHeights
          rw [if_pos hr1_q, hat, heights_side hgeomN.word_ok.1 k hy_qr hy_not_m,
            heights_side hpw_ord k hxopp_ray hxm2, hcum1, hcum2]
        · -- Case 2: `x ∈ p.side.ray`.
          have hxabs : |x| = p.side.sign * x := abs_eq_sign_mul hx_s
          have hsx : p.side.sign * |x| = x := by rw [hxabs, ← mul_assoc, Side.sign_sq, one_mul]
          have hrem_eq : p.remaining.val |x| = p.exposed |x| := by
            by_contra hne; exact hxE (Or.inr (hfin_desc.mem_toFinset.2 ⟨hx_s, hne⟩))
          have hrhs : (passWord k p.side p.remaining).heights k x = p.side.sign * lam k * (-1 + p.exposed |x|) := by
            rw [heights_side hpw_ord k hx_s hxm2]
            have hcum_r : (passWord k p.side p.remaining).cum p.side |x| = -2 + p.remaining.val |x| :=
              N7_3Base.passWord_cum_self k p.side hrem_valid (abs_nonneg _)
            rw [hrem_eq] at hcum_r
            rw [hcum_r]; ring
          rw [hrhs]
          unfold Pocket.pocketHeights
          have hret_arc : p.retained.chart (realPt x) ∈ p.arc.openTrace := by
            rw [← hbank_ret]; exact ⟨realPt x, ⟨x, hx_s, rfl⟩, rfl⟩
          by_cases hr1_opp : lam_s * x + y₀ ∈ p.side.opp.ray
          · -- Subcase 2a: `y_q := qN.atReal (lam_s * x + y₀)` lies strictly between `0` and `y_star`.
            have hr1_q : lam_s * x + y₀ ∈ qN.side.ray := by rw [hqside]; exact hr1_opp
            obtain ⟨y_q, hy_qr, hqe, hat⟩ := hq_opp_pt _ hr1_opp
            rw [if_pos hr1_q, hat]
            have hy_not_m : y_q ∉ cN.w.marks := fun hm => hxm1 (Or.inr ⟨hr1_q, by
              show qN.atReal (lam_s * x + y₀) ∈ cN.w.marks
              rw [hat]; exact hm⟩)
            have hc_x : p.retained.chart (realPt x) = cN.chart (realPt y_q) :=
              (hfac_cl x).trans (congrArg cN.chart hqe)
            have hy_lt : p.side.opp.sign * y_q < p.side.opp.sign * y_star := by
              by_contra hge; push_neg at hge
              rcases eq_or_lt_of_le hge with heq | hgt
              · have hy_eq : y_q = y_star := (mul_left_cancel₀ (N4_5G.sign_ne _) heq).symm
                have h0_in : pt 0 ∈ p.arc.openTrace := by
                  rw [← h0_eq, ← hy_eq, ← hc_x]; exact hret_arc
                obtain ⟨t, ht, ht0⟩ := h0_in
                exact ht.1.ne (hgood.2.2.1 unitInterval.zero_mem ⟨ht.1.le, ht.2.le⟩ (hgood.2.1.1.trans ht0.symm))
              · have hc_opp : p.retained.chart (realPt x) ∈ p.side.opp.physicalRay := by
                  rw [hc_x]; exact hopp_ray y_q (by rw [mul_sub]; linarith)
                exact Set.disjoint_left.1 hgood.2.2.2.1 (N7_3Base.curve_openTrace_subset_trace _ hret_arc) hc_opp
            obtain ⟨_, _, hsp_orig, hsp_act⟩ := hside_past y_q hy_qr hy_lt
            have hmono_q : StrictMonoOn qN.atReal qN.side.ray := N5_3.pocket_atReal_strictMono hqof
            have hcont_q : ContinuousOn qN.atReal qN.side.ray := N4_5ZE.continuousOn_hR hqof
            have hopen_q : IsOpen qN.side.ray := by
              show IsOpen {r : ℝ | 0 < qN.side.sign * r}
              exact isOpen_lt continuous_const (continuous_const.mul continuous_id)
            by_cases horig : p.original |x|
            · have horig' : ∀ᶠ a in 𝓝 |x|, p.retained.chart (realPt (p.side.sign * a)) ∈ p.side.physicalRay := horig
              obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.1 horig'
              obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.isOpen_iff.1 hopen_q (lam_s * x + y₀) hr1_q
              obtain ⟨δ, hδ, hδ1, hδ2⟩ := exists_pos_lt_lt hδ₁ (div_pos hδ₂ hlam)
              have hlδ : lam_s * δ < δ₂ := by
                have := (lt_div_iff₀ hlam).1 hδ2; linarith
              have hlδ0 : 0 < lam_s * δ := mul_pos hlam hδ
              have hr12_sub : Icc ((lam_s * x + y₀) - lam_s * δ) ((lam_s * x + y₀) + lam_s * δ) ⊆ qN.side.ray :=
                fun r hr => hball₂ (by
                  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
                  constructor <;> linarith [hr.1, hr.2])
              have hlt1 : qN.atReal ((lam_s * x + y₀) - lam_s * δ) < y_q := by
                rw [← hat]; exact hmono_q (hr12_sub ⟨le_rfl, by linarith⟩) hr1_q (by linarith)
              have hlt2 : y_q < qN.atReal ((lam_s * x + y₀) + lam_s * δ) := by
                rw [← hat]; exact hmono_q hr1_q (hr12_sub ⟨by linarith, le_rfl⟩) (by linarith)
              have hch_orig : ∀ᶠ y in 𝓝 y_q, cN.chart (realPt y) ∈ p.side.physicalRay := by
                filter_upwards [isOpen_Ioo.mem_nhds ⟨hlt1, hlt2⟩] with y hy
                obtain ⟨r, hr, hqr⟩ := intermediate_value_Ioo
                  (by linarith : (lam_s * x + y₀) - lam_s * δ ≤ (lam_s * x + y₀) + lam_s * δ)
                  (hcont_q.mono hr12_sub) hy
                have hrr : r ∈ p.side.opp.ray := by
                  rw [← hqside]; exact hr12_sub ⟨hr.1.le, hr.2.le⟩
                have ha_eq : lam_s * (p.side.sign * (p.side.sign * ((r - y₀) / lam_s))) + y₀ = r := by
                  rw [← mul_assoc p.side.sign, Side.sign_sq, one_mul, mul_div_cancel₀ _ hlam.ne', sub_add_cancel]
                have ha_dist : dist (p.side.sign * ((r - y₀) / lam_s)) |x| < δ₁ := by
                  have h0 : (r - (lam_s * x + y₀)) / lam_s = (r - y₀) / lam_s - x := by
                    rw [show r - (lam_s * x + y₀) = (r - y₀) - lam_s * x by ring, sub_div,
                      mul_div_cancel_left₀ _ hlam.ne']
                  have h1 : p.side.sign * ((r - y₀) / lam_s) - |x| = p.side.sign * ((r - (lam_s * x + y₀)) / lam_s) := by
                    rw [hxabs, h0]; ring
                  rw [Real.dist_eq, h1, abs_mul, Side.abs_sign, one_mul, abs_div, abs_of_pos hlam]
                  have h2 : |r - (lam_s * x + y₀)| < lam_s * δ := abs_lt.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩
                  have h3 : |r - (lam_s * x + y₀)| / lam_s < δ := (div_lt_iff₀ hlam).2 (by linarith)
                  exact h3.trans hδ1
                have hret_r := hball₁ ha_dist
                rw [hfac_cl, ha_eq] at hret_r
                obtain ⟨yr, _, hyr, hyra⟩ := hq_opp_pt r hrr
                have hyreq : yr = y := hyra.symm.trans hqr
                have h4 : f (realPt r) = cN.chart (realPt y) := by
                  show cN.chart (qN.chart (realPt r)) = _
                  rw [hyr, hyreq]
                rwa [h4] at hret_r
              have hnotU : |(value (cN.chart (realPt y_q))).re| ∉ p.data.steps.map Prod.fst := fun hm =>
                hxE (Or.inl (Or.inr (hfin_u.mem_toFinset.2 ⟨by rw [hc_x]; exact List.mem_toFinset.2 hm,
                  by rw [hc_x]; exact hch_orig.self_of_nhds⟩)))
              have hexp : p.exposed |x| = p.data.val |(value (cN.chart (realPt y_q))).re| := by
                rw [show p.exposed |x| = p.data.val |(value (p.retained.chart (realPt (p.side.sign * |x|)))).re| from
                  if_pos horig, hsx, hc_x]
              rw [hsp_orig hy_not_m hch_orig hnotU, hexp]
            · have hnot_ch : ¬ ∀ᶠ y in 𝓝 y_q, cN.chart (realPt y) ∈ p.side.physicalRay := fun hev => by
                apply horig
                have hcf : Continuous (fun a : ℝ => lam_s * (p.side.sign * a) + y₀) :=
                  (continuous_const.mul (continuous_const.mul continuous_id)).add continuous_const
                have hT : Tendsto (fun a : ℝ => lam_s * (p.side.sign * a) + y₀) (𝓝 |x|) (𝓝 (lam_s * x + y₀)) := by
                  have h := hcf.tendsto |x|
                  simp only [hsx] at h
                  exact h
                have hpre : ∀ᶠ r in 𝓝 (lam_s * x + y₀), cN.chart (realPt (qN.atReal r)) ∈ p.side.physicalRay :=
                  (hcont_q.continuousAt (hopen_q.mem_nhds hr1_q)).tendsto.eventually
                    (p := fun y => cN.chart (realPt y) ∈ p.side.physicalRay) (by rw [hat]; exact hev)
                have hrop : ∀ᶠ r in 𝓝 (lam_s * x + y₀), r ∈ qN.side.ray := hopen_q.mem_nhds hr1_q
                show ∀ᶠ a in 𝓝 |x|, p.retained.chart (realPt (p.side.sign * a)) ∈ p.side.physicalRay
                filter_upwards [hT.eventually hpre, hT.eventually hrop] with a ha1 ha2
                obtain ⟨ya, _, hya, hyaa⟩ := hq_opp_pt (lam_s * (p.side.sign * a) + y₀) (by rw [← hqside]; exact ha2)
                have ha1' : cN.chart (realPt (qN.atReal (lam_s * (p.side.sign * a) + y₀))) ∈ p.side.physicalRay := ha1
                rw [hyaa] at ha1'
                rw [(hfac_cl (p.side.sign * a)).trans (congrArg cN.chart hya)]
                exact ha1'
              have hact_ev : ∀ᶠ y in 𝓝 y_q, cN.chart (realPt y) ∉ p.side.physicalRay → cN.w.heights k y = -p.side.sign * lam k := by
                filter_upwards [hsp_act hy_not_m hnot_ch, (N4_5J.marks_fin cN.w).isClosed.isOpen_compl.mem_nhds hy_not_m] with y hy1 hy2
                exact hy1 hy2
              have hloc_const : ∀ᶠ y in 𝓝 y_q, cN.w.heights k y = cN.w.heights k y_q :=
                heights_eventually_eq cN.w k hy_not_m
              have hne_ev : ∃ y, cN.chart (realPt y) ∉ p.side.physicalRay ∧
                  (cN.chart (realPt y) ∉ p.side.physicalRay → cN.w.heights k y = -p.side.sign * lam k) ∧
                  cN.w.heights k y = cN.w.heights k y_q := by
                by_contra hno; push_neg at hno
                apply hnot_ch
                filter_upwards [hact_ev, hloc_const] with y hy1 hy2
                by_contra hnot_y; exact hno y hnot_y hy1 hy2
              obtain ⟨y, hy1, hy2, hy3⟩ := hne_ev
              rw [show p.exposed |x| = 0 from if_neg horig]
              rw [← hy3, hy2 hy1]; ring
          · -- Subcase 2b: the point lies on `aN.path`, which has no real interval.
            have hr1_s : lam_s * x + y₀ ∈ p.side.ray := hnot_opp hr1_opp
            rw [if_neg (show ¬ lam_s * x + y₀ ∈ qN.side.ray by rw [hqside]; exact hr1_opp)]
            have hnot_orig : ¬ p.original |x| := fun horig => by
              have horig' : ∀ᶠ a in 𝓝 |x|, p.retained.chart (realPt (p.side.sign * a)) ∈ p.side.physicalRay := horig
              have hmem_a : qN.chart (realPt (lam_s * x + y₀)) ∈ aN.path.openTrace := by
                rw [← hbank_q]; exact ⟨realPt _, ⟨_, hr1_s, rfl⟩, rfl⟩
              obtain ⟨t_a, ht_a, ht_eq⟩ := hmem_a
              have hev_a : ∀ᶠ r in 𝓝 (lam_s * x + y₀), cN.chart (qN.chart (realPt r)) ∈ p.side.physicalRay := by
                have hc : Continuous (fun r : ℝ => p.side.sign * ((r - y₀) / lam_s)) :=
                  continuous_const.mul ((continuous_id.sub continuous_const).div_const _)
                have h0 : p.side.sign * (((lam_s * x + y₀) - y₀) / lam_s) = |x| := by
                  rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hlam.ne', hxabs]
                have hT : Tendsto (fun r : ℝ => p.side.sign * ((r - y₀) / lam_s)) (𝓝 (lam_s * x + y₀)) (𝓝 |x|) := by
                  have h := hc.tendsto (lam_s * x + y₀)
                  simp only [h0] at h
                  exact h
                filter_upwards [hT.eventually horig'] with r hr
                have h1 : p.retained.chart (realPt (p.side.sign * (p.side.sign * ((r - y₀) / lam_s)))) = f (realPt r) := by
                  rw [← mul_assoc, Side.sign_sq, one_mul, hfac_cl, mul_div_cancel₀ _ hlam.ne', sub_add_cancel]
                rw [h1] at hr
                exact hr
              have hnbhd_a : ∀ᶠ t' in 𝓝 t_a, cN.chart (aN.path.run t') ∈ p.side.physicalRay := by
                obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev_a
                let S_cl : Set Sph := closure half \ (pt '' Metric.ball ((lam_s * x + y₀ : ℝ) : ℂ) δ)
                have hSc : IsCompact S_cl :=
                  (isClosed_closure.sdiff (OnePoint.isOpenMap_coe _ Metric.isOpen_ball)).isCompact
                have hnot_in : aN.path.run t_a ∉ qN.chart '' S_cl := by
                  rintro ⟨w, ⟨hwcl, hwnot⟩, hwq⟩
                  have hweq := hq_inj_cl hwcl (N4_5J.realPt_mem_closure _) (hwq.trans ht_eq)
                  exact hwnot ⟨_, Metric.mem_ball_self hδ, hweq.symm⟩
                have hopen_u : IsOpen (qN.chart '' S_cl)ᶜ :=
                  (hSc.image_of_continuousOn (hq_cont.mono diff_subset)).isClosed.isOpen_compl
                filter_upwards [(N17_2Window.continuous_run aN.path).continuousAt.preimage_mem_nhds (hopen_u.mem_nhds hnot_in),
                  isOpen_Ioo.mem_nhds ht_a] with t' ht'1 ht'2
                have hmem_b : aN.path.run t' ∈ bank qN.chart p.side := by rw [hbank_q]; exact ⟨t', ht'2, rfl⟩
                obtain ⟨_, ⟨r', hr's, rfl⟩, hr'eq⟩ := hmem_b
                have hr'in : dist r' (lam_s * x + y₀) < δ := by
                  by_contra hnot_b
                  refine ht'1 ⟨realPt r', ⟨N4_5J.realPt_mem_closure r', ?_⟩, hr'eq⟩
                  rintro ⟨z', hzb, hzr⟩
                  have hz' : z' = (r' : ℂ) := OnePoint.coe_injective hzr
                  rw [hz', Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hzb
                  exact hnot_b (by rw [Real.dist_eq]; exact hzb)
                rw [← hr'eq]; exact hball hr'in
              obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hnbhd_a.and (isOpen_Ioo.mem_nhds ht_a))
              have hr1 : t_a - δ / 2 ∈ Ioo (0 : ℝ) 1 := (hball (show dist (t_a - δ / 2) t_a < δ by
                rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ)]; linarith)).2
              have hr2 : t_a + δ / 2 ∈ Ioo (0 : ℝ) 1 := (hball (show dist (t_a + δ / 2) t_a < δ by
                rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]; linarith)).2
              refine path_leaves_half hgenN hWN hW0N haN_simp haN_top hr1 hr2 (by linarith) fun r hr => ?_
              rintro ⟨w, hwH, hwr⟩
              have hmem := (hball (show dist r t_a < δ by
                rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])).1
              have hpt : cN.chart (pt w) = pt (localCoord cN.chart w) :=
                (N17_2Chart.pt_value (hgeomN.finite_on_cl hndN w (le_of_lt hwH))).symm
              have hdom_w : localCoord cN.chart w ∈ QH := (hdom ▸ mem_image_of_mem (localCoord cN.chart) hwH).1
              rw [← hwr, hpt] at hmem
              obtain ⟨u, _, hu⟩ := hmem
              have h : localCoord cN.chart w = (u : ℂ) := OnePoint.coe_injective hu.symm
              rw [h] at hdom_w; simp [QuantumZipper.H] at hdom_w
            rw [show p.exposed |x| = 0 from if_neg hnot_orig, hqside, Side.opp_sign]; ring
      simpa [hht_eq] using hlim_lhs.sub hlim_rhs

/-- Generalized terminal active affine factorization for ANY cursor `cN` satisfying `CursorGeom`
and ANY regular infinite-lifetime stage `aN` (not tied to `cN.h`), yielding the exact `(lam_s, y₀)`
for the resulting `TermArc`! -/
theorem terminal_active_affine_of_cursor {k : ℝ} (hk : ordinary k) {s : Side} {u : Wall}
    (hu : u.valid) {h0 : HField} {cN : Cursor}
    (hgeomN : CursorGeom k s u h0 cN) (hndN : cN.done = false) (hrdyN : cN.w.ready)
    {aN : Stage} (haN_top : aN.life = ⊤)
    (haN : aN.generated ∧ Continuous aN.W ∧ aN.W 0 = 0 ∧
      aN.path.Simple ∧ halfChord aN.path ∧ Disjoint aN.path.trace s.opp.physicalRay)
    (hpiece_done : PieceSpec s u (cN.past.join (aN.path.map cN.chart))) :
    let p : TermArc := ⟨k, s, u, h0, cN.past.join (aN.path.map cN.chart)⟩
    let qN := incident aN.path s.opp.sign
    let qN_mean := Classical.epsilon (InteractingSLE.IsBoundedHarmonicExtension
      (qN.pocketHeights cN.w k) (qN.changes cN.w))
    ∃ (lam_s y₀ : ℝ), 0 < lam_s ∧
      (∀ z ∈ QH, localCoord p.retained.chart z =
        localCoord (cN.chart ∘ qN.chart) ((lam_s : ℂ) * z + (y₀ : ℂ))) ∧
      p.noise = pullAdd hWin (fun z => (lam_s : ℂ) * z + (y₀ : ℂ)) (fun _ => 0) (qN.inPocket k cN.h) ∧
      (∀ z ∈ QH, qN_mean ((lam_s : ℂ) * z + (y₀ : ℂ)) =
        (passWord k s p.remaining).mean k z) := by
  intro p qN qN_mean
  have hqof : qN.ofChord aN.path :=
    (N7_3ActiveStep.full_ray_pocket_ext haN.2.2.2.1 haN.2.2.2.2.1 haN.2.2.2.2.2).2.1
  exact terminal_active_affine_aux hk (p := p) rfl hgeomN hndN haN_top haN rfl hpiece_done
    (qN := qN) rfl (Classical.epsilon_spec (N7_3Base.exists_pocket_bhe hqof cN.w k))

end IGBlueprint.Lib.N7_3Geometry
