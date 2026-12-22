import IGBlueprint.Lib.N7_3GeomAux

/-! # Node 7.3, Module 3: preservation of `CursorGeom` by `Cursor.connect`

Split from `N7_3Geometry`, same namespace and statements. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N7_3Geometry

open IGBlueprint InteractingSLE LQGMetric
open IGBlueprint.Lib IGBlueprint.Lib.N7_3Base IGBlueprint.Lib.N7_2Algebra

local notation "QH" => QuantumZipper.H
set_option maxHeartbeats 3200000 in
/-- Preservation of `CursorGeom` under `Cursor.connect` (both the terminal `E = ∅` branch along
`alongRay s` and the finite connector branch along `linePiece 0 x`). -/
theorem cursorGeom_connect {k : ℝ} (hk : ordinary k) {s : Side} {u : Wall} {h0 : HField}
    {c : Cursor} (hgeom : CursorGeom k s u h0 c) (hnd : c.done = false) (hnr : ¬ c.w.ready) :
    CursorGeom k s u h0 (c.connect k s) := by
  obtain ⟨y_star, α, hy_star, hcont, hmaps, hdiff, hinj, hdom, hpole, h0_eq,
    hopp_ray, hopp_cum, hs_ray, hs_disj, hs_mono, hs_cum, hside_past, hlift, hα0, hh_eq⟩ :=
    hgeom.chart_spec hnd
  have hwok := hgeom.word_ok
  have hpc := hgeom.piece
  have hfin_c : c.past.finish = c.chart (pt 0) := by simpa [hnd] using hgeom.finish_eq
  -- Since `¬ c.w.ready`, the force weight at `0` on side `s` is `≤ -2`!
  have hcum0_le : c.w.cum s 0 ≤ -2 := by
    by_contra hgt; push_neg at hgt
    have hopp0 : -2 < c.w.cum s.opp 0 := by
      have hmin := hwok.2 0 le_rfl
      -- `avoid k = k/2 - 2 > -2` since `0 < k`!
      have : -2 < avoid k := by unfold avoid; linarith [hk.1]
      linarith [hwok.2 0 le_rfl]
    have hsum0 : ∀ sd : Side, c.w.cum sd 0 =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (c.w.atSide sd).length => ((c.w.atSide sd).get i).1 = 0),
          ((c.w.atSide sd).get i).2 := fun sd => by
      unfold Word.cum; rw [← Finset.sum_filter]
      refine Finset.sum_congr (by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, abs_nonpos_iff, List.get_eq_getElem]) fun _ _ => rfl
    exact hnr ⟨hwok.1, fun hthr => by
      rcases hthr with hL | hR
      · have hL' : c.w.cum .left 0 ≤ -2 := by rw [hsum0 .left]; exact hL
        cases s
        · exact not_lt.2 hL' hgt
        · exact not_lt.2 hL' hopp0
      · have hR' : c.w.cum .right 0 ≤ -2 := by rw [hsum0 .right]; exact hR
        cases s
        · exact not_lt.2 hR' hopp0
        · exact not_lt.2 hR' hgt⟩
  unfold Cursor.connect
  dsimp only
  split_ifs with hE
  · -- Branch 1: `E = c.w.sites s ∩ s.ray = ∅` → terminal ray `alongRay s`!
    -- On all of `s.ray`, `c.w.cum s |r| = c.w.cum s 0 ≤ -2`, so `u.val |(value (c.chart (realPt r))).re| = c.w.cum s 0 + 2 ≤ 0`!
    have hcum_const : ∀ r ∈ s.ray, c.w.cum s |r| = c.w.cum s 0 := fun r hr => by
      unfold Word.cum; refine Finset.sum_congr rfl fun i _ => ?_
      have h0 : ((c.w.atSide s).get i).1 = 0 := by
        by_contra hne
        have hray : ((c.w.atSide s).get i).1 ∈ s.ray := by
          cases s
          · show 0 < (-1 : ℝ) * c.w.xL i; linarith [lt_of_le_of_ne (hwok.1.2.1 i) hne]
          · show 0 < (1 : ℝ) * c.w.xR i; linarith [lt_of_le_of_ne (hwok.1.2.2.2 i) (Ne.symm hne)]
        have hmem : ((c.w.atSide s).get i).1 ∈ c.w.sites s ∩ s.ray :=
          ⟨⟨((c.w.atSide s).get i).2, List.get_mem _ i⟩, hray⟩
        rw [hE] at hmem; exact hmem
      rw [List.get_eq_getElem] at h0; simp [h0, abs_nonneg r]
    let d := (alongRay s).map c.chart
    have hraw_cl : ∀ u : unitInterval, N7_3Base.rawAlongRay s u ∈ closure half := fun u => by
      dsimp only [N7_3Base.rawAlongRay, ContinuousMap.coe_mk]
      change (if (u : ℝ) < 1 then realPt (s.sign * (u : ℝ) / (1 - (u : ℝ))) else pole) ∈ closure half
      by_cases hu : (u : ℝ) < 1
      · rw [if_pos hu]; exact N4_5J.realPt_mem_closure _
      · rw [if_neg hu]; exact N1_1.pole_mem_closure_half
    let pRay : RawCurve := N17_2Chart.comp c.chart (N7_3Base.rawAlongRay s) hcont hraw_cl
    have hd_raw : d = Curve.ofRaw pRay := by
      dsimp only [d]; rw [N7_3Base.alongRay_eq_ofRaw]
      exact N17_2Chart.map_ofRaw isClosed_closure.isCompact hraw_cl hcont
    have hd_start : d.start = c.chart (pt 0) := by
      rw [hd_raw, N4_3Rep.start_ofRaw]; simp [pRay, N17_2Chart.comp, N7_3Base.rawAlongRay, realPt]
    have hd_fin : d.finish = pole := by
      rw [hd_raw, N4_3Rep.finish_ofRaw]; simp [pRay, N17_2Chart.comp, N7_3Base.rawAlongRay, hpole]
    have hd_in_cl : d.trace ⊆ closure half := by
      rw [hd_raw, N4_1.trace_ofRaw]; rintro _ ⟨u, rfl⟩; exact hmaps (hraw_cl u)
    have h0_ne_pole : c.chart (pt 0) ≠ pole := hgeom.finite_on_cl hnd 0 (by simp)
    have hpRay_open : ∀ u : unitInterval, 0 < (u : ℝ) → (u : ℝ) < 1 →
        pRay u = c.chart (realPt (s.sign * (u : ℝ) / (1 - (u : ℝ)))) ∧ s.sign * (u : ℝ) / (1 - (u : ℝ)) ∈ s.ray :=
      fun u hu0 hu1 => ⟨by change c.chart (if (u : ℝ) < 1 then realPt _ else pole) = _; rw [if_pos hu1], by
        show 0 < s.sign * (s.sign * (u : ℝ) / (1 - (u : ℝ)))
        rw [mul_div_assoc', ← mul_assoc, Side.sign_sq, one_mul]; exact div_pos hu0 (sub_pos.2 hu1)⟩
    have hpRay_inj : Function.Injective pRay := fun u₁ u₂ heq => by
      by_contra hne
      have hlt_case : ∀ {a b : unitInterval}, a < b → pRay a ≠ pRay b := fun {a b} hlt heq' => by
        rcases eq_or_lt_of_le a.2.1 with ha0 | hapos
        · have ha_eq : a = 0 := Subtype.ext ha0.symm; subst ha_eq
          rcases eq_or_lt_of_le b.2.2 with hb1 | hblt
          · have hb_eq : b = 1 := Subtype.ext hb1; subst hb_eq
            have h0 : pRay 0 = c.chart (pt 0) := by simp [pRay, N17_2Chart.comp, N7_3Base.rawAlongRay, realPt]
            have h1 : pRay 1 = pole := by simp [pRay, N17_2Chart.comp, N7_3Base.rawAlongRay, hpole]
            exact h0_ne_pole (h0.symm.trans (heq'.trans h1))
          · have ⟨hb_eq, hb_sr⟩ := hpRay_open b hlt hblt
            have hmem_s : pRay b ∈ c.chart '' (realPt '' s.ray) :=
              ⟨realPt (s.sign * (b : ℝ) / (1 - (b : ℝ))), ⟨_, hb_sr, rfl⟩, hb_eq.symm⟩
            have h0 : pRay 0 = c.past.finish := by
              rw [hfin_c]; simp [pRay, N17_2Chart.comp, N7_3Base.rawAlongRay, realPt]
            exact Set.disjoint_left.1 hs_disj hmem_s (heq' ▸ h0 ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
        · rcases eq_or_lt_of_le b.2.2 with hb1 | hblt
          · have hb_eq : b = 1 := Subtype.ext hb1; subst hb_eq
            have ⟨ha_eq, ha_sr⟩ := hpRay_open a hapos hlt
            have hray := hs_ray _ ha_sr
            rw [← ha_eq, heq'] at hray
            have h1 : pRay 1 = pole := by simp [pRay, N17_2Chart.comp, N7_3Base.rawAlongRay, hpole]
            rw [h1] at hray
            obtain ⟨x, _, hx⟩ := hray; exact OnePoint.coe_ne_infty (x : ℂ) hx
          · have ⟨ha_eq, _⟩ := hpRay_open a hapos (lt_trans hlt hblt)
            have ⟨hb_eq, _⟩ := hpRay_open b (hapos.trans hlt) hblt
            have hlt_x : (a : ℝ) / (1 - (a : ℝ)) < (b : ℝ) / (1 - (b : ℝ)) := by
              rw [div_lt_div_iff₀ (sub_pos.2 (show (a : ℝ) < 1 from lt_trans hlt hblt)) (sub_pos.2 hblt)]; nlinarith [show (a : ℝ) < b from hlt]
            have hne_re : s.sign * (value (pRay a)).re ≠ s.sign * (value (pRay b)).re := by
              rw [ha_eq, hb_eq, mul_div_assoc, mul_div_assoc]
              exact (hs_mono (div_pos hapos (sub_pos.2 (lt_trans hlt hblt)))
                (div_pos (hapos.trans hlt) (sub_pos.2 hblt)) hlt_x).ne
            exact hne_re (by rw [heq'])
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hlt_case hlt heq
      · exact hlt_case hgt heq.symm
    have hd_simp : d.Simple := hd_raw ▸ N4_5B.simple_ofRaw hpRay_inj
    have hd_open_ray : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ u : unitInterval, 0 < (u : ℝ) ∧ (u : ℝ) < 1 ∧
        d.run t ∈ s.physicalRay ∧ c.chart (realPt (s.sign * (u : ℝ) / (1 - (u : ℝ)))) = d.run t := fun t ht => by
      have hmem_tr : d.run t ∈ range pRay := by rw [← N4_1.trace_ofRaw, ← hd_raw]; exact ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
      obtain ⟨u, hu⟩ := hmem_tr
      have hu0 : 0 < (u : ℝ) := lt_of_le_of_ne u.2.1 fun h0 => by
        have hueq : u = 0 := Subtype.ext h0.symm; subst hueq
        have hrun0 : d.run 0 = pRay 0 := by change d.start = pRay 0; rw [hd_start]; simp [pRay, N17_2Chart.comp, N7_3Base.rawAlongRay, realPt]
        exact ht.1.ne' (hd_simp ⟨ht.1.le, ht.2.le⟩ unitInterval.zero_mem (hu.symm.trans hrun0.symm))
      have hu1 : (u : ℝ) < 1 := lt_of_le_of_ne u.2.2 fun h1 => by
        have hueq : u = 1 := Subtype.ext h1; subst hueq
        have hrun1 : d.run 1 = pRay 1 := by change d.finish = pRay 1; rw [hd_fin]; simp [pRay, N17_2Chart.comp, N7_3Base.rawAlongRay, hpole]
        exact ht.2.ne (hd_simp ⟨ht.1.le, ht.2.le⟩ unitInterval.one_mem (hu.symm.trans hrun1.symm))
      have ⟨hpeq, hsr⟩ := hpRay_open u hu0 hu1
      exact ⟨u, hu0, hu1, (hu.symm.trans hpeq) ▸ hs_ray _ hsr, hpeq.symm.trans hu⟩
    have hdis_tr : c.past.trace ∩ d.trace = {c.past.finish} := by
      ext z; constructor
      · rintro ⟨hz1, hz2⟩
        rw [hd_raw, N4_1.trace_ofRaw] at hz2
        obtain ⟨u, rfl⟩ := hz2
        rcases eq_or_lt_of_le u.2.1 with hu0 | hu0
        · have hueq : u = 0 := Subtype.ext hu0.symm; subst hueq
          exact mem_singleton_iff.2 (by rw [hfin_c]; simp [pRay, N17_2Chart.comp, N7_3Base.rawAlongRay, realPt])
        · rcases eq_or_lt_of_le u.2.2 with hu1 | hu1
          · have hueq : u = 1 := Subtype.ext hu1; subst hueq
            have h1 : pRay 1 = pole := by simp [pRay, N17_2Chart.comp, N7_3Base.rawAlongRay, hpole]
            exact (hgeom.pole_not_mem hnd (h1 ▸ hz1)).elim
          · have ⟨hr, hsr⟩ := hpRay_open u hu0 hu1
            have hmem_s : pRay u ∈ c.chart '' (realPt '' s.ray) :=
              ⟨realPt (s.sign * (u : ℝ) / (1 - (u : ℝ))), ⟨_, hsr, rfl⟩, hr.symm⟩
            exact (Set.disjoint_left.1 hs_disj hmem_s hz1).elim
      · rintro rfl
        exact ⟨⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, ⟨0, ⟨le_rfl, zero_le_one⟩, hd_start.trans hfin_c.symm⟩⟩
    have hval_const : ∀ t ∈ Ioo (0 : ℝ) 1, u.val |(value (d.run t)).re| = c.w.cum s 0 + 2 := fun t ht => by
      obtain ⟨v, hv0, hv1, hray, hr⟩ := hd_open_ray t ht
      have htpos : 0 < (v : ℝ) / (1 - (v : ℝ)) := div_pos hv0 (sub_pos.2 hv1)
      have hsr : s.sign * ((v : ℝ) / (1 - (v : ℝ))) ∈ s.ray := by
        show 0 < s.sign * (s.sign * ((v : ℝ) / (1 - (v : ℝ)))); rw [← mul_assoc, Side.sign_sq, one_mul]; exact htpos
      rw [← hr, mul_div_assoc]
      refine wall_val_eq_along_ray hcont hs_ray hs_mono hs_cum htpos.le (lt_add_one _)
        (by obtain ⟨y, _, hy⟩ := hray; rw [← mul_div_assoc, hr, ← hy]; exact OnePoint.coe_ne_infty (y : ℂ))
        (by
          obtain ⟨y, hyr, hy⟩ := hray
          have hv : (value (c.chart (realPt (s.sign * ((v : ℝ) / (1 - (v : ℝ))))))).re = y := by
            rw [← mul_div_assoc, hr, ← hy]; simp [realPt, value, pt]
          rw [hv]; cases s
          · have hyn : y < 0 := by have : 0 < (-1 : ℝ) * y := hyr; linarith
            rw [abs_of_neg hyn]; simp [Side.sign]
          · have hyp : 0 < y := by simpa [Side.ray, Side.sign] using hyr
            rw [abs_of_pos hyp]; simp [Side.sign])
        (fun r hr => by
          have hrpos : 0 < r := htpos.trans hr.1
          have hsr' : s.sign * r ∈ s.ray := by show 0 < s.sign * (s.sign * r); rw [← mul_assoc, Side.sign_sq, one_mul]; exact hrpos
          have := hcum_const (s.sign * r) hsr'
          rw [abs_mul, Side.abs_sign, one_mul, abs_of_pos hrpos] at this
          linarith)
    have hB0_le : d.run 0 ∈ s.physicalRay → u.val |(value (d.run 0)).re| ≤ 0 := fun hray0 => by
      have h0eq : d.run 0 = c.chart (realPt (s.sign * 0)) := by change d.start = _; simp [hd_start, realPt]
      rw [h0eq]
      have heq := wall_val_eq_along_ray hcont hs_ray hs_mono hs_cum le_rfl zero_lt_one
        (by rw [← h0eq]; obtain ⟨y, _, hy⟩ := hray0; rw [← hy]; exact OnePoint.coe_ne_infty (y : ℂ))
        (by
          obtain ⟨y, hyr, hy⟩ := hray0
          have hv : (value (c.chart (realPt (s.sign * 0)))).re = y := by rw [← h0eq, ← hy]; simp [realPt, value, pt]
          rw [hv]; cases s
          · have hyn : y < 0 := by have : 0 < (-1 : ℝ) * y := hyr; linarith
            rw [abs_of_neg hyn]; simp [Side.sign]
          · have hyp : 0 < y := by simpa [Side.ray, Side.sign] using hyr
            rw [abs_of_pos hyp]; simp [Side.sign])
        (fun r hr => by
          have hsr' : s.sign * r ∈ s.ray := by show 0 < s.sign * (s.sign * r); rw [← mul_assoc, Side.sign_sq, one_mul]; exact hr.1
          have hc := hcum_const (s.sign * r) hsr'
          rw [abs_mul, Side.abs_sign, one_mul, abs_of_pos hr.1] at hc
          change c.w.cum s r = c.w.cum s 0 + 2 - 2; linarith)
      linarith
    have hd_disj_opp : Disjoint d.trace s.opp.physicalRay := Set.disjoint_left.2 fun z hz1 hz2 => by
      obtain ⟨t, ht, rfl⟩ := hz1
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · exact Set.disjoint_left.1 hpc.disj_opp (by change d.start ∈ _; rw [hd_start, ← hfin_c]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩) hz2
      · rcases eq_or_lt_of_le ht.2 with rfl | ht1
        · obtain ⟨x, _, hx⟩ := hz2; exact OnePoint.coe_ne_infty (x : ℂ) (hx.trans (show d.run 1 = pole from hd_fin))
        · obtain ⟨_, _, _, h1, _⟩ := hd_open_ray t ⟨ht0, ht1⟩
          obtain ⟨a, ha, hae⟩ := h1
          obtain ⟨b, hb, hbe⟩ := hz2
          have hEq : a = b := Complex.ofReal_injective (OnePoint.coe_injective (hae.trans hbe.symm))
          subst hEq; have : 0 < s.sign * a := ha; have : 0 < -s.sign * a := by simpa [Side.ray, Side.opp_sign] using hb
          linarith
    refine ⟨hwok, pieceSpec_join_connector hpc hd_simp (hfin_c.trans hd_start.symm) hdis_tr
        hd_in_cl hd_disj_opp (by linarith) (fun t ht => ⟨(hd_open_ray t ht).choose_spec.2.2.1, hval_const t ht⟩) hB0_le,
      by dsimp only [Cursor.complete]; exact (N7_3Base.curve_finish_join (hfin_c.trans hd_start.symm)).trans hd_fin,
      fun h => by simp [Cursor.complete] at h,
      fun h => by simp [Cursor.complete] at h,
      fun h => by simp [Cursor.complete] at h⟩
  · -- Branch 2: `E = c.w.sites s ∩ s.ray ≠ ∅` → finite connector `linePiece 0 x`!
    have hEne : (c.w.sites s ∩ s.ray).Nonempty := Set.nonempty_iff_ne_empty.2 hE
    obtain ⟨hwok', _⟩ := connect_ok hk hwok hnr hEne
    set x := s.sign * sInf (abs '' (c.w.sites s ∩ s.ray))
    have hx_ray : x ∈ s.ray := by
      have hfin : (abs '' (c.w.sites s ∩ s.ray)).Finite :=
        ((N7_3Base.finite_sites s c.w).inter_of_left _).image _
      have hmem := hfin.isClosed.csInf_mem (hEne.image _) hfin.bddBelow
      obtain ⟨y, ⟨_, hyr⟩, hy_eq⟩ := hmem
      have hpos : 0 < sInf (abs '' (c.w.sites s ∩ s.ray)) := by
        rw [← hy_eq]; exact abs_pos.2 fun h0 => by rw [h0] at hyr; simp [Side.ray] at hyr
      show 0 < s.sign * (s.sign * sInf (abs '' (c.w.sites s ∩ s.ray)))
      rw [← mul_assoc, Side.sign_sq, one_mul]; exact hpos
    -- `c.chart ∘ translate x` shifts `y_*` to `y_* - x ∈ s.opp.ray`, `α` to `z ↦ α (z + x)`,
    -- and appends the monotone connector piece `(linePiece 0 x).map c.chart ⊆ s.physicalRay`!
    let d := (linePiece 0 x).map c.chart
    let pLine : RawCurve := N17_2Chart.comp c.chart (N42_1RecordOperations.rawLine x) hcont (fun _ => N4_5J.realPt_mem_closure _)
    have hd_raw : d = Curve.ofRaw pLine := by
      dsimp only [d]; rw [← N42_1RecordOperations.linePiece_eq x]
      exact N17_2Chart.map_ofRaw isClosed_closure.isCompact (fun _ => N4_5J.realPt_mem_closure _) hcont
    have hd_start : d.start = c.chart (pt 0) := by
      rw [hd_raw, N4_3Rep.start_ofRaw]; simp [pLine, N17_2Chart.comp, N42_1RecordOperations.rawLine, realPt]
    have hd_fin : d.finish = c.chart (realPt x) := by
      rw [hd_raw, N4_3Rep.finish_ofRaw]; simp [pLine, N17_2Chart.comp, N42_1RecordOperations.rawLine, realPt]
    have hy'_opp : y_star - x ∈ s.opp.ray := by
      show 0 < s.opp.sign * (y_star - x)
      rw [mul_sub, Side.opp_sign, neg_mul]
      have hxpos : 0 < s.sign * x := hx_ray
      rcases hy_star.1 with rfl | hyo
      · simp; linarith
      · have hypos : 0 < -(s.sign * y_star) := by
          have : 0 < s.opp.sign * y_star := hyo
          rwa [Side.opp_sign, neg_mul] at this
        linarith
    -- Assemble `CursorGeom` for the translated cursor!
    have hx_abs_pos : 0 < |x| := abs_pos.2 fun h0 => by rw [h0] at hx_ray; simp [Side.ray] at hx_ray
    have hx_sign : s.sign * |x| = x := by
      cases s
      · have hxn : x < 0 := by have : 0 < (-1 : ℝ) * x := hx_ray; linarith
        rw [abs_of_neg hxn]; simp [Side.sign]
      · have hxp : 0 < x := by simpa [Side.ray, Side.sign] using hx_ray
        rw [abs_of_pos hxp]; simp [Side.sign]
    have hd_in_cl : d.trace ⊆ closure half := by
      rw [hd_raw, N4_1.trace_ofRaw]; rintro _ ⟨u, rfl⟩; exact hmaps (N4_5J.realPt_mem_closure _)
    have hpLine_inj : Function.Injective pLine := fun u₁ u₂ heq => by
      by_contra hne
      have hlt_case : ∀ {a b : unitInterval}, a < b → pLine a ≠ pLine b := fun {a b} hlt heq' => by
        rcases eq_or_lt_of_le a.2.1 with ha0 | hapos
        · have ha_eq : a = 0 := Subtype.ext ha0.symm; subst ha_eq
          have hmem_s : pLine b ∈ c.chart '' (realPt '' s.ray) :=
            ⟨realPt ((b : ℝ) * x), ⟨(b : ℝ) * x, by show 0 < s.sign * ((b : ℝ) * x); rw [mul_left_comm]; exact mul_pos hlt hx_ray, rfl⟩, rfl⟩
          have h0 : pLine 0 = c.past.finish := by
            rw [hfin_c]; simp [pLine, N17_2Chart.comp, N42_1RecordOperations.rawLine, realPt]
          exact Set.disjoint_left.1 hs_disj hmem_s (heq' ▸ h0 ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
        · have hne_re : s.sign * (value (pLine a)).re ≠ s.sign * (value (pLine b)).re := by
            dsimp only [pLine, N17_2Chart.comp, N42_1RecordOperations.rawLine, ContinuousMap.coe_mk]
            have h1' : (a : ℝ) * x = s.sign * ((a : ℝ) * |x|) := by (conv_lhs => rw [← hx_sign]); ring
            have h2' : (b : ℝ) * x = s.sign * ((b : ℝ) * |x|) := by (conv_lhs => rw [← hx_sign]); ring
            change s.sign * (value (c.chart (realPt ((a : ℝ) * x)))).re ≠ s.sign * (value (c.chart (realPt ((b : ℝ) * x)))).re
            rw [h1', h2']
            exact (hs_mono (mul_pos hapos hx_abs_pos) (mul_pos (hapos.trans hlt) hx_abs_pos)
              (mul_lt_mul_of_pos_right (show (a : ℝ) < b from hlt) hx_abs_pos)).ne
          exact hne_re (by rw [heq'])
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hlt_case hlt heq
      · exact hlt_case hgt heq.symm
    have hd_simp : d.Simple := hd_raw ▸ N4_5B.simple_ofRaw hpLine_inj
    have hd_open : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ u : unitInterval, 0 < (u : ℝ) ∧ (u : ℝ) < 1 ∧
        d.run t = c.chart (realPt ((u : ℝ) * x)) ∧ (u : ℝ) * x ∈ s.ray := fun t ht => by
      have hmem_tr : d.run t ∈ range pLine := by rw [← N4_1.trace_ofRaw, ← hd_raw]; exact ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
      obtain ⟨u, hu⟩ := hmem_tr
      have hu0 : 0 < (u : ℝ) := lt_of_le_of_ne u.2.1 fun h0 => by
        have hueq : u = 0 := Subtype.ext h0.symm; subst hueq
        have hrun0 : d.run 0 = pLine 0 := by change d.start = pLine 0; rw [hd_start]; simp [pLine, N17_2Chart.comp, N42_1RecordOperations.rawLine, realPt]
        exact ht.1.ne' (hd_simp ⟨ht.1.le, ht.2.le⟩ unitInterval.zero_mem (hu.symm.trans hrun0.symm))
      have hu1 : (u : ℝ) < 1 := lt_of_le_of_ne u.2.2 fun h1 => by
        have hueq : u = 1 := Subtype.ext h1; subst hueq
        have hrun1 : d.run 1 = pLine 1 := by change d.finish = pLine 1; rw [hd_fin]; simp [pLine, N17_2Chart.comp, N42_1RecordOperations.rawLine, realPt]
        exact ht.2.ne (hd_simp ⟨ht.1.le, ht.2.le⟩ unitInterval.one_mem (hu.symm.trans hrun1.symm))
      exact ⟨u, hu0, hu1, hu.symm, by show 0 < s.sign * ((u : ℝ) * x); rw [mul_left_comm]; exact mul_pos hu0 hx_ray⟩
    have hdis_tr : c.past.trace ∩ d.trace = {c.past.finish} := by
      ext z; constructor
      · rintro ⟨hz1, hz2⟩
        rw [hd_raw, N4_1.trace_ofRaw] at hz2
        obtain ⟨u, rfl⟩ := hz2
        rcases eq_or_lt_of_le u.2.1 with hu0 | hu0
        · have hueq : u = 0 := Subtype.ext hu0.symm; subst hueq
          exact mem_singleton_iff.2 (by rw [hfin_c]; simp [pLine, N17_2Chart.comp, N42_1RecordOperations.rawLine, realPt])
        · have hmem_s : pLine u ∈ c.chart '' (realPt '' s.ray) :=
            ⟨realPt ((u : ℝ) * x), ⟨(u : ℝ) * x, by show 0 < s.sign * ((u : ℝ) * x); rw [mul_left_comm]; exact mul_pos hu0 hx_ray, rfl⟩, rfl⟩
          exact (Set.disjoint_left.1 hs_disj hmem_s hz1).elim
      · rintro rfl
        exact ⟨⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, ⟨0, ⟨le_rfl, zero_le_one⟩, hd_start.trans hfin_c.symm⟩⟩
    have hcum_below : ∀ r ∈ Ioo (0 : ℝ) |x|, c.w.cum s r = c.w.cum s 0 := fun r hr => by
      unfold Word.cum; refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hp0 : ((c.w.atSide s).get i).1 = 0
      · rw [List.get_eq_getElem] at hp0; simp [hp0, hr.1.le]
      · have hray : ((c.w.atSide s).get i).1 ∈ s.ray := by
          cases s
          · show 0 < (-1 : ℝ) * c.w.xL i; linarith [lt_of_le_of_ne (hwok.1.2.1 i) hp0]
          · show 0 < (1 : ℝ) * c.w.xR i; linarith [lt_of_le_of_ne (hwok.1.2.2.2 i) (Ne.symm hp0)]
        have hgt : 0 < |((c.w.atSide s).get i).1| := abs_pos.2 hp0
        have hmem : |((c.w.atSide s).get i).1| ∈ abs '' (c.w.sites s ∩ s.ray) :=
          ⟨((c.w.atSide s).get i).1, ⟨⟨((c.w.atSide s).get i).2, List.get_mem _ i⟩, hray⟩, rfl⟩
        have hle_x : |x| ≤ |((c.w.atSide s).get i).1| := by
          have hfin : (abs '' (c.w.sites s ∩ s.ray)).Finite := ((N7_3Base.finite_sites _ _).inter_of_left _).image _
          have hx_abs : |x| = sInf (abs '' (c.w.sites s ∩ s.ray)) := by
            simp only [x, abs_mul, Side.abs_sign, one_mul]
            exact abs_of_nonneg (Real.sInf_nonneg fun _ ⟨_, _, h⟩ => h ▸ abs_nonneg _)
          rw [hx_abs]; exact csInf_le hfin.bddBelow hmem
        have hnot1 : ¬ |((c.w.atSide s).get i).1| ≤ r := not_le.2 (hr.2.trans_le hle_x)
        have hnot2 : ¬ |((c.w.atSide s).get i).1| ≤ 0 := not_le.2 hgt
        rw [List.get_eq_getElem] at hnot1 hnot2
        simp [hnot1, hnot2]
    have hval_const : ∀ t ∈ Ioo (0 : ℝ) 1, u.val |(value (d.run t)).re| = c.w.cum s 0 + 2 := fun t ht => by
      obtain ⟨v, hv0, hv1, hveq, hvsr⟩ := hd_open t ht
      have htx : (v : ℝ) * x = s.sign * ((v : ℝ) * |x|) := by (conv_lhs => rw [← hx_sign]); ring
      rw [hveq, htx]
      have hray := hs_ray (s.sign * ((v : ℝ) * |x|)) (by rw [← htx]; exact hvsr)
      refine wall_val_eq_along_ray hcont hs_ray hs_mono hs_cum (mul_pos hv0 hx_abs_pos).le
        (mul_lt_of_lt_one_left hx_abs_pos hv1)
        (by obtain ⟨y, _, hy⟩ := hray; rw [← hy]; exact OnePoint.coe_ne_infty (y : ℂ))
        (by
          obtain ⟨y, hyr, hy⟩ := hray
          have hv : (value (c.chart (realPt (s.sign * ((v : ℝ) * |x|))))).re = y := by rw [← hy]; simp [realPt, value, pt]
          rw [hv]; cases s
          · have hyn : y < 0 := by have : 0 < (-1 : ℝ) * y := hyr; linarith
            rw [abs_of_neg hyn]; simp [Side.sign]
          · have hyp : 0 < y := by simpa [Side.ray, Side.sign] using hyr
            rw [abs_of_pos hyp]; simp [Side.sign])
        (fun r hr => by
          have := hcum_below r ⟨(mul_pos hv0 hx_abs_pos).trans hr.1, hr.2⟩; linarith)
    have hB0_le : d.run 0 ∈ s.physicalRay → u.val |(value (d.run 0)).re| ≤ 0 := fun hray0 => by
      have h0eq : d.run 0 = c.chart (realPt (s.sign * 0)) := by change d.start = _; simp [hd_start, realPt]
      rw [h0eq]
      have heq := wall_val_eq_along_ray hcont hs_ray hs_mono hs_cum le_rfl hx_abs_pos
        (by rw [← h0eq]; obtain ⟨y, _, hy⟩ := hray0; rw [← hy]; exact OnePoint.coe_ne_infty (y : ℂ))
        (by
          obtain ⟨y, hyr, hy⟩ := hray0
          have hv : (value (c.chart (realPt (s.sign * 0)))).re = y := by rw [← h0eq, ← hy]; simp [realPt, value, pt]
          rw [hv]; cases s
          · have hyn : y < 0 := by have : 0 < (-1 : ℝ) * y := hyr; linarith
            rw [abs_of_neg hyn]; simp [Side.sign]
          · have hyp : 0 < y := by simpa [Side.ray, Side.sign] using hyr
            rw [abs_of_pos hyp]; simp [Side.sign])
        (fun r hr => by have h1 := hcum_below r hr; change c.w.cum s r = c.w.cum s 0 + 2 - 2; linarith)
      linarith
    have hd_disj_opp : Disjoint d.trace s.opp.physicalRay := Set.disjoint_left.2 fun z hz1 hz2 => by
      rw [hd_raw, N4_1.trace_ofRaw] at hz1
      obtain ⟨v, rfl⟩ := hz1
      rcases eq_or_lt_of_le v.2.1 with hv0 | hv0
      · have hveq : v = 0 := Subtype.ext hv0.symm; subst hveq
        have h0 : pLine 0 = c.past.finish := by rw [hfin_c]; simp [pLine, N17_2Chart.comp, N42_1RecordOperations.rawLine, realPt]
        exact Set.disjoint_left.1 hpc.disj_opp (h0 ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩) hz2
      · have hsr : (v : ℝ) * x ∈ s.ray := by show 0 < s.sign * ((v : ℝ) * x); rw [mul_left_comm]; exact mul_pos hv0 hx_ray
        obtain ⟨a, ha, hae⟩ := hs_ray _ hsr
        obtain ⟨b, hb, hbe⟩ := hz2
        have hEq : a = b := Complex.ofReal_injective (OnePoint.coe_injective (hae.trans hbe.symm))
        subst hEq; have : 0 < s.sign * a := ha; have : 0 < -s.sign * a := by simpa [Side.ray, Side.opp_sign] using hb
        linarith
    refine ⟨hwok', pieceSpec_join_connector hpc hd_simp (hfin_c.trans hd_start.symm) hdis_tr
        hd_in_cl hd_disj_opp (show c.w.cum s 0 + 2 ≤ 0 by linarith)
        (fun t ht => by obtain ⟨_, _, _, hveq, hvsr⟩ := hd_open t ht; exact ⟨hveq ▸ hs_ray _ hvsr, hval_const t ht⟩) hB0_le,
      by
        change (c.past.join d).finish = c.chart (atInfinity (fun z => z + (x : ℂ)) (pt 0))
        rw [N7_3Base.curve_finish_join (hfin_c.trans hd_start.symm), hd_fin]
        simp [atInfinity, realPt, pt],
      fun _ hmem => by
        rw [N7_3Pocket.trace_join (hfin_c.trans hd_start.symm)] at hmem
        rcases hmem with h1 | h2
        · exact hgeom.pole_not_mem hnd h1
        · rw [hd_raw, N4_1.trace_ofRaw] at h2
          obtain ⟨v, hv⟩ := h2
          exact hgeom.finite_on_cl hnd (((v : ℝ) * x : ℝ) : ℂ) (by simp) (by simpa [pLine, N17_2Chart.comp, N42_1RecordOperations.rawLine, realPt] using hv),
      fun _ z hzim => by
        have : (z + (x : ℂ)).im = z.im := by simp
        simpa [translate, atInfinity, pt] using hgeom.finite_on_cl hnd (z + (x : ℂ)) (this ▸ hzim),
      fun _ => ?_⟩
    · -- `chart_spec` for `c.chart ∘ translate x` with `y_*' = y_star - x`, `α' z = α (z + x)`!
      have hjoin_not_const : c.past.join d ≠ .const (pt 0) := fun hc => by
        have hps := pieceSpec_join_connector hpc hd_simp (hfin_c.trans hd_start.symm) hdis_tr
          hd_in_cl hd_disj_opp (show c.w.cum s 0 + 2 ≤ 0 by linarith)
          (fun t ht => by obtain ⟨_, _, _, hveq, hvsr⟩ := hd_open t ht; exact ⟨hveq ▸ hs_ray _ hvsr, hval_const t ht⟩) hB0_le
        rcases hpc.simple with h0 | hAsimp
        · have hB0 : d.start = pt 0 := (hfin_c.trans hd_start.symm).symm.trans (by simp [h0, Curve.finish, N7_3Base.curve_const_run])
          rw [h0, const_join_eq hB0] at hc
          exact zero_ne_one (hd_simp unitInterval.zero_mem unitInterval.one_mem (by simp [hc, N7_3Base.curve_const_run]))
        · obtain ⟨hJsimp, _⟩ := join_reparam hAsimp hd_simp (hfin_c.trans hd_start.symm) hdis_tr
          exact zero_ne_one (hJsimp unitInterval.zero_mem unitInterval.one_mem (by simp [hc, N7_3Base.curve_const_run]))
      have hcum_shift_eq : ∀ (d_side : Side) (r : ℝ), r ∈ d_side.ray → r + x ∈ d_side.ray →
          (c.w.atNewRoot k x).cum d_side |r| = c.w.cum d_side |r + x| := fun d_side r hr hrx => by
        -- Compare right-continuous step functions at `r'` just past `|r|` avoiding all finite marks/breaks!
        let S_bad : Set ℝ :=
          {0} ∪ (fun y => |y|) '' (c.w.atNewRoot k x).marks ∪
            (fun y => |y - x|) '' (c.w.breaks : Set ℝ) ∪
            (fun y => |y - x|) '' c.w.marks
        have hSfin : S_bad.Finite :=
          (((Set.finite_singleton 0).union ((N4_5J.marks_fin _).image _)).union
            ((Finset.finite_toSet _).image _)).union ((N4_5J.marks_fin _).image _)
        have habove : (S_bad ∩ Ioi |r|).Finite := hSfin.subset inter_subset_left
        let r1 : ℝ := if h : (S_bad ∩ Ioi |r|).Nonempty then (|r| + sInf (S_bad ∩ Ioi |r|)) / 2 else |r| + 1
        have hr1_gt : |r| < r1 := by
          dsimp only [r1]; split_ifs with hne
          · have hgt : |r| < sInf (S_bad ∩ Ioi |r|) := (habove.isClosed.csInf_mem hne habove.bddBelow).2
            linarith
          · linarith
        have hr1_not : r1 ∉ S_bad := by
          dsimp only [r1]; split_ifs with hne
          · intro hm
            have hgt : |r| < sInf (S_bad ∩ Ioi |r|) := (habove.isClosed.csInf_mem hne habove.bddBelow).2
            have hle : sInf (S_bad ∩ Ioi |r|) ≤ (|r| + sInf (S_bad ∩ Ioi |r|)) / 2 :=
              csInf_le habove.bddBelow ⟨hm, show |r| < (|r| + sInf (S_bad ∩ Ioi |r|)) / 2 by linarith⟩
            linarith
          · intro hm; exact hne ⟨|r| + 1, hm, show |r| < |r| + 1 by linarith⟩
        have hno_between : ∀ y ∈ S_bad, ¬ (|r| < y ∧ y ≤ r1) := fun y hy ⟨h1, h2⟩ => by
          dsimp only [r1] at h2; split_ifs at h2 with hne
          · have hgt : |r| < sInf (S_bad ∩ Ioi |r|) := (habove.isClosed.csInf_mem hne habove.bddBelow).2
            have hle : sInf (S_bad ∩ Ioi |r|) ≤ y := csInf_le habove.bddBelow ⟨hy, h1⟩
            linarith
          · exact hne ⟨y, hy, h1⟩
        have hrpos : 0 < |r| := abs_pos.2 fun h0 => by rw [h0] at hr; simp [Side.ray] at hr
        have hr1_pos : 0 < r1 := hrpos.trans hr1_gt
        have hr_eq : d_side.sign * |r| = r := by
          cases d_side
          · have hrn : r < 0 := by have : 0 < (-1 : ℝ) * r := hr; linarith
            rw [abs_of_neg hrn]; simp [Side.sign]
          · have hrp : 0 < r := by simpa [Side.ray, Side.sign] using hr
            rw [abs_of_pos hrp]; simp [Side.sign]
        let r' := d_side.sign * r1
        have hr'abs : |r'| = r1 := by rw [abs_mul, Side.abs_sign, one_mul, abs_of_pos hr1_pos]
        have hrx_pos : 0 < d_side.sign * (r' + x) := by
          have h1 : d_side.sign * (r' + x) = r1 + d_side.sign * x := by
            dsimp only [r']; rw [mul_add, ← mul_assoc, Side.sign_sq, one_mul]
          have h2 : d_side.sign * (r + x) = |r| + d_side.sign * x := by
            conv_lhs => rw [← hr_eq]
            rw [mul_add, ← mul_assoc, Side.sign_sq, one_mul]
          have h0 : 0 < d_side.sign * (r + x) := hrx
          linarith
        have hrx_abs : |r' + x| = |r + x| + (r1 - |r|) := by
          have h1 : |r' + x| = d_side.sign * (r' + x) := by
            cases d_side
            · have hn : r' + x < 0 := by have : 0 < (-1 : ℝ) * (r' + x) := hrx_pos; linarith
              rw [abs_of_neg hn]; simp [Side.sign]
            · have hp : 0 < r' + x := by simpa [Side.sign] using hrx_pos
              rw [abs_of_pos hp]; simp [Side.sign]
          have h2 : |r + x| = d_side.sign * (r + x) := by
            cases d_side
            · have hn : r + x < 0 := by have : 0 < (-1 : ℝ) * (r + x) := hrx; linarith
              rw [abs_of_neg hn]; simp [Side.sign]
            · have hp : 0 < r + x := by simpa [Side.ray, Side.sign] using hrx
              rw [abs_of_pos hp]; simp [Side.sign]
          rw [h1, h2]; dsimp only [r']; rw [mul_add, ← mul_assoc, Side.sign_sq, one_mul]
          have h3 : d_side.sign * (r + x) = |r| + d_side.sign * x := by
            conv_lhs => rw [← hr_eq]
            rw [mul_add, ← mul_assoc, Side.sign_sq, one_mul]
          linarith
        have hcum1 : (c.w.atNewRoot k x).cum d_side |r| = (c.w.atNewRoot k x).cum d_side r1 := by
          unfold Word.cum; refine Finset.sum_congr rfl fun i _ => ?_
          have hm : |(((c.w.atNewRoot k x).atSide d_side).get i).1| ∈ S_bad := by
            left; left; right
            refine ⟨(((c.w.atNewRoot k x).atSide d_side).get i).1, ?_, rfl⟩
            cases d_side; exact Or.inr (Or.inl ⟨i, rfl⟩); exact Or.inr (Or.inr ⟨i, rfl⟩)
          have hiff : |(((c.w.atNewRoot k x).atSide d_side).get i).1| ≤ |r| ↔
              |(((c.w.atNewRoot k x).atSide d_side).get i).1| ≤ r1 :=
            ⟨fun h => h.trans hr1_gt.le, fun h => by by_contra hgt; exact hno_between _ hm ⟨not_le.1 hgt, h⟩⟩
          rw [List.get_eq_getElem] at hiff
          simp [hiff]
        have hcum2 : c.w.cum d_side |r + x| = c.w.cum d_side |r' + x| := by
          unfold Word.cum; refine Finset.sum_congr rfl fun i _ => ?_
          have hiff : |((c.w.atSide d_side).get i).1| ≤ |r + x| ↔
              |((c.w.atSide d_side).get i).1| ≤ |r' + x| := by
            refine ⟨fun h => h.trans (by linarith), fun h => ?_⟩
            by_contra hgt; push_neg at hgt
            set m := ((c.w.atSide d_side).get i).1
            have hm_mem : m ∈ c.w.marks := by
              cases d_side; exact Or.inr (Or.inl ⟨i, rfl⟩); exact Or.inr (Or.inr ⟨i, rfl⟩)
            have hm_sgn : |m| = d_side.sign * m := by
              cases d_side
              · rw [abs_of_nonpos (show m ≤ 0 from hwok.1.2.1 i)]; simp [Side.sign]
              · rw [abs_of_nonneg (show 0 ≤ m from hwok.1.2.2.2 i)]; simp [Side.sign]
            have hmx_pos : |r| < d_side.sign * (m - x) := by
              have : d_side.sign * (r + x) = |r| + d_side.sign * x := by
                conv_lhs => rw [← hr_eq]
                rw [mul_add, ← mul_assoc, Side.sign_sq, one_mul]
              have h2 : |r + x| = d_side.sign * (r + x) := by
                cases d_side
                · have hn : r + x < 0 := by have : 0 < (-1 : ℝ) * (r + x) := hrx; linarith
                  rw [abs_of_neg hn]; simp [Side.sign]
                · have hp : 0 < r + x := by simpa [Side.ray, Side.sign] using hrx
                  rw [abs_of_pos hp]; simp [Side.sign]
              rw [mul_sub, ← hm_sgn]; linarith
            have hmx_abs : |m - x| = d_side.sign * (m - x) := by
              have hpos : 0 < d_side.sign * (m - x) := hrpos.trans hmx_pos
              cases d_side
              · have hn : m - x < 0 := by have : 0 < (-1 : ℝ) * (m - x) := hpos; linarith
                rw [abs_of_neg hn]; simp [Side.sign]
              · have hp : 0 < m - x := by simpa [Side.sign] using hpos
                rw [abs_of_pos hp]; simp [Side.sign]
            have hmx_le : |m - x| ≤ r1 := by
              rw [hmx_abs, mul_sub, ← hm_sgn]
              have h1 : |r' + x| = r1 + d_side.sign * x := by
                have h2 : |r' + x| = d_side.sign * (r' + x) := by
                  cases d_side
                  · have hn : r' + x < 0 := by have : 0 < (-1 : ℝ) * (r' + x) := hrx_pos; linarith
                    rw [abs_of_neg hn]; simp [Side.sign]
                  · have hp : 0 < r' + x := by simpa [Side.sign] using hrx_pos
                    rw [abs_of_pos hp]; simp [Side.sign]
                rw [h2]; dsimp only [r']; rw [mul_add, ← mul_assoc, Side.sign_sq, one_mul]
              linarith
            exact hno_between |m - x| (Or.inr ⟨m, hm_mem, rfl⟩) ⟨hmx_abs.symm ▸ hmx_pos, hmx_le⟩
          rw [List.get_eq_getElem] at hiff
          simp [hiff]
        rw [hcum1, hcum2]
        have hr'0 : r' ≠ 0 := fun h0 => hr1_not (Or.inl (Or.inl (Or.inl (show r1 = 0 by rw [← hr'abs, h0, abs_zero]))))
        have hr'B : r' + x ∉ (c.w.breaks : Set ℝ) := fun hm =>
          hr1_not (Or.inl (Or.inr ⟨r' + x, hm, by dsimp only; rw [add_sub_cancel_right, hr'abs]⟩))
        have hr'M1 : r' ∉ (c.w.atNewRoot k x).marks := fun hm =>
          hr1_not (Or.inl (Or.inl (Or.inr ⟨r', hm, hr'abs⟩)))
        have hr'M2 : r' + x ∉ c.w.marks := fun hm =>
          hr1_not (Or.inr ⟨r' + x, hm, by dsimp only; rw [add_sub_cancel_right, hr'abs]⟩)
        have hH : (c.w.atNewRoot k x).heights k r' = c.w.heights k (r' + x) :=
          heights_atNewRoot_eq hk c.w x r' hr'0 hr'B
        have hlam_ne : lam k ≠ 0 := (InteractingSLE.Sec4.sleLambda_pos hk.1).ne'
        rw [N7_3Pocket.heights_of_unmarked_cum hwok'.1 k hr'M1, N7_3Pocket.heights_of_unmarked_cum hwok.1 k hr'M2] at hH
        cases d_side
        · have h1 : r' < 0 := by dsimp only [r']; simp [Side.sign]; linarith
          have h2 : r' + x < 0 := by have : 0 < (-1 : ℝ) * (r' + x) := hrx_pos; linarith
          rw [if_pos h1, if_pos h2, hr'abs] at hH
          exact add_left_cancel (mul_left_cancel₀ (neg_ne_zero.2 hlam_ne) hH)
        · have h1 : 0 < r' := by dsimp only [r']; simp [Side.sign]; linarith
          have h2 : 0 < r' + x := by simpa [Side.sign] using hrx_pos
          rw [if_neg (not_lt.2 h1.le), if_neg (not_lt.2 h2.le), hr'abs] at hH
          exact add_left_cancel (mul_left_cancel₀ hlam_ne hH)
      refine ⟨y_star - x, fun z => α (z + (x : ℂ)), ⟨Or.inr hy'_opp, fun hc => (hjoin_not_const hc).elim⟩,
        hcont.comp (N5_2.continuous_translate _).continuousOn (fun _ hz => N5_2L.translate_closure (by simp) hz),
        fun _ hz => hmaps (N5_2L.translate_closure (by simp) hz),
        ?_, ?_, ?_, by change c.chart (OnePoint.map (fun z => z + (x : ℂ)) pole) = pole; exact hpole,
        by change c.chart (pt (((y_star - x : ℝ) : ℂ) + (x : ℂ))) = pt 0; rw [← Complex.ofReal_add, sub_add_cancel]; exact h0_eq,
        fun r hr => by
          have hsub : s.opp.sign * ((r + x) - y_star) > 0 := by
            have : (r + x) - y_star = r - (y_star - x) := by ring
            rwa [this]
          simpa [translate, atInfinity, pt, realPt, ← Complex.ofReal_add] using hopp_ray (r + x) hsub,
        fun r hr => by
          have hsub : s.opp.sign * ((r + x) - y_star) > 0 := by
            have : (r + x) - y_star = r - (y_star - x) := by ring
            rwa [this]
          have hr_opp : r ∈ s.opp.ray := by
            show 0 < s.opp.sign * r; rw [mul_sub] at hr; linarith [show 0 < s.opp.sign * (y_star - x) from hy'_opp]
          have hrx_opp : r + x ∈ s.opp.ray := by
            show 0 < s.opp.sign * (r + x); rw [mul_sub] at hsub
            have hy0 : 0 ≤ s.opp.sign * y_star := by rcases hy_star.1 with rfl | h; simp; exact h.le
            linarith
          rw [hcum_shift_eq s.opp r hr_opp hrx_opp]; exact hopp_cum (r + x) hsub,
        fun r hr => by
          have hrx : 0 < s.sign * (r + x) := by rw [mul_add]; exact add_pos hr hx_ray
          simpa [translate, atInfinity, pt, realPt, ← Complex.ofReal_add] using hs_ray (r + x) hrx,
        Set.disjoint_left.2 (fun z ⟨_, ⟨r, hrr, rfl⟩, hzr⟩ hz => by
          -- `c.chart (realPt (r + x))` lies strictly beyond `d.finish = c.chart (realPt x)` on `s.physicalRay`!
          rw [N7_3Pocket.trace_join (hfin_c.trans hd_start.symm)] at hz
          rcases hz with hz1 | hz2
          · have hrx : r + x ∈ s.ray := by show 0 < s.sign * (r + x); rw [mul_add]; exact add_pos hrr hx_ray
            exact Set.disjoint_left.1 hs_disj ⟨realPt (r + x), ⟨r + x, hrx, rfl⟩,
              by simpa [translate, atInfinity, pt, realPt, ← Complex.ofReal_add] using hzr⟩ hz1
          · rw [hd_raw, N4_1.trace_ofRaw] at hz2
            obtain ⟨u, htz⟩ := hz2
            -- `u * x` has `s.sign * (u * x) ≤ s.sign * x < s.sign * (r + x)`!
            have hrx : r + x ∈ s.ray := by show 0 < s.sign * (r + x); rw [mul_add]; exact add_pos hrr hx_ray
            rcases eq_or_lt_of_le u.2.1 with hu0 | hu0
            · have hueq : u = 0 := Subtype.ext hu0.symm; subst hueq
              have h0 : pLine 0 = c.past.finish := by
                rw [hfin_c]; simp [pLine, N17_2Chart.comp, N42_1RecordOperations.rawLine, realPt]
              exact Set.disjoint_left.1 hs_disj ⟨realPt (r + x), ⟨r + x, hrx, rfl⟩,
                by simpa [translate, atInfinity, pt, realPt, ← Complex.ofReal_add] using hzr⟩
                (by rw [← htz, h0]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
            · have hne_re : s.sign * (value (c.chart (realPt ((u : ℝ) * x)))).re ≠
                  s.sign * (value (c.chart (realPt (r + x)))).re := by
                have hr_pos : 0 < s.sign * r := hrr
                have h1' : (u : ℝ) * x = s.sign * ((u : ℝ) * |x|) := by (conv_lhs => rw [← hx_sign]); ring
                have h2' : r + x = s.sign * (s.sign * r + |x|) := by
                  rw [mul_add, ← mul_assoc, Side.sign_sq, one_mul, hx_sign]
                rw [h1', h2']
                exact (hs_mono (mul_pos hu0 hx_abs_pos) (add_pos hr_pos hx_abs_pos) (by nlinarith [u.2.2])).ne
              have heq_pt : c.chart (realPt ((u : ℝ) * x)) = c.chart (realPt (r + x)) := by
                have h1 : pLine u = c.chart (realPt ((u : ℝ) * x)) := rfl
                have h2 : (c.chart ∘ translate x) (realPt r) = c.chart (realPt (r + x)) := by
                  simp [translate, atInfinity, pt, realPt, ← Complex.ofReal_add]
                exact h1.symm.trans (htz.trans (hzr.symm.trans h2))
              exact hne_re (by rw [heq_pt])),
        fun t₁ h1 t₂ h2 h12 => by
          have h1' : s.sign * t₁ + x = s.sign * (t₁ + |x|) := by (conv_lhs => rw [← hx_sign]); ring
          have h2' : s.sign * t₂ + x = s.sign * (t₂ + |x|) := by (conv_lhs => rw [← hx_sign]); ring
          have hpt1 : (c.chart ∘ translate (x : ℂ)) (realPt (s.sign * t₁)) = c.chart (realPt (s.sign * (t₁ + |x|))) := by
            show c.chart (pt (((s.sign * t₁ : ℝ) : ℂ) + (x : ℂ))) = c.chart (pt (((s.sign * (t₁ + |x|) : ℝ) : ℂ)))
            rw [← Complex.ofReal_add, h1']
          have hpt2 : (c.chart ∘ translate (x : ℂ)) (realPt (s.sign * t₂)) = c.chart (realPt (s.sign * (t₂ + |x|))) := by
            show c.chart (pt (((s.sign * t₂ : ℝ) : ℂ) + (x : ℂ))) = c.chart (pt (((s.sign * (t₂ + |x|) : ℝ) : ℂ)))
            rw [← Complex.ofReal_add, h2']
          dsimp only; rw [hpt1, hpt2]
          exact hs_mono (add_pos h1 hx_abs_pos) (add_pos h2 hx_abs_pos) (show t₁ + |x| < t₂ + |x| by linarith),
        fun r hr hnot => by
          have hrx : r + x ∈ s.ray := by show 0 < s.sign * (r + x); rw [mul_add]; exact add_pos hr hx_ray
          have hnot' : |(value (c.chart (realPt (r + x)))).re| ∉ u.steps.map Prod.fst := by
            simpa [translate, atInfinity, pt, realPt, ← Complex.ofReal_add] using hnot
          rw [hcum_shift_eq s r hr hrx]
          simpa [translate, atInfinity, pt, realPt, ← Complex.ofReal_add] using hs_cum (r + x) hrx hnot',
        fun r hr1 hr2 => by
          -- Split `r + x` into `(0, x)` on `s.ray` (new connector `d`), `r + x = 0`, or `(0, y_star)` on `s.opp.ray` (old `c.past`)!
          have hpt_tr : (c.chart ∘ translate x) (realPt r) = c.chart (realPt (r + x)) := by
            simp [translate, atInfinity, pt, realPt, ← Complex.ofReal_add]
          have hheight_at : ∀ z : ℝ, z ≠ 0 → z ∉ (c.w.atNewRoot k x).marks → z + x ∉ (c.w.breaks : Set ℝ) →
              (c.w.atNewRoot k x).heights k z = c.w.heights k (z + x) := fun z hz0 _ hzB =>
            heights_atNewRoot_eq hk c.w x z hz0 hzB
          have hr_opp_pos : 0 < s.opp.sign * r := hr1
          have hr0 : r ≠ 0 := fun h0 => by rw [h0, mul_zero] at hr1; exact lt_irrefl 0 hr1
          have hrx_lt : s.opp.sign * (r + x) < s.opp.sign * y_star := by
            have hr2' : s.opp.sign * r < s.opp.sign * (y_star - x) := hr2
            have h1 : s.opp.sign * (y_star - x) = s.opp.sign * y_star - s.opp.sign * x := mul_sub _ _ _
            have h2 : s.opp.sign * (r + x) = s.opp.sign * r + s.opp.sign * x := mul_add _ _ _
            linarith
          rcases lt_trichotomy (s.opp.sign * (r + x)) 0 with hnew | hzero | hold
          · -- Subcase 1: `r + x ∈ s.ray` with `0 < s.sign * (r + x) < s.sign * x` (strictly inside new connector `d`!)
            have hrx_s : 0 < s.sign * (r + x) := by rw [Side.opp_sign, neg_mul] at hnew; linarith
            have ht_mem : (r + x) / x ∈ Ioo (0 : ℝ) 1 := by
              have h1 : (r + x) / x = (s.sign * (r + x)) / (s.sign * x) := by
                rw [mul_div_mul_left _ _ (by cases s <;> simp [Side.sign])]
              rw [h1]; refine ⟨div_pos hrx_s hx_ray, (div_lt_one hx_ray).2 ?_⟩
              have : s.sign * r < 0 := by rw [Side.opp_sign, neg_mul] at hr1; linarith
              rw [mul_add]; linarith
            obtain ⟨t₀, ht₀, hrun₀⟩ := exists_run_eq hpLine_inj
              (u := ⟨(r + x) / x, ⟨ht_mem.1.le, ht_mem.2.le⟩⟩) ht_mem
            have hd_at : d.run t₀ = (c.chart ∘ translate x) (realPt r) := by
              have hx0 : x ≠ 0 := fun h0 => by rw [h0] at hx_ray; simp [Side.ray] at hx_ray
              rw [hpt_tr, hd_raw, hrun₀]
              show c.chart (realPt ((r + x) / x * x)) = c.chart (realPt (r + x))
              rw [div_mul_cancel₀ _ hx0]
            have hmem_d : (c.chart ∘ translate x) (realPt r) ∈ d.trace :=
              ⟨t₀, ⟨ht₀.1.le, ht₀.2.le⟩, hd_at⟩
            have hnbhd_ray : ∀ᶠ y in 𝓝 r, (c.chart ∘ translate x) (realPt y) ∈ s.physicalRay := by
              have hopen : ∀ᶠ y in 𝓝 r, 0 < s.sign * (y + x) :=
                (continuous_const.mul (continuous_id.add continuous_const)).continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hrx_s)
              filter_upwards [hopen] with y hy
              simpa [translate, atInfinity, pt, realPt, ← Complex.ofReal_add] using hs_ray (y + x) hy
            refine ⟨by rw [N7_3Pocket.trace_join (hfin_c.trans hd_start.symm)]; exact Or.inr hmem_d,
              fun _ => hnbhd_ray.self_of_nhds,
              fun hrm _ _ => ?_, fun _ hnot => (hnot hnbhd_ray).elim⟩
            -- On `(0, x)`, `c.w` has NO sites (so `r + x ∉ c.w.breaks`) and `c.w.cum s |r + x| = c.w.cum s 0`,
            -- while `u.val |(value (c.chart (realPt (r + x)))).re| = c.w.cum s 0 + 2` by `hval_const`!
            have hnot_B : r + x ∉ (c.w.breaks : Set ℝ) := by
              intro hb
              have hrx0 : r + x ≠ 0 := fun h0 => by rw [h0, mul_zero] at hrx_s; exact lt_irrefl 0 hrx_s
              rcases Finset.mem_insert.1 hb with h0 | hmemL
              · exact hrx0 h0
              · obtain ⟨p, hp, hpx⟩ := List.mem_map.1 (List.mem_toFinset.1 hmemL)
                rcases List.mem_append.1 hp with hL | hR
                · obtain ⟨i, hi⟩ := List.mem_iff_get.1 hL
                  have hle : r + x ≤ 0 := hpx ▸ (congrArg Prod.fst hi) ▸ hwok.1.2.1 i
                  cases s
                  · have hsite : r + x ∈ c.w.sites .left ∩ Side.left.ray := ⟨⟨p.2, by rwa [← hpx]⟩, hrx_s⟩
                    have hle_inf : |x| ≤ |r + x| := by
                      have habs_x : |x| = sInf (abs '' (c.w.sites .left ∩ Side.left.ray)) := by
                        have hpos : 0 < sInf (abs '' (c.w.sites .left ∩ Side.left.ray)) := by
                          have : 0 < (-1 : ℝ) * x := hx_ray; dsimp only [x] at this; simp [Side.sign] at this; linarith
                        dsimp only [x]; rw [abs_mul, Side.abs_sign, one_mul, abs_of_pos hpos]
                      rw [habs_x]
                      exact csInf_le ((N7_3Base.finite_sites .left c.w).subset Set.inter_subset_left |>.image _).bddBelow ⟨r + x, hsite, rfl⟩
                    have h1 : |x| = -x := abs_of_neg (by have : 0 < (-1 : ℝ) * x := hx_ray; linarith)
                    have h2 : |r + x| = -(r + x) := abs_of_neg (by have : 0 < (-1 : ℝ) * (r + x) := hrx_s; linarith)
                    have h3 : 0 < r := by simpa [Side.opp, Side.sign] using hr1
                    linarith
                  · have hpos : 0 < r + x := by have : 0 < (1 : ℝ) * (r + x) := hrx_s; linarith
                    linarith
                · obtain ⟨j, hj⟩ := List.mem_iff_get.1 hR
                  have hge : 0 ≤ r + x := hpx ▸ (congrArg Prod.fst hj) ▸ hwok.1.2.2.2 j
                  cases s
                  · have hneg : r + x < 0 := by have : 0 < (-1 : ℝ) * (r + x) := hrx_s; linarith
                    linarith
                  · have hsite : r + x ∈ c.w.sites .right ∩ Side.right.ray := ⟨⟨p.2, by rwa [← hpx]⟩, hrx_s⟩
                    have hle_inf : |x| ≤ |r + x| := by
                      have habs_x : |x| = sInf (abs '' (c.w.sites .right ∩ Side.right.ray)) := by
                        have hpos : 0 < sInf (abs '' (c.w.sites .right ∩ Side.right.ray)) := by
                          have : 0 < (1 : ℝ) * x := hx_ray; dsimp only [x] at this; simp [Side.sign] at this; linarith
                        dsimp only [x]; rw [abs_mul, Side.abs_sign, one_mul, abs_of_pos hpos]
                      rw [habs_x]
                      exact csInf_le ((N7_3Base.finite_sites .right c.w).subset Set.inter_subset_left |>.image _).bddBelow ⟨r + x, hsite, rfl⟩
                    have h1 : |x| = x := abs_of_pos (by have : 0 < (1 : ℝ) * x := hx_ray; linarith)
                    have h2 : |r + x| = r + x := abs_of_pos (by have : 0 < (1 : ℝ) * (r + x) := hrx_s; linarith)
                    have h3 : r < 0 := by have : 0 < (-1 : ℝ) * r := hr1; linarith
                    linarith
            have hnot_M : r + x ∉ c.w.marks := fun hm => hnot_B (by
              rcases hm with h0 | (⟨i, hi⟩ | ⟨j, hj⟩)
              · rw [h0]; exact Finset.mem_insert_self 0 _
              · exact Finset.mem_insert_of_mem (List.mem_toFinset.2 (List.mem_map.2
                  ⟨c.w.left.get i, List.mem_append_left _ (List.get_mem _ _), hi⟩))
              · exact Finset.mem_insert_of_mem (List.mem_toFinset.2 (List.mem_map.2
                  ⟨c.w.right.get j, List.mem_append_right _ (List.get_mem _ _), hj⟩)))
            rw [hheight_at r hr0 hrm hnot_B, N7_3Pocket.heights_of_unmarked_cum hwok.1 k hnot_M]
            have hvc := hval_const t₀ ht₀
            rw [hd_at] at hvc
            have hcum_r : c.w.cum s |r + x| = c.w.cum s 0 := by
              have hlt_x : |r + x| < |x| := by
                have h1 : |x| = s.sign * x := by
                  cases s
                  · rw [abs_of_neg (by have : 0 < (-1 : ℝ) * x := hx_ray; linarith)]; simp [Side.sign]
                  · rw [abs_of_pos (by have : 0 < (1 : ℝ) * x := hx_ray; linarith)]; simp [Side.sign]
                have h2 : |r + x| = s.sign * (r + x) := by
                  cases s
                  · rw [abs_of_neg (by have : 0 < (-1 : ℝ) * (r + x) := hrx_s; linarith)]; simp [Side.sign]
                  · rw [abs_of_pos (by have : 0 < (1 : ℝ) * (r + x) := hrx_s; linarith)]; simp [Side.sign]
                have h3 : s.sign * r < 0 := by rw [Side.opp_sign, neg_mul] at hr1; linarith
                rw [h1, h2, mul_add]; linarith
              have habs_x : |x| = sInf (abs '' (c.w.sites s ∩ s.ray)) := by
                have hpos : 0 < sInf (abs '' (c.w.sites s ∩ s.ray)) := by
                  have : 0 < s.sign * x := hx_ray; dsimp only [x] at this; rw [← mul_assoc, Side.sign_sq, one_mul] at this; exact this
                dsimp only [x]; rw [abs_mul, Side.abs_sign, one_mul, abs_of_pos hpos]
              refine cum_eq_zero_of_lt_site hwok.1 s (abs_nonneg _) fun m hm => hlt_x.trans_le ?_
              rw [habs_x]
              exact csInf_le ((N7_3Base.finite_sites s c.w).subset Set.inter_subset_left |>.image _).bddBelow ⟨m, hm, rfl⟩
            cases s
            · have hneg : r + x < 0 := by have : 0 < (-1 : ℝ) * (r + x) := hrx_s; linarith
              rw [if_pos hneg, hcum_r, hvc]; simp only [Side.sign]; ring
            · have hpos : 0 < r + x := by have : 0 < (1 : ℝ) * (r + x) := hrx_s; linarith
              rw [if_neg (not_lt.2 hpos.le), hcum_r, hvc]; simp only [Side.sign]; ring
          · -- Subcase 2: `r + x = 0` (`r = -x`): `(c.chart ∘ translate x) (realPt r) = c.chart (pt 0) = c.past.finish ∈ c.past.trace`!
            have hrx0 : r + x = 0 := by cases s <;> simp only [Side.opp, Side.sign] at hzero <;> linarith
            have hmem_tr : (c.chart ∘ translate x) (realPt r) ∈ (c.past.join d).trace := by
              rw [hpt_tr, hrx0, N7_3Pocket.trace_join (hfin_c.trans hd_start.symm)]
              exact Or.inl (hfin_c ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
            have h0_cont_ray : (∀ᶠ z in 𝓝[≠] r, (c.chart ∘ translate x) (realPt z) ∈ s.physicalRay) →
                (c.chart ∘ translate x) (realPt r) ∈ s.physicalRay := fun _ => by
              rw [hpt_tr, hrx0, show realPt 0 = pt 0 from rfl]
              have hys_pos : 0 < s.opp.sign * y_star := by rwa [hzero] at hrx_lt
              have hne_p : c.chart (pt 0) ≠ pole := hgeom.finite_on_cl hnd 0 (by simp)
              have hne_0 : c.chart (pt 0) ≠ pt 0 := fun h0 => by
                rcases hpc.simple with hconst | hsimp
                · have := hy_star.2 hconst; rw [this, mul_zero] at hys_pos; exact lt_irrefl 0 hys_pos
                · exact zero_ne_one (hsimp unitInterval.zero_mem unitInterval.one_mem (hpc.start_eq.trans (hfin_c.trans h0).symm))
              exact origin_mem_physicalRay hcont hs_ray hne_p hne_0
            refine ⟨hmem_tr, h0_cont_ray, fun hrm horig _ => ?_, fun hrm hnot => ?_⟩
            · -- Since `r ∉ marks`, `(c.w.atNewRoot k x).heights k` is locally constant around `r`;
              -- evaluate at `r' = r + s.sign * ε` (inside `(0, x)`!) using `hval_const` + right-continuity of `u.val`!
              have hloc_c : ∀ᶠ y in 𝓝 r, (c.w.atNewRoot k x).heights k y = (c.w.atNewRoot k x).heights k r := by
                exact heights_eventually_eq _ k hrm
              obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hloc_c
              let ε := min (δ / 2) (|x| / 2)
              have hε : 0 < ε := lt_min (by positivity) (by positivity)
              let y := r + s.sign * ε
              have hyx : y + x = s.sign * ε := by dsimp only [y]; rw [add_right_comm, hrx0, zero_add]
              have hy_in : dist y r < δ := by
                rw [Real.dist_eq]; dsimp only [y]; rw [add_sub_cancel_left, abs_mul, Side.abs_sign, one_mul, abs_of_pos hε]
                exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
              have hy_opp : 0 < s.opp.sign * y := by
                have : s.opp.sign * r = |x| := by
                  have hrx0' : r = -x := by linarith
                  rw [hrx0', mul_neg, Side.opp_sign, neg_mul, neg_neg]
                  cases s
                  · rw [abs_of_neg (by have : 0 < (-1 : ℝ) * x := hx_ray; linarith)]; simp [Side.sign]
                  · rw [abs_of_pos (by have : 0 < (1 : ℝ) * x := hx_ray; linarith)]; simp [Side.sign]
                have : s.opp.sign * y = |x| - ε := by
                  dsimp only [y]; rw [mul_add, this, ← mul_assoc, Side.opp_sign, neg_mul, Side.sign_sq]; ring
                linarith [min_le_right (δ / 2) (|x| / 2)]
              have hy_not_B : y + x ∉ (c.w.breaks : Set ℝ) := by
                rw [hyx]; intro hb
                have hε0 : s.sign * ε ≠ 0 := by cases s <;> simp [Side.sign] <;> linarith
                rcases Finset.mem_insert.1 hb with h0 | hmemL
                · exact hε0 h0
                · obtain ⟨p, hp, hpx⟩ := List.mem_map.1 (List.mem_toFinset.1 hmemL)
                  have hsr : s.sign * ε ∈ s.ray := by show 0 < s.sign * (s.sign * ε); rw [← mul_assoc, Side.sign_sq, one_mul]; exact hε
                  have habs_x : |x| = sInf (abs '' (c.w.sites s ∩ s.ray)) := by
                    have hpos : 0 < sInf (abs '' (c.w.sites s ∩ s.ray)) := by
                      have : 0 < s.sign * x := hx_ray; dsimp only [x] at this; rw [← mul_assoc, Side.sign_sq, one_mul] at this; exact this
                    dsimp only [x]; rw [abs_mul, Side.abs_sign, one_mul, abs_of_pos hpos]
                  have hsite : s.sign * ε ∈ c.w.sites s ∩ s.ray := by
                    refine ⟨?_, hsr⟩
                    rcases List.mem_append.1 hp with hL | hR
                    · obtain ⟨i, hi⟩ := List.mem_iff_get.1 hL
                      have hle : s.sign * ε ≤ 0 := hpx ▸ (congrArg Prod.fst hi) ▸ hwok.1.2.1 i
                      cases s; exact ⟨p.2, by rwa [← hpx]⟩; simp [Side.sign] at hle; linarith
                    · obtain ⟨j, hj⟩ := List.mem_iff_get.1 hR
                      have hge : 0 ≤ s.sign * ε := hpx ▸ (congrArg Prod.fst hj) ▸ hwok.1.2.2.2 j
                      cases s; simp [Side.sign] at hge; linarith; exact ⟨p.2, by rwa [← hpx]⟩
                  have hle_inf : |x| ≤ |s.sign * ε| := by
                    rw [habs_x]; exact csInf_le ((N7_3Base.finite_sites s c.w).subset Set.inter_subset_left |>.image _).bddBelow ⟨_, hsite, rfl⟩
                  have habs_e : |s.sign * ε| = ε := by rw [abs_mul, Side.abs_sign, one_mul, abs_of_pos hε]
                  rw [habs_e] at hle_inf
                  linarith [min_le_right (δ / 2) (|x| / 2)]
              have hy_not_M : y + x ∉ c.w.marks := fun hm => hy_not_B (by
                rcases hm with h0 | (⟨i, hi⟩ | ⟨j, hj⟩)
                · rw [h0]; exact Finset.mem_insert_self 0 _
                · exact Finset.mem_insert_of_mem (List.mem_toFinset.2 (List.mem_map.2
                    ⟨c.w.left.get i, List.mem_append_left _ (List.get_mem _ _), hi⟩))
                · exact Finset.mem_insert_of_mem (List.mem_toFinset.2 (List.mem_map.2
                    ⟨c.w.right.get j, List.mem_append_right _ (List.get_mem _ _), hj⟩)))
              have hy0 : y ≠ 0 := fun h0 => by rw [h0, mul_zero] at hy_opp; exact lt_irrefl 0 hy_opp
              have hy_h := hball hy_in
              rw [← hy_h, heights_atNewRoot_eq hk c.w x y hy0 hy_not_B,
                N7_3Pocket.heights_of_unmarked_cum hwok.1 k hy_not_M]
              have hray0 : c.chart (pt 0) ∈ s.physicalRay := by
                have h : (c.chart ∘ translate (x : ℂ)) (realPt r) ∈ s.physicalRay := horig.self_of_nhds
                rw [hpt_tr, hrx0] at h; exact h
              have hval0 : u.val |(value (c.chart (pt 0))).re| = c.w.cum s 0 + 2 := by
                have h0eq : c.chart (pt 0) = c.chart (realPt (s.sign * 0)) := by simp [realPt]
                rw [h0eq]
                refine wall_val_eq_along_ray hcont hs_ray hs_mono hs_cum le_rfl hx_abs_pos
                  (by rw [← h0eq]; obtain ⟨a0, _, ha0⟩ := hray0; rw [← ha0]; exact OnePoint.coe_ne_infty (a0 : ℂ))
                  (by
                    obtain ⟨a0, ha0r, ha0⟩ := hray0
                    have hv : (value (c.chart (realPt (s.sign * 0)))).re = a0 := by rw [← h0eq, ← ha0]; simp [realPt, value, pt]
                    rw [hv]; cases s
                    · rw [abs_of_neg (by have : 0 < (-1 : ℝ) * a0 := ha0r; linarith)]; simp [Side.sign]
                    · rw [abs_of_pos (by simpa [Side.ray, Side.sign] using ha0r)]; simp [Side.sign])
                  (fun t ht => by
                    have habs_x : |x| = sInf (abs '' (c.w.sites s ∩ s.ray)) := by
                      have hpos : 0 < sInf (abs '' (c.w.sites s ∩ s.ray)) := by
                        have : 0 < s.sign * x := hx_ray; dsimp only [x] at this; rw [← mul_assoc, Side.sign_sq, one_mul] at this; exact this
                      dsimp only [x]; rw [abs_mul, Side.abs_sign, one_mul, abs_of_pos hpos]
                    have : c.w.cum s t = c.w.cum s 0 := by
                      refine cum_eq_zero_of_lt_site hwok.1 s ht.1.le fun m hm => ht.2.trans_le ?_
                      rw [habs_x]
                      exact csInf_le ((N7_3Base.finite_sites s c.w).subset Set.inter_subset_left |>.image _).bddBelow ⟨m, hm, rfl⟩
                    linarith)
              have hcum_y : c.w.cum s |y + x| = c.w.cum s 0 := by
                rw [hyx, abs_mul, Side.abs_sign, one_mul, abs_of_pos hε]
                have habs_x : |x| = sInf (abs '' (c.w.sites s ∩ s.ray)) := by
                  have hpos : 0 < sInf (abs '' (c.w.sites s ∩ s.ray)) := by
                    have : 0 < s.sign * x := hx_ray; dsimp only [x] at this; rw [← mul_assoc, Side.sign_sq, one_mul] at this; exact this
                  dsimp only [x]; rw [abs_mul, Side.abs_sign, one_mul, abs_of_pos hpos]
                refine cum_eq_zero_of_lt_site hwok.1 s hε.le fun m hm =>
                  (show ε < |x| by linarith [min_le_right (δ / 2) (|x| / 2), abs_pos.2 (show x ≠ 0 from fun h0 => by rw [h0] at hx_ray; simp [Side.ray] at hx_ray)]).trans_le ?_
                rw [habs_x]
                exact csInf_le ((N7_3Base.finite_sites s c.w).subset Set.inter_subset_left |>.image _).bddBelow ⟨m, hm, rfl⟩
              have hce : (c.chart ∘ translate (x : ℂ)) (realPt r) = c.chart (pt 0) := by rw [hpt_tr, hrx0]; rfl
              show _ = s.sign * lam k * (-1 + u.val |(value ((c.chart ∘ translate (x : ℂ)) (realPt r))).re|)
              rw [hce, hval0]
              cases s
              · have hyn : y + x < 0 := by rw [hyx]; simp [Side.sign]; linarith
                rw [if_pos hyn, hcum_y]; simp only [Side.sign]; ring
              · have hyp : 0 < y + x := by rw [hyx]; simp [Side.sign]; linarith
                rw [if_neg (not_lt.2 hyp.le), hcum_y]; simp only [Side.sign]; ring
            · -- `r = -x ∉ (c.w.atNewRoot k x).marks` and `¬ ∀ᶠ y in 𝓝 r, (c.chart ∘ translate x) (realPt y) ∈ s.physicalRay`!
              -- Since `r ∉ marks`, `c.w.heights k` has NO jump at `0` (`c.w.heights k 0⁻ = c.w.heights k 0⁺`)!
              -- Wait: on `0⁺` (side `s`), `c.w.heights k = s.sign * lam k * (1 + c.w.cum s 0) ≤ -s.sign * lam k`,
              -- while on `0⁻` (side `s.opp`), `c.w.heights k = s.opp.sign * lam k * (1 + c.w.cum s.opp 0) = -s.sign * lam k * (1 + c.w.cum s.opp 0)`.
              -- Since `r ∉ marks`, `(c.w.atNewRoot k x).heights` is locally constant around `r`; we evaluate at a point `y`
              -- slightly on the `s.opp`-side of `r` (`0 < s.opp.sign * (y + x) < s.opp.sign * y_star`) where `c.chart (realPt (y + x)) ∉ s.physicalRay`!
              have hloc_c : ∀ᶠ y in 𝓝 r, (c.w.atNewRoot k x).heights k y = (c.w.atNewRoot k x).heights k r := by
                exact heights_eventually_eq _ k hrm
              have hval_r : (c.w.atNewRoot k x).heights k r = -s.sign * lam k := by
                -- Since `hnot` holds, for arbitrarily small `ε > 0` there is `y` near `r` with `c.chart (realPt (y + x)) ∉ s.physicalRay`.
                -- Such `y` MUST have `s.opp.sign * (y + x) ≥ 0` (since `y + x ∈ s.ray` maps into `s.physicalRay` by `hs_ray`!).
                -- If `y + x = 0`, pick `y'` slightly further on `s.opp`: wait — since `r ∉ marks`, `c.w.heights k` has the SAME value
                -- on `0⁺` (where `= s.sign * lam k * (1 + c.w.cum s 0)`) and `0⁻` (where `= -s.sign * lam k * (1 + c.w.cum s.opp 0)`).
                -- In fact, `y` near `r` with `0 < s.opp.sign * (y + x) < s.opp.sign * y_star` exists (as `0 = s.opp.sign * (r + x) < s.opp.sign * y_star`!):
                -- if EVERY such `y` had `c.chart (realPt (y + x)) ∈ s.physicalRay` AND `c.chart (pt 0) ∈ s.physicalRay`, then `∀ᶠ y in 𝓝 r, ...`, contradicting `hnot`!
                -- Wait: what if `c.chart (pt 0) ∉ s.physicalRay` while `c.chart (realPt z) ∈ s.physicalRay` for all `z ≠ 0` near `0`?
                -- Even simpler: `y = r + s.opp.sign * ε` satisfies `0 < s.opp.sign * (y + x) < s.opp.sign * y_star`!
                -- If `c.chart (realPt z) ∈ s.physicalRay` for ALL `z` with `0 < s.opp.sign * z < δ`, then by continuity of `c.chart` at `pt 0`,
                -- `c.chart (pt 0)` lies in `closure s.physicalRay`, and since `c.chart (pt 0) = c.past.finish ∉ s.opp.physicalRay` and `≠ pole` and `≠ pt 0`
                -- (because `y_star ≠ 0` → `c.past.Simple` → `c.past.finish ≠ pt 0`), `c.chart (pt 0) ∈ s.physicalRay` TOO, contradicting `hnot`!
                have hys_pos : 0 < s.opp.sign * y_star := by rwa [hzero] at hrx_lt
                obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.1 hloc_c
                have hfin_all : ((c.w.atNewRoot k x).marks ∪ ((fun z => z - x) '' (c.w.breaks : Set ℝ)) ∪
                    ((fun z => z - x) '' c.w.marks)).Finite :=
                  ((N4_5J.marks_fin _).union ((Finset.finite_toSet _).image _)).union ((N4_5J.marks_fin _).image _)
                have hex_z : ∃ z : ℝ, 0 < s.opp.sign * z ∧ s.opp.sign * z < min δ₁ (s.opp.sign * y_star) ∧
                    c.chart (realPt z) ∉ s.physicalRay := by
                  by_contra hall; push_neg at hall
                  -- Every `z` with `0 < s.opp.sign * z < min δ₁ (s.opp.sign * y_star)` has `c.chart (realPt z) ∈ s.physicalRay`,
                  -- AND every `z ∈ s.ray` has `c.chart (realPt z) ∈ s.physicalRay`!
                  -- By continuity of `c.chart` at `pt 0`, `c.chart (pt 0) ∈ closure s.physicalRay = s.physicalRay ∪ {pt 0, pole}`!
                  have h0_in_ray : c.chart (pt 0) ∈ s.physicalRay := by
                    have hne_p : c.chart (pt 0) ≠ pole := hgeom.finite_on_cl hnd 0 (by simp)
                    have hne_0 : c.chart (pt 0) ≠ pt 0 := fun h0 => by
                      rcases hpc.simple with hconst | hsimp
                      · have := hy_star.2 hconst; rw [this, mul_zero] at hys_pos; exact lt_irrefl 0 hys_pos
                      · exact zero_ne_one (hsimp unitInterval.zero_mem unitInterval.one_mem (hpc.start_eq.trans (hfin_c.trans h0).symm))
                    exact origin_mem_physicalRay hcont hs_ray hne_p hne_0
                  apply hnot
                  filter_upwards [Metric.ball_mem_nhds r (lt_min hδ₁ hys_pos)] with y hy
                  have hpt_y : (c.chart ∘ translate (x : ℂ)) (realPt y) = c.chart (realPt (y + x)) := by
                    simp [translate, atInfinity, pt, realPt, ← Complex.ofReal_add]
                  rw [hpt_y]
                  have hyx_abs : |y + x| < min δ₁ (s.opp.sign * y_star) := by
                    have h1 := Metric.mem_ball.1 hy; rw [Real.dist_eq, show y - r = y + x by linarith] at h1; exact h1
                  rcases lt_trichotomy (s.opp.sign * (y + x)) 0 with h1 | h2 | h3
                  · exact hs_ray (y + x) (by rw [Side.opp_sign, neg_mul] at h1; linarith)
                  · have hyx0 : y + x = 0 := by cases s <;> simp only [Side.opp, Side.sign] at h2 <;> linarith
                    rw [hyx0]; exact h0_in_ray
                  · refine hall (y + x) h3 ?_
                    have : s.opp.sign * (y + x) = |y + x| := by
                      cases s
                      · rw [abs_of_pos (by simpa [Side.opp, Side.sign] using h3)]; simp [Side.opp, Side.sign]
                      · rw [abs_of_neg (by have : 0 < (-1 : ℝ) * (y + x) := h3; linarith)]; simp [Side.opp, Side.sign]
                    rwa [this]
                obtain ⟨z₀, hz₀_pos, hz₀_lt, hz₀_not⟩ := hex_z
                -- Since `c.chart` is continuous and `s.physicalRay` is closed in `Sph \ {pt 0, pole}`,
                -- Wait: `{z | c.chart (realPt z) ∉ s.physicalRay}` is NOT necessarily open, so just apply `hside_past` at `z₀`!
                -- Wait: if `z₀ ∈ c.w.marks`, since `hnot` applies at `r`, can `z₀` be picked avoiding `c.w.marks`?
                -- Even simpler: `z₀` is NOT in `∀ᶠ w in 𝓝 z₀, c.chart (realPt w) ∈ s.physicalRay` (since `c.chart (realPt z₀) ∉ s.physicalRay`)!
                -- Pick `z₁` close to `z₀` (or if `z₀ ∉ c.w.marks`, use `z₀` directly!):
                -- Wait: `c.chart (realPt z)` is in `c.past.trace` for all `0 < s.opp.sign * z < s.opp.sign * y_star`,
                -- and `s.opp.sign * z₀ < min δ₁ (s.opp.sign * y_star)`.
                -- Since `¬ ∀ᶠ w in 𝓝 z₀, c.chart (realPt w) ∈ s.physicalRay` and `c.w.marks` is finite,
                -- EITHER `z₀ ∉ c.w.marks` (apply `hside_past z₀`) OR `z₀ ∈ c.w.marks`: wait, `δ₁` can be shrunk below all marks `> 0` on `s.opp.ray`!
                let δ₂ := min δ₁ (min (s.opp.sign * y_star)
                  (if h : ((fun m => s.opp.sign * m) '' (c.w.marks ∪ (c.w.breaks : Set ℝ)) ∩ Ioi 0).Nonempty
                   then sInf ((fun m => s.opp.sign * m) '' (c.w.marks ∪ (c.w.breaks : Set ℝ)) ∩ Ioi 0) else 1))
                have hδ₂ : 0 < δ₂ := lt_min hδ₁ (lt_min hys_pos (by
                  split_ifs with hne
                  · have hF : ((fun m => s.opp.sign * m) '' (c.w.marks ∪ (c.w.breaks : Set ℝ)) ∩ Ioi 0).Finite :=
                      (((N4_5J.marks_fin c.w).union (Finset.finite_toSet c.w.breaks)).image _).subset inter_subset_left
                    exact (hF.isClosed.csInf_mem hne hF.bddBelow).2
                  · exact zero_lt_one))
                -- Repeat `hex_z` with `δ₂` so `z₀ ∉ c.w.marks` and `z₀ ∉ c.w.breaks` automatically!
                have hex_z₂ : ∃ z : ℝ, 0 < s.opp.sign * z ∧ s.opp.sign * z < δ₂ ∧ c.chart (realPt z) ∉ s.physicalRay := by
                  by_contra hall; push_neg at hall
                  have h0_in_ray : c.chart (pt 0) ∈ s.physicalRay := by
                    have hne_p : c.chart (pt 0) ≠ pole := hgeom.finite_on_cl hnd 0 (by simp)
                    have hne_0 : c.chart (pt 0) ≠ pt 0 := fun h0 => by
                      rcases hpc.simple with hconst | hsimp
                      · have := hy_star.2 hconst; rw [this, mul_zero] at hys_pos; exact lt_irrefl 0 hys_pos
                      · exact zero_ne_one (hsimp unitInterval.zero_mem unitInterval.one_mem (hpc.start_eq.trans (hfin_c.trans h0).symm))
                    exact origin_mem_physicalRay hcont hs_ray hne_p hne_0
                  apply hnot
                  filter_upwards [Metric.ball_mem_nhds r hδ₂] with y hy
                  have hpt_y : (c.chart ∘ translate (x : ℂ)) (realPt y) = c.chart (realPt (y + x)) := by
                    simp [translate, atInfinity, pt, realPt, ← Complex.ofReal_add]
                  rw [hpt_y]
                  have hyx_abs : |y + x| < δ₂ := by
                    have h1 := Metric.mem_ball.1 hy; rw [Real.dist_eq, show y - r = y + x by linarith] at h1; exact h1
                  rcases lt_trichotomy (s.opp.sign * (y + x)) 0 with h1 | h2 | h3
                  · exact hs_ray (y + x) (by rw [Side.opp_sign, neg_mul] at h1; linarith)
                  · have hyx0 : y + x = 0 := by cases s <;> simp only [Side.opp, Side.sign] at h2 <;> linarith
                    rw [hyx0]; exact h0_in_ray
                  · refine hall (y + x) h3 ?_
                    have : s.opp.sign * (y + x) = |y + x| := by
                      cases s
                      · rw [abs_of_pos (by simpa [Side.opp, Side.sign] using h3)]; simp [Side.opp, Side.sign]
                      · rw [abs_of_neg (by have : 0 < (-1 : ℝ) * (y + x) := h3; linarith)]; simp [Side.opp, Side.sign]
                    rwa [this]
                obtain ⟨z₂, hz₂_pos, hz₂_lt, hz₂_not⟩ := hex_z₂
                have hz₂_notM : z₂ ∉ c.w.marks ∧ z₂ ∉ (c.w.breaks : Set ℝ) := by
                  have hnotU : z₂ ∉ c.w.marks ∪ (c.w.breaks : Set ℝ) := fun hm => by
                    have hmem : s.opp.sign * z₂ ∈ (fun m => s.opp.sign * m) '' (c.w.marks ∪ (c.w.breaks : Set ℝ)) ∩ Ioi 0 :=
                      ⟨⟨z₂, hm, rfl⟩, hz₂_pos⟩
                    have hle : δ₂ ≤ s.opp.sign * z₂ := (min_le_right _ _).trans ((min_le_right _ _).trans (by
                      rw [dif_pos ⟨_, hmem⟩]
                      exact csInf_le ((((N4_5J.marks_fin c.w).union (Finset.finite_toSet _)).image _ |>.subset inter_subset_left).bddBelow) hmem))
                    linarith
                  exact ⟨fun h => hnotU (Or.inl h), fun h => hnotU (Or.inr h)⟩
                have hz₂_lt_y : s.opp.sign * z₂ < s.opp.sign * y_star :=
                  hz₂_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
                have hact := (hside_past z₂ hz₂_pos hz₂_lt_y).2.2.2 hz₂_notM.1 (fun hev => hz₂_not hev.self_of_nhds)
                have hcz := hact.self_of_nhds hz₂_notM.1 hz₂_not
                have hy2_in : dist (z₂ - x) r < δ₁ := by
                  rw [Real.dist_eq, show (z₂ - x) - r = z₂ by linarith]
                  have : |z₂| = s.opp.sign * z₂ := by
                    cases s
                    · rw [abs_of_pos (by simpa [Side.opp, Side.sign] using hz₂_pos)]; simp [Side.opp, Side.sign]
                    · rw [abs_of_neg (by have : 0 < (-1 : ℝ) * z₂ := hz₂_pos; linarith)]; simp [Side.opp, Side.sign]
                  rw [this]; exact hz₂_lt.trans_le (min_le_left _ _)
                have hy2_0 : z₂ - x ≠ 0 := by
                  have h1 : s.opp.sign * (z₂ - x) = s.opp.sign * z₂ + s.sign * x := by
                    rw [mul_sub, Side.opp_sign, neg_mul]; ring
                  intro h0; rw [h0, mul_zero] at h1; linarith [show 0 < s.sign * x from hx_ray]
                rw [← hball₁ hy2_in]
                rw [heights_atNewRoot_eq hk c.w x (z₂ - x) hy2_0 (by rw [sub_add_cancel]; exact hz₂_notM.2),
                  sub_add_cancel, hcz]
              filter_upwards [hloc_c] with y hy _ _
              exact hy.trans hval_r
          · -- Subcase 3: `0 < s.opp.sign * (r + x) < s.opp.sign * y_star` (strictly inside old `c.past`!)
            obtain ⟨hmem_old, hpunc_old, horig_old, hact_old⟩ := hside_past (r + x) hold hrx_lt
            have hmem_tr : (c.chart ∘ translate x) (realPt r) ∈ (c.past.join d).trace := by
              rw [hpt_tr, N7_3Pocket.trace_join (hfin_c.trans hd_start.symm)]; exact Or.inl hmem_old
            have hshift_orig : (∀ᶠ y in 𝓝 r, (c.chart ∘ translate x) (realPt y) ∈ s.physicalRay) ↔
                (∀ᶠ z in 𝓝 (r + x), c.chart (realPt z) ∈ s.physicalRay) := by
              constructor
              · intro hev
                filter_upwards [eventually_shift (x := x) hev] with z hz
                have hz' : (c.chart ∘ translate (x : ℂ)) (realPt (z - x)) ∈ s.physicalRay := hz
                rwa [comp_translate_realPt, sub_add_cancel] at hz'
              · intro hev
                have hpre := (show Continuous fun y : ℝ => y + x from continuous_id.add continuous_const).continuousAt (x := r).preimage_mem_nhds hev
                filter_upwards [hpre] with y hy
                simpa [translate, atInfinity, pt, realPt, ← Complex.ofReal_add] using hy
            have hpunc_tr : (∀ᶠ y in 𝓝[≠] r, (c.chart ∘ translate x) (realPt y) ∈ s.physicalRay) →
                (c.chart ∘ translate x) (realPt r) ∈ s.physicalRay := fun hev => by
              rw [hpt_tr]
              refine hpunc_old ?_
              have htend : Tendsto (fun z : ℝ => z - x) (𝓝[≠] (r + x)) (𝓝[≠] r) :=
                tendsto_nhdsWithin_iff.2
                  ⟨((continuous_sub_right x).tendsto' (r + x) r (add_sub_cancel_right r x)).mono_left nhdsWithin_le_nhds,
                   eventually_nhdsWithin_of_forall fun z hz h => hz (by
                     have h' : z - x = r := h
                     show z = r + x
                     linarith)⟩
              filter_upwards [htend hev] with z hz
              have hz' : (c.chart ∘ translate (x : ℂ)) (realPt (z - x)) ∈ s.physicalRay := hz
              rwa [comp_translate_realPt, sub_add_cancel] at hz'
            have hrx_notM_of : r ∉ (c.w.atNewRoot k x).marks →
                ∀ᶠ y in 𝓝 r, (c.w.atNewRoot k x).heights k y = (c.w.atNewRoot k x).heights k r := fun hrm => by
              exact heights_eventually_eq _ k hrm
            refine ⟨hmem_tr, hpunc_tr, fun hrm horig hnotU => ?_, fun hrm hnot => ?_⟩
            · have horig' := hshift_orig.1 horig
              have hloc := hrx_notM_of hrm
              have hnotU' : |(value (c.chart (realPt (r + x)))).re| ∉ u.steps.map Prod.fst := by
                have h : |(value ((c.chart ∘ translate (x : ℂ)) (realPt r))).re| ∉ u.steps.map Prod.fst := hnotU
                rwa [hpt_tr] at h
              -- Since `r₀ := |(value (c.chart (realPt (r + x)))).re| ∉ u.steps.map Prod.fst`,
              -- `u.val` is locally constant around `r₀` and `z ↦ |(value (c.chart (realPt z))).re|` is continuous at `r + x`!
              let r₀ := |(value (c.chart (realPt (r + x)))).re|
              have hu_loc : ∀ᶠ v in 𝓝 r₀, v ∉ u.steps.map Prod.fst ∧ u.val v = u.val r₀ :=
                wall_val_eventually_eq u hnotU'
              have hcont_re : ContinuousAt (fun z : ℝ => |(value (c.chart (realPt z))).re|) (r + x) := by
                have hne : c.chart (realPt (r + x)) ≠ pole := hgeom.finite_on_cl hnd ((r + x : ℝ) : ℂ) (by simp)
                exact continuousAt_abs_re_chart hcont hne
              have hu_z : ∀ᶠ z in 𝓝 (r + x), |(value (c.chart (realPt z))).re| ∉ u.steps.map Prod.fst ∧
                  u.val |(value (c.chart (realPt z))).re| = u.val r₀ := hcont_re.preimage_mem_nhds hu_loc
              have hpre_loc : ∀ᶠ z in 𝓝 (r + x),
                  (c.w.atNewRoot k x).heights k (z - x) = (c.w.atNewRoot k x).heights k r := eventually_shift hloc
              have hopen_int : ∀ᶠ z in 𝓝 (r + x), 0 < s.opp.sign * z ∧ s.opp.sign * z < s.opp.sign * y_star :=
                eventually_mul_between hold hrx_lt
              have hopen_orig : ∀ᶠ z in 𝓝 (r + x), ∀ᶠ w in 𝓝 z, c.chart (realPt w) ∈ s.physicalRay :=
                eventually_eventually_nhds.2 horig'
              have hne_x : ∀ᶠ z in 𝓝 (r + x), z - x ≠ 0 :=
                eventually_shift (P := fun y => y ≠ 0) (isOpen_ne.mem_nhds hr0)
              have hnotM_new : ∀ᶠ z in 𝓝 (r + x), z - x ∉ (c.w.atNewRoot k x).marks :=
                eventually_shift (P := fun y => y ∉ (c.w.atNewRoot k x).marks) ((N4_5J.marks_fin _).isClosed.isOpen_compl.mem_nhds hrm)
              have hall_ev := (((((hu_z.and hpre_loc).and hopen_int).and hopen_orig).and hne_x).and hnotM_new)
              obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hall_ev
              have hfin_d : (c.w.marks \ {r + x}).Finite := (N4_5J.marks_fin c.w).subset diff_subset
              obtain ⟨δ', hδ', hball'⟩ := Metric.mem_nhds_iff.1 (hfin_d.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
              let z := (r + x) + min δ δ' / 2
              have hz_ne : z ≠ r + x := by dsimp only [z]; linarith [lt_min hδ hδ']
              have hz_in : dist z (r + x) < δ := by
                rw [Real.dist_eq]; dsimp only [z]; rw [add_sub_cancel_left, abs_of_pos (by positivity)]
                exact (half_lt_self (lt_min hδ hδ')).trans_le (min_le_left δ δ')
              have hz_in' : z ∈ Metric.ball (r + x) δ' := by
                rw [Metric.mem_ball, Real.dist_eq]; dsimp only [z]; rw [add_sub_cancel_left, abs_of_pos (by positivity)]
                exact (half_lt_self (lt_min hδ hδ')).trans_le (min_le_right δ δ')
              have hzm : z ∉ c.w.marks := fun hm => hball' hz_in' ⟨hm, hz_ne⟩
              obtain ⟨⟨⟨⟨⟨⟨hz_notU, hzu_eq⟩, hz_loc⟩, ⟨hz1, hz2⟩⟩, hz_orig⟩, hzx0⟩, hzm'⟩ := hball hz_in
              have hzB : z ∉ (c.w.breaks : Set ℝ) := fun hb => by
                rcases Finset.mem_insert.1 hb with hz0 | hmemL
                · exact hzm (Or.inl hz0)
                · obtain ⟨p, hp, hpx⟩ := List.mem_map.1 (List.mem_toFinset.1 hmemL)
                  rcases List.mem_append.1 hp with hL | hR
                  · obtain ⟨i, hi⟩ := List.mem_iff_get.1 hL
                    exact hzm (Or.inr (Or.inl ⟨i, (congrArg Prod.fst hi).trans hpx⟩))
                  · obtain ⟨j, hj⟩ := List.mem_iff_get.1 hR
                    exact hzm (Or.inr (Or.inr ⟨j, (congrArg Prod.fst hj).trans hpx⟩))
              have h1 := (hside_past z hz1 hz2).2.2.1 hzm hz_orig hz_notU
              have h2 := hheight_at (z - x) hzx0 hzm' (by simpa [sub_add_cancel] using hzB)
              rw [sub_add_cancel] at h2
              rw [← hz_loc, h2, h1, hzu_eq]
              have hval : u.val |(value ((c.chart ∘ translate (x : ℂ)) (realPt r))).re| = u.val r₀ := by
                rw [hpt_tr]
              exact congrArg (fun v => s.sign * lam k * (-1 + v)) hval.symm
            · have hnot' : ¬ ∀ᶠ z in 𝓝 (r + x), c.chart (realPt z) ∈ s.physicalRay := mt hshift_orig.2 hnot
              have hloc := hrx_notM_of hrm
              have hval_r : (c.w.atNewRoot k x).heights k r = -s.sign * lam k := by
                have hopen_int : ∀ᶠ z in 𝓝 (r + x), 0 < s.opp.sign * z ∧ s.opp.sign * z < s.opp.sign * y_star :=
                  eventually_mul_between hold hrx_lt
                have hpre_loc : ∀ᶠ z in 𝓝 (r + x),
                  (c.w.atNewRoot k x).heights k (z - x) = (c.w.atNewRoot k x).heights k r := eventually_shift hloc
                have hne_x : ∀ᶠ z in 𝓝 (r + x), z - x ≠ 0 :=
                  eventually_shift (P := fun y => y ≠ 0) (isOpen_ne.mem_nhds hr0)
                have hnotM_new : ∀ᶠ z in 𝓝 (r + x), z - x ∉ (c.w.atNewRoot k x).marks :=
                  eventually_shift (P := fun y => y ∉ (c.w.atNewRoot k x).marks) ((N4_5J.marks_fin _).isClosed.isOpen_compl.mem_nhds hrm)
                obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
                  ((hopen_int.and hpre_loc).and (hne_x.and hnotM_new))
                have hfin_diff : (c.w.marks \ {r + x}).Finite := (N4_5J.marks_fin c.w).subset diff_subset
                obtain ⟨δ', hδ', hball'⟩ := Metric.mem_nhds_iff.1 (hfin_diff.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
                have hex_z : ∃ z, dist z (r + x) < min δ δ' ∧ z ≠ r + x ∧ c.chart (realPt z) ∉ s.physicalRay := by
                  by_contra hno; push_neg at hno
                  have hpunc : ∀ᶠ z in 𝓝[≠] (r + x), c.chart (realPt z) ∈ s.physicalRay := by
                    rw [eventually_nhdsWithin_iff]
                    filter_upwards [Metric.ball_mem_nhds (r + x) (lt_min hδ hδ')] with z hz hzne
                    exact hno z hz hzne
                  have hat_rx : c.chart (realPt (r + x)) ∈ s.physicalRay := hpunc_old hpunc
                  apply hnot'
                  filter_upwards [Metric.ball_mem_nhds (r + x) (lt_min hδ hδ')] with z hz
                  by_cases hzne : z = r + x
                  · exact hzne ▸ hat_rx
                  · exact hno z hz hzne
                obtain ⟨z, hz_d, hz_ne, hz_not⟩ := hex_z
                obtain ⟨⟨⟨hz1, hz2⟩, hz_loc⟩, ⟨hzx0, hzm'⟩⟩ := hball (hz_d.trans_le (min_le_left _ _))
                have hzm : z ∉ c.w.marks := fun hm => hball' (hz_d.trans_le (min_le_right _ _)) ⟨hm, hz_ne⟩
                have hzB : z ∉ (c.w.breaks : Set ℝ) := fun hb => by
                  rcases Finset.mem_insert.1 hb with rfl | hmemL
                  · exact hzm (Or.inl rfl)
                  · obtain ⟨p, hp, hpx⟩ := List.mem_map.1 (List.mem_toFinset.1 hmemL)
                    rcases List.mem_append.1 hp with hL | hR
                    · obtain ⟨i, hi⟩ := List.mem_iff_get.1 hL
                      exact hzm (Or.inr (Or.inl ⟨i, (congrArg Prod.fst hi).trans hpx⟩))
                    · obtain ⟨j, hj⟩ := List.mem_iff_get.1 hR
                      exact hzm (Or.inr (Or.inr ⟨j, (congrArg Prod.fst hj).trans hpx⟩))
                have hact := (hside_past z hz1 hz2).2.2.2 hzm (fun hev => hz_not hev.self_of_nhds)
                have hcz := hact.self_of_nhds hzm hz_not
                have h2 := hheight_at (z - x) hzx0 hzm' (by simpa [sub_add_cancel] using hzB)
                rw [sub_add_cancel] at h2
                rw [← hz_loc, h2, hcz]
              filter_upwards [hloc] with y hy _ _
              exact hy.trans hval_r,
        ?_, ?_, ?_⟩
      · -- `DifferentiableOn` of `z ↦ localCoord c.chart (z + x)` on `QH`
        have heq_lc : EqOn (localCoord (c.chart ∘ translate x)) (fun z => localCoord c.chart (z + (x : ℂ))) QH :=
          fun z _ => rfl
        exact (hdiff.comp (differentiableOn_id.add (differentiableOn_const _))
          fun z hz => add_real_mem_H x hz).congr heq_lc
      · -- `InjOn` on `QH`
        intro z₁ h1 z₂ h2 heq
        have h1' : z₁ + (x : ℂ) ∈ QH := add_real_mem_H x h1
        have h2' : z₂ + (x : ℂ) ∈ QH := add_real_mem_H x h2
        have heq' : localCoord c.chart (z₁ + (x : ℂ)) = localCoord c.chart (z₂ + (x : ℂ)) := heq
        exact add_right_cancel (hinj h1' h2' heq')
      · -- Image equals `QH \ fillH (c.past.join d).finiteTrace` (since `d ⊆ ℝ` does not change `fillH`!)
        have hfill_eq : InteractingSLE.fillH (c.past.join d).finiteTrace = InteractingSLE.fillH c.past.finiteTrace := by
          have hcl_past : IsClosed c.past.finiteTrace := by
            have hcp : IsCompact c.past.trace :=
              isCompact_Icc.image (N17_2Window.continuous_run c.past)
            have : c.past.finiteTrace = pt ⁻¹' c.past.trace := rfl
            rw [this]; exact hcp.isClosed.preimage OnePoint.continuous_coe
          refine N1_1.fillH_eq_of_inter_H hcl_past ?_
          ext z; simp only [mem_inter_iff, and_congr_left_iff]
          intro hzH
          rw [N7_3Base.curve_finiteTrace_join (hfin_c.trans hd_start.symm)]
          constructor
          · rintro (h1 | h2)
            · exact h1
            · have h3 : pt z ∈ d.trace := h2
              rw [hd_raw, N4_1.trace_ofRaw] at h3
              obtain ⟨v, hv⟩ := h3
              have hv' : c.chart (realPt ((v : ℝ) * x)) = pt z := hv
              rcases eq_or_lt_of_le v.2.1 with h0 | h0
              · rw [← h0, zero_mul] at hv'
                exact ⟨1, ⟨zero_le_one, le_rfl⟩, hfin_c.trans hv'⟩
              · exfalso
                have hsr : 0 < s.sign * ((v : ℝ) * x) := by rw [mul_left_comm]; exact mul_pos h0 hx_ray
                obtain ⟨r', _, hr'⟩ := hs_ray _ hsr
                have hz_eq : z = (r' : ℂ) := OnePoint.coe_injective (hv'.symm.trans hr'.symm)
                rw [hz_eq] at hzH; exact lt_irrefl 0 (show (0 : ℝ) < ((r' : ℂ)).im from hzH)
          · exact Or.inl
        rw [hfill_eq, ← hdom]
        ext w; constructor
        · rintro ⟨z, hz, rfl⟩
          exact ⟨z + (x : ℂ), add_real_mem_H x hz, rfl⟩
        · rintro ⟨z, hz, rfl⟩
          exact ⟨z - (x : ℂ), by simpa [QuantumZipper.H] using hz, by
            show localCoord c.chart (z - (x : ℂ) + (x : ℂ)) = localCoord c.chart z
            rw [sub_add_cancel]⟩
      · -- `Lift QH (localCoord (c.chart ∘ translate x)) (fun z => α (z + x))`
        refine ⟨hlift.1.comp (continuous_id.add continuous_const).continuousOn fun z hz => add_real_mem_H x hz,
          fun z hz => ?_⟩
        have hderiv : deriv (localCoord (c.chart ∘ translate x)) z = deriv (localCoord c.chart) (z + (x : ℂ)) := by
          have hev : localCoord (c.chart ∘ translate x) =ᶠ[𝓝 z] fun w => localCoord c.chart (w + (x : ℂ)) :=
            Eventually.of_forall fun w => rfl
          rw [hev.deriv_eq]
          exact deriv_comp_add_const _ _ _
        rw [hderiv]; exact hlift.2 (z + (x : ℂ)) (add_real_mem_H x hz)
      · -- `Tendsto (fun z => α (z + x)) (𝓝[QH] r) (𝓝 0)` for `s.opp.sign * (r - (y_star - x)) > 0`
        intro r hr
        have hsub : s.opp.sign * ((r + x) - y_star) > 0 := by
          have : (r + x) - y_star = r - (y_star - x) := by ring
          rwa [this]
        exact (hα0 (r + x) hsub).comp (tendsto_nhdsWithin_iff.2
          ⟨((show Continuous (fun w : ℂ => w + (x : ℂ)) by fun_prop).tendsto' (r : ℂ) ((r + x : ℝ) : ℂ)
              (Complex.ofReal_add r x).symm).mono_left nhdsWithin_le_nhds,
           eventually_nhdsWithin_of_forall fun z hz => add_real_mem_H x hz⟩)
      · -- Field composition: `pullAdd (z ↦ z + x) 0 (coordField (localCoord c.chart) α (chi k) h0)` via `N4_6FieldCompose.pullAdd_comp`!
        rw [hh_eq]
        have hmapsH : MapsTo (localCoord c.chart) (points hWin) (points hWin) := fun z hz => (hdom ▸ mem_image_of_mem _ hz).1
        have htr_d : DifferentiableOn ℂ (fun z : ℂ => z + (x : ℂ)) (points hWin) := differentiableOn_id.add (differentiableOn_const _)
        have htr_i : InjOn (fun z : ℂ => z + (x : ℂ)) (points hWin) := fun _ _ _ _ h => add_right_cancel h
        have htr_m : MapsTo (fun z : ℂ => z + (x : ℂ)) (points hWin) (points hWin) := fun z hz => add_real_mem_H x hz
        unfold coordField
        rw [N4_6FieldCompose.pullAdd_comp hdiff hinj hmapsH (hlift.1.const_mul (-chi k)) htr_d htr_i htr_m continuousOn_const]
        exact N4_6FieldRead.pullAdd_congr_on h0 (fun z _ => rfl) (fun z _ => by ring)

end IGBlueprint.Lib.N7_3Geometry
