import IGBlueprint.Lib.N7_3
import IGBlueprint.Lib.N7_2Algebra

set_option autoImplicit false

/-! 9.3/39. The straight connector appends a simple piece on the forward ray. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_3
open IGBlueprint IGBlueprint.Lib InteractingSLE LQGMetric Complex
open IGBlueprint.Lib.N7_3Geometry IGBlueprint.Lib.N7_3Base IGBlueprint.Lib.N7_2Algebra

local notation "QH" => QuantumZipper.H

set_option maxHeartbeats 3200000 in
theorem StraightPiece {k : ℝ} (hk : ordinary k) {s : Side} {u : Wall} {h : HField} {c : Cursor}
    (hg : N7_3Geometry.CursorGeom k s u h c) (hd : c.done = false) (hw : ¬ c.w.ready) :
    ∃ B : Curve, (c.connect k s).past = c.past.join B ∧ B.Simple ∧
      c.past.finish = B.start ∧ c.past.trace ∩ B.trace = {c.past.finish} ∧
      ((∀ t ∈ Ioo (0:ℝ) 1, ¬ ∀ᶠ r in 𝓝 t, B.run r ∈ s.physicalRay) ∨
       (∀ t ∈ Ioo (0:ℝ) 1, B.run t ∈ s.physicalRay ∧
         ∃ v ≤ 0, ∀ t' ∈ Ioo (0:ℝ) 1, u.val |(value (B.run t')).re| = v)) := by
  obtain ⟨y_star, α, hy_star, hcont, hmaps, hdiff, hinj, hdom, hpole, h0_eq,
    hopp_ray, hopp_cum, hs_ray, hs_disj, hs_mono, hs_cum, hside_past, hlift, hα0, hh_eq⟩ :=
    hg.chart_spec hd
  have hwok := hg.word_ok
  have hpc := hg.piece
  have hfin_c : c.past.finish = c.chart (pt 0) := by simpa [hd] using hg.finish_eq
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
    exact hw ⟨hwok.1, fun hthr => by
      rcases hthr with hL | hR
      · have hL' : c.w.cum .left 0 ≤ -2 := by rw [hsum0 .left]; exact hL
        cases s
        · exact not_lt.2 hL' hgt
        · exact not_lt.2 hL' hopp0
      · have hR' : c.w.cum .right 0 ≤ -2 := by rw [hsum0 .right]; exact hR
        cases s
        · exact not_lt.2 hR' hopp0
        · exact not_lt.2 hR' hgt⟩
  by_cases hE : c.w.sites s ∩ s.ray = ∅
  ·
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
    have h0_ne_pole : c.chart (pt 0) ≠ pole := hg.finite_on_cl hd 0 (by simp)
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
            exact (hg.pole_not_mem hd (h1 ▸ hz1)).elim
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
    refine ⟨d, ?_, hd_simp, hfin_c.trans hd_start.symm, hdis_tr, Or.inr (fun t ht =>
      ⟨(hd_open_ray t ht).choose_spec.2.2.1, c.w.cum s 0 + 2, by linarith,
        fun t' ht' => hval_const t' ht'⟩)⟩
    unfold Cursor.connect Cursor.complete
    dsimp only
    rw [if_pos hE]
  ·
    have hEne : (c.w.sites s ∩ s.ray).Nonempty := Set.nonempty_iff_ne_empty.2 hE
    obtain ⟨hwok', _⟩ := connect_ok hk hwok hw hEne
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
    refine ⟨d, ?_, hd_simp, hfin_c.trans hd_start.symm, hdis_tr, Or.inr (fun t ht => ⟨by
        obtain ⟨_, _, _, hveq, hvsr⟩ := hd_open t ht
        exact hveq ▸ hs_ray _ hvsr,
      c.w.cum s 0 + 2, by linarith, fun t' ht' => hval_const t' ht'⟩)⟩
    unfold Cursor.connect
    dsimp only
    rw [if_neg hE]

end IGBlueprint.Lib.N9_3
