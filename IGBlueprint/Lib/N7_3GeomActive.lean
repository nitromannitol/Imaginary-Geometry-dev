import IGBlueprint.Lib.N7_3GeomAux

/-! # Node 7.3, Module 3: preservation of `CursorGeom` by `Cursor.activeStep`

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
/-- Preservation of `CursorGeom` under `Cursor.activeStep` on any regular stage `a` (both `a.life = ⊤`
and `a.life < ⊤`). -/
theorem cursorGeom_activeStep {k : ℝ} (hk : ordinary k) {s : Side} {u : Wall} {h0 : HField}
    {c : Cursor} (hgeom : CursorGeom k s u h0 c) (hnd : c.done = false) (hrdy : c.w.ready)
    (hreg : let a := sampleStage (k, c.w, c.h)
      a.generated ∧ Continuous a.W ∧ a.W 0 = 0 ∧ a.path.Simple ∧
      Disjoint a.path.trace s.opp.physicalRay ∧
      (a.life = ⊤ → a.path.finish = pole) ∧
      (∀ t : ℝ≥0, (t : ℝ≥0∞) = a.life →
        PassWordOK k s (a.reword c.w t) ∧ sepSiteCount s (a.reword c.w t) < sepSiteCount s c.w ∧
        ¬ (a.reword c.w t).ready ∧
        (∀ i : Fin c.w.left.length, a.toDrive.left c.w i t =
          -InteractingSLE.MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) (-c.w.xL i) t) ∧
        (∀ j : Fin c.w.right.length, a.toDrive.right c.w j t =
          InteractingSLE.MartChar.RealFlow.rightImg a.toDrive.realDriver (c.w.xR j) t))) :
    CursorGeom k s u h0 (c.activeStep k) ∧
    ((c.activeStep k).done = false → sepSiteCount s (c.activeStep k).w < sepSiteCount s c.w) := by
  obtain ⟨y_star, α, hy_star, hcont, hmaps, hdiff, hinj, hdom, hpole, h0_eq,
    hopp_ray, hopp_cum, hs_ray, hs_disj, hs_mono, hs_cum, hside_past, hlift, hα0, hh_eq⟩ :=
    hgeom.chart_spec hnd
  have hwok := hgeom.word_ok
  have hpc := hgeom.piece
  have hfin_c : c.past.finish = c.chart (pt 0) := by simpa [hnd] using hgeom.finish_eq
  set a := sampleStage (k, c.w, c.h)
  obtain ⟨hgen, hW, hW0, hasimp, hadisj, hlife_top, hlife_fin⟩ := hreg
  let d := a.path.map c.chart
  have ha_cl : a.path.trace ⊆ closure half := path_in_closure_half hgen
  let pAct : RawCurve := ⟨fun r : unitInterval => c.chart (a.path.run r),
    hcont.comp_continuous ((N17_2Window.continuous_run a.path).comp continuous_subtype_val)
      fun r => ha_cl ⟨r, r.2, rfl⟩⟩
  have hd_raw : d = Curve.ofRaw pAct := by
    dsimp only [d]; unfold Curve.map; exact N1_2.ofFun_eq_ofRaw (fun _ => rfl)
  have hd_start : d.start = c.chart (pt 0) := by
    rw [hd_raw, N4_3Rep.start_ofRaw]; change c.chart (a.path.start) = _; rw [N4_3Start.path_start hgen]; rfl
  have hd_in_cl : d.trace ⊆ closure half := by
    rw [hd_raw, N4_1.trace_ofRaw]; rintro _ ⟨r, rfl⟩; exact hmaps (ha_cl ⟨r, r.2, rfl⟩)
  -- Classify points of `a.path.trace`: interior `half`, `pt 0` (at `r = 0`), `s.physicalRay`, or `pole` (at `r = 1` when `a.life = ⊤`)!
  have ha_cases : ∀ r ∈ Icc (0 : ℝ) 1,
      a.path.run r = pt 0 ∨ a.path.run r = pole ∨ a.path.run r ∈ half ∨ a.path.run r ∈ s.physicalRay := fun r hr => by
    have hcl := ha_cl ⟨r, hr, rfl⟩
    by_cases hp : a.path.run r = pole
    · exact Or.inr (Or.inl hp)
    · have hv : a.path.run r = pt (value (a.path.run r)) := (N17_2Chart.pt_value hp).symm
      have him : 0 ≤ (value (a.path.run r)).im := by
        by_contra hneg; push_neg at hneg
        have hmem_cl := mem_closure_iff.1 hcl _
          (isOpen_iff_mem_nhds.2 fun z (hz : z ≠ pole ∧ (value z).im < 0) =>
            Filter.inter_mem (isOpen_ne.mem_nhds hz.1) ((Complex.continuous_im.continuousAt.comp
              (N4_5.continuousAt_value hz.1)).preimage_mem_nhds (isOpen_Iio.mem_nhds hz.2)))
          ⟨hp, hneg⟩
        obtain ⟨w, ⟨hwne, hwim⟩, ⟨z, hzH, rfl⟩⟩ := hmem_cl
        simp [value, pt] at hwim; linarith [show (0 : ℝ) < z.im from hzH]
      rcases eq_or_lt_of_le him with him0 | himpos
      · have hre : a.path.run r = realPt (value (a.path.run r)).re := by
          rw [hv]; congr 1; exact Complex.ext rfl (by simp [him0])
        rcases lt_trichotomy (s.sign * (value (a.path.run r)).re) 0 with hneg | hzero | hpos
        · exfalso
          have hopp : (value (a.path.run r)).re ∈ s.opp.ray := by
            show 0 < s.opp.sign * (value (a.path.run r)).re; rw [Side.opp_sign, neg_mul]; linarith
          exact Set.disjoint_left.1 hadisj ⟨r, hr, rfl⟩ ⟨_, hopp, hre.symm⟩
        · left
          have hre0 : (value (a.path.run r)).re = 0 := by
            cases s <;> simp only [Side.sign] at hzero <;> linarith
          rw [hre, hre0]; rfl
        · exact Or.inr (Or.inr (Or.inr ⟨_, hpos, hre.symm⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨_, himpos, hv.symm⟩))
  -- `c.chart` is injective on `a.path.trace`, so `d = a.path.map c.chart` is `Simple`!
  have hpAct_inj : Function.Injective pAct := fun r₁ r₂ heq => by
    apply Subtype.ext
    apply hasimp r₁.2 r₂.2
    have hpt_H : ∀ z ∈ QH, c.chart (pt z) = pt (localCoord c.chart z) ∧ localCoord c.chart z ∈ QH := fun z hz =>
      ⟨(N17_2Chart.pt_value (hgeom.finite_on_cl hnd z (le_of_lt hz))).symm, (hdom ▸ mem_image_of_mem _ hz).1⟩
    have hc_not_H : ∀ z ∈ QH, c.chart (pt z) ∉ s.physicalRay ∧ c.chart (pt z) ≠ pole := fun z hz => by
      obtain ⟨hpt, hmem⟩ := hpt_H z hz
      exact ⟨fun ⟨x, _, hx⟩ => by
        have := OnePoint.coe_injective (hpt.symm.trans hx.symm)
        rw [this] at hmem; simp [QuantumZipper.H] at hmem, hgeom.finite_on_cl hnd z (le_of_lt hz)⟩
    have hc_ray_ne_0 : ∀ x ∈ s.ray, c.chart (realPt x) ≠ c.chart (pt 0) := fun x hxr he =>
      Set.disjoint_left.1 hs_disj ⟨realPt x, ⟨x, hxr, rfl⟩, rfl⟩
        (he ▸ hfin_c ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
    have hc_H_ne_0 : ∀ z ∈ QH, c.chart (pt z) ≠ c.chart (pt 0) := fun z hz he => by
      obtain ⟨hpt, hmem⟩ := hpt_H z hz
      have hmem_tr : pt (localCoord c.chart z) ∈ c.past.trace := hpt ▸ he ▸ hfin_c ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
      exact (hdom ▸ mem_image_of_mem _ hz).2 (N7_3Base.mem_fillH_of_mem ⟨hmem, hmem_tr⟩)
    dsimp only [pAct, ContinuousMap.coe_mk] at heq
    rcases ha_cases r₁ r₁.2 with h10 | h1p | ⟨z₁, hz₁, h1H⟩ | ⟨x₁, hx₁, h1R⟩ <;>
    rcases ha_cases r₂ r₂.2 with h20 | h2p | ⟨z₂, hz₂, h2H⟩ | ⟨x₂, hx₂, h2R⟩
    · exact h10.trans h20.symm
    · exfalso; rw [h10, h2p, hpole] at heq; exact hgeom.finite_on_cl hnd 0 (by simp) heq
    · exfalso; rw [h10, ← h2H] at heq; exact hc_H_ne_0 z₂ hz₂ heq.symm
    · exfalso; rw [h10, ← h2R] at heq; exact hc_ray_ne_0 x₂ hx₂ heq.symm
    · exfalso; rw [h1p, h20, hpole] at heq; exact hgeom.finite_on_cl hnd 0 (by simp) heq.symm
    · exact h1p.trans h2p.symm
    · exfalso; rw [h1p, ← h2H, hpole] at heq; exact (hc_not_H z₂ hz₂).2 heq.symm
    · exfalso; rw [h1p, ← h2R, hpole] at heq; exact hgeom.finite_on_cl hnd (x₂ : ℂ) (by simp) heq.symm
    · exfalso; rw [← h1H, h20] at heq; exact hc_H_ne_0 z₁ hz₁ heq
    · exfalso; rw [← h1H, h2p, hpole] at heq; exact (hc_not_H z₁ hz₁).2 heq
    · rw [← h1H, ← h2H]; congr 1
      rw [← h1H, ← h2H, (hpt_H z₁ hz₁).1, (hpt_H z₂ hz₂).1] at heq
      exact hinj hz₁ hz₂ (OnePoint.coe_injective heq)
    · exfalso; rw [← h1H, ← h2R] at heq; exact (hc_not_H z₁ hz₁).1 (heq ▸ hs_ray x₂ hx₂)
    · exfalso; rw [← h1R, h20] at heq; exact hc_ray_ne_0 x₁ hx₁ heq
    · exfalso; rw [← h1R, h2p, hpole] at heq; exact hgeom.finite_on_cl hnd (x₁ : ℂ) (by simp) heq
    · exfalso; rw [← h1R, ← h2H] at heq; exact (hc_not_H z₂ hz₂).1 (heq.symm ▸ hs_ray x₁ hx₁)
    · rw [← h1R, ← h2R]; congr 1
      have h1' : x₁ = s.sign * (s.sign * x₁) := by rw [← mul_assoc, Side.sign_sq, one_mul]
      have h2' : x₂ = s.sign * (s.sign * x₂) := by rw [← mul_assoc, Side.sign_sq, one_mul]
      by_contra hne
      have hne' : s.sign * x₁ ≠ s.sign * x₂ := fun h => hne (by rw [h1', h2', h])
      rw [← h1R, ← h2R] at heq
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · exact (hs_mono hx₁ hx₂ hlt).ne (by dsimp only; rw [← h1', ← h2', heq])
      · exact (hs_mono hx₂ hx₁ hgt).ne' (by dsimp only; rw [← h1', ← h2', heq])
  have hd_simp : d.Simple := hd_raw ▸ N4_5B.simple_ofRaw hpAct_inj
  -- `a.path` contains NO nondegenerate real interval (`not_real_interval_of_generated`)!
  have hd_no_real : ∀ t ∈ Ioo (0 : ℝ) 1, ¬ ∀ᶠ r in 𝓝 t, d.run r ∈ s.physicalRay := fun t ht hev => by
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (Filter.inter_mem hev (isOpen_Ioo.mem_nhds ht))
    have hLd : 0 < Curve.clock pAct 1 := N4_5B.clock_pos hpAct_inj
    let r₁ := t - δ / 2; let r₂ := t + δ / 2
    have hr1 : r₁ ∈ Ioo (0 : ℝ) 1 := (hball (show dist r₁ t < δ by rw [Real.dist_eq]; dsimp only [r₁]; rw [sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ)]; linarith)).2
    have hr2 : r₂ ∈ Ioo (0 : ℝ) 1 := (hball (show dist r₂ t < δ by rw [Real.dist_eq]; dsimp only [r₂]; rw [add_sub_cancel_left, abs_of_pos (half_pos hδ)]; linarith)).2
    obtain ⟨u₁, hu₁⟩ := N4_3Rep.Phi_surj pAct hLd ⟨r₁, hr1.1.le, hr1.2.le⟩
    obtain ⟨u₂, hu₂⟩ := N4_3Rep.Phi_surj pAct hLd ⟨r₂, hr2.1.le, hr2.2.le⟩
    have hu12 : u₁ < u₂ := by
      by_contra hle; push_neg at hle
      have := N4_3Rep.Phi_mono pAct hle; rw [hu₁, hu₂] at this
      exact (not_le.2 (show r₁ < r₂ by dsimp only [r₁, r₂]; linarith)) this
    have hu1_pos : 0 < (u₁ : ℝ) := lt_of_le_of_ne u₁.2.1 fun h0 => by
      rw [show u₁ = 0 from Subtype.ext h0.symm, N4_3Rep.Phi_zero _ hLd] at hu₁
      exact hr1.1.ne' (congrArg Subtype.val hu₁).symm
    have hu2_lt1 : (u₂ : ℝ) < 1 := lt_of_le_of_ne u₂.2.2 fun h1 => by
      rw [show u₂ = 1 from Subtype.ext h1, N4_3Rep.Phi_one _ hLd] at hu₂
      exact hr2.2.ne (congrArg Subtype.val hu₂).symm
    have hnot_half : ∀ r ∈ Icc (u₁ : ℝ) (u₂ : ℝ), a.path.run r ∉ half := fun r hr hhalf => by
      let ur : unitInterval := ⟨r, hu1_pos.le.trans hr.1, hr.2.trans hu2_lt1.le⟩
      have hPhi_r : (N4_3Rep.Phi pAct ur : ℝ) ∈ Icc r₁ r₂ :=
        ⟨(congrArg Subtype.val hu₁).symm.trans_le (show (N4_3Rep.Phi pAct u₁ : ℝ) ≤ (N4_3Rep.Phi pAct ur : ℝ) from N4_3Rep.Phi_mono pAct hr.1),
         (show (N4_3Rep.Phi pAct ur : ℝ) ≤ (N4_3Rep.Phi pAct u₂ : ℝ) from N4_3Rep.Phi_mono pAct hr.2).trans_eq (congrArg Subtype.val hu₂)⟩
      have hmem := (hball (show dist (N4_3Rep.Phi pAct ur : ℝ) t < δ by
        rw [Real.dist_eq, abs_lt]; dsimp only [r₁, r₂] at hPhi_r; constructor <;> linarith [hPhi_r.1, hPhi_r.2])).1
      have hrun_d : d.run (N4_3Rep.Phi pAct ur : ℝ) = c.chart (a.path.run r) := by
        rw [hd_raw, N61_1.run_of_mem (N4_3Rep.Phi pAct ur).2,
          N1_1.rep_ofRaw_Phi hLd ur]; rfl
      obtain ⟨z, hz, hzr⟩ := hhalf
      have hmem_dom : localCoord c.chart z ∈ QH := (hdom ▸ mem_image_of_mem _ hz).1
      have hpt := (N17_2Chart.pt_value (hgeom.finite_on_cl hnd z (le_of_lt hz))).symm
      change d.run (N4_3Rep.Phi pAct ur : ℝ) ∈ s.physicalRay at hmem
      rw [hrun_d, ← hzr, hpt] at hmem
      obtain ⟨x, _, hx⟩ := hmem
      have : localCoord c.chart z = (x : ℂ) := OnePoint.coe_injective hx.symm
      rw [this] at hmem_dom; simp [QuantumZipper.H] at hmem_dom
    have hgood := PathMeasurable.good_of_generated hgen
    have hpath_raw : a.path = Curve.ofRaw (PathMeasurable.raw a) := PathMeasurable.path_eq_raw hgood
    have hLpos : 0 < Curve.clock (PathMeasurable.raw a) 1 := by
      refine N5_2.clock_pos_of_ne (PathMeasurable.raw a) (a := (0 : unitInterval)) (b := (1 : unitInterval)) fun h01 => (zero_ne_one (α := ℝ)) ?_
      refine hasimp unitInterval.zero_mem unitInterval.one_mem ?_
      have hst : a.path.start = PathMeasurable.raw a 0 := hpath_raw ▸ N4_3Rep.start_ofRaw _
      have hfn : a.path.finish = PathMeasurable.raw a 1 := hpath_raw ▸ N4_3Rep.finish_ofRaw _
      exact hst.trans (h01.trans hfn.symm)
    obtain ⟨v₁, hv₁⟩ := N4_3Rep.Phi_surj (PathMeasurable.raw a) hLpos u₁
    obtain ⟨v₂, hv₂⟩ := N4_3Rep.Phi_surj (PathMeasurable.raw a) hLpos u₂
    have hv12 : v₁ < v₂ := by
      by_contra hle; push_neg at hle
      have hmono := N4_3Rep.Phi_mono (PathMeasurable.raw a) hle
      rw [hv₁, hv₂] at hmono
      exact (not_le.2 hu12) hmono
    have hv2_lt1 : (v₂ : ℝ) < 1 := lt_of_le_of_ne v₂.2.2 fun h1 => by
      have hv2eq : v₂ = 1 := Subtype.ext h1
      rw [hv2eq, N4_3Rep.Phi_one _ hLpos] at hv₂
      exact hu2_lt1.ne (congrArg Subtype.val hv₂).symm
    let t₁ : ℝ≥0 := ((v₁ : ℝ) / (1 - (v₁ : ℝ))).toNNReal
    let t₂ : ℝ≥0 := ((v₂ : ℝ) / (1 - (v₂ : ℝ))).toNNReal
    have hv1_lt1 : (v₁ : ℝ) < 1 := lt_trans (show (v₁ : ℝ) < v₂ from hv12) hv2_lt1
    have ht12 : t₁ < t₂ := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (div_nonneg v₁.2.1 (sub_pos.2 hv1_lt1).le),
          Real.coe_toNNReal _ (div_nonneg v₂.2.1 (sub_pos.2 hv2_lt1).le),
          div_lt_div_iff₀ (sub_pos.2 hv1_lt1) (sub_pos.2 hv2_lt1)]
      nlinarith [show (v₁ : ℝ) < v₂ from hv12]
    have ht2l : (t₂ : ℝ≥0∞) < a.life := by
      by_contra hge
      have hconst_tail : ∀ v : unitInterval, v₂ ≤ v → PathMeasurable.raw a v = a.endPoint := fun v hv => by
        rw [PathMeasurable.raw_apply, if_pos hgood]
        by_cases hv1' : (v : ℝ) = 1
        · exact (Subtype.ext hv1' : v = 1) ▸ N6_2.fromTime_one a
        · have hvlt : (v : ℝ) < 1 := lt_of_le_of_ne v.2.2 hv1'
          have hmono : (v₂ : ℝ) / (1 - (v₂ : ℝ)) ≤ (v : ℝ) / (1 - (v : ℝ)) := by
            rw [div_le_div_iff₀ (sub_pos.2 hv2_lt1) (sub_pos.2 hvlt)]; nlinarith [show (v₂ : ℝ) ≤ v from hv]
          have hle_t : a.life ≤ (((v : ℝ) / (1 - (v : ℝ))).toNNReal : ℝ≥0∞) :=
            (not_lt.1 hge).trans (ENNReal.coe_le_coe.2 (Real.toNNReal_le_toNNReal hmono))
          unfold Stage.fromTime; rw [if_pos hvlt, hgen.2.2.1 _ hle_t]
          unfold Stage.endPoint
          by_cases htop' : a.life = ⊤
          · exfalso; rw [htop'] at hle_t; exact ENNReal.coe_ne_top (top_le_iff.1 hle_t)
          · rw [if_neg htop']
      have hck := N1_1.clock_eq_of_const (PathMeasurable.raw a) (show v₂ ≤ 1 from v₂.2.2)
        (fun v hv _ => (hconst_tail v hv).trans (hconst_tail v₂ le_rfl).symm)
      have hPhi1 : N4_3Rep.Phi (PathMeasurable.raw a) v₂ = 1 := Subtype.ext (by
        rw [N4_3Rep.Phi_coe _ hLpos, hck, div_self hLpos.ne']; rfl)
      rw [hPhi1] at hv₂; exact hu2_lt1.ne (congrArg Subtype.val hv₂).symm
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
  have hdis_tr : c.past.trace ∩ d.trace = {c.past.finish} := by
    ext z; constructor
    · rintro ⟨hz1, hz2⟩
      rw [hd_raw, N4_1.trace_ofRaw] at hz2; obtain ⟨r, rfl⟩ := hz2
      dsimp only [pAct, ContinuousMap.coe_mk] at hz1 ⊢
      rcases ha_cases r r.2 with hr0 | hrp | ⟨w, hw, hrH⟩ | ⟨x, hx, hrR⟩
      · exact mem_singleton_iff.2 (by rw [hr0, hfin_c])
      · exact (hgeom.pole_not_mem hnd (by rwa [hrp, hpole] at hz1)).elim
      · exfalso
        have hpt := (N17_2Chart.pt_value (hgeom.finite_on_cl hnd w (le_of_lt hw))).symm
        have hmem := hdom ▸ mem_image_of_mem (localCoord c.chart) hw
        rw [← hrH, hpt] at hz1
        exact hmem.2 (N7_3Base.mem_fillH_of_mem ⟨hmem.1, hz1⟩)
      · exfalso
        rw [← hrR] at hz1
        exact Set.disjoint_left.1 hs_disj ⟨realPt x, ⟨x, hx, rfl⟩, rfl⟩ hz1
    · rintro rfl
      exact ⟨⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, ⟨0, ⟨le_rfl, zero_le_one⟩, hd_start.trans hfin_c.symm⟩⟩
  have hd_disj_opp : Disjoint d.trace s.opp.physicalRay := Set.disjoint_left.2 fun z hz1 hz2 => by
    rw [hd_raw, N4_1.trace_ofRaw] at hz1; obtain ⟨r, rfl⟩ := hz1
    dsimp only [pAct, ContinuousMap.coe_mk] at hz2
    rcases ha_cases r r.2 with hr0 | hrp | ⟨w, hw, hrH⟩ | ⟨x, hx, hrR⟩
    · exact Set.disjoint_left.1 hpc.disj_opp
        (by rw [hr0, ← hfin_c]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩) hz2
    · obtain ⟨y, _, hy⟩ := hz2
      rw [hrp, hpole] at hy
      exact OnePoint.coe_ne_infty (y : ℂ) hy
    · have hpt := (N17_2Chart.pt_value (hgeom.finite_on_cl hnd w (le_of_lt hw))).symm
      have hmem := (hdom ▸ mem_image_of_mem (localCoord c.chart) hw).1
      obtain ⟨y, _, hy⟩ := hz2
      rw [← hrH, hpt] at hy
      have heq_y : value (c.chart (pt w)) = (y : ℂ) := OnePoint.coe_injective hy.symm
      change value (c.chart (pt w)) ∈ QH at hmem
      rw [heq_y] at hmem; simp [QuantumZipper.H] at hmem
    · have h1 := hs_ray x hx
      rw [← hrR] at hz2
      obtain ⟨a1, ha1, h1'⟩ := h1; obtain ⟨a2, ha2, h2'⟩ := hz2
      have heq := Complex.ofReal_injective (OnePoint.coe_injective (h1'.trans h2'.symm))
      subst heq; have : 0 < s.sign * a1 := ha1; have : 0 < -s.sign * a1 := by simpa [Side.ray, Side.opp_sign] using ha2
      linarith
  unfold Cursor.activeStep
  dsimp only
  split_ifs with htop
  · -- Terminal active branch (`a.life = ⊤`, `done = true`)!
    have hd_fin : d.finish = pole := by rw [hd_raw, N4_3Rep.finish_ofRaw]; change c.chart (a.path.finish) = pole; rw [hlife_top htop, hpole]
    refine ⟨⟨hwok, pieceSpec_join_active hpc hd_simp (hfin_c.trans hd_start.symm) hdis_tr
        hd_in_cl hd_disj_opp hd_no_real,
      by dsimp only [Cursor.complete]; exact (N7_3Base.curve_finish_join (hfin_c.trans hd_start.symm)).trans hd_fin,
      fun h => by simp [Cursor.complete] at h,
      fun h => by simp [Cursor.complete] at h,
      fun h => by simp [Cursor.complete] at h⟩,
      fun h => by simp [Cursor.complete] at h⟩
  · -- Finite active branch (`a.life < ⊤`, `t = a.life.toNNReal`, `done = false`)!
    set t := a.life.toNNReal
    have ht_eq : (t : ℝ≥0∞) = a.life := ENNReal.coe_toNNReal htop
    obtain ⟨hwok', hcnt_lt, hnr_rw, hforceL, hforceR⟩ := hlife_fin t ht_eq
    have ht_pos : 0 < t := by
      by_contra h0; simp only [not_lt, le_zero_iff] at h0
      have hfin_eq : a.path.finish = a.path.start := by
        have hgood := PathMeasurable.good_of_generated hgen
        rw [PathMeasurable.path_eq_raw hgood, N4_3Rep.start_ofRaw, N4_3Rep.finish_ofRaw,
          PathMeasurable.raw_apply, if_pos hgood, PathMeasurable.raw_apply, if_pos hgood]
        change a.fromTime 1 = a.fromTime 0
        unfold Stage.fromTime Stage.endPoint
        rw [if_neg (lt_irrefl (1 : ℝ)), if_neg htop, if_pos (show (0 : ℝ) < 1 by norm_num),
          zero_div, Real.toNNReal_zero, show a.life.toNNReal = 0 from h0]
      exact (zero_ne_one (α := ℝ)) (hasimp unitInterval.zero_mem unitInterval.one_mem hfin_eq.symm)
    have hzc := N42_1ClosedChart.zipChart_closed hgen hW hW0 ht_pos ht_eq.le
    have hd_fin : d.finish = c.chart (a.zipChart t (pt 0)) := by
      have hgood := PathMeasurable.good_of_generated hgen
      have hafin : a.path.finish = pt (a.η t) := by
        rw [PathMeasurable.path_eq_raw hgood, N4_3Rep.finish_ofRaw, PathMeasurable.raw_apply, if_pos hgood]
        change a.fromTime 1 = pt (a.η t)
        unfold Stage.fromTime Stage.endPoint
        rw [if_neg (lt_irrefl (1 : ℝ)), if_neg htop]
      rw [hd_raw, N4_3Rep.finish_ofRaw]; change c.chart a.path.finish = _; rw [hafin, hzc.2.2.2.1]
    have ha_no_pole : pole ∉ a.path.trace := by
      rintro ⟨r, hr, hrp⟩
      have hgood := PathMeasurable.good_of_generated hgen
      have hmem : pole ∈ (Curve.ofRaw (PathMeasurable.raw a)).trace :=
        (PathMeasurable.path_eq_raw hgood) ▸ ⟨r, hr, hrp⟩
      rw [N15_3G1Cut.trace_ofRaw] at hmem
      obtain ⟨v, hv⟩ := hmem
      rw [PathMeasurable.raw_apply, if_pos hgood] at hv
      unfold Stage.fromTime at hv
      split_ifs at hv
      · exact OnePoint.coe_ne_infty _ hv
      · unfold Stage.endPoint at hv; rw [if_neg htop] at hv; exact OnePoint.coe_ne_infty _ hv
    refine ⟨⟨hwok', pieceSpec_join_active hpc hd_simp (hfin_c.trans hd_start.symm) hdis_tr
        hd_in_cl hd_disj_opp hd_no_real,
      by dsimp only; exact (N7_3Base.curve_finish_join (hfin_c.trans hd_start.symm)).trans hd_fin,
      fun _ hmem => by
        rw [N7_3Pocket.trace_join (hfin_c.trans hd_start.symm)] at hmem
        rcases hmem with h1 | ⟨r, hr, h2⟩
        · exact hgeom.pole_not_mem hnd h1
        · have hp_mem : pole ∈ d.trace := ⟨r, hr, h2⟩
          rw [N7_3Base.curve_trace_map isClosed_closure.isCompact hcont ha_cl] at hp_mem
          obtain ⟨q, ⟨rq, hrq, rfl⟩, h2'⟩ := hp_mem
          rcases ha_cases rq hrq with hr0 | hrp | ⟨w, hw, hrH⟩ | ⟨x, hx, hrR⟩
          · exact hgeom.finite_on_cl hnd 0 (by simp) (by rwa [hr0] at h2')
          · exact ha_no_pole ⟨rq, hrq, hrp⟩
          · exact hgeom.finite_on_cl hnd w (le_of_lt hw) (by rwa [← hrH] at h2')
          · exact hgeom.finite_on_cl hnd (x : ℂ) (by simp) (by rwa [← hrR] at h2'),
      fun _ z hzim => by
        have hzcl : pt z ∈ closure half := N1_1.pt_mem_cl hzim
        have huz := hzc.2.2.2.2.2 hzcl
        have hpt_z : a.zipChart t (pt z) = pt (extendFrom QH (QuantumZipper.fwdMapInv a.toDrive.realDriver t) z) := by
          rw [huz, N4_6Zip.uzChart_coe_of_mem (show z ∈ QuantumZipper.Hbar from hzim)]
        have him_z : 0 ≤ (extendFrom QH (QuantumZipper.fwdMapInv a.toDrive.realDriver t) z).im := by
          have hm := hzc.2.1 hzcl; rw [hpt_z] at hm
          by_contra hneg; push_neg at hneg
          have hmem_cl := mem_closure_iff.1 hm _
            (isOpen_iff_mem_nhds.2 fun w (hw : w ≠ pole ∧ (value w).im < 0) =>
              Filter.inter_mem (isOpen_ne.mem_nhds hw.1) ((Complex.continuous_im.continuousAt.comp
                (N4_5.continuousAt_value hw.1)).preimage_mem_nhds (isOpen_Iio.mem_nhds hw.2)))
            ⟨OnePoint.coe_ne_infty _, by simpa [value, pt] using hneg⟩
          obtain ⟨_, ⟨_, hwim⟩, ⟨u, huH, rfl⟩⟩ := hmem_cl
          simp [value, pt] at hwim; linarith [show (0 : ℝ) < u.im from huH]
        show c.chart (a.zipChart t (pt z)) ≠ pole
        rw [hpt_z]; exact hgeom.finite_on_cl hnd _ him_z,
      fun _ => ?_⟩, fun _ => hcnt_lt⟩
    · -- Complete inline `chart_spec` for `c' = c.activeStep k` (`c.chart ∘ a.zipChart t`)!
      let W := a.toDrive.realDriver
      have hWc : Continuous W := hW.comp continuous_real_toNNReal
      have hW0' : W 0 = 0 := by simpa [W, Drive.realDriver] using hW0
      have hWt : W t = a.W t := by simp [W, Drive.realDriver]
      have hη := InteractingSLE.GB7a.isLoewnerTraceLT_of_agree hgen.1 ht_eq.le (U := W) fun _ _ _ => rfl
      have hηc : ContinuousOn (fun r : ℝ => a.η r.toNNReal) (Icc 0 (t : ℝ)) :=
        hgen.1.2.1.comp continuous_real_toNNReal.continuousOn fun r hr =>
          (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hr.2)).trans ht_eq.le
      have hB := InteractingSLE.TraceClose.hasBdryLimits_of_isLoewnerTraceLT hη hWc hW0' (NNReal.coe_pos.2 ht_pos) hηc
      have htip : extendFrom QH (QuantumZipper.fwdMapInv W t) 0 = a.η t := by
        simpa only [Real.toNNReal_coe] using InteractingSLE.TraceClose.extendFrom_zero_eq hη hWc hW0' (NNReal.coe_pos.2 ht_pos) hηc
      have hfill_a : QuantumZipper.fwdHull W t = InteractingSLE.fillH (a.track t) := by
        have h1 := InteractingSLE.TraceClose.fwdHull_eq_fillH_of_isLoewnerTraceLT hη hWc hW0' (NNReal.coe_pos.2 ht_pos) hηc
        rwa [N2_8.image_real_Icc a.η t.coe_nonneg, Real.toNNReal_coe] at h1
      have ha_track_eq : a.path.trace = pt '' a.track t := by
        have hgood := PathMeasurable.good_of_generated hgen
        rw [PathMeasurable.path_eq_raw hgood, N15_3G1Cut.trace_ofRaw]
        ext z; constructor
        · rintro ⟨v, rfl⟩
          rw [PathMeasurable.raw_apply, if_pos hgood]; unfold Stage.fromTime
          split_ifs with hv1
          · set r' := ((v : ℝ) / (1 - (v : ℝ))).toNNReal
            by_cases hle : r' ≤ t
            · exact ⟨a.η r', ⟨r', ⟨bot_le, hle⟩, rfl⟩, rfl⟩
            · have hge : a.life ≤ (r' : ℝ≥0∞) := ht_eq ▸ ENNReal.coe_le_coe.2 (le_of_not_ge hle)
              exact ⟨a.η t, ⟨t, ⟨bot_le, le_rfl⟩, rfl⟩, by rw [hgen.2.2.1 r' hge]⟩
          · unfold Stage.endPoint; rw [if_neg htop]; exact ⟨a.η t, ⟨t, ⟨bot_le, le_rfl⟩, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
          rcases eq_or_lt_of_le hr.2 with rfl | hlt
          · refine ⟨1, ?_⟩
            rw [PathMeasurable.raw_apply, if_pos hgood]
            change a.fromTime 1 = pt (a.η t)
            unfold Stage.fromTime Stage.endPoint; rw [if_neg (lt_irrefl (1 : ℝ)), if_neg htop]
          · let vr : unitInterval := ⟨(r : ℝ) / (1 + (r : ℝ)), div_nonneg r.coe_nonneg (by positivity),
              (div_le_one (by positivity)).2 (by linarith)⟩
            refine ⟨vr, ?_⟩
            rw [PathMeasurable.raw_apply, if_pos hgood]; unfold Stage.fromTime
            have h1 : 1 - (vr : ℝ) = 1 / (1 + (r : ℝ)) := by dsimp only [vr]; field_simp [show (1 : ℝ) + r ≠ 0 by positivity]; ring
            have hvr_lt1 : (vr : ℝ) < 1 := (div_lt_one (by positivity)).2 (by linarith)
            have h2 : ((vr : ℝ) / (1 - (vr : ℝ))).toNNReal = r := by
              rw [h1]; dsimp only [vr]; rw [div_div_eq_mul_div, div_one, div_mul_cancel₀ _ (by positivity), Real.toNNReal_coe]
            rw [if_pos hvr_lt1, h2]
      have hZ_real : ∀ x : ℝ, a.zipChart t (realPt x) = pt (extendFrom QH (a.unzip t) (x : ℂ)) := fun x => by
        have he := hzc.2.2.2.2.2 (N4_5J.realPt_mem_closure x)
        change a.zipChart t (pt (x : ℂ)) = _
        exact he.trans (N4_6Zip.uzChart_coe_of_mem (by simp [QuantumZipper.Hbar] : (x : ℂ) ∈ QuantumZipper.Hbar))
      -- 1. Every `y ∈ s.opp.ray` is alive through time `t` (`Aux10.exists_isForwardSol_of_notMem_closure` + `R6FdLand` + `hadisj`)!
      have hopp_alive : ∀ y : ℝ, y ∈ s.opp.ray → ∃ u : ℝ → ℂ, QuantumZipper.IsForwardSol W (y : ℂ) t u := fun y hy => by
        have hy0 : y ≠ 0 := fun h0 => by rw [h0] at hy; simp [Side.ray] at hy
        refine InteractingSLE.Aux10.exists_isForwardSol_of_notMem_closure hWc hW0' t.coe_nonneg hy0 fun hmem => ?_
        rw [hfill_a] at hmem
        have hZcomp : IsCompact (a.track t) := isCompact_Icc.image (N2_5.continuous_eta_of_generated hgen)
        have hZH : a.track t ⊆ QuantumZipper.Hbar := fun _ ⟨r, hr, hz⟩ =>
          hz ▸ hgen.2.1 r ((ENNReal.coe_le_coe.2 hr.2).trans ht_eq.le)
        cases s with
        | right =>
          have hyn : y < 0 := by have : 0 < (-1 : ℝ) * y := hy; linarith
          obtain ⟨z, hz, him, hre⟩ := InteractingSLE.Sec7.R6Fd.exists_real_le_of_mem_closure_fillH hZcomp hZH hmem
          have hz_eq : pt z = realPt z.re := by congr 1; exact Complex.ext rfl (by simp [him])
          exact Set.disjoint_left.1 hadisj (ha_track_eq ▸ mem_image_of_mem pt hz)
            ⟨z.re, by show 0 < (-1 : ℝ) * z.re; linarith, hz_eq.symm⟩
        | left =>
          have hyp : 0 < y := by simpa [Side.opp, Side.ray, Side.sign] using hy
          obtain ⟨z, hz, him, hre⟩ := InteractingSLE.Sec7.R6Fd.exists_real_ge_of_mem_closure_fillH hZcomp hZH hmem
          have hz_eq : pt z = realPt z.re := by congr 1; exact Complex.ext rfl (by simp [him])
          exact Set.disjoint_left.1 hadisj (ha_track_eq ▸ mem_image_of_mem pt hz)
            ⟨z.re, by show 0 < (1 : ℝ) * z.re; linarith, hz_eq.symm⟩
      -- 2. Cumulative preservation at EVERY alive point `y ∈ d_side.ray` (`hforceL`, `hforceR`, `rightImg_mono_index`, `alive_of_le_point`)!
      have hcum_reword_alive : ∀ (d_side : Side) {y : ℝ} {u : ℝ → ℂ}, y ∈ d_side.ray →
          QuantumZipper.IsForwardSol W (y : ℂ) t u →
          (a.reword c.w t).cum d_side |(u t).re| = c.w.cum d_side |y| := by
        intro d_side y u hy hu
        have hfu : QuantumZipper.fwdMap W t (y : ℂ) = u t :=
          QuantumZipper.F1.fwdMap_eq_of_isForwardSol hu ⟨t.coe_nonneg, le_rfl⟩
        cases d_side with
        | right =>
          have hyp : 0 < y := by simpa [Side.ray, Side.sign] using hy
          have hal : InteractingSLE.MartChar.RealFlow.Alive W y t :=
            ⟨_, InteractingSLE.WangWu.isPosSol_of_isForwardSol hWc hW0' hyp hu⟩
          have hflow := InteractingSLE.WangWu.rightImg_sub_eq_re_fwdMap hWc hW0' t.coe_nonneg hyp hu
          rw [hfu] at hflow
          have hx_pos : 0 < (u t).re := by
            have := hal.lt_gImg hWc ⟨t.coe_nonneg, le_rfl⟩
            rw [← InteractingSLE.MartChar.RealFlow.rightImg_eq_gImg hWc t.coe_nonneg hal] at this
            linarith
          have hlen := N15_1M.length_right_rw (a := a) (w := c.w) (t := t)
          change (∑ j : Fin (a.reword c.w t).right.length,
              if |(a.reword c.w t).xR j| ≤ |(u t).re| then (a.reword c.w t).ρR j else 0) =
            (∑ j : Fin c.w.right.length, if |c.w.xR j| ≤ |y| then c.w.ρR j else 0)
          refine Finset.sum_equiv (finCongr hlen) (fun _ => by simp only [Finset.mem_univ]) fun j _ => ?_
          have hxj : (a.reword c.w t).xR j = InteractingSLE.MartChar.RealFlow.rightImg W (c.w.xR (Fin.cast hlen j)) t - a.W t := by
            rw [N15_1M.xR_rw (a := a) (w := c.w) (t := t) j, hforceR]
          have hge0' : 0 ≤ (a.reword c.w t).xR j := hwok'.1.2.2.2 j
          have hge0 : 0 ≤ c.w.xR (Fin.cast hlen j) := hwok.1.2.2.2 (Fin.cast hlen j)
          have hiff : |(a.reword c.w t).xR j| ≤ |(u t).re| ↔ |c.w.xR (Fin.cast hlen j)| ≤ |y| := by
            rw [abs_of_nonneg hge0', abs_of_pos hx_pos, abs_of_nonneg hge0, abs_of_pos hyp, hxj, ← hflow, hWt]
            constructor
            · intro hle; by_contra hgt; push_neg at hgt
              have hal_j := InteractingSLE.Theorem14.GW2Nu.alive_of_le_point hWc t.coe_nonneg hal hgt.le
              have hstrict : InteractingSLE.MartChar.RealFlow.gImg W y t <
                  InteractingSLE.MartChar.RealFlow.gImg W (c.w.xR (Fin.cast hlen j)) t := by
                have hsol_j := InteractingSLE.WangWu.isForwardSol_of_alive hWc hal_j
                have hord := N7_3Pocket.forward_real_order hWc hW0' t.coe_nonneg
                  (show y ∈ Side.right.ray from hy) (show c.w.xR (Fin.cast hlen j) ∈ Side.right.ray from by
                    show 0 < (1 : ℝ) * _; linarith)
                  hu hsol_j (by rw [abs_of_pos hyp, abs_of_pos (hyp.trans hgt)]; exact hgt)
                have h1 := InteractingSLE.WangWu.rightImg_sub_eq_re_fwdMap hWc hW0' t.coe_nonneg (hyp.trans hgt) hsol_j
                rw [InteractingSLE.MartChar.RealFlow.rightImg_eq_gImg hWc t.coe_nonneg hal_j] at h1
                rw [InteractingSLE.MartChar.RealFlow.rightImg_eq_gImg hWc t.coe_nonneg hal] at hflow
                have hord' : (u t).re < (QuantumZipper.fwdMap W t (c.w.xR (Fin.cast hlen j) : ℂ)).re := by
                  have h' := hord; simp only [Side.sign, one_mul] at h'
                  rw [← QuantumZipper.F1.fwdMap_eq_of_isForwardSol hsol_j ⟨t.coe_nonneg, le_rfl⟩] at h'; exact h'
                linarith
              rw [InteractingSLE.MartChar.RealFlow.rightImg_eq_gImg hWc t.coe_nonneg hal,
                  InteractingSLE.MartChar.RealFlow.rightImg_eq_gImg hWc t.coe_nonneg hal_j] at hle
              linarith
            · intro hle
              have := InteractingSLE.MartChar.RealFlow.rightImg_mono_index hWc t.coe_nonneg hle
              linarith
          have hρ : (a.reword c.w t).ρR j = c.w.ρR (Fin.cast hlen j) :=
            N15_1M.ρR_rw (a := a) (w := c.w) (t := t) j
          change (if |(a.reword c.w t).xR j| ≤ |(u t).re| then (a.reword c.w t).ρR j else 0) =
            (if |c.w.xR (Fin.cast hlen j)| ≤ |y| then c.w.ρR (Fin.cast hlen j) else 0)
          rw [hρ]; by_cases hc : |(a.reword c.w t).xR j| ≤ |(u t).re|
          · rw [if_pos hc, if_pos (hiff.1 hc)]
          · rw [if_neg hc, if_neg (mt hiff.2 hc)]
        | left =>
          have hyn : y < 0 := by have : 0 < (-1 : ℝ) * y := hy; linarith
          obtain ⟨u', hu'⟩ := (InteractingSLE.LP.exists_isForwardSol_neg_iff (W := W) (z := (y : ℂ)) (T := (t : ℝ))).2 ⟨u, hu⟩
          have hal : InteractingSLE.MartChar.RealFlow.Alive (-W) (-y) t :=
            ⟨_, InteractingSLE.WangWu.isPosSol_of_isForwardSol (Continuous.neg hWc) (by simp [hW0']) (neg_pos.2 hyn)
              (by simpa [InteractingSLE.LP.reflectC] using hu')⟩
          have hflow := InteractingSLE.WangWu.neg_rightImg_neg_sub_eq_re_fwdMap hWc hW0' t.coe_nonneg hyn hu
          rw [hfu] at hflow
          have hx_neg : (u t).re < 0 := by
            have := hal.lt_gImg (Continuous.neg hWc) ⟨t.coe_nonneg, le_rfl⟩
            rw [← InteractingSLE.MartChar.RealFlow.rightImg_eq_gImg (Continuous.neg hWc) t.coe_nonneg hal] at this
            have hneg_lt : -W t < InteractingSLE.MartChar.RealFlow.rightImg (-W) (-y) t := this
            have hflow' : -InteractingSLE.MartChar.RealFlow.rightImg (-W) (-y) t - W t = (u t).re := hflow
            linarith
          have hlen := N15_1M.length_left_rw (a := a) (w := c.w) (t := t)
          change (∑ i : Fin (a.reword c.w t).left.length,
              if |(a.reword c.w t).xL i| ≤ |(u t).re| then (a.reword c.w t).ρL i else 0) =
            (∑ i : Fin c.w.left.length, if |c.w.xL i| ≤ |y| then c.w.ρL i else 0)
          refine Finset.sum_equiv (finCongr hlen) (fun _ => by simp only [Finset.mem_univ]) fun i _ => ?_
          have hxi : (a.reword c.w t).xL i = -InteractingSLE.MartChar.RealFlow.rightImg (-W) (-c.w.xL (Fin.cast hlen i)) t - a.W t := by
            rw [N15_1M.xL_rw (a := a) (w := c.w) (t := t) i, hforceL]; rfl
          have hle0' : (a.reword c.w t).xL i ≤ 0 := hwok'.1.2.1 i
          have hle0 : c.w.xL (Fin.cast hlen i) ≤ 0 := hwok.1.2.1 (Fin.cast hlen i)
          have hiff : |(a.reword c.w t).xL i| ≤ |(u t).re| ↔ |c.w.xL (Fin.cast hlen i)| ≤ |y| := by
            rw [abs_of_nonpos hle0', abs_of_neg hx_neg, abs_of_nonpos hle0, abs_of_neg hyn, hxi, ← hflow, hWt]
            constructor
            · intro hle; by_contra hgt; push_neg at hgt
              have hal_i := InteractingSLE.Theorem14.GW2Nu.alive_of_le_point (Continuous.neg hWc) t.coe_nonneg hal hgt.le
              have hsol_i' := InteractingSLE.WangWu.isForwardSol_neg_of_alive hWc hal_i
              rw [show -((-c.w.xL (Fin.cast hlen i) : ℝ) : ℂ) = (c.w.xL (Fin.cast hlen i) : ℂ) by push_cast; ring] at hsol_i'
              have hord := N7_3Pocket.forward_real_order hWc hW0' t.coe_nonneg
                (show y ∈ Side.left.ray from hy) (show c.w.xL (Fin.cast hlen i) ∈ Side.left.ray from by
                  show 0 < (-1 : ℝ) * _; linarith)
                hu hsol_i' (by rw [abs_of_neg hyn, abs_of_neg (by linarith)]; exact hgt)
              have h1 := InteractingSLE.WangWu.neg_rightImg_neg_sub_eq_re_fwdMap hWc hW0' t.coe_nonneg (by linarith) hsol_i'
              have h1' : -InteractingSLE.MartChar.RealFlow.rightImg (-W) (-c.w.xL (Fin.cast hlen i)) t - W t =
                  (QuantumZipper.fwdMap W t (c.w.xL (Fin.cast hlen i) : ℂ)).re := h1
              have hflow' : -InteractingSLE.MartChar.RealFlow.rightImg (-W) (-y) t - W t = (u t).re := hflow
              have hord' : (QuantumZipper.fwdMap W t (c.w.xL (Fin.cast hlen i) : ℂ)).re < (u t).re := by
                have h' := hord; simp only [Side.sign, neg_mul, one_mul] at h'
                rw [← QuantumZipper.F1.fwdMap_eq_of_isForwardSol hsol_i' ⟨t.coe_nonneg, le_rfl⟩] at h'; linarith
              linarith
            · intro hle
              have hmono : InteractingSLE.MartChar.RealFlow.rightImg (-W) (-c.w.xL (Fin.cast hlen i)) t ≤
                  InteractingSLE.MartChar.RealFlow.rightImg (-W) (-y) t :=
                InteractingSLE.MartChar.RealFlow.rightImg_mono_index (Continuous.neg hWc) t.coe_nonneg hle
              have hflow' : -InteractingSLE.MartChar.RealFlow.rightImg (-W) (-y) t - W t = (u t).re := hflow
              linarith
          have hρ : (a.reword c.w t).ρL i = c.w.ρL (Fin.cast hlen i) :=
            N15_1M.ρL_rw (a := a) (w := c.w) (t := t) i
          change (if |(a.reword c.w t).xL i| ≤ |(u t).re| then (a.reword c.w t).ρL i else 0) =
            (if |c.w.xL (Fin.cast hlen i)| ≤ |y| then c.w.ρL (Fin.cast hlen i) else 0)
          rw [hρ]; by_cases hc : |(a.reword c.w t).xL i| ≤ |(u t).re|
          · rw [if_pos hc, if_pos (hiff.1 hc)]
          · rw [if_neg hc, if_neg (mt hiff.2 hc)]
      -- 3. `e_s = 0` (`s`-edge of the hull is at `0` because `¬ (a.reword c.w t).ready` forces `(a.reword c.w t).cum s 0 ≤ -2`,
      -- so at least one index on side `s` sits at `0`!)
      have he_s_zero : match s with
          | .right => InteractingSLE.MartChar.RealFlow.rightImg W 0 t - a.W t = 0
          | .left => -InteractingSLE.MartChar.RealFlow.rightImg (-W) 0 t - a.W t = 0 := by
        have hcum_s0 : (a.reword c.w t).cum s 0 ≤ -2 := by
          have hav_gt : -2 < avoid k := by unfold avoid; linarith [hk.1]
          have hsum_eq : ∀ d : Side,
              (∑ i ∈ Finset.univ.filter (fun i => (((a.reword c.w t).atSide d).get i).1 = 0),
                (((a.reword c.w t).atSide d).get i).2) = (a.reword c.w t).cum d 0 := fun d => by
            unfold Word.cum; rw [Finset.sum_filter]
            exact Finset.sum_congr rfl fun i _ => by simp [abs_nonpos_iff]
          by_contra hgt; push_neg at hgt
          apply hnr_rw; refine ⟨hwok'.1, ?_⟩
          simp only [ForceWord.ThresholdCondition, not_or, not_le]
          rw [show (∑ i ∈ Finset.univ.filter (fun i => (a.reword c.w t).xL i = 0), (a.reword c.w t).ρL i) =
                (a.reword c.w t).cum .left 0 from hsum_eq .left,
              show (∑ j ∈ Finset.univ.filter (fun j => (a.reword c.w t).xR j = 0), (a.reword c.w t).ρR j) =
                (a.reword c.w t).cum .right 0 from hsum_eq .right]
          cases s
          · exact ⟨hgt, hav_gt.trans_le (hwok'.2 0 le_rfl)⟩
          · exact ⟨hav_gt.trans_le (hwok'.2 0 le_rfl), hgt⟩
        have hex_zero : ∃ i : Fin ((a.reword c.w t).atSide s).length, (((a.reword c.w t).atSide s).get i).1 = 0 := by
          by_contra hnone; push_neg at hnone
          have h0 : (a.reword c.w t).cum s 0 = 0 := by
            unfold Word.cum; refine Finset.sum_eq_zero fun i _ => if_neg ?_
            exact not_le.2 (abs_pos.2 (hnone i))
          linarith
        cases s with
        | right =>
          obtain ⟨j, hj0⟩ := hex_zero
          have hge : 0 ≤ c.w.xR (Fin.cast (N15_1M.length_right_rw (a := a) (w := c.w) (t := t)) j) := hwok.1.2.2.2 _
          have h1 : InteractingSLE.MartChar.RealFlow.rightImg W (c.w.xR (Fin.cast (N15_1M.length_right_rw (a := a) (w := c.w) (t := t)) j)) t - a.W t = 0 := by
            have hj0' : (a.reword c.w t).xR j = 0 := hj0
            rwa [N15_1M.xR_rw (a := a) (w := c.w) (t := t) j, hforceR] at hj0'
          have hle1 : a.W t ≤ InteractingSLE.MartChar.RealFlow.rightImg W 0 t :=
            hWt ▸ InteractingSLE.MartChar.RealFlow.le_rightImg hWc 0 t.coe_nonneg
          have hle2 : InteractingSLE.MartChar.RealFlow.rightImg W 0 t ≤
              InteractingSLE.MartChar.RealFlow.rightImg W (c.w.xR (Fin.cast (N15_1M.length_right_rw (a := a) (w := c.w) (t := t)) j)) t :=
            InteractingSLE.MartChar.RealFlow.rightImg_mono_index hWc t.coe_nonneg hge
          linarith
        | left =>
          obtain ⟨i, hi0⟩ := hex_zero
          have hge : 0 ≤ -c.w.xL (Fin.cast (N15_1M.length_left_rw (a := a) (w := c.w) (t := t)) i) := neg_nonneg.2 (hwok.1.2.1 _)
          have h1 : -InteractingSLE.MartChar.RealFlow.rightImg (-W) (-c.w.xL (Fin.cast (N15_1M.length_left_rw (a := a) (w := c.w) (t := t)) i)) t - a.W t = 0 := by
            have hi0' : (a.reword c.w t).xL i = 0 := hi0
            rwa [N15_1M.xL_rw (a := a) (w := c.w) (t := t) i, hforceL] at hi0'
          have hle1 : -a.W t ≤ InteractingSLE.MartChar.RealFlow.rightImg (-W) 0 t := by
            simpa [hWt] using InteractingSLE.MartChar.RealFlow.le_rightImg (Continuous.neg hWc) 0 t.coe_nonneg
          have hle2 : InteractingSLE.MartChar.RealFlow.rightImg (-W) 0 t ≤
              InteractingSLE.MartChar.RealFlow.rightImg (-W) (-c.w.xL (Fin.cast (N15_1M.length_left_rw (a := a) (w := c.w) (t := t)) i)) t :=
            InteractingSLE.MartChar.RealFlow.rightImg_mono_index (Continuous.neg hWc) t.coe_nonneg hge
          linarith
      -- 4. Define `e_opp` and `y_star'`, prove `e_opp ∈ s.opp.ray`, `y_star' ∈ s.opp.ray`, `a.zipChart t (realPt e_opp) = pt 0`,
      -- and `c'.chart (realPt y_star') = pt 0`!
      let e_opp : ℝ := match s.opp with
        | .right => InteractingSLE.MartChar.RealFlow.rightImg W 0 t - a.W t
        | .left => -InteractingSLE.MartChar.RealFlow.rightImg (-W) 0 t - a.W t
      let y_star' : ℝ := if y_star = 0 then e_opp else match s.opp with
        | .right => InteractingSLE.MartChar.RealFlow.rightImg W y_star t - a.W t
        | .left => -InteractingSLE.MartChar.RealFlow.rightImg (-W) (-y_star) t - a.W t
      have he_opp_ray : e_opp ∈ s.opp.ray := by
        cases s with
        | left =>
          show 0 < (1 : ℝ) * (InteractingSLE.MartChar.RealFlow.rightImg W 0 t - a.W t)
          have hle : a.W t ≤ InteractingSLE.MartChar.RealFlow.rightImg W 0 t :=
            hWt ▸ InteractingSLE.MartChar.RealFlow.le_rightImg hWc 0 t.coe_nonneg
          have hne : InteractingSLE.MartChar.RealFlow.rightImg W 0 t ≠ a.W t := fun heq => by
            obtain ⟨him, hre⟩ := InteractingSLE.Restart.FlowStopIdentLL.real_tip_of_rightImg_eq
              hWc hW0' t.coe_nonneg hB htip (hWt.symm ▸ heq)
            rcases eq_or_lt_of_le hre with h0 | hpos
            · have hη0 : a.η t = 0 := Complex.ext h0.symm him
              have hfin0 : a.path.finish = a.path.start := by
                have hgood := PathMeasurable.good_of_generated hgen
                rw [PathMeasurable.path_eq_raw hgood, N4_3Rep.finish_ofRaw, N4_3Rep.start_ofRaw,
                  PathMeasurable.raw_apply, if_pos hgood, PathMeasurable.raw_apply, if_pos hgood]
                change a.fromTime 1 = a.fromTime 0
                unfold Stage.fromTime Stage.endPoint
                rw [if_neg (lt_irrefl (1 : ℝ)), if_neg htop, if_pos (show (0 : ℝ) < 1 by norm_num),
                  zero_div, Real.toNNReal_zero, hgen.1.1]
                exact congrArg pt hη0
              exact zero_ne_one (hasimp unitInterval.zero_mem unitInterval.one_mem hfin0.symm)
            · exact Set.disjoint_left.1 hadisj
                (by rw [ha_track_eq]; exact ⟨a.η t, ⟨t, ⟨bot_le, le_rfl⟩, rfl⟩, rfl⟩)
                ⟨(a.η t).re, by show 0 < (1 : ℝ) * (a.η t).re; linarith,
                  show pt (((a.η t).re : ℝ) : ℂ) = pt (a.η t) from congrArg pt (Complex.ext rfl (by simp [him]))⟩
          linarith [lt_of_le_of_ne hle hne.symm]
        | right =>
          show 0 < (-1 : ℝ) * (-InteractingSLE.MartChar.RealFlow.rightImg (-W) 0 t - a.W t)
          have hle : -a.W t ≤ InteractingSLE.MartChar.RealFlow.rightImg (-W) 0 t := by
            simpa [hWt] using InteractingSLE.MartChar.RealFlow.le_rightImg (Continuous.neg hWc) 0 t.coe_nonneg
          have hη' := InteractingSLE.Theorem14.SB.Vo.isLoewnerTraceLT_reflect hη
          have hB' := InteractingSLE.TraceClose.hasBdryLimits_of_isLoewnerTraceLT hη' (Continuous.neg hWc) (by simp [hW0'])
            (NNReal.coe_pos.2 ht_pos) (InteractingSLE.LP.continuous_reflectC.continuousOn.comp hηc fun _ _ => mem_univ _)
          have htip' : extendFrom QH (QuantumZipper.fwdMapInv (-W) t) 0 = InteractingSLE.LP.reflectC (a.η t) := by
            simpa only [Real.toNNReal_coe] using InteractingSLE.TraceClose.extendFrom_zero_eq hη' (Continuous.neg hWc) (by simp [hW0'])
              (NNReal.coe_pos.2 ht_pos) (InteractingSLE.LP.continuous_reflectC.continuousOn.comp hηc fun _ _ => mem_univ _)
          have hne : InteractingSLE.MartChar.RealFlow.rightImg (-W) 0 t ≠ -a.W t := fun heq => by
            obtain ⟨him, hre⟩ := InteractingSLE.Restart.FlowStopIdentLL.real_tip_of_rightImg_eq
              (Continuous.neg hWc) (by simp [hW0']) t.coe_nonneg hB' htip' (by simpa [hWt] using heq)
            simp only [InteractingSLE.LP.reflectC, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im,
              neg_eq_zero, Left.nonneg_neg_iff] at him hre
            rcases eq_or_lt_of_le hre with h0 | hneg
            · have hη0 : a.η t = 0 := Complex.ext h0 him
              have hfin0 : a.path.finish = a.path.start := by
                have hgood := PathMeasurable.good_of_generated hgen
                rw [PathMeasurable.path_eq_raw hgood, N4_3Rep.finish_ofRaw, N4_3Rep.start_ofRaw,
                  PathMeasurable.raw_apply, if_pos hgood, PathMeasurable.raw_apply, if_pos hgood]
                change a.fromTime 1 = a.fromTime 0
                unfold Stage.fromTime Stage.endPoint
                rw [if_neg (lt_irrefl (1 : ℝ)), if_neg htop, if_pos (show (0 : ℝ) < 1 by norm_num),
                  zero_div, Real.toNNReal_zero, hgen.1.1]
                exact congrArg pt hη0
              exact zero_ne_one (hasimp unitInterval.zero_mem unitInterval.one_mem hfin0.symm)
            · exact Set.disjoint_left.1 hadisj
                (by rw [ha_track_eq]; exact ⟨a.η t, ⟨t, ⟨bot_le, le_rfl⟩, rfl⟩, rfl⟩)
                ⟨(a.η t).re, by show 0 < (-1 : ℝ) * (a.η t).re; linarith,
                  show pt (((a.η t).re : ℝ) : ℂ) = pt (a.η t) from congrArg pt (Complex.ext rfl (by simp [him]))⟩
          linarith [lt_of_le_of_ne hle hne.symm]
      have he_opp_le_ystar' : s.opp.sign * e_opp ≤ s.opp.sign * y_star' := by
        dsimp only [y_star']; split_ifs with hy0
        · exact le_rfl
        · have hyr : y_star ∈ s.opp.ray := hy_star.1.resolve_left hy0
          cases s with
          | left =>
            have hyp : 0 < y_star := by simpa [Side.opp, Side.ray, Side.sign] using hyr
            have := InteractingSLE.MartChar.RealFlow.rightImg_mono_index hWc t.coe_nonneg hyp.le
            simp only [Side.opp, Side.sign, one_mul, e_opp]; linarith
          | right =>
            have hyn : y_star < 0 := by have : 0 < (-1 : ℝ) * y_star := hyr; linarith
            have := InteractingSLE.MartChar.RealFlow.rightImg_mono_index (Continuous.neg hWc) t.coe_nonneg (neg_nonneg.2 hyn.le)
            simp only [Side.opp, Side.sign, neg_mul, one_mul, e_opp]; linarith
      have hy_star'_ray : y_star' ∈ s.opp.ray := lt_of_lt_of_le he_opp_ray he_opp_le_ystar'
      have ha_e_opp_zero : a.zipChart t (realPt e_opp) = pt 0 := by
        rw [hZ_real]; congr 1
        -- Approach `0` along `y_n = s.opp.sign * (1 / (n + 1))` (all alive by `hopp_alive`), whose forward images tend to `e_opp`!
        let yn : ℕ → ℝ := fun n => s.opp.sign * (1 / ((n : ℝ) + 1))
        have hyn_ray : ∀ n, yn n ∈ s.opp.ray := fun n => by
          show 0 < s.opp.sign * (s.opp.sign * (1 / ((n : ℝ) + 1)))
          rw [← mul_assoc, Side.sign_sq, one_mul]; positivity
        have hyn_tend : Tendsto (fun n => (yn n : ℂ)) atTop (𝓝 (0 : ℂ)) := by
          have h1 : Tendsto yn atTop (𝓝 0) := by
            have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul s.opp.sign
            simpa only [mul_zero, yn, one_div] using this
          exact (Complex.continuous_ofReal.continuousAt.tendsto.comp h1).trans (by simp)
        let xn : ℕ → ℝ := fun n => (QuantumZipper.fwdMap W t (yn n : ℂ)).re
        have hxn_ext : ∀ n, extendFrom QH (a.unzip t) (xn n : ℂ) = (yn n : ℂ) := fun n => by
          obtain ⟨u, hu⟩ := hopp_alive (yn n) (hyn_ray n)
          have h1 := InteractingSLE.Sec7.SideHeight.extendFrom_eq_of_isForwardSol' hB hWc hW0' t.coe_nonneg
            (show (yn n : ℂ) ∈ QuantumZipper.Hbar by simp [QuantumZipper.Hbar]) hu
          have h2 : u t = (xn n : ℂ) := by
            have hfu := QuantumZipper.F1.fwdMap_eq_of_isForwardSol hu ⟨t.coe_nonneg, le_rfl⟩
            have him := QuantumZipper.im_isForwardSol_real hWc t.coe_nonneg hu t ⟨t.coe_nonneg, le_rfl⟩
            exact Complex.ext (by simp [xn, hfu]) (by simp [him])
          rwa [h2] at h1
        have hxn_tend : Tendsto (fun n => (xn n : ℂ)) atTop (𝓝[QuantumZipper.Hbar] (e_opp : ℂ)) := by
          refine tendsto_nhdsWithin_iff.2 ⟨Complex.continuous_ofReal.continuousAt.tendsto.comp ?_,
            Eventually.of_forall fun n => by simp [QuantumZipper.Hbar]⟩
          cases s with
          | left =>
            have h1 : ∀ n, e_opp ≤ xn n ∧ xn n ≤ e_opp + 1 / ((n : ℝ) + 1) := fun n => by
              obtain ⟨u, hu⟩ := hopp_alive (yn n) (hyn_ray n)
              have hyp : 0 < yn n := by simpa [yn, Side.opp, Side.sign] using (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
              have hfl := InteractingSLE.WangWu.rightImg_sub_eq_re_fwdMap hWc hW0' t.coe_nonneg hyp hu
              have hle1 := InteractingSLE.MartChar.RealFlow.rightImg_mono_index hWc t.coe_nonneg hyp.le
              have hle2 := InteractingSLE.Restart.FlowStopIdentLL.rightImg_le_add_index hWc t.coe_nonneg hyp.le
              have hyn_eq : yn n = 1 / ((n : ℝ) + 1) := by simp [yn, Side.opp, Side.sign]
              dsimp only [xn, e_opp, Side.opp]; rw [← hWt]; rw [sub_zero] at hle2; constructor <;> linarith
            exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
              (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add e_opp)
              (fun n => (h1 n).1) (fun n => (h1 n).2)
          | right =>
            have h1 : ∀ n : ℕ, e_opp - 1 / ((n : ℝ) + 1) ≤ xn n ∧ xn n ≤ e_opp := fun n => by
              obtain ⟨u, hu⟩ := hopp_alive (yn n) (hyn_ray n)
              have hyn_lt : yn n < 0 := by
                dsimp only [yn, Side.opp, Side.sign]
                have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
                linarith
              have hfl := InteractingSLE.WangWu.neg_rightImg_neg_sub_eq_re_fwdMap hWc hW0' t.coe_nonneg hyn_lt hu
              have hle1 := InteractingSLE.MartChar.RealFlow.rightImg_mono_index (Continuous.neg hWc) t.coe_nonneg (neg_nonneg.2 hyn_lt.le)
              have hle2 := InteractingSLE.Restart.FlowStopIdentLL.rightImg_le_add_index (Continuous.neg hWc) t.coe_nonneg (neg_nonneg.2 hyn_lt.le)
              have hyn_eq : -yn n = 1 / ((n : ℝ) + 1) := by simp [yn, Side.opp, Side.sign]
              have hle1' : InteractingSLE.MartChar.RealFlow.rightImg (-W) 0 t ≤
                  InteractingSLE.MartChar.RealFlow.rightImg (-W) (-yn n) t := hle1
              have hle2' : InteractingSLE.MartChar.RealFlow.rightImg (-W) (-yn n) t ≤
                  InteractingSLE.MartChar.RealFlow.rightImg (-W) 0 t + 1 / ((n : ℝ) + 1) := by
                have h2 := hle2; rw [sub_zero] at h2; rw [← hyn_eq]; exact h2
              have hfl' : -InteractingSLE.MartChar.RealFlow.rightImg (-W) (-yn n) t - W t = xn n := hfl
              dsimp only [e_opp, Side.opp]; rw [← hWt]; constructor <;> linarith
            exact tendsto_of_tendsto_of_tendsto_of_le_of_le
              (by simpa using (tendsto_const_nhds (x := e_opp)).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
              tendsto_const_nhds (fun n => (h1 n).1) (fun n => (h1 n).2)
        have hlim := (hB.continuousOn (e_opp : ℂ) (by simp [QuantumZipper.Hbar])).tendsto.comp hxn_tend
        exact tendsto_nhds_unique (hlim.congr (fun n => hxn_ext n)) hyn_tend
      have ha_ystar'_eq : a.zipChart t (realPt y_star') = realPt y_star := by
        dsimp only [y_star']; split_ifs with hy0
        · subst hy0; exact ha_e_opp_zero
        · rw [hZ_real]; congr 1
          have hyr : y_star ∈ s.opp.ray := hy_star.1.resolve_left hy0
          obtain ⟨u, hu⟩ := hopp_alive y_star hyr
          have h1 := InteractingSLE.Sec7.SideHeight.extendFrom_eq_of_isForwardSol' hB hWc hW0' t.coe_nonneg
            (show (y_star : ℂ) ∈ QuantumZipper.Hbar by simp [QuantumZipper.Hbar]) hu
          have h2 : u t = ((match s.opp with
              | .right => InteractingSLE.MartChar.RealFlow.rightImg W y_star t - a.W t
              | .left => -InteractingSLE.MartChar.RealFlow.rightImg (-W) (-y_star) t - a.W t : ℝ) : ℂ) := by
            have hfu := QuantumZipper.F1.fwdMap_eq_of_isForwardSol hu ⟨t.coe_nonneg, le_rfl⟩
            have him := QuantumZipper.im_isForwardSol_real hWc t.coe_nonneg hu t ⟨t.coe_nonneg, le_rfl⟩
            refine Complex.ext ?_ (by simp [him])
            cases s with
            | left =>
              have hyp : 0 < y_star := by simpa [Side.opp, Side.ray, Side.sign] using hyr
              have hfl := InteractingSLE.WangWu.rightImg_sub_eq_re_fwdMap hWc hW0' t.coe_nonneg hyp hu
              rw [hfu, hWt] at hfl; exact hfl.symm
            | right =>
              have hyn : y_star < 0 := by have : 0 < (-1 : ℝ) * y_star := hyr; linarith
              have hfl := InteractingSLE.WangWu.neg_rightImg_neg_sub_eq_re_fwdMap hWc hW0' t.coe_nonneg hyn hu
              rw [hfu, hWt] at hfl; exact hfl.symm
          rwa [h2] at h1
      -- 5. Opposite-side points beyond `e_opp` (and `s`-side points on `s.ray`) have live real preimages!
      have hopp_beyond_live : ∀ x : ℝ, s.opp.sign * (x - e_opp) > 0 →
          ∃ y ∈ s.opp.ray, extendFrom QH (a.unzip t) (x : ℂ) = (y : ℂ) ∧
            ∃ u : ℝ → ℂ, QuantumZipper.IsForwardSol W (y : ℂ) t u ∧ u t = (x : ℂ) := fun x hx => by
        have hxr : x ∈ s.opp.ray := by
          have he : 0 < s.opp.sign * e_opp := he_opp_ray
          show 0 < s.opp.sign * x; rw [mul_sub] at hx; linarith
        have hoff : extendFrom QH (a.unzip t) (x : ℂ) ∉ a.track t := by
          cases s with
          | left => exact N42_1NewBank.right_edge_off hgen hW hW0 ht_pos ht_eq.le (by simpa [e_opp, Side.opp, Side.sign] using hx)
          | right => exact N42_1NewBank.left_edge_off hgen hW hW0 ht_pos ht_eq.le (by
              have h' : 0 < (-1 : ℝ) * (x - (-InteractingSLE.MartChar.RealFlow.rightImg (-W) 0 t - a.W t)) := hx
              change x < -InteractingSLE.MartChar.RealFlow.rightImg (-W) 0 t - a.W t; linarith)
        exact N7_3Pocket.inverse_live hgen hW hW0 ht_pos ht_eq.le hxr hoff
      have hs_ray_live : ∀ x : ℝ, x ∈ s.ray →
          ∃ y ∈ s.ray, extendFrom QH (a.unzip t) (x : ℂ) = (y : ℂ) ∧ (y : ℂ) ∉ a.track t ∧
            ∃ u : ℝ → ℂ, QuantumZipper.IsForwardSol W (y : ℂ) t u ∧ u t = (x : ℂ) := fun x hx => by
        have hoff : extendFrom QH (a.unzip t) (x : ℂ) ∉ a.track t := by
          cases s with
          | right =>
            have hxp : 0 < x := by simpa [Side.ray, Side.sign] using hx
            exact N42_1NewBank.right_edge_off hgen hW hW0 ht_pos ht_eq.le (by
              have he : InteractingSLE.MartChar.RealFlow.rightImg W 0 t - a.W t = 0 := he_s_zero
              change InteractingSLE.MartChar.RealFlow.rightImg W 0 t - a.W t < x; linarith)
          | left =>
            have hxn : x < 0 := by have : 0 < (-1 : ℝ) * x := hx; linarith
            exact N42_1NewBank.left_edge_off hgen hW hW0 ht_pos ht_eq.le (by
              have he : -InteractingSLE.MartChar.RealFlow.rightImg (-W) 0 t - a.W t = 0 := he_s_zero
              change x < -InteractingSLE.MartChar.RealFlow.rightImg (-W) 0 t - a.W t; linarith)
        obtain ⟨y, hy, hyEq, u, hu, hux⟩ := N7_3Pocket.inverse_live hgen hW hW0 ht_pos ht_eq.le hx hoff
        exact ⟨y, hy, hyEq, hyEq ▸ hoff, u, hu, hux⟩
      -- 6. Holomorphicity, injectivity, image, argument lift, and field identity for `c.chart ∘ a.zipChart t`!
      have hud : DifferentiableOn ℂ (a.unzip t) QH := QuantumZipper.RS.differentiableOn_fwdMapInv hWc hW0' t.coe_nonneg
      have hum : MapsTo (a.unzip t) QH QH := fun z hz => QuantumZipper.RS.fwdMapInv_mem_H hWc hW0' t.coe_nonneg hz
      have hui : InjOn (a.unzip t) QH := fun z₁ h1 z₂ h2 he => by
        have := congrArg (QuantumZipper.fwdMap W t) he
        change QuantumZipper.fwdMap W t (QuantumZipper.fwdMapInv W t z₁) = QuantumZipper.fwdMap W t (QuantumZipper.fwdMapInv W t z₂) at this
        rwa [QuantumZipper.RS.fwdMap_fwdMapInv hWc hW0' t.coe_nonneg h1,
             QuantumZipper.RS.fwdMap_fwdMapInv hWc hW0' t.coe_nonneg h2] at this
      have hlc_comp : EqOn (localCoord (c.chart ∘ a.zipChart t)) (localCoord c.chart ∘ a.unzip t) QH := fun z hz => by
        show value (c.chart (a.zipChart t (pt z))) = value (c.chart (pt (a.unzip t z)))
        rw [hzc.2.2.1 z hz]
      have hdiff' : DifferentiableOn ℂ (localCoord (c.chart ∘ a.zipChart t)) QH :=
        (hdiff.comp hud hum).congr hlc_comp
      have hinj' : InjOn (localCoord (c.chart ∘ a.zipChart t)) QH := fun z₁ h1 z₂ h2 he => by
        rw [hlc_comp h1, hlc_comp h2] at he; exact hui h1 h2 (hinj (hum h1) (hum h2) he)
      have hdom' : localCoord (c.chart ∘ a.zipChart t) '' QH = QH \ InteractingSLE.fillH (c.past.join d).finiteTrace := by
        have hEqImg : localCoord (c.chart ∘ a.zipChart t) '' QH = localCoord c.chart '' (QH \ InteractingSLE.fillH (a.track t)) := by
          rw [image_congr hlc_comp, image_comp, ← hfill_a]
          change localCoord c.chart '' (QuantumZipper.fwdMapInv W t '' QH) = _
          rw [QuantumZipper.RS.image_fwdMapInv_H hWc hW0' t.coe_nonneg]
        rw [hEqImg]
        have htr_a_cpt : IsCompact (a.track t) := isCompact_Icc.image (N2_5.continuous_eta_of_generated hgen)
        have htr_j_cpt : IsCompact (c.past.join d).finiteTrace := by
          -- `c.past.join d` misses `pole`!
          have hno_p : pole ∉ (c.past.join d).trace := by
            rw [N7_3Pocket.trace_join (hfin_c.trans hd_start.symm)]
            rintro (h1 | ⟨r, hr, h2⟩)
            · exact hgeom.pole_not_mem hnd h1
            · have hp_mem : pole ∈ d.trace := ⟨r, hr, h2⟩
              rw [N7_3Base.curve_trace_map isClosed_closure.isCompact hcont ha_cl] at hp_mem
              obtain ⟨q, ⟨rq, hrq, rfl⟩, h2'⟩ := hp_mem
              rcases ha_cases rq hrq with hr0 | hrp | ⟨w, hw, hrH⟩ | ⟨x, hx, hrR⟩
              · exact hgeom.finite_on_cl hnd 0 (by simp) (by rwa [hr0] at h2')
              · exact ha_no_pole ⟨rq, hrq, hrp⟩
              · exact hgeom.finite_on_cl hnd w (le_of_lt hw) (by rwa [← hrH] at h2')
              · exact hgeom.finite_on_cl hnd (x : ℂ) (by simp) (by rwa [← hrR] at h2')
          have hcpt : IsCompact (c.past.join d).trace := isCompact_Icc.image (N17_2Window.continuous_run _)
          have hval_c : ContinuousOn value (c.past.join d).trace := fun p hp =>
            (N4_5.continuousAt_value (fun h => hno_p (h ▸ hp))).continuousWithinAt
          have hEqV : (c.past.join d).finiteTrace = value '' (c.past.join d).trace := by
            ext z; constructor
            · intro hz; exact ⟨pt z, hz, rfl⟩
            · rintro ⟨p, hp, rfl⟩; show pt (value p) ∈ (c.past.join d).trace
              rw [N17_2Chart.pt_value (fun h => hno_p (h ▸ hp))]; exact hp
          rw [hEqV]; exact hcpt.image_of_continuousOn hval_c
        have hdom_a_conn : IsPreconnected (QH \ InteractingSLE.fillH (a.track t)) := by
          rw [← hfill_a, ← QuantumZipper.RS.image_fwdMapInv_H hWc hW0' t.coe_nonneg]
          exact N4_1.isConnected_H.isPreconnected.image _ hud.continuousOn
        -- Unboundedness of `U := localCoord c.chart '' (QH \ fillH (a.track t))`:
        have hU_unbdd : ¬ Bornology.IsBounded (localCoord c.chart '' (QH \ InteractingSLE.fillH (a.track t))) := by
          intro hbdd
          obtain ⟨R, hR⟩ := hbdd.subset_ball (0 : ℂ)
          obtain ⟨Ra, hRa⟩ := htr_a_cpt.isBounded.subset_ball (0 : ℂ)
          have hlim_inf : Tendsto (fun n : ℕ => c.chart (pt (((max Ra 0 + 1 + n : ℝ) : ℂ) * I))) atTop (𝓝 pole) := by
            rw [← hpole]
            refine (hcont _ N1_1.pole_mem_closure_half).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_,
              Eventually.of_forall fun n => subset_closure ⟨_, by
                show 0 < (((max Ra 0 + 1 + n : ℝ) : ℂ) * I).im; simp; positivity, rfl⟩⟩)
            have ht1 : Tendsto (fun n : ℕ => ((max Ra 0 + 1 + n : ℝ) : ℂ) * I) atTop (Filter.coclosedCompact ℂ) := by
              rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
              refine tendsto_atTop_mono (fun n => ?_) (tendsto_natCast_atTop_atTop (R := ℝ))
              simp only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
                abs_of_pos (show (0 : ℝ) < max Ra 0 + 1 + n by positivity)]
              linarith [le_max_right Ra 0]
            exact OnePoint.tendsto_coe_infty.comp ht1
          have hmem_nhds : ({p : Sph | p = pole ∨ R < ‖value p‖}) ∈ 𝓝 pole := by
            have hcomp : IsCompact (pt '' Metric.closedBall (0 : ℂ) R) :=
              (isCompact_closedBall 0 R).image OnePoint.continuous_coe
            have hopen : IsOpen (pt '' Metric.closedBall (0 : ℂ) R)ᶜ := hcomp.isClosed.isOpen_compl
            refine Filter.mem_of_superset (hopen.mem_nhds fun ⟨z, _, hz⟩ => OnePoint.coe_ne_infty z hz) fun p hp => ?_
            by_cases hp0 : p = pole
            · exact Or.inl hp0
            · right; by_contra hle; push_neg at hle
              exact hp ⟨value p, by simpa [Metric.mem_closedBall, dist_eq_norm] using hle, N17_2Chart.pt_value hp0⟩
          obtain ⟨n, hn⟩ := (hlim_inf.eventually hmem_nhds).exists
          let zn : ℂ := ((max Ra 0 + 1 + n : ℝ) : ℂ) * I
          have hzn_H : zn ∈ QH := by show 0 < zn.im; simp [zn]; positivity
          have hzn_not : zn ∉ InteractingSLE.fillH (a.track t) := by
            intro hf
            have h1 := InteractingSLE.fillH_subset_closedBall_zero (r := max Ra 0 + 1 / 2)
              (fun w hw => by
                rw [htr_a_cpt.isClosed.closure_eq] at hw
                have := Metric.mem_ball.1 (hRa hw); rw [Metric.mem_closedBall]; linarith [le_max_left Ra 0]) hf
            rw [Metric.mem_closedBall, dist_zero_right] at h1
            have h2 : ‖zn‖ = max Ra 0 + 1 + n := by
              simp only [zn, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
                abs_of_pos (show (0 : ℝ) < max Ra 0 + 1 + n by positivity)]
            linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
          have hne_p : c.chart (pt zn) ≠ pole := hgeom.finite_on_cl hnd zn (le_of_lt hzn_H)
          have hgt_R : R < ‖localCoord c.chart zn‖ := hn.resolve_left hne_p
          have hlt_R : ‖localCoord c.chart zn‖ < R := by
            simpa [Metric.mem_ball, dist_zero_right] using hR ⟨zn, ⟨hzn_H, hzn_not⟩, rfl⟩
          linarith
        refine subset_antisymm ?_ ?_
        · -- `⊆`: `U` is preconnected, unbounded, and contained in `QH \ (c.past.join d).finiteTrace`!
          have hU_sub : localCoord c.chart '' (QH \ InteractingSLE.fillH (a.track t)) ⊆ QH \ (c.past.join d).finiteTrace := by
            rintro _ ⟨z, ⟨hzH, hznot⟩, rfl⟩
            have hw : localCoord c.chart z ∈ QH \ InteractingSLE.fillH c.past.finiteTrace := hdom ▸ mem_image_of_mem _ hzH
            refine ⟨hw.1, fun htr => ?_⟩
            have htr' : pt (localCoord c.chart z) ∈ (c.past.join d).trace := htr
            rw [N7_3Pocket.trace_join (hfin_c.trans hd_start.symm)] at htr'
            rcases htr' with h1 | h2_tr
            · exact hw.2 (N7_3Base.mem_fillH_of_mem ⟨hw.1, h1⟩)
            · rw [hd_raw, N4_1.trace_ofRaw] at h2_tr; obtain ⟨r, h2⟩ := h2_tr
              dsimp only [pAct, ContinuousMap.coe_mk] at h2
              rcases ha_cases r r.2 with hr0 | hrp | ⟨w, hwH, hrH⟩ | ⟨x, hx, hrR⟩
              · rw [hr0, ← hfin_c] at h2
                have hf_mem : pt (localCoord c.chart z) ∈ c.past.trace := h2 ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
                exact hw.2 (N7_3Base.mem_fillH_of_mem ⟨hw.1, hf_mem⟩)
              · exact ha_no_pole ⟨r, r.2, hrp⟩
              · have hpt_w : c.chart (pt w) = pt (localCoord c.chart w) :=
                  (N17_2Chart.pt_value (hgeom.finite_on_cl hnd w (le_of_lt hwH))).symm
                rw [← hrH, hpt_w] at h2
                have hzw : w = z := hinj hwH hzH (OnePoint.coe_injective h2)
                have hw_tr : w ∈ a.track t := by
                  have : pt w ∈ pt '' a.track t := ha_track_eq ▸ ⟨r, r.2, hrH.symm⟩
                  obtain ⟨u', hu', hu'w⟩ := this; rwa [OnePoint.coe_injective hu'w] at hu'
                exact hznot (N7_3Base.mem_fillH_of_mem ⟨hzH, hzw ▸ hw_tr⟩)
              · obtain ⟨y, _, hy⟩ := hs_ray x hx
                rw [← hrR, ← hy] at h2
                have := OnePoint.coe_injective h2; rw [← this] at hw; simp [QuantumZipper.H] at hw
          have hU_conn : IsPreconnected (localCoord c.chart '' (QH \ InteractingSLE.fillH (a.track t))) :=
            hdom_a_conn.image _ (hdiff.continuousOn.mono fun _ h => h.1)
          intro w hw
          refine ⟨(hU_sub hw).1, fun hfill => ?_⟩
          rcases hfill.2 with hcl | hbd
          · exact (hU_sub hw).2 (htr_j_cpt.isClosed.closure_eq ▸ hcl)
          · have hsub_cc := hU_conn.subset_connectedComponentIn hw
              (show localCoord c.chart '' (QH \ InteractingSLE.fillH (a.track t)) ⊆ QH \ closure (c.past.join d).finiteTrace from
                fun w' hw' => ⟨(hU_sub hw').1, by simpa [htr_j_cpt.isClosed.closure_eq] using (hU_sub hw').2⟩)
            exact hU_unbdd (hbd.subset hsub_cc)
        · -- `⊇`: pull `V := QH \ fillH (c.past.join d).finiteTrace` back via `(localCoord c.chart)⁻¹`!
          have hV_sub_dom : QH \ InteractingSLE.fillH (c.past.join d).finiteTrace ⊆ localCoord c.chart '' QH := fun w hw => by
            rw [hdom]; refine ⟨hw.1, fun hf => hw.2 (InteractingSLE.fillH_mono ?_ hf)⟩
            intro z hz; show pt z ∈ (c.past.join d).trace
            rw [N7_3Pocket.trace_join (hfin_c.trans hd_start.symm)]; exact Or.inl hz
          have hbij : SupercriticalConformalCovariance.IsConformalBijection (localCoord c.chart) QH (localCoord c.chart '' QH) :=
            ⟨hdiff, hinj.bijOn_image⟩
          have hinv_bij := InteractingSLE.isConformalBijection_invFunOn N1_1.isOpen_H hbij
          let g := Function.invFunOn (localCoord c.chart) QH
          have hg_maps : MapsTo g (QH \ InteractingSLE.fillH (c.past.join d).finiteTrace) (QH \ a.track t) := fun w hw => by
            have hgw_H : g w ∈ QH := hinv_bij.2.1 (hV_sub_dom hw)
            have hfg : localCoord c.chart (g w) = w := hbij.2.surjOn.rightInvOn_invFunOn (hV_sub_dom hw)
            refine ⟨hgw_H, fun htr => ?_⟩
            have hd_mem : pt w ∈ d.trace := by
              have : pt (g w) ∈ a.path.trace := ha_track_eq ▸ mem_image_of_mem pt htr
              obtain ⟨r, hr, hre⟩ := this
              have heq_w : c.chart (a.path.run r) = pt w := by
                have hfg' : value (c.chart (pt (g w))) = w := hfg
                rw [hre, (N17_2Chart.pt_value (hgeom.finite_on_cl hnd (g w) (le_of_lt hgw_H))).symm, hfg']
              rw [show d = a.path.map c.chart from rfl,
                N7_3Base.curve_trace_map isClosed_closure.isCompact hcont ha_cl]
              exact ⟨a.path.run r, ⟨r, hr, rfl⟩, heq_w⟩
            exact hw.2 (N7_3Base.mem_fillH_of_mem ⟨hw.1, by
              show pt w ∈ (c.past.join d).trace
              rw [N7_3Pocket.trace_join (hfin_c.trans hd_start.symm)]; exact Or.inr hd_mem⟩)
          have hV_conn : IsPreconnected (QH \ InteractingSLE.fillH (c.past.join d).finiteTrace) :=
            InteractingSLE.HalfPlaneSep.isPreconnected_H_diff_fillH htr_j_cpt.isClosed htr_j_cpt.isBounded
          have hgV_conn : IsPreconnected (g '' (QH \ InteractingSLE.fillH (c.past.join d).finiteTrace)) :=
            hV_conn.image _ (hinv_bij.1.continuousOn.mono hV_sub_dom)
          have hgV_unbdd : ¬ Bornology.IsBounded (g '' (QH \ InteractingSLE.fillH (c.past.join d).finiteTrace)) := by
            intro hbdd
            obtain ⟨R, hR⟩ := hbdd.subset_ball (0 : ℂ)
            have hK : IsCompact (closure half ∩ pt '' Metric.closedBall (0 : ℂ) R) :=
              ((isCompact_closedBall 0 R).image OnePoint.continuous_coe).inter_left isClosed_closure
            have hval_c : ContinuousOn (fun p => value (c.chart p)) (closure half ∩ pt '' Metric.closedBall (0 : ℂ) R) :=
              fun p hp => by
                obtain ⟨z, _, rfl⟩ := hp.2
                have hzim : 0 ≤ z.im := by
                  rcases N1_1.mem_cl_cases hp.1 with h | ⟨w, hw, he⟩
                  · exact (OnePoint.coe_ne_infty z h).elim
                  · exact (OnePoint.coe_injective he) ▸ hw
                exact (N4_5.continuousAt_value (hgeom.finite_on_cl hnd z hzim)).comp_continuousWithinAt
                  ((hcont _ hp.1).mono inter_subset_left)
            obtain ⟨M, hM⟩ := (hK.image_of_continuousOn hval_c).isBounded.subset_ball (0 : ℂ)
            obtain ⟨Rj, hRj⟩ := htr_j_cpt.isBounded.subset_ball (0 : ℂ)
            let w0 : ℂ := ((max (max M Rj) 0 + 1 : ℝ) : ℂ) * I
            have hw0_H : w0 ∈ QH := by show 0 < w0.im; simp [w0]; positivity
            have hw0_not : w0 ∉ InteractingSLE.fillH (c.past.join d).finiteTrace := fun hf => by
              have h1 := InteractingSLE.fillH_subset_closedBall_zero (r := max (max M Rj) 0 + 1 / 2)
                (fun z hz => by
                  rw [htr_j_cpt.isClosed.closure_eq] at hz
                  have := Metric.mem_ball.1 (hRj hz); rw [Metric.mem_closedBall]
                  linarith [le_max_right M Rj, le_max_left (max M Rj) 0]) hf
              rw [Metric.mem_closedBall, dist_zero_right] at h1
              have h2 : ‖w0‖ = max (max M Rj) 0 + 1 := by
                simp only [w0, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
                  abs_of_pos (show (0 : ℝ) < max (max M Rj) 0 + 1 by positivity)]
              linarith
            have hgw0 := hR ⟨w0, ⟨hw0_H, hw0_not⟩, rfl⟩
            have hmemK : pt (g w0) ∈ closure half ∩ pt '' Metric.closedBall (0 : ℂ) R :=
              ⟨subset_closure ⟨g w0, (hg_maps ⟨hw0_H, hw0_not⟩).1, rfl⟩,
               ⟨g w0, Metric.ball_subset_closedBall hgw0, rfl⟩⟩
            have hbound := Metric.mem_ball.1 (hM ⟨pt (g w0), hmemK, rfl⟩)
            have heq_w0 : value (c.chart (pt (g w0))) = w0 := hbij.2.surjOn.rightInvOn_invFunOn (hV_sub_dom ⟨hw0_H, hw0_not⟩)
            dsimp only at hbound; rw [heq_w0, dist_zero_right] at hbound
            have h2 : ‖w0‖ = max (max M Rj) 0 + 1 := by
              simp only [w0, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
                abs_of_pos (show (0 : ℝ) < max (max M Rj) 0 + 1 by positivity)]
            linarith [le_max_left M Rj, le_max_left (max M Rj) 0]
          intro w hw
          refine ⟨g w, ⟨(hg_maps hw).1, fun hfill => ?_⟩, hbij.2.surjOn.rightInvOn_invFunOn (hV_sub_dom hw)⟩
          rcases hfill.2 with hcl | hbd
          · exact (hg_maps hw).2 (htr_a_cpt.isClosed.closure_eq ▸ hcl)
          · have hsub_cc := hgV_conn.subset_connectedComponentIn ⟨w, hw, rfl⟩
              (show g '' (QH \ InteractingSLE.fillH (c.past.join d).finiteTrace) ⊆ QH \ closure (a.track t) from
                by rintro _ ⟨w', hw', rfl⟩; exact ⟨(hg_maps hw').1, by rw [htr_a_cpt.isClosed.closure_eq]; exact (hg_maps hw').2⟩)
            exact hgV_unbdd (hbd.subset hsub_cc)
      -- 7. Argument lift `α' z = α (a.unzip t z) - N37_3.logTerm W t z` and field identity!
      let α' : ℂ → ℝ := fun z => α (a.unzip t z) - N37_3.logTerm W t z
      have hlift' : Lift QH (localCoord (c.chart ∘ a.zipChart t)) α' := by
        refine ⟨(hlift.1.comp hud.continuousOn hum).sub (N37_3.continuousOn_logTerm hWc hW0' t.coe_nonneg), fun z hz => ?_⟩
        have hev : localCoord (c.chart ∘ a.zipChart t) =ᶠ[𝓝 z] (localCoord c.chart ∘ a.unzip t) :=
          Filter.eventuallyEq_of_mem (N1_1.isOpen_H.mem_nhds hz) hlc_comp
        rw [hev.deriv_eq]
        have h1 := N6_4.hasDerivAt_fwdMapInv' hWc hW0' t.coe_nonneg hz
        have h2 := (hdiff.differentiableAt (N1_1.isOpen_H.mem_nhds (hum hz))).hasDerivAt
        rw [(h2.comp z h1).deriv]
        have harg := N4_5X.argOf_mul (hlift.2 _ (hum hz)) (N4_5X.argOf_exp (-QuantumZipper.logDerivFwd W t (a.unzip t z)))
        simpa only [α', N37_3.logTerm, Stage.unzip, Drive.realDriver, Complex.neg_im, sub_eq_add_neg] using harg
      have hα0' : ∀ x : ℝ, s.opp.sign * (x - y_star') > 0 → Tendsto α' (𝓝[QH] (x : ℂ)) (𝓝 0) := fun x hx => by
        have hx_gt_e : s.opp.sign * (x - e_opp) > 0 := by rw [mul_sub] at hx ⊢; linarith [he_opp_le_ystar']
        obtain ⟨y, hy_ray, hyEq, u, hu, hux⟩ := hopp_beyond_live x hx_gt_e
        have hy_gt : s.opp.sign * (y - y_star) > 0 := by
          by_cases hy0 : y_star = 0
          · rw [hy0, sub_zero]; exact hy_ray
          · have hys_ray : y_star ∈ s.opp.ray := hy_star.1.resolve_left hy0
            obtain ⟨u_s, hu_s⟩ := hopp_alive y_star hys_ray
            have hus_t : (u_s t).re = y_star' := by
              have hfu := QuantumZipper.F1.fwdMap_eq_of_isForwardSol hu_s ⟨t.coe_nonneg, le_rfl⟩
              dsimp only [y_star']; rw [if_neg hy0]
              cases s with
              | left =>
                have hyp : 0 < y_star := by simpa [Side.opp, Side.ray, Side.sign] using hys_ray
                have hfl := InteractingSLE.WangWu.rightImg_sub_eq_re_fwdMap hWc hW0' t.coe_nonneg hyp hu_s
                rw [hfu, hWt] at hfl; exact hfl.symm
              | right =>
                have hyn : y_star < 0 := by have : 0 < (-1 : ℝ) * y_star := hys_ray; linarith
                have hfl := InteractingSLE.WangWu.neg_rightImg_neg_sub_eq_re_fwdMap hWc hW0' t.coe_nonneg hyn hu_s
                rw [hfu, hWt] at hfl; exact hfl.symm
            have hlt_abs : |y_star'| < |x| := by
              have h1 : |y_star'| = s.opp.sign * y_star' := by
                cases s
                · rw [abs_of_pos (by simpa [Side.opp, Side.ray, Side.sign] using hy_star'_ray)]; simp [Side.opp, Side.sign]
                · rw [abs_of_neg (by have : 0 < (-1 : ℝ) * y_star' := hy_star'_ray; linarith)]; simp [Side.opp, Side.sign]
              have hx_ray : x ∈ s.opp.ray := by
                have hy' : 0 < s.opp.sign * y_star' := hy_star'_ray
                show 0 < s.opp.sign * x; rw [mul_sub] at hx; linarith
              have h2 : |x| = s.opp.sign * x := by
                cases s
                · rw [abs_of_pos (by simpa [Side.opp, Side.ray, Side.sign] using hx_ray)]; simp [Side.opp, Side.sign]
                · rw [abs_of_neg (by have : 0 < (-1 : ℝ) * x := hx_ray; linarith)]; simp [Side.opp, Side.sign]
              rw [h1, h2]; rw [mul_sub] at hx; linarith
            have hy_lt_abs : |y_star| < |y| := by
              by_contra hge; push_neg at hge
              rcases eq_or_lt_of_le hge with heq | hlt
              · have hy_eq : y = y_star := by
                  cases s <;> simp only [Side.opp, Side.ray, Side.sign, one_mul, neg_mul] at hy_ray hys_ray
                  · rw [abs_of_pos hy_ray, abs_of_pos hys_ray] at heq; linarith
                  · have hy_n : y < 0 := by change 0 < -y at hy_ray; linarith
                    have hys_n : y_star < 0 := by change 0 < -y_star at hys_ray; linarith
                    rw [abs_of_neg hy_n, abs_of_neg hys_n] at heq; linarith
                have hf1 := QuantumZipper.F1.fwdMap_eq_of_isForwardSol hu ⟨t.coe_nonneg, le_rfl⟩
                have hf2 := QuantumZipper.F1.fwdMap_eq_of_isForwardSol hu_s ⟨t.coe_nonneg, le_rfl⟩
                have hxeq : x = y_star' := by
                  have hre := congrArg Complex.re (hux.symm.trans (hf1.symm.trans (by rw [hy_eq])))
                  have hus_t' : (QuantumZipper.fwdMap W t (y_star : ℂ)).re = y_star' := by rw [hf2]; exact hus_t
                  exact (Complex.ofReal_re x).symm.trans (hre.trans hus_t')
                rw [hxeq] at hlt_abs; exact lt_irrefl _ hlt_abs
              · have hord := N7_3Pocket.forward_real_order hWc hW0' t.coe_nonneg hy_ray hys_ray hu hu_s hlt
                rw [hux, Complex.ofReal_re, hus_t] at hord
                cases s
                · have hy'_pos : 0 < y_star' := by simpa [Side.opp, Side.ray, Side.sign] using hy_star'_ray
                  have hx_gt : y_star' < x := by have : 0 < (1 : ℝ) * (x - y_star') := hx; linarith
                  rw [abs_of_pos hy'_pos, abs_of_pos (hy'_pos.trans hx_gt)] at hlt_abs
                  simp only [Side.opp, Side.sign, one_mul] at hord; exact (not_lt.2 hord.le hlt_abs).elim
                · have hy'_neg : y_star' < 0 := by have : 0 < (-1 : ℝ) * y_star' := hy_star'_ray; linarith
                  have hx_lt : x < y_star' := by have : 0 < (-1 : ℝ) * (x - y_star') := hx; linarith
                  rw [abs_of_neg hy'_neg, abs_of_neg (hx_lt.trans hy'_neg)] at hlt_abs
                  simp only [Side.opp, Side.sign, neg_mul, one_mul] at hord; linarith
            have h1 : |y_star| = s.opp.sign * y_star := by
              cases s
              · rw [abs_of_pos (by simpa [Side.opp, Side.ray, Side.sign] using hys_ray)]; simp [Side.opp, Side.sign]
              · rw [abs_of_neg (by have : 0 < (-1 : ℝ) * y_star := hys_ray; linarith)]; simp [Side.opp, Side.sign]
            have h2 : |y| = s.opp.sign * y := by
              cases s
              · rw [abs_of_pos (by simpa [Side.opp, Side.ray, Side.sign] using hy_ray)]; simp [Side.opp, Side.sign]
              · rw [abs_of_neg (by have : 0 < (-1 : ℝ) * y := hy_ray; linarith)]; simp [Side.opp, Side.sign]
            rw [mul_sub]; linarith
        have huz_tend : Tendsto (a.unzip t) (𝓝[QH] (x : ℂ)) (𝓝[QH] (y : ℂ)) :=
          tendsto_nhdsWithin_iff.2 ⟨hyEq ▸ hB.tendsto (show (x : ℂ) ∈ QuantumZipper.Hbar by simp [QuantumZipper.Hbar]),
            eventually_nhdsWithin_of_forall hum⟩
        have h1 : Tendsto (fun z => α (a.unzip t z)) (𝓝[QH] (x : ℂ)) (𝓝 0) := (hα0 y hy_gt).comp huz_tend
        have h2 : Tendsto (fun z => N37_3.logTerm W t z) (𝓝[QH] (x : ℂ)) (𝓝 0) :=
          N62_4.logTerm_limit_of_alive hW hu huz_tend
        simpa [α'] using h1.sub h2
      have hh_eq' : a.active k c.h t = coordField hWin (localCoord (c.chart ∘ a.zipChart t)) α' (chi k) h0 := by
        rw [hh_eq]
        have hmapsH : MapsTo (localCoord c.chart) (points hWin) (points hWin) := fun z hz => (hdom ▸ mem_image_of_mem _ hz).1
        unfold Stage.active coordField
        rw [N4_6FieldCompose.pullAdd_comp hdiff hinj hmapsH (hlift.1.const_mul (-chi k))
            hud hui hum ((N37_3.continuousOn_logTerm hWc hW0' t.coe_nonneg).const_mul (chi k))]
        exact N4_6FieldRead.pullAdd_congr_on h0 (fun z hz => (hlc_comp hz).symm) (fun z _ => by dsimp only [α', N37_3.logTerm, Stage.unzip, Drive.realDriver]; ring)
      -- 8. Prove `c'.past ≠ .const (pt 0)` and assemble all 20 clauses of `chart_spec`!
      have hjoin_not_const : c.past.join d ≠ .const (pt 0) := fun hc => by
        rcases hpc.simple with h0 | hAsimp
        · have hB0 : d.start = pt 0 := (hfin_c.trans hd_start.symm).symm.trans (by simp [h0, Curve.finish, N7_3Base.curve_const_run])
          rw [h0, const_join_eq hB0] at hc
          exact zero_ne_one (hd_simp unitInterval.zero_mem unitInterval.one_mem (by simp [hc, N7_3Base.curve_const_run]))
        · obtain ⟨hJsimp, _⟩ := join_reparam hAsimp hd_simp (hfin_c.trans hd_start.symm) hdis_tr
          exact zero_ne_one (hJsimp unitInterval.zero_mem unitInterval.one_mem (by simp [hc, N7_3Base.curve_const_run]))
      -- No open subinterval of `(0, e_opp)` maps into `s.physicalRay` (`YuanCorollary13.exists_ne_of_injOn` + `hd_no_real`)!
      have hnew_bank_no_int : ∀ x₁ x₂ : ℝ, x₁ < x₂ →
          (∀ x ∈ Ioo x₁ x₂, 0 < s.opp.sign * x ∧ s.opp.sign * x < s.opp.sign * e_opp) →
          ¬ (∀ x ∈ Ioo x₁ x₂, (c.chart ∘ a.zipChart t) (realPt x) ∈ s.physicalRay) := fun x₁ x₂ hx12 hsub hall => by
        let F := extendFrom QH (a.unzip t)
        have hF_tr : ∀ x ∈ Ioo x₁ x₂, F (x : ℂ) ∈ a.track t ∧ (F (x : ℂ)).im = 0 := fun x hx => by
          have hmem_tr : F (x : ℂ) ∈ a.track t := by
            by_contra hoff
            obtain ⟨y, hyr, hyEq, u, hu, hux⟩ := N7_3Pocket.inverse_live hgen hW hW0 ht_pos ht_eq.le (hsub x hx).1 hoff
            have hfu := QuantumZipper.F1.fwdMap_eq_of_isForwardSol hu ⟨t.coe_nonneg, le_rfl⟩
            cases s with
            | left =>
              have hyp : 0 < y := by simpa [Side.opp, Side.ray, Side.sign] using hyr
              have hfl := InteractingSLE.WangWu.rightImg_sub_eq_re_fwdMap hWc hW0' t.coe_nonneg hyp hu
              have hle := InteractingSLE.MartChar.RealFlow.rightImg_mono_index hWc t.coe_nonneg hyp.le
              rw [hfu, hux, Complex.ofReal_re, hWt] at hfl
              have := (hsub x hx).2; simp only [Side.opp, Side.sign, one_mul, e_opp] at this; linarith
            | right =>
              have hyn : y < 0 := by have : 0 < (-1 : ℝ) * y := hyr; linarith
              have hfl := InteractingSLE.WangWu.neg_rightImg_neg_sub_eq_re_fwdMap hWc hW0' t.coe_nonneg hyn hu
              have hle := InteractingSLE.MartChar.RealFlow.rightImg_mono_index (Continuous.neg hWc) t.coe_nonneg (neg_nonneg.2 hyn.le)
              rw [hfu, hux, Complex.ofReal_re, hWt] at hfl
              have hlt2 := (hsub x hx).2; simp only [Side.opp, Side.sign, neg_mul, one_mul, e_opp] at hlt2; have hle' : InteractingSLE.MartChar.RealFlow.rightImg (-W) 0 t ≤ InteractingSLE.MartChar.RealFlow.rightImg (-W) (-y) t := hle; have hfl' : -InteractingSLE.MartChar.RealFlow.rightImg (-W) (-y) t - a.W t = x := hfl; linarith
          refine ⟨hmem_tr, ?_⟩
          have him_ge : 0 ≤ (F (x : ℂ)).im := by
            obtain ⟨r, hr, hre⟩ := hmem_tr
            exact hre ▸ hgen.2.1 r ((ENNReal.coe_le_coe.2 hr.2).trans ht_eq.le)
          refine le_antisymm ?_ him_ge
          by_contra hpos; push_neg at hpos
          have hmem_H : localCoord c.chart (F (x : ℂ)) ∈ QH := (hdom ▸ mem_image_of_mem (localCoord c.chart) (show F (x : ℂ) ∈ QH from hpos)).1
          have hpt_eq : (c.chart ∘ a.zipChart t) (realPt x) = pt (localCoord c.chart (F (x : ℂ))) := by
            change c.chart (a.zipChart t (realPt x)) = _
            rw [hZ_real]
            exact (N17_2Chart.pt_value (hgeom.finite_on_cl hnd (F (x : ℂ)) him_ge)).symm
          obtain ⟨r', _, hr'⟩ := hall x hx
          have := OnePoint.coe_injective (hpt_eq.symm.trans hr'.symm)
          rw [this] at hmem_H; simp [QuantumZipper.H] at hmem_H
        have hF_eq : ∀ z ∈ QH, F z = a.unzip t z := fun z hz =>
          extendFrom_eq (subset_closure hz) ((hud.continuousOn.continuousAt (N1_1.isOpen_H.mem_nhds hz)).tendsto.mono_left nhdsWithin_le_nhds)
        have hF_d : DifferentiableOn ℂ F QH := hud.congr fun z hz => hF_eq z hz
        have hF_i : InjOn F QH := fun z₁ h1 z₂ h2 he => by
          rw [hF_eq z₁ h1, hF_eq z₂ h2] at he; exact hui h1 h2 he
        let xm := (x₁ + x₂) / 2
        have hxm : xm ∈ Ioo x₁ x₂ := ⟨by dsimp only [xm]; linarith, by dsimp only [xm]; linarith⟩
        obtain ⟨m, hm, hFm⟩ := InteractingSLE.exists_ne_of_injOn hF_d hB.continuousOn hF_i hx12 (F (xm : ℂ))
        have hpc_re : IsPreconnected ((fun x : ℝ => (F (x : ℂ)).re) '' Ioo x₁ x₂) :=
          isPreconnected_Ioo.image _ (Complex.continuous_re.continuousOn.comp
            (hB.continuousOn.comp Complex.continuous_ofReal.continuousOn fun _ _ => by simp [QuantumZipper.Hbar])
            fun _ _ => mem_univ _)
        have hre_ne : (F (m : ℂ)).re ≠ (F (xm : ℂ)).re := fun hre => hFm (Complex.ext hre ((hF_tr m hm).2.trans (hF_tr xm hxm).2.symm))
        let a₁ := min (F (m : ℂ)).re (F (xm : ℂ)).re
        let a₂ := max (F (m : ℂ)).re (F (xm : ℂ)).re
        have ha12 : a₁ < a₂ := min_lt_max.2 hre_ne
        have hIcc_sub : Icc a₁ a₂ ⊆ (fun x : ℝ => (F (x : ℂ)).re) '' Ioo x₁ x₂ := by
          rcases lt_or_gt_of_ne hre_ne with hlt | hgt
          · rw [show a₁ = (F (m : ℂ)).re from min_eq_left hlt.le, show a₂ = (F (xm : ℂ)).re from max_eq_right hlt.le]
            exact hpc_re.Icc_subset ⟨m, hm, rfl⟩ ⟨xm, hxm, rfl⟩
          · rw [show a₁ = (F (xm : ℂ)).re from min_eq_right hgt.le, show a₂ = (F (m : ℂ)).re from max_eq_left hgt.le]
            exact hpc_re.Icc_subset ⟨xm, hxm, rfl⟩ ⟨m, hm, rfl⟩
        -- Pull `[a₁, a₂]` back through the homeomorphism `a.path.run : [0, 1] ≃ₜ a.path.trace` to get an open interval in `(0, 1)`!
        have hIcc_tr : realPt '' Icc a₁ a₂ ⊆ a.path.trace := by
          rintro _ ⟨r, hr, rfl⟩
          obtain ⟨x, hx, hxr⟩ := hIcc_sub hr
          have hFx : F (x : ℂ) = (r : ℂ) := Complex.ext hxr (by simp [(hF_tr x hx).2])
          exact ha_track_eq ▸ ⟨F (x : ℂ), (hF_tr x hx).1, by rw [hFx]; rfl⟩
        obtain ⟨r₁, hr1, hrun1⟩ := hIcc_tr ⟨a₁, ⟨le_rfl, ha12.le⟩, rfl⟩
        obtain ⟨r₂, hr2, hrun2⟩ := hIcc_tr ⟨a₂, ⟨ha12.le, le_rfl⟩, rfl⟩
        have hr12_ne : r₁ ≠ r₂ := fun h => ha12.ne (Complex.ofReal_injective (OnePoint.coe_injective (hrun1.symm.trans (h ▸ hrun2))))
        have hKc : IsPreconnected (c.chart '' (realPt '' Icc a₁ a₂)) :=
          (isPreconnected_Icc.image realPt N4_5ZE.continuous_realPt.continuousOn).image c.chart
            (hcont.mono (by rintro _ ⟨r, _, rfl⟩; exact N4_5J.realPt_mem_closure r))
        have hKd : c.chart '' (realPt '' Icc a₁ a₂) ⊆ d.trace := by
          rw [show d = a.path.map c.chart from rfl,
            N7_3Base.curve_trace_map isClosed_closure.isCompact hcont ha_cl]
          exact Set.image_mono hIcc_tr
        have hKs : c.chart '' (realPt '' Icc a₁ a₂) ⊆ s.physicalRay := by
          rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          obtain ⟨x, hx, hxr⟩ := hIcc_sub hy
          have hFx : F (x : ℂ) = (y : ℂ) := Complex.ext hxr (by simp [(hF_tr x hx).2])
          have h := hall x hx
          have he : (c.chart ∘ a.zipChart t) (realPt x) = c.chart (realPt y) := by
            show c.chart (a.zipChart t (realPt x)) = _
            rw [hZ_real, show extendFrom QH (a.unzip t) (x : ℂ) = (y : ℂ) from hFx]; rfl
          rwa [he] at h
        have hne : c.chart (realPt a₁) ≠ c.chart (realPt a₂) := fun h => hr12_ne (by
          have h' : pAct ⟨r₁, hr1⟩ = pAct ⟨r₂, hr2⟩ := by
            show c.chart (a.path.run r₁) = c.chart (a.path.run r₂)
            rw [hrun1, hrun2]; exact h
          exact congrArg Subtype.val (hpAct_inj h'))
        obtain ⟨t₀, ht₀, hev⟩ := exists_run_interval hd_simp hKc hKd
          ⟨_, ⟨a₁, ⟨le_rfl, ha12.le⟩, rfl⟩, rfl⟩ ⟨_, ⟨a₂, ⟨ha12.le, le_rfl⟩, rfl⟩, rfl⟩ hne
        exact hd_no_real t₀ ht₀ (hev.mono fun r hr => hKs hr)
      -- Every site of the new word on `s.opp` lies at or beyond `e_opp`.
      have hsites_ge : ∀ m ∈ (a.reword c.w t).sites s.opp, s.opp.sign * e_opp ≤ |m| := by
        rintro m ⟨b, hb⟩
        cases s with
        | left =>
          have hb' : (m, b) ∈ (a.reword c.w t).right := hb
          obtain ⟨j, hj⟩ := List.mem_iff_get.1 hb'
          have hm : (a.reword c.w t).xR j = m := congrArg Prod.fst hj
          have hge : InteractingSLE.MartChar.RealFlow.rightImg W 0 t - a.W t ≤ (a.reword c.w t).xR j := by
            rw [N15_1M.xR_rw (a := a) (w := c.w) (t := t), hforceR]
            exact sub_le_sub_right
              (InteractingSLE.MartChar.RealFlow.rightImg_mono_index hWc t.coe_nonneg (hwok.1.2.2.2 _)) _
          rw [hm] at hge
          show (1 : ℝ) * (InteractingSLE.MartChar.RealFlow.rightImg W 0 t - a.W t) ≤ |m|
          rw [one_mul]; exact hge.trans (le_abs_self m)
        | right =>
          have hb' : (m, b) ∈ (a.reword c.w t).left := hb
          obtain ⟨i, hi⟩ := List.mem_iff_get.1 hb'
          have hm : (a.reword c.w t).xL i = m := congrArg Prod.fst hi
          have hle : (a.reword c.w t).xL i ≤ -InteractingSLE.MartChar.RealFlow.rightImg (-W) 0 t - a.W t := by
            rw [N15_1M.xL_rw (a := a) (w := c.w) (t := t), hforceL]
            exact sub_le_sub_right (neg_le_neg
              (InteractingSLE.MartChar.RealFlow.rightImg_mono_index (Continuous.neg hWc) t.coe_nonneg
                (neg_nonneg.2 (hwok.1.2.1 _)))) _
          rw [hm] at hle
          show (-1 : ℝ) * (-InteractingSLE.MartChar.RealFlow.rightImg (-W) 0 t - a.W t) ≤ |m|
          linarith [neg_le_abs m]
      refine ⟨y_star', α', ⟨Or.inr hy_star'_ray, fun hc => (hjoin_not_const hc).elim⟩,
        hcont.comp hzc.1 hzc.2.1, hmaps.comp hzc.2.1, hdiff', hinj', hdom',
        by show c.chart (a.zipChart t pole) = pole; rw [hzc.2.2.2.2.1, hpole], by show c.chart (a.zipChart t (realPt y_star')) = pt 0; rw [ha_ystar'_eq, h0_eq],
        fun x hx => by
          have hx_gt_e : s.opp.sign * (x - e_opp) > 0 := by rw [mul_sub] at hx ⊢; linarith [he_opp_le_ystar']
          obtain ⟨y, hy_ray, hyEq, u, hu, hux⟩ := hopp_beyond_live x hx_gt_e
          have hy_gt : s.opp.sign * (y - y_star) > 0 := by
            by_cases hy0 : y_star = 0
            · rw [hy0, sub_zero]; exact hy_ray
            · have hys_ray : y_star ∈ s.opp.ray := hy_star.1.resolve_left hy0
              obtain ⟨u_s, hu_s⟩ := hopp_alive y_star hys_ray
              have hus_t : (u_s t).re = y_star' := by
                have hfu := QuantumZipper.F1.fwdMap_eq_of_isForwardSol hu_s ⟨t.coe_nonneg, le_rfl⟩
                dsimp only [y_star']; rw [if_neg hy0]
                cases s with
                | left =>
                  have hyp : 0 < y_star := by simpa [Side.opp, Side.ray, Side.sign] using hys_ray
                  have hfl := InteractingSLE.WangWu.rightImg_sub_eq_re_fwdMap hWc hW0' t.coe_nonneg hyp hu_s
                  rw [hfu, hWt] at hfl; exact hfl.symm
                | right =>
                  have hyn : y_star < 0 := by have : 0 < (-1 : ℝ) * y_star := hys_ray; linarith
                  have hfl := InteractingSLE.WangWu.neg_rightImg_neg_sub_eq_re_fwdMap hWc hW0' t.coe_nonneg hyn hu_s
                  rw [hfu, hWt] at hfl; exact hfl.symm
              have hord := forward_side_order hWc hW0' t.coe_nonneg hys_ray hy_ray hu_s hu hus_t
                (show (u t).re = x by rw [hux, Complex.ofReal_re]) (by rw [mul_sub] at hx; linarith)
              rw [mul_sub]; linarith
          show c.chart (a.zipChart t (realPt x)) ∈ s.opp.physicalRay
          rw [hZ_real, hyEq]; exact hopp_ray y hy_gt,
        fun x hx => by
          have hx_gt_e : s.opp.sign * (x - e_opp) > 0 := by rw [mul_sub] at hx ⊢; linarith [he_opp_le_ystar']
          obtain ⟨y, hy_ray, hyEq, u, hu, hux⟩ := hopp_beyond_live x hx_gt_e
          have hcum_eq := hcum_reword_alive s.opp hy_ray hu
          rw [hux, Complex.ofReal_re] at hcum_eq
          rw [hcum_eq]
          have hy_gt : s.opp.sign * (y - y_star) > 0 := by
            by_cases hy0 : y_star = 0
            · rw [hy0, sub_zero]; exact hy_ray
            · have hys_ray : y_star ∈ s.opp.ray := hy_star.1.resolve_left hy0
              obtain ⟨u_s, hu_s⟩ := hopp_alive y_star hys_ray
              have hus_t : (u_s t).re = y_star' := by
                have hfu := QuantumZipper.F1.fwdMap_eq_of_isForwardSol hu_s ⟨t.coe_nonneg, le_rfl⟩
                dsimp only [y_star']; rw [if_neg hy0]
                cases s with
                | left =>
                  have hyp : 0 < y_star := by simpa [Side.opp, Side.ray, Side.sign] using hys_ray
                  have hfl := InteractingSLE.WangWu.rightImg_sub_eq_re_fwdMap hWc hW0' t.coe_nonneg hyp hu_s
                  rw [hfu, hWt] at hfl; exact hfl.symm
                | right =>
                  have hyn : y_star < 0 := by have : 0 < (-1 : ℝ) * y_star := hys_ray; linarith
                  have hfl := InteractingSLE.WangWu.neg_rightImg_neg_sub_eq_re_fwdMap hWc hW0' t.coe_nonneg hyn hu_s
                  rw [hfu, hWt] at hfl; exact hfl.symm
              have hord := forward_side_order hWc hW0' t.coe_nonneg hys_ray hy_ray hu_s hu hus_t
                (show (u t).re = x by rw [hux, Complex.ofReal_re]) (by rw [mul_sub] at hx; linarith)
              rw [mul_sub]; linarith
          exact hopp_cum y hy_gt,
        fun x hx => by
          obtain ⟨y, hy, hyEq, _, _, _, _⟩ := hs_ray_live x hx
          show c.chart (a.zipChart t (realPt x)) ∈ s.physicalRay
          rw [hZ_real, hyEq]; exact hs_ray y hy,
        Set.disjoint_left.2 (fun z ⟨_, ⟨x, hxr, rfl⟩, hzx⟩ hz => by
          obtain ⟨y, hy, hyEq, hyoff, _, _, _⟩ := hs_ray_live x hxr
          have hzx' : c.chart (realPt y) = z := by
            rw [← hzx]; show c.chart (realPt y) = c.chart (a.zipChart t (realPt x)); rw [hZ_real, hyEq]; rfl
          rw [N7_3Pocket.trace_join (hfin_c.trans hd_start.symm)] at hz
          rcases hz with h1 | h2_tr
          · exact Set.disjoint_left.1 hs_disj ⟨realPt y, ⟨y, hy, rfl⟩, hzx'⟩ h1
          · rw [hd_raw, N4_1.trace_ofRaw] at h2_tr; obtain ⟨r, h2⟩ := h2_tr
            dsimp only [pAct, ContinuousMap.coe_mk] at h2
            rcases ha_cases r r.2 with hr0 | hrp | ⟨w, hwH, hrH⟩ | ⟨x', hx', hrR⟩
            · exact Set.disjoint_left.1 hs_disj ⟨realPt y, ⟨y, hy, rfl⟩, hzx'⟩
                (by rw [← h2, hr0, ← hfin_c]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
            · exact ha_no_pole ⟨r, r.2, hrp⟩
            · have hpt_w := (N17_2Chart.pt_value (hgeom.finite_on_cl hnd w (le_of_lt hwH))).symm
              have hmem := (hdom ▸ mem_image_of_mem (localCoord c.chart) hwH).1
              obtain ⟨a0, _, ha0⟩ := hs_ray y hy
              rw [← hrH, hpt_w, ← hzx', ← ha0] at h2
              have h3 : localCoord c.chart w = (a0 : ℂ) := OnePoint.coe_injective h2
              rw [h3] at hmem; simp [QuantumZipper.H] at hmem
            · rw [← hrR, ← hzx'] at h2
              have h1' : x' = s.sign * (s.sign * x') := by rw [← mul_assoc, Side.sign_sq, one_mul]
              have h2' : y = s.sign * (s.sign * y) := by rw [← mul_assoc, Side.sign_sq, one_mul]
              have heq_xy : x' = y := by
                by_contra hne
                have hne' : s.sign * x' ≠ s.sign * y := fun h => hne (by rw [h1', h2', h])
                rcases lt_or_gt_of_ne hne' with hlt | hgt
                · exact (hs_mono hx' hy hlt).ne (by
                    show s.sign * (value (c.chart (realPt (s.sign * (s.sign * x'))))).re = s.sign * (value (c.chart (realPt (s.sign * (s.sign * y))))).re
                    rw [← h1', ← h2', h2])
                · exact (hs_mono hy hx' hgt).ne' (by
                    show s.sign * (value (c.chart (realPt (s.sign * (s.sign * x'))))).re = s.sign * (value (c.chart (realPt (s.sign * (s.sign * y))))).re
                    rw [← h1', ← h2', h2])
              have hmem_tr : (x' : ℂ) ∈ a.track t := by
                have : pt (x' : ℂ) ∈ pt '' a.track t := ha_track_eq ▸ ⟨r, r.2, hrR.symm⟩
                obtain ⟨u', hu', hu'x⟩ := this; rwa [OnePoint.coe_injective hu'x] at hu'
              exact hyoff (heq_xy ▸ hmem_tr)),
        fun t₁ h1 t₂ h2 h12 => by
          have hx1 : s.sign * t₁ ∈ s.ray := by show 0 < s.sign * (s.sign * t₁); rw [← mul_assoc, Side.sign_sq, one_mul]; exact h1
          have hx2 : s.sign * t₂ ∈ s.ray := by show 0 < s.sign * (s.sign * t₂); rw [← mul_assoc, Side.sign_sq, one_mul]; exact h2
          obtain ⟨y₁, hy₁, hyEq₁, hyoff₁, _, _, _⟩ := hs_ray_live (s.sign * t₁) hx1
          have habs_lt : |s.sign * t₁| < |s.sign * t₂| := by
            rw [abs_mul, abs_mul, Side.abs_sign, one_mul, one_mul, abs_of_pos h1, abs_of_pos h2]; exact h12
          obtain ⟨y₁', hy₁', y₂', hy₂', hlt_y, hE1, hE2, _⟩ :=
            N7_3Pocket.inverse_live_outward hgen hW hW0 ht_pos ht_eq.le hx1 hx2 habs_lt (hyEq₁.symm ▸ hyoff₁)
          have h1_pos : 0 < s.sign * y₁' := hy₁'
          have h2_pos : 0 < s.sign * y₂' := hy₂'
          have hlt_s : s.sign * y₁' < s.sign * y₂' := by
            rwa [abs_eq_sign_mul h1_pos, abs_eq_sign_mul h2_pos] at hlt_y
          have h1' : y₁' = s.sign * (s.sign * y₁') := by rw [← mul_assoc, Side.sign_sq, one_mul]
          have h2' : y₂' = s.sign * (s.sign * y₂') := by rw [← mul_assoc, Side.sign_sq, one_mul]
          show s.sign * (value (c.chart (a.zipChart t (realPt (s.sign * t₁))))).re <
               s.sign * (value (c.chart (a.zipChart t (realPt (s.sign * t₂))))).re
          rw [hZ_real, hZ_real, hE1, hE2]
          simpa [← h1', ← h2', realPt] using hs_mono h1_pos h2_pos hlt_s,
        fun x hx hnot => by
          obtain ⟨y, hy, hyEq, _, u₁, hu, hux⟩ := hs_ray_live x hx
          have hcum_eq := hcum_reword_alive s hy hu
          rw [hux, Complex.ofReal_re] at hcum_eq
          have hpt_eq : (c.chart ∘ a.zipChart t) (realPt x) = c.chart (realPt y) := by
            show c.chart (a.zipChart t (realPt x)) = _; rw [hZ_real, hyEq]; rfl
          have hnot' : |(value ((c.chart ∘ a.zipChart t) (realPt x))).re| ∉ u.steps.map Prod.fst := hnot
          rw [hpt_eq] at hnot'
          show (a.reword c.w t).cum s |x| = -2 + u.val |(value ((c.chart ∘ a.zipChart t) (realPt x))).re|
          rw [hcum_eq, hpt_eq]
          exact hs_cum y hy hnot',
        fun x hx1 hx2 => by
          -- Split `x` relative to `e_opp` (`0 < s.opp.sign * e_opp ≤ s.opp.sign * y_star'`)!
          have hx0 : x ≠ 0 := fun h0 => by rw [h0, mul_zero] at hx1; exact lt_irrefl 0 hx1
          rcases lt_trichotomy (s.opp.sign * x) (s.opp.sign * e_opp) with hnew | hedge | hold
          · -- Subcase A (`0 < s.opp.sign * x < s.opp.sign * e_opp`): NEW bank of `a.track t`!
            have hF_tr : extendFrom QH (a.unzip t) (x : ℂ) ∈ a.track t := by
              by_contra hoff
              obtain ⟨y, hyr, hyEq, u, hu, hux⟩ := N7_3Pocket.inverse_live hgen hW hW0 ht_pos ht_eq.le hx1 hoff
              have hfu := QuantumZipper.F1.fwdMap_eq_of_isForwardSol hu ⟨t.coe_nonneg, le_rfl⟩
              cases s with
              | left =>
                have hyp : 0 < y := by simpa [Side.opp, Side.ray, Side.sign] using hyr
                have hfl := InteractingSLE.WangWu.rightImg_sub_eq_re_fwdMap hWc hW0' t.coe_nonneg hyp hu
                have hle := InteractingSLE.MartChar.RealFlow.rightImg_mono_index hWc t.coe_nonneg hyp.le
                rw [hfu, hux, Complex.ofReal_re, hWt] at hfl
                simp only [Side.opp, Side.sign, one_mul, e_opp] at hnew; linarith
              | right =>
                have hyn : y < 0 := by have : 0 < (-1 : ℝ) * y := hyr; linarith
                have hfl := InteractingSLE.WangWu.neg_rightImg_neg_sub_eq_re_fwdMap hWc hW0' t.coe_nonneg hyn hu
                have hle := InteractingSLE.MartChar.RealFlow.rightImg_mono_index (Continuous.neg hWc) t.coe_nonneg (neg_nonneg.2 hyn.le)
                rw [hfu, hux, Complex.ofReal_re, hWt] at hfl
                have hle' : InteractingSLE.MartChar.RealFlow.rightImg (-W) 0 t ≤
                    InteractingSLE.MartChar.RealFlow.rightImg (-W) (-y) t := hle
                have hfl' : -InteractingSLE.MartChar.RealFlow.rightImg (-W) (-y) t - a.W t = x := hfl
                simp only [Side.opp, Side.sign, neg_mul, one_mul, e_opp] at hnew; linarith
            have hmem_d : (c.chart ∘ a.zipChart t) (realPt x) ∈ (c.past.join d).trace := by
              rw [N7_3Pocket.trace_join (hfin_c.trans hd_start.symm)]; right
              have : pt (extendFrom QH (a.unzip t) (x : ℂ)) ∈ a.path.trace := ha_track_eq ▸ mem_image_of_mem pt hF_tr
              rw [show d = a.path.map c.chart from rfl,
                N7_3Base.curve_trace_map isClosed_closure.isCompact hcont ha_cl]
              exact ⟨_, this, by show _ = c.chart (a.zipChart t (realPt x)); rw [hZ_real]⟩
            have hno_punc : ¬ ∀ᶠ z in 𝓝[≠] x, (c.chart ∘ a.zipChart t) (realPt z) ∈ s.physicalRay := fun hev => by
              rw [eventually_nhdsWithin_iff] at hev
              obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
              have hopen : ∀ᶠ z in 𝓝 x, 0 < s.opp.sign * z ∧ s.opp.sign * z < s.opp.sign * e_opp :=
                eventually_mul_between hx1 hnew
              obtain ⟨δ', hδ', hball'⟩ := Metric.eventually_nhds_iff.1 hopen
              let ε := min δ δ'
              have hε : 0 < ε := lt_min hδ hδ'
              refine hnew_bank_no_int x (x + ε / 2) (by linarith) (fun z hz => hball' (by
                rw [Real.dist_eq, abs_of_pos (sub_pos.2 hz.1)]; exact lt_of_lt_of_le (by linarith [hz.2]) (min_le_right _ _)))
                (fun z hz => hball (by
                  rw [Real.dist_eq, abs_of_pos (sub_pos.2 hz.1)]; exact lt_of_lt_of_le (by linarith [hz.2]) (min_le_left _ _)) hz.1.ne')
            have hht_new : ∀ᶠ y in 𝓝 x, y ∉ (a.reword c.w t).marks → (a.reword c.w t).heights k y = -s.sign * lam k := by
              have hopen : ∀ᶠ y in 𝓝 x, 0 < s.opp.sign * y ∧ s.opp.sign * y < s.opp.sign * e_opp :=
                eventually_mul_between hx1 hnew
              filter_upwards [hopen] with y ⟨hy1, hy2⟩ hym
              rw [heights_side hwok'.1 k hy1 hym, cum_eq_zero_of_lt_sites fun m hm => by
                rw [abs_eq_sign_mul hy1]; exact hy2.trans_le (hsites_ge m hm), Side.opp_sign]
              ring
            refine ⟨hmem_d, fun h => (hno_punc h).elim,
              fun _ horig _ => (hno_punc (nhdsWithin_le_nhds horig)).elim,
              fun _ _ => hht_new.mono fun y hy hym _ => hy hym⟩
          · -- Subcase B (`x = e_opp`, with `s.opp.sign * e_opp < s.opp.sign * y_star'`):
            have hx_eq : x = e_opp := by cases s <;> simp only [Side.opp, Side.sign] at hedge <;> linarith
            subst hx_eq
            have hmem_tr : (c.chart ∘ a.zipChart t) (realPt e_opp) ∈ (c.past.join d).trace := by
              show c.chart (a.zipChart t (realPt e_opp)) ∈ _
              rw [ha_e_opp_zero, ← hfin_c, N7_3Pocket.trace_join (hfin_c.trans hd_start.symm)]
              exact Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
            have hno_punc : ¬ ∀ᶠ z in 𝓝[≠] e_opp, (c.chart ∘ a.zipChart t) (realPt z) ∈ s.physicalRay := fun hev => by
              rw [eventually_nhdsWithin_iff] at hev
              obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
              obtain ⟨ε, hε, hε1, hε2⟩ := exists_pos_lt_lt hδ (show 0 < s.opp.sign * e_opp from he_opp_ray)
              cases s with
              | left =>
                have hε2' : ε < (1 : ℝ) * e_opp := hε2
                refine hnew_bank_no_int (e_opp - ε) e_opp (by linarith) (fun z hz => by
                  show 0 < (1 : ℝ) * z ∧ (1 : ℝ) * z < (1 : ℝ) * e_opp
                  exact ⟨by linarith [hz.1], by linarith [hz.2]⟩)
                  (fun z hz => hball (by rw [Real.dist_eq, abs_of_neg (sub_neg.2 hz.2)]; linarith [hz.1]) hz.2.ne)
              | right =>
                have hε2' : ε < (-1 : ℝ) * e_opp := hε2
                refine hnew_bank_no_int e_opp (e_opp + ε) (by linarith) (fun z hz => by
                  show 0 < (-1 : ℝ) * z ∧ (-1 : ℝ) * z < (-1 : ℝ) * e_opp
                  exact ⟨by linarith [hz.2], by linarith [hz.1]⟩)
                  (fun z hz => hball (by rw [Real.dist_eq, abs_of_pos (sub_pos.2 hz.1)]; linarith [hz.2]) hz.1.ne')
            refine ⟨hmem_tr, fun h => (hno_punc h).elim,
              fun _ horig _ => (hno_punc (nhdsWithin_le_nhds horig)).elim,
              fun hxm _ => ?_⟩
            -- Since `e_opp ∉ (a.reword c.w t).marks`, EVERY mark of `c.w` on `s.opp` is strictly away from `0`,
            -- hence maps STRICTLY past `e_opp`! So `(a.reword c.w t).cum s.opp = 0` in a full neighborhood of `e_opp`!
            obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1
              (N4_5J.marks_fin (a.reword c.w t)).isClosed.isOpen_compl e_opp hxm
            have hep : 0 < s.opp.sign * e_opp := he_opp_ray
            have heabs := abs_eq_sign_mul hep
            filter_upwards [Metric.ball_mem_nhds e_opp (lt_min hδ (abs_pos.2 hx0))] with y hy hym _
            have hd : |y - e_opp| < min δ |e_opp| := by rwa [Metric.mem_ball, Real.dist_eq] at hy
            have hyp : 0 < s.opp.sign * y := by
              have h1 : s.opp.sign * (e_opp - y) ≤ |y - e_opp| := by
                refine (le_abs_self _).trans (le_of_eq ?_)
                rw [abs_mul, Side.abs_sign, one_mul, abs_sub_comm]
              rw [mul_sub] at h1
              linarith [hd.trans_le (min_le_right _ _)]
            have hcum0 : (a.reword c.w t).cum s.opp |y| = 0 := cum_eq_zero_of_lt_sites fun m hm => by
              obtain ⟨hmm, hms⟩ := site_facts hwok'.1 hm
              have hge := hsites_ge m hm
              have hout : δ ≤ |m - e_opp| := by
                by_contra h
                exact hball (Metric.mem_ball.2 (by rw [Real.dist_eq]; exact not_le.1 h)) hmm
              have h1 : s.opp.sign * (m - e_opp) = |m| - |e_opp| := by rw [mul_sub, ← hms, ← heabs]
              have h2 : |m - e_opp| = |m| - |e_opp| := by
                have h3 : |s.opp.sign * (m - e_opp)| = |m - e_opp| := by
                  rw [abs_mul, Side.abs_sign, one_mul]
                rw [← h3, h1]
                exact abs_of_nonneg (by linarith)
              have hy' : |y| ≤ |e_opp| + |y - e_opp| := by
                have h3 := abs_add_le e_opp (y - e_opp)
                rwa [add_sub_cancel] at h3
              linarith [hd.trans_le (min_le_left _ _)]
            rw [heights_side hwok'.1 k hyp hym, hcum0, Side.opp_sign]
            ring
          · -- Subcase C (`s.opp.sign * e_opp < s.opp.sign * x < s.opp.sign * y_star'`): OLD `c.past` via homeomorphism!
            have hx_gt_e : s.opp.sign * (x - e_opp) > 0 := by rw [mul_sub]; linarith
            obtain ⟨y, hy_ray, hyEq, u₁, hu, hux⟩ := hopp_beyond_live x hx_gt_e
            have hy_star_ne0 : y_star ≠ 0 := fun h0 => by
              have : y_star' = e_opp := by simp [y_star', h0]
              rw [this] at hx2; linarith
            have hys_ray : y_star ∈ s.opp.ray := hy_star.1.resolve_left hy_star_ne0
            obtain ⟨u_s, hu_s⟩ := hopp_alive y_star hys_ray
            have hus_t : (u_s t).re = y_star' := by
              have hfu := QuantumZipper.F1.fwdMap_eq_of_isForwardSol hu_s ⟨t.coe_nonneg, le_rfl⟩
              dsimp only [y_star']; rw [if_neg hy_star_ne0]
              cases s with
              | left =>
                have hyp : 0 < y_star := by simpa [Side.opp, Side.ray, Side.sign] using hys_ray
                have hfl := InteractingSLE.WangWu.rightImg_sub_eq_re_fwdMap hWc hW0' t.coe_nonneg hyp hu_s
                rw [hfu, hWt] at hfl; exact hfl.symm
              | right =>
                have hyn : y_star < 0 := by have : 0 < (-1 : ℝ) * y_star := hys_ray; linarith
                have hfl := InteractingSLE.WangWu.neg_rightImg_neg_sub_eq_re_fwdMap hWc hW0' t.coe_nonneg hyn hu_s
                rw [hfu, hWt] at hfl; exact hfl.symm
            have hy_lt : s.opp.sign * y < s.opp.sign * y_star := by
              exact forward_side_order hWc hW0' t.coe_nonneg hy_ray hys_ray hu hu_s
                (show (u₁ t).re = x by rw [hux, Complex.ofReal_re]) hus_t hx2
            obtain ⟨hmem_old, hpunc_old, horig_old, hact_old⟩ := hside_past y hy_ray hy_lt
            have hpt_eq : (c.chart ∘ a.zipChart t) (realPt x) = c.chart (realPt y) := by
              show c.chart (a.zipChart t (realPt x)) = _; rw [hZ_real, hyEq]; rfl
            -- Local homeomorphism `φ(z) = (extendFrom QH (a.unzip t) z).re` around `x` mapping `x ↦ y`!
            let φ : ℝ → ℝ := fun z => (extendFrom QH (a.unzip t) (z : ℂ)).re
            have hφ_cont : Continuous φ :=
              Complex.continuous_re.comp (hB.continuousOn.comp_continuous Complex.continuous_ofReal fun _ => by simp [QuantumZipper.Hbar])
            have hφ_x : φ x = y := by simp [φ, hyEq]
            have hφ_live : ∀ z : ℝ, s.opp.sign * (z - e_opp) > 0 →
                a.zipChart t (realPt z) = realPt (φ z) ∧ φ z ∈ s.opp.ray ∧
                  ∃ u_z, QuantumZipper.IsForwardSol W (φ z : ℂ) t u_z ∧ u_z t = (z : ℂ) := fun z hz => by
              obtain ⟨yz, hyzr, hyzEq, uz, huz, huzt⟩ := hopp_beyond_live z hz
              have hφz : φ z = yz := by simp [φ, hyzEq]
              rw [hφz]; exact ⟨by rw [hZ_real, hyzEq]; rfl, hyzr, uz, huz, huzt⟩
            have hφ_inj : ∀ z₁ z₂ : ℝ, s.opp.sign * (z₁ - e_opp) > 0 → s.opp.sign * (z₂ - e_opp) > 0 →
                φ z₁ = φ z₂ → z₁ = z₂ := fun z₁ z₂ h1 h2 heq => by
              obtain ⟨_, _, u1, hu1, hu1t⟩ := hφ_live z₁ h1
              obtain ⟨_, _, u2, hu2, hu2t⟩ := hφ_live z₂ h2
              have hf1 := QuantumZipper.F1.fwdMap_eq_of_isForwardSol hu1 ⟨t.coe_nonneg, le_rfl⟩
              have hf2 := QuantumZipper.F1.fwdMap_eq_of_isForwardSol hu2 ⟨t.coe_nonneg, le_rfl⟩
              exact Complex.ofReal_injective (hu1t.symm.trans (hf1.symm.trans (by rw [heq]; exact hf2.trans hu2t)))
            -- `φ` maps any open neighborhood of `x` onto a neighborhood of `y` (by IVT + injectivity on `{z | s.opp.sign * (z - e_opp) > 0}`!)
            have hφ_open_nhds : ∀ δ > 0, (∀ z ∈ Icc (x - δ) (x + δ), s.opp.sign * (z - e_opp) > 0) →
                ∀ᶠ w in 𝓝 y, ∃ z ∈ Ioo (x - δ) (x + δ), φ z = w := fun δ hδ hsub => by
              have hne1 : φ (x - δ) ≠ y := fun h => by
                have := hφ_inj (x - δ) x (hsub _ ⟨le_rfl, by linarith⟩) hx_gt_e (h.trans hφ_x.symm); linarith
              have hne2 : φ (x + δ) ≠ y := fun h => by
                have := hφ_inj (x + δ) x (hsub _ ⟨by linarith, le_rfl⟩) hx_gt_e (h.trans hφ_x.symm); linarith
              have hdiff_side : (φ (x - δ) < y ∧ y < φ (x + δ)) ∨ (φ (x + δ) < y ∧ y < φ (x - δ)) := by
                -- If both `φ(x - δ)` and `φ(x + δ)` lay on the same side of `y`, IVT would give `z₁ ∈ (x-δ, x)` and `z₂ ∈ (x, x+δ)` with `φ z₁ = φ z₂`!
                rcases lt_or_gt_of_ne hne1 with h1 | h1 <;> rcases lt_or_gt_of_ne hne2 with h2 | h2
                · exfalso
                  obtain ⟨w₀, ha, hb⟩ := exists_between (max_lt h1 h2)
                  have hw1 : w₀ ∈ Ioo (φ (x - δ)) (φ x) := ⟨(max_lt_iff.1 ha).1, by rw [hφ_x]; exact hb⟩
                  have hw2 : w₀ ∈ Ioo (φ (x + δ)) (φ x) := ⟨(max_lt_iff.1 ha).2, by rw [hφ_x]; exact hb⟩
                  obtain ⟨z₁, hz₁, hfz₁⟩ := intermediate_value_Ioo (by linarith : x - δ ≤ x) hφ_cont.continuousOn hw1
                  obtain ⟨z₂, hz₂, hfz₂⟩ := intermediate_value_Ioo' (by linarith : x ≤ x + δ) hφ_cont.continuousOn hw2
                  have := hφ_inj z₁ z₂ (hsub z₁ ⟨hz₁.1.le, by linarith [hz₁.2]⟩) (hsub z₂ ⟨by linarith [hz₂.1], hz₂.2.le⟩) (hfz₁.trans hfz₂.symm)
                  linarith [hz₁.2, hz₂.1]
                · exact Or.inl ⟨h1, h2⟩
                · exact Or.inr ⟨h2, h1⟩
                · exfalso
                  obtain ⟨w₀, ha, hb⟩ := exists_between (lt_min h1 h2)
                  have hw1 : w₀ ∈ Ioo (φ x) (φ (x - δ)) := ⟨by rw [hφ_x]; exact ha, (lt_min_iff.1 hb).1⟩
                  have hw2 : w₀ ∈ Ioo (φ x) (φ (x + δ)) := ⟨by rw [hφ_x]; exact ha, (lt_min_iff.1 hb).2⟩
                  obtain ⟨z₁, hz₁, hfz₁⟩ := intermediate_value_Ioo' (by linarith : x - δ ≤ x) hφ_cont.continuousOn hw1
                  obtain ⟨z₂, hz₂, hfz₂⟩ := intermediate_value_Ioo (by linarith : x ≤ x + δ) hφ_cont.continuousOn hw2
                  have := hφ_inj z₁ z₂ (hsub z₁ ⟨hz₁.1.le, by linarith [hz₁.2]⟩) (hsub z₂ ⟨by linarith [hz₂.1], hz₂.2.le⟩) (hfz₁.trans hfz₂.symm)
                  linarith [hz₁.2, hz₂.1]
              rcases hdiff_side with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · filter_upwards [isOpen_Ioo.mem_nhds ⟨h1, h2⟩] with w hw
                obtain ⟨z, hz, hfz⟩ := intermediate_value_Ioo (by linarith : x - δ ≤ x + δ) hφ_cont.continuousOn hw
                exact ⟨z, hz, hfz⟩
              · filter_upwards [isOpen_Ioo.mem_nhds ⟨h1, h2⟩] with w hw
                obtain ⟨z, hz, hfz⟩ := intermediate_value_Ioo' (by linarith : x - δ ≤ x + δ) hφ_cont.continuousOn hw
                exact ⟨z, hz, hfz⟩
            have hmark_pull : ∀ z : ℝ, s.opp.sign * (z - e_opp) > 0 → z ∉ (a.reword c.w t).marks → φ z ∉ c.w.marks := by
              intro z hz hzm hfm
              obtain ⟨_, hφr, uz, huz, huzt⟩ := hφ_live z hz
              have hfu := QuantumZipper.F1.fwdMap_eq_of_isForwardSol huz ⟨t.coe_nonneg, le_rfl⟩
              rcases hfm with h0 | (⟨i, hi⟩ | ⟨j, hj⟩)
              · rw [h0] at hφr; simp [Side.ray] at hφr
              · cases s with
                | left =>
                  have hyp : 0 < φ z := by simpa [Side.opp, Side.ray, Side.sign] using hφr
                  linarith [hwok.1.2.1 i, hi]
                | right =>
                  have hyn : φ z < 0 := by have : 0 < (-1 : ℝ) * φ z := hφr; linarith
                  have hfl := InteractingSLE.WangWu.neg_rightImg_neg_sub_eq_re_fwdMap hWc hW0' t.coe_nonneg hyn huz
                  rw [hfu, huzt, Complex.ofReal_re, hWt] at hfl
                  let i' : Fin (a.reword c.w t).left.length := Fin.cast (N15_1M.length_left_rw (a := a) (w := c.w) (t := t)).symm i
                  have hxi' : (a.reword c.w t).xL i' = z := by
                    rw [N15_1M.xL_rw (a := a) (w := c.w) (t := t), hforceL]
                    change -InteractingSLE.MartChar.RealFlow.rightImg (-W) (-c.w.xL i) t - a.W t = z
                    rw [hi]; exact hfl
                  exact hzm (Or.inr (Or.inl ⟨i', hxi'⟩))
              · cases s with
                | right =>
                  have hyn : φ z < 0 := by have : 0 < (-1 : ℝ) * φ z := hφr; linarith
                  linarith [hwok.1.2.2.2 j, hj]
                | left =>
                  have hyp : 0 < φ z := by simpa [Side.opp, Side.ray, Side.sign] using hφr
                  have hfl := InteractingSLE.WangWu.rightImg_sub_eq_re_fwdMap hWc hW0' t.coe_nonneg hyp huz
                  rw [hfu, huzt, Complex.ofReal_re, hWt] at hfl
                  let j' : Fin (a.reword c.w t).right.length := Fin.cast (N15_1M.length_right_rw (a := a) (w := c.w) (t := t)).symm j
                  have hxj' : (a.reword c.w t).xR j' = z := by
                    rw [N15_1M.xR_rw (a := a) (w := c.w) (t := t), hforceR]
                    change InteractingSLE.MartChar.RealFlow.rightImg W (c.w.xR j) t - a.W t = z
                    rw [hj]; exact hfl
                  exact hzm (Or.inr (Or.inr ⟨j', hxj'⟩))
            have hht_pull : ∀ z : ℝ, s.opp.sign * (z - e_opp) > 0 → z ∉ (a.reword c.w t).marks →
                (a.reword c.w t).heights k z = c.w.heights k (φ z) := fun z hz hzm => by
              obtain ⟨_, hφr, uz, huz, huzt⟩ := hφ_live z hz
              have hfm := hmark_pull z hz hzm
              have hcum_eq := hcum_reword_alive s.opp hφr huz
              rw [huzt, Complex.ofReal_re] at hcum_eq
              rw [N7_3Pocket.heights_of_unmarked_cum hwok'.1 k hzm, N7_3Pocket.heights_of_unmarked_cum hwok.1 k hfm]
              have hz_ray : z ∈ s.opp.ray := by show 0 < s.opp.sign * z; rw [mul_sub] at hz; linarith [show 0 < s.opp.sign * e_opp from he_opp_ray]
              cases s with
              | left =>
                have h1 : 0 < z := by simpa [Side.opp, Side.ray, Side.sign] using hz_ray
                have h2 : 0 < φ z := by simpa [Side.opp, Side.ray, Side.sign] using hφr
                rw [if_neg (not_lt.2 h1.le), if_neg (not_lt.2 h2.le), show Side.right = Side.left.opp from rfl, hcum_eq]
              | right =>
                have h1 : z < 0 := by have : 0 < (-1 : ℝ) * z := hz_ray; linarith
                have h2 : φ z < 0 := by have : 0 < (-1 : ℝ) * φ z := hφr; linarith
                rw [if_pos h1, if_pos h2, show Side.left = Side.right.opp from rfl, hcum_eq]
            have horig_iff : (∀ᶠ z in 𝓝 x, (c.chart ∘ a.zipChart t) (realPt z) ∈ s.physicalRay) ↔
                (∀ᶠ w in 𝓝 y, c.chart (realPt w) ∈ s.physicalRay) := by
              constructor
              · intro hev
                obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.1 hev
                have hopen_e : ∀ᶠ z in 𝓝 x, s.opp.sign * (z - e_opp) > 0 :=
                  (continuous_const.mul (continuous_id.sub continuous_const)).continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hx_gt_e)
                obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.eventually_nhds_iff.1 hopen_e
                obtain ⟨δ, hδ, hδ1, hδ2⟩ := exists_pos_lt_lt hδ₁ hδ₂
                filter_upwards [hφ_open_nhds δ hδ (fun z hz => hball₂ (by
                  rw [Real.dist_eq]; exact (abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩).trans_lt hδ2))] with w hw
                obtain ⟨z, hz, rfl⟩ := hw
                have hz_e : s.opp.sign * (z - e_opp) > 0 := hball₂ (by
                  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩)
                have h1 := hball₁ (by
                  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩)
                have h2 := (hφ_live z hz_e).1
                show c.chart (realPt (φ z)) ∈ s.physicalRay; rwa [← h2]
              · intro hev
                have hpre := hφ_cont.continuousAt.preimage_mem_nhds (by rwa [hφ_x])
                have hopen_e : ∀ᶠ z in 𝓝 x, s.opp.sign * (z - e_opp) > 0 :=
                  (continuous_const.mul (continuous_id.sub continuous_const)).continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hx_gt_e)
                filter_upwards [hpre, hopen_e] with z hz1 hz2
                show c.chart (a.zipChart t (realPt z)) ∈ s.physicalRay
                rw [(hφ_live z hz2).1]; exact hz1
            have hmem_new : (c.chart ∘ a.zipChart t) (realPt x) ∈ (c.past.join d).trace := by
              rw [hpt_eq, N7_3Pocket.trace_join (hfin_c.trans hd_start.symm)]; exact Or.inl hmem_old
            refine ⟨hmem_new,
              fun hpunc => by
                show (c.chart ∘ a.zipChart t) (realPt x) ∈ s.physicalRay
                rw [hpt_eq]; refine hpunc_old ?_
                rw [eventually_nhdsWithin_iff] at hpunc ⊢
                obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.1 hpunc
                have hopen_e : ∀ᶠ z in 𝓝 x, s.opp.sign * (z - e_opp) > 0 :=
                  (continuous_const.mul (continuous_id.sub continuous_const)).continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hx_gt_e)
                obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.eventually_nhds_iff.1 hopen_e
                obtain ⟨δ, hδ, hδ1, hδ2⟩ := exists_pos_lt_lt hδ₁ hδ₂
                filter_upwards [hφ_open_nhds δ hδ (fun z hz => hball₂ (by
                  rw [Real.dist_eq]; exact (abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩).trans_lt hδ2))] with w hw hne
                obtain ⟨z, hz, rfl⟩ := hw
                have hz_e : s.opp.sign * (z - e_opp) > 0 := hball₂ (by
                  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩)
                have hzx : z ≠ x := fun h => hne (by rw [h, hφ_x]; exact mem_singleton _)
                have h1 := hball₁ (by
                  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩) hzx
                have h2 := (hφ_live z hz_e).1
                show c.chart (realPt (φ z)) ∈ s.physicalRay; rwa [← h2],
              fun hxm horig hnotU => by
                have h1 := hht_pull x hx_gt_e hxm
                rw [hφ_x] at h1
                have hnotU' : |(value ((c.chart ∘ a.zipChart t) (realPt x))).re| ∉ u.steps.map Prod.fst := hnotU
                rw [hpt_eq] at hnotU'
                show (a.reword c.w t).heights k x =
                  s.sign * lam k * (-1 + u.val |(value ((c.chart ∘ a.zipChart t) (realPt x))).re|)
                rw [h1, hpt_eq]
                exact horig_old (hφ_x ▸ hmark_pull x hx_gt_e hxm) (horig_iff.1 horig) hnotU',
              fun hxm hnot => by
                have hact := hact_old (hφ_x ▸ hmark_pull x hx_gt_e hxm) (mt horig_iff.2 hnot)
                have hpre := hφ_cont.continuousAt.preimage_mem_nhds (by rwa [hφ_x])
                have hopen_e : ∀ᶠ z in 𝓝 x, s.opp.sign * (z - e_opp) > 0 :=
                  (continuous_const.mul (continuous_id.sub continuous_const)).continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hx_gt_e)
                filter_upwards [hpre, hopen_e] with z hz1 hz2 hzm hznot
                rw [hht_pull z hz2 hzm]
                exact hz1 (hmark_pull z hz2 hzm) (by rwa [← (hφ_live z hz2).1])⟩,
        hlift', hα0', hh_eq'⟩

end IGBlueprint.Lib.N7_3Geometry
