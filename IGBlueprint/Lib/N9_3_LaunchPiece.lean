import IGBlueprint.Lib.N7_3
import IGBlueprint.Lib.N7_2Algebra

set_option autoImplicit false

/-! 9.3/38. One launch appends a simple piece containing no real interval. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_3
open IGBlueprint IGBlueprint.Lib InteractingSLE LQGMetric Complex
open IGBlueprint.Lib.N7_3Geometry IGBlueprint.Lib.N7_3Base IGBlueprint.Lib.N7_2Algebra

local notation "QH" => QuantumZipper.H

set_option maxHeartbeats 3200000 in
theorem LaunchPiece {k : ℝ} (hk : ordinary k) {s : Side} {u : Wall} {h : HField} {c : Cursor}
    (hg : N7_3Geometry.CursorGeom k s u h c) (hd : c.done = false) (hw : c.w.ready)
    (hr : let a := sampleStage (k,c.w,c.h)
      a.generated ∧ Continuous a.W ∧ a.W 0 = 0 ∧ a.path.Simple ∧
      Disjoint a.path.trace s.opp.physicalRay ∧ (a.life = ⊤ → a.path.finish = pole)) :
    ∃ B : Curve, (c.activeStep k).past = c.past.join B ∧ B.Simple ∧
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
  set a := sampleStage (k, c.w, c.h)
  obtain ⟨hgen, hW, hW0, hasimp, hadisj, hlife_top⟩ := hr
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
      ⟨(N17_2Chart.pt_value (hg.finite_on_cl hd z (le_of_lt hz))).symm, (hdom ▸ mem_image_of_mem _ hz).1⟩
    have hc_not_H : ∀ z ∈ QH, c.chart (pt z) ∉ s.physicalRay ∧ c.chart (pt z) ≠ pole := fun z hz => by
      obtain ⟨hpt, hmem⟩ := hpt_H z hz
      exact ⟨fun ⟨x, _, hx⟩ => by
        have := OnePoint.coe_injective (hpt.symm.trans hx.symm)
        rw [this] at hmem; simp [QuantumZipper.H] at hmem, hg.finite_on_cl hd z (le_of_lt hz)⟩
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
    · exfalso; rw [h10, h2p, hpole] at heq; exact hg.finite_on_cl hd 0 (by simp) heq
    · exfalso; rw [h10, ← h2H] at heq; exact hc_H_ne_0 z₂ hz₂ heq.symm
    · exfalso; rw [h10, ← h2R] at heq; exact hc_ray_ne_0 x₂ hx₂ heq.symm
    · exfalso; rw [h1p, h20, hpole] at heq; exact hg.finite_on_cl hd 0 (by simp) heq.symm
    · exact h1p.trans h2p.symm
    · exfalso; rw [h1p, ← h2H, hpole] at heq; exact (hc_not_H z₂ hz₂).2 heq.symm
    · exfalso; rw [h1p, ← h2R, hpole] at heq; exact hg.finite_on_cl hd (x₂ : ℂ) (by simp) heq.symm
    · exfalso; rw [← h1H, h20] at heq; exact hc_H_ne_0 z₁ hz₁ heq
    · exfalso; rw [← h1H, h2p, hpole] at heq; exact (hc_not_H z₁ hz₁).2 heq
    · rw [← h1H, ← h2H]; congr 1
      rw [← h1H, ← h2H, (hpt_H z₁ hz₁).1, (hpt_H z₂ hz₂).1] at heq
      exact hinj hz₁ hz₂ (OnePoint.coe_injective heq)
    · exfalso; rw [← h1H, ← h2R] at heq; exact (hc_not_H z₁ hz₁).1 (heq ▸ hs_ray x₂ hx₂)
    · exfalso; rw [← h1R, h20] at heq; exact hc_ray_ne_0 x₁ hx₁ heq
    · exfalso; rw [← h1R, h2p, hpole] at heq; exact hg.finite_on_cl hd (x₁ : ℂ) (by simp) heq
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
      have hpt := (N17_2Chart.pt_value (hg.finite_on_cl hd z (le_of_lt hz))).symm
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
      · exact (hg.pole_not_mem hd (by rwa [hrp, hpole] at hz1)).elim
      · exfalso
        have hpt := (N17_2Chart.pt_value (hg.finite_on_cl hd w (le_of_lt hw))).symm
        have hmem := hdom ▸ mem_image_of_mem (localCoord c.chart) hw
        rw [← hrH, hpt] at hz1
        exact hmem.2 (N7_3Base.mem_fillH_of_mem ⟨hmem.1, hz1⟩)
      · exfalso
        rw [← hrR] at hz1
        exact Set.disjoint_left.1 hs_disj ⟨realPt x, ⟨x, hx, rfl⟩, rfl⟩ hz1
    · rintro rfl
      exact ⟨⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, ⟨0, ⟨le_rfl, zero_le_one⟩, hd_start.trans hfin_c.symm⟩⟩
  refine ⟨d, ?_, hd_simp, hfin_c.trans hd_start.symm, hdis_tr, Or.inl hd_no_real⟩
  unfold Cursor.activeStep
  dsimp only
  split_ifs <;> rfl

end IGBlueprint.Lib.N9_3
