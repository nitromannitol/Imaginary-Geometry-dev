import IGBlueprint.Lib.N11_4SsbCut
import IGBlueprint.Lib.N11_4SglDed
import IGBlueprint.Lib.N11_4SdgDefs
import IGBlueprint.Lib.N11_1FinCur

/-! # Node 11.4, `WholeStep`: a nice path up to its first dead point is the path of a whole stroke

`whole_of_nice`: a nice path which keeps off the other half of the line and ends at the first point at which the word is `≤ -2` is the path of a stage as in
`N11_4Sdg.Runs.act`. `thin_nice`: a nice path has no interval of the line. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shf
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N11_4Sdg (dead)
open IGBlueprint.Lib.N11_4Sqc (Nice fine_of_nice)
open InteractingSLE.MartChar.RealFlow (rightImg)

variable {v : Word} {Y : Curve} {t : Side} {b : Stage} {T : ℝ≥0}

/-- A nice path has no interval of the line. -/
theorem thin_nice (h : Nice Y) (x y : ℝ) (hxy : x < y) : ∃ z ∈ Icc x y, realPt z ∉ Y.trace := by
  by_contra hn
  push Not at hn
  have hs : IsPreconnected (realPt '' Icc x y) :=
    isPreconnected_Icc.image _ (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn
  have h1 := N11_4Ssn.no_run h hs (by rintro _ ⟨z, hz, rfl⟩; exact hn z hz)
    (disjoint_left.2 (by rintro _ ⟨z, -, rfl⟩; exact N11_4Ssn.real_out z))
  have h2 := h1 (mem_image_of_mem realPt (left_mem_Icc.2 hxy.le)) (mem_image_of_mem realPt (right_mem_Icc.2 hxy.le))
  exact hxy.ne (Complex.ofReal_injective (OnePoint.coe_injective h2))

/-- A path with a finite life is its last segment. -/
theorem path_seg {a : Stage} (ha : a.generated) (hl : a.life ≠ ⊤) : a.path = a.segment a.life.toNNReal := by
  rw [← N11_1FinHit.path_cut ha]
  have h := N11_1FinCur.cutE_life ha
  rw [N11_1FinCur.cutE, ite_eq_right hl] at h
  exact h.symm

/-- The stage of a nice path is injective up to its end. -/
theorem inj_of (hb : N11_1FinDefs.Fine v b) (hT : 0 < T) (hl : b.life = T) (hs : (b.segment T).Simple) :
    ∀ x y : ℝ≥0, x < y → y ≤ T → b.η x ≠ b.η y := by
  obtain ⟨φ, hφ⟩ := N11_4Sqc.exists_clk (t := T) hb
  have hT' : (0 : ℝ) < T := hT
  intro x y hxy hy e
  have hx' : (x : ℝ) < y := hxy
  have hy' : (y : ℝ) ≤ T := hy
  have hr : ∀ z : ℝ≥0, z ≤ T → (z : ℝ) / T ∈ unitInterval ∧ N11_4Sqc.raw b T (z / T) = b.η z := fun z hz =>
    ⟨⟨by positivity, (div_le_one hT').2 hz⟩, by unfold N11_4Sqc.raw; rw [mul_div_cancel₀ _ hT'.ne', Real.toNNReal_coe]⟩
  obtain ⟨x1, x2⟩ := hr x (hxy.le.trans hy)
  obtain ⟨y1, y2⟩ := hr y hy
  have hlt : (x : ℝ) / T < y / T := div_lt_div_of_pos_right hx' hT'
  have e1 : φ (x / T) = φ (y / T) := hs (hφ.maps x1) (hφ.maps y1) (by rw [hφ.run _ x1, hφ.run _ y1, x2, y2, e])
  have e2 : ∀ r ∈ Icc ((x : ℝ) / T) (y / T), b.η ((T : ℝ) * r).toNNReal = b.η x := fun r hr' => by
    have r1 : r ∈ unitInterval := ⟨x1.1.trans hr'.1, hr'.2.trans y1.2⟩
    have e3 : φ r = φ (x / T) := le_antisymm ((hφ.mono r1 y1 hr'.2).trans e1.ge) (hφ.mono x1 r1 hr'.1)
    have e4 := hφ.run r r1
    rw [e3, hφ.run _ x1, x2] at e4
    exact (OnePoint.coe_injective e4).symm
  obtain ⟨m, m1, m2⟩ := exists_between hlt
  have h3 : ((T : ℝ) * m).toNNReal < T := by
    rw [Real.toNNReal_lt_iff_lt_coe (mul_nonneg hT'.le (x1.1.trans m1.le))]
    calc (T : ℝ) * m < T * 1 := mul_lt_mul_of_pos_left (m2.trans_le y1.2) hT'
      _ = T := mul_one _
  have h4 := hb.simple.1 (show ((((T : ℝ) * m).toNNReal : ℝ≥0) : ℝ≥0∞) < b.life by rw [hl]; exact ENNReal.coe_lt_coe.2 h3)
    (show (x : ℝ≥0∞) < b.life by rw [hl]; exact ENNReal.coe_lt_coe.2 (hxy.trans_le hy)) (e2 m ⟨m1.le, m2.le⟩)
  have h5 : (T : ℝ) * m = x := by
    have := congrArg NNReal.toReal h4
    rwa [Real.coe_toNNReal _ (mul_nonneg hT'.le (x1.1.trans m1.le))] at this
  have h6 : m = x / T := by rw [← h5]; field_simp
  exact m1.ne' h6

/-- A fine stage with a finite life is regular. -/
theorem reg8 (hb : N11_1FinDefs.Fine v b) (hT : 0 < T) (hl : b.life = T) : b ∈ N8_1Fin.Reg := by
  have hg := hb.traced.generated
  have hη : Continuous b.η := N2_5.continuous_eta_of_generated hg
  have hfr := hb.traced.frozen
  have hD : b ∈ StrongMarkov.DrvGood := ⟨⟨hfr.1, hfr.2.1⟩, hb.traced.zero⟩
  have e1 : (fun t => StrongMarkov.wP t b) = b.W := by
    funext t
    simp only [StrongMarkov.wP, ite_eq_left hD]
  have e2 : StrongMarkov.ηP b = b.η := by simp only [StrongMarkov.ηP, ite_eq_left hη]
  have hlast : ∀ u : ℝ≥0, T ≤ u → b.η u = b.η T := fun u hu => by
    have h := hg.2.2.1 u (by rw [hl]; exact ENNReal.coe_le_coe.2 hu)
    rwa [hl, ENNReal.toNNReal_coe] at h
  refine ⟨hD, PathMeasurable.good_of_generated hg, by rw [e1, e2]; exact hg.1, by rw [hl]; exact ENNReal.coe_pos.2 hT, fun q => ?_, fun q r hq hr => ?_⟩
  · rcases le_total (q : ℝ).toNNReal T with h | h
    · exact hg.2.1 _ (by rw [hl]; exact ENNReal.coe_le_coe.2 h)
    · rw [hlast _ h]; exact hg.2.1 _ hl.ge
  · rw [hl] at hq hr
    have hq' := (ENNReal.coe_lt_coe.1 hq).le
    have hr' := (ENNReal.coe_lt_coe.1 hr).le
    refine ⟨?_, by rw [hlast _ hq', hlast _ hr']⟩
    exact ((hfr.2.2.2 _ (by rw [hl]; exact ENNReal.coe_le_coe.2 hq')).1).trans ((hfr.2.2.2 _ (by rw [hl]; exact ENNReal.coe_le_coe.2 hr')).1).symm

theorem img_cont {W : ℝ → ℝ} (hW : Continuous W) (x : ℝ) : Continuous fun t : ℝ≥0 => rightImg W x t :=
  (InteractingSLE.MartChar.RealFlow.continuousOn_rightImg hW x).comp_continuous NNReal.continuous_coe fun t => t.2

/-- **A nice path up to its first dead point is the path of a whole stroke.** -/
theorem whole_of_nice (hw : v.ordered) (h : Nice Y) (hoff : Disjoint Y.trace t.opp.physicalRay) (hd : Y.finish ∈ dead t v) :
    ∃ a ∈ N8_1Fin.Reg, Fit t v a ∧ a.life < ⊤ ∧ a.path = Y := by
  obtain ⟨b, T, hb, hT, hl, e⟩ := fine_of_nice hw h
  have hg := hb.traced.generated
  have hη : Continuous b.η := N2_5.continuous_eta_of_generated hg
  have hfr := hb.traced.frozen
  have hlt : b.life < ⊤ := by rw [hl]; exact ENNReal.coe_lt_top
  have hTl : b.life.toNNReal = T := by rw [hl, ENNReal.toNNReal_coe]
  have hp : b.path = Y := by rw [path_seg hg hlt.ne, hTl, ← e]
  have hinj := inj_of hb hT hl (e ▸ h.simple)
  have hfrW : ∀ u, T ≤ u → b.W u = b.W T := fun u hu => by
    have := (hfr.2.2.2 u (by rw [hl]; exact ENNReal.coe_le_coe.2 hu)).1
    rwa [hTl] at this
  obtain ⟨η, h1, hF⟩ := exists_ext v hfr.1 hb.traced.zero hg hl hfrW
  have hfin : Y.finish = pt (b.η T) := by
    have hcη : Continuous η := N2_5.continuous_eta_of_generated hF.good.1
    rw [← hp, ← longer_segment (w := v) hg hT hl hcη h1, N6_4Fin.finish_segment hF.good hT]
    show pt (η T) = _
    rw [h1 T le_rfl]
  obtain ⟨r, hr, hc, er⟩ := hd
  have hland : b.η T = ((t.sign * r : ℝ) : ℂ) := OnePoint.coe_injective (hfin.symm.trans er)
  have hsr : t.sign * (t.sign * r) = r := by rw [← mul_assoc, sign_sq, one_mul]
  have cR : ∀ x : ℝ, Continuous fun u : ℝ≥0 => rightImg b.toDrive.realDriver x u := img_cont (hfr.1.comp continuous_real_toNNReal)
  have cL : ∀ x : ℝ, Continuous fun u : ℝ≥0 => -rightImg (fun s => -b.toDrive.realDriver s) x u := fun x =>
    (img_cont (hfr.1.comp continuous_real_toNNReal).neg x).neg
  have hR : ∀ j, b.toDrive.right v j T = rightImg b.toDrive.realDriver (v.xR j) T := fun j =>
    N42_1Fin.eq_upto (hfr.2.1 .right j) (cR _) (fun s hs => N42_1Fin.right_img hfr.1 hb.traced.zero hb.traced.transports hs j) hT hl.ge
  have hL : ∀ i, b.toDrive.left v i T = -rightImg (fun s => -b.toDrive.realDriver s) (-v.xL i) T := fun i =>
    N42_1Fin.eq_upto (hfr.2.1 .left i) (cL _) (fun s hs => N42_1Fin.left_img hfr.1 hb.traced.transports hs i) hT hl.ge
  have hthr : ¬ (b.reword v T).ready := by
    have L : Lnd t b.toDrive.realDriver T (t.sign * r) :=
      lnd_of hF.good hT (by rw [hsr]; exact hr) ((h1 T le_rfl).trans hland) fun q hq => by
        show η q ≠ _
        rw [h1 q hq.le, ← hland]; exact hinj q T hq le_rfl
    refine N11_4Sgl.not_ready (t := t) ?_
    have e1 : (longer v b η).reword v T = b.reword v T := longer_reword hR hL
    have e2 : (longer v b η).reword v T = pushed v b.toDrive.realDriver T := by
      have h3 : ∀ v : Word, v = ⟨v.left, v.right⟩ := fun v => rfl
      rw [h3 ((longer v b η).reword v T), N6_4Fin.reword_left hF T, N6_4Fin.reword_right hF T]
      rfl
    rw [← e1, e2, N11_4Sgl.cum_land hw L, hsr]
    exact hc
  refine ⟨b, reg8 hb hT hl, ⟨hfr.1, hb.traced.zero, hg, hp ▸ h.simple, hp ▸ hoff, fun x y hxy => ?_, fun _ => ?_⟩, hlt, hp⟩
  · rw [hp]; exact thin_nice h x y hxy
  · refine ⟨?_, ?_, ⟨t.sign * r, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> try rw [hTl]
    · exact hT
    · exact hfrW
    · rw [hsr]; exact hr
    · exact hland
    · exact fun u hu => hinj u T hu le_rfl
    · exact hR
    · exact hL
    · exact hthr

end IGBlueprint.Lib.N11_4Shf
