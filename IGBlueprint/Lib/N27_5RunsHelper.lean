import IGBlueprint.Lib.N27_5BankRegular
import IGBlueprint.Lib.N27_5Defs
import IGBlueprint.Lib.N27_1RayFacts
import IGBlueprint.Lib.N27_3_Extend
import IGBlueprint.Lib.N22_1CurveParts
import IGBlueprint.Lib.N22_1PrefixRead
import IGBlueprint.Lib.N5_2P

/-! 27.5, capture: a run recorded by a helper code curve gives an actual
traversal of the helper which carries the same compact piece, and every
inner time of it is fresh. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N27_5

open IGBlueprint IGBlueprint.Lib

theorem runs_helper {U A : Window} {z : ℂ} {v : Ray}
    (hE : Exhausts (around U z) (exhauster (around U z))) (hR : RayReg (around U z) v)
    (k θ : ℝ) {e : ℕ} {J : Curve} (h : Runs A (Ray.geometry U z v e) J) :
    N27_1.liveSample (Passage.ray U z v k θ) z ∧
    ∃ l r : ℝ, l < r ∧ Icc l r ⊆ (Passage.ray U z v k θ).I ∧
      InjOn (Passage.ray U z v k θ).pos (Icc l r) ∧
      (Passage.ray U z v k θ).piece l r = J ∧
      ∀ w ∈ Ioo l r, (Passage.ray U z v k θ).fresh w := by
  have hord := N27_1.StageOrder hE hR.cons hR.cont
  have harc := N27_1.ArcSample (k := k) (θ := θ) (N27_1.ClockLog hord hE hR.stage)
  set u := Passage.ray U z v k θ with hu
  have hls := harc.1
  have hlocal : ∀ y ∈ u.I, u.localArc y := fun y hy => (hls.2.2.2.2.2 y hy).2
  refine ⟨hls, ?_⟩
  set T := Ray.endTime (around U z) v e with hT
  have hpos : ∀ y ≤ T, y ∈ u.I ∧ u.pos y = (v e).η y + z := by
    intro y hy
    have hyI : y ∈ u.I := ⟨e, hy⟩
    refine ⟨hyI, ?_⟩
    rw [harc.2 y hyI]
    show (Ray.atClock (around U z) v y).η y + z = _
    rw [(N27_1.ReadLogStage (fun m => hord m) (n := e) (t := y) hy).2]
    show (v e).η (min y y) + z = _
    rw [min_self]
  have hPR : v e ∈ N22_1.PrefixRegular :=
    N22_1.prefixRegular_of_cont (hR.cont e).1 (hR.cont e).2
  set Q : ℝ → Sph := fun x => translate z (N22_1.prefixFun (v e) T x) with hQ
  have htr : Continuous (translate z) := (Homeomorph.addRight z).onePointCongr.continuous
  have hQc : Continuous Q := htr.comp (N22_1.continuous_prefixFun hPR T)
  have hcode : Ray.geometry U z v e = Curve.ofFun Q := by
    show (Ray.code (around U z) v e).map (translate z) = _
    have h1 : Ray.code (around U z) v e = Curve.ofFun (N22_1.prefixFun (v e) T) := rfl
    rw [h1, N5_2.map_ofFun (N22_1.continuous_prefixFun hPR T).continuousOn htr]
    rfl
  have hQX : ∀ y ≤ T, Q (Real.exp (y - T)) = pt (u.pos y) := by
    intro y hy
    have hlog : T + Real.log (Real.exp (y - T)) = y := by
      rw [Real.log_exp]; ring
    show translate z (N22_1.prefixFun (v e) T (Real.exp (y - T))) = _
    rw [N22_1.prefixFun, if_neg (not_le.2 (Real.exp_pos _)), hlog, (hpos y hy).2]
    rfl
  set q : RawCurve := ⟨fun t => Q t, hQc.comp continuous_subtype_val⟩ with hq
  have hc : Curve.ofFun Q = Curve.ofRaw q := N1_2.ofFun_eq_ofRaw (q := q) fun u => rfl
  have hqx : ∀ x ∈ unitInterval, q (projIcc 0 1 zero_le_one x) = Q x := by
    intro x hx
    rw [projIcc_of_mem zero_le_one hx]
    rfl
  have hnc : ∀ c d : ℝ, 0 ≤ c → c < d → d ≤ 1 → ¬ ∀ x ∈ Icc c d, Q x = Q c := by
    intro c d hc0 hcd hd1 hcon
    set c' := max c (d / 2) with hc'
    have hd0 : 0 < d := hc0.trans_lt hcd
    have hc'd : c' < d := max_lt hcd (by linarith)
    have hc'0 : 0 < c' := (show 0 < d / 2 by linarith).trans_le (le_max_right _ _)
    set y0 := T + Real.log c' with hy0
    have hlogd : Real.log d ≤ 0 := Real.log_nonpos hd0.le hd1
    have hlt : Real.log c' < Real.log d := Real.log_lt_log hc'0 hc'd
    have hy0T : y0 ≤ T := by linarith
    obtain ⟨δ, hδ, hsub, -, hinj, -⟩ := hlocal y0 (hpos y0 hy0T).1
    set y1 := min (y0 + δ) (T + Real.log d) with hy1
    have h01 : y0 < y1 := lt_min (by linarith) (by linarith)
    have hy1T : y1 ≤ T := (min_le_right _ _).trans (by linarith)
    have hmem : Real.exp (y1 - T) ∈ Icc c' d := by
      constructor
      · have : Real.log c' ≤ y1 - T := by linarith
        have := Real.exp_le_exp.2 this
        rwa [Real.exp_log hc'0] at this
      · have : y1 - T ≤ Real.log d := by
          have := min_le_right (y0 + δ) (T + Real.log d)
          linarith
        have := Real.exp_le_exp.2 this
        rwa [Real.exp_log hd0] at this
    have hQy0 : Q c' = pt (u.pos y0) := by
      have h1 := hQX y0 hy0T
      have h2 : y0 - T = Real.log c' := by rw [hy0]; ring
      rwa [h2, Real.exp_log hc'0] at h1
    have e1 := hcon _ (show Real.exp (y1 - T) ∈ Icc c d from
      ⟨(le_max_left _ _).trans hmem.1, hmem.2⟩)
    have e2 := hcon c' ⟨le_max_left _ _, hc'd.le⟩
    rw [← e2, hQy0, hQX y1 hy1T] at e1
    have := hinj ⟨by linarith, min_le_left _ _⟩ ⟨by linarith, by linarith⟩
      (OnePoint.coe_injective e1)
    linarith
  have hL : 0 < Curve.clock q 1 := by
    rcases (N4_3Rep.clock_nonneg q 1).lt_or_eq with h' | h'
    · exact h'
    exfalso
    refine hnc 0 1 le_rfl zero_lt_one le_rfl fun x hx => ?_
    have h3 : Curve.clock q ⟨x, hx⟩ = 0 :=
      le_antisymm ((N4_3Rep.clock_mono q (b := 1) hx.2).trans h'.symm.le)
        (N4_3Rep.clock_nonneg _ _)
    have h4 := N4_3Rep.eq_of_clock_eq q (a := ⟨0, unitInterval.zero_mem⟩)
      (b := ⟨x, hx⟩) hx.1 (by
        rw [h3]
        exact N4_3Rep.clock_zero q)
    exact h4.symm
  have hrun : ∀ x ∈ unitInterval, (Curve.ofRaw q).run (StrongMarkov.phr q x) = Q x := by
    intro x hx
    rw [StrongMarkov.run_phr hL, hqx x hx]
  have hmono : StrictMonoOn (StrongMarkov.phr q) unitInterval := by
    intro x hx y hy hxy
    refine lt_of_le_of_ne (StrongMarkov.monotone_phr q hxy.le) fun he => ?_
    refine hnc x y hx.1 hxy hy.2 fun a ha => ?_
    have haI : a ∈ unitInterval := ⟨hx.1.trans ha.1, ha.2.trans hy.2⟩
    have h1 : StrongMarkov.phr q a = StrongMarkov.phr q x :=
      le_antisymm (he ▸ StrongMarkov.monotone_phr q ha.2) (StrongMarkov.monotone_phr q ha.1)
    rw [← hrun a haI, ← hrun x hx, h1]
  rw [hcode, hc] at h
  obtain ⟨s, t, hs, hst, ht, -, hdis, hinjc, hpart⟩ := h
  have hsur : ∀ y ∈ Icc (0 : ℝ) 1, ∃ x ∈ unitInterval, StrongMarkov.phr q x = y := by
    intro y hy
    have h1 := intermediate_value_Icc (zero_le_one' ℝ)
      (StrongMarkov.continuous_phr q).continuousOn
    rw [StrongMarkov.phr_zero hL, StrongMarkov.phr_one hL] at h1
    exact h1 hy
  obtain ⟨x1, hx1, h1⟩ := hsur s ⟨hs.le, (hst.trans ht).le⟩
  obtain ⟨x2, hx2, h2⟩ := hsur t ⟨(hs.trans hst).le, ht.le⟩
  have hx12 : x1 < x2 := (hmono.lt_iff_lt hx1 hx2).1 (by rw [h1, h2]; exact hst)
  have hx10 : 0 < x1 := by
    refine lt_of_le_of_ne hx1.1 fun he => hs.ne ?_
    rw [← h1, ← he, StrongMarkov.phr_zero hL]
  have hx21 : x2 < 1 := by
    refine lt_of_le_of_ne hx2.2 fun he => ht.ne ?_
    rw [← h2, he, StrongMarkov.phr_one hL]
  have hx20 : 0 < x2 := hx10.trans hx12
  set l := T + Real.log x1 with hl
  set r := T + Real.log x2 with hr
  have hlr : l < r := by
    have := Real.log_lt_log hx10 hx12
    linarith
  have hrT : r < T := by
    have := Real.log_neg hx20 hx21
    linarith
  have hsubI : Icc l r ⊆ u.I := fun y hy => (hpos y (hy.2.trans hrT.le)).1
  have hX : ∀ y ∈ Icc l r, Real.exp (y - T) ∈ Icc x1 x2 := by
    intro y hy
    constructor
    · have : Real.log x1 ≤ y - T := by linarith [hy.1]
      have := Real.exp_le_exp.2 this
      rwa [Real.exp_log hx10] at this
    · have : y - T ≤ Real.log x2 := by linarith [hy.2]
      have := Real.exp_le_exp.2 this
      rwa [Real.exp_log hx20] at this
  have hIcc01 : Icc x1 x2 ⊆ unitInterval := Icc_subset_Icc hx1.1 hx2.2
  have hphrmem : ∀ x ∈ Icc x1 x2, StrongMarkov.phr q x ∈ Icc s t := by
    intro x hx
    rw [← h1, ← h2]
    exact ⟨StrongMarkov.monotone_phr q hx.1, StrongMarkov.monotone_phr q hx.2⟩
  have hinj : InjOn u.pos (Icc l r) := by
    intro y hy y' hy' he
    have e1 : Q (Real.exp (y - T)) = Q (Real.exp (y' - T)) := by
      rw [hQX y (hy.2.trans hrT.le), hQX y' (hy'.2.trans hrT.le), he]
    rw [← hrun _ (hIcc01 (hX y hy)), ← hrun _ (hIcc01 (hX y' hy'))] at e1
    have e2 := hinjc (hphrmem _ (hX y hy)) (hphrmem _ (hX y' hy')) e1
    have e3 := hmono.injOn (hIcc01 (hX y hy)) (hIcc01 (hX y' hy')) e2
    have := Real.exp_injective e3
    linarith
  have hcont : ContinuousOn u.pos (Icc l r) := hls.2.2.2.1.mono hsubI
  have hpiece : u.piece l r = J := by
    set F : ℝ → Sph := fun w => pt (u.pos (l + (r - l) * w)) with hF
    have hmemF : ∀ w ∈ unitInterval, l + (r - l) * w ∈ Icc l r := by
      intro w hw
      have a1 := mul_le_of_le_one_right (sub_pos.2 hlr).le hw.2
      have a2 := mul_nonneg (sub_pos.2 hlr).le hw.1
      exact ⟨by linarith, by linarith⟩
    have hFc : ContinuousOn F unitInterval :=
      OnePoint.continuous_coe.comp_continuousOn (hcont.comp
        (continuous_const.add (continuous_const.mul continuous_id)).continuousOn hmemF)
    have haff : ∀ w ∈ unitInterval, x1 + (x2 - x1) * w ∈ Icc x1 x2 := by
      intro w hw
      have a1 := mul_le_of_le_one_right (sub_pos.2 hx12).le hw.2
      have a2 := mul_nonneg (sub_pos.2 hx12).le hw.1
      exact ⟨by linarith, by linarith⟩
    set g : ℝ → ℝ := fun w => (T + Real.log (x1 + (x2 - x1) * w) - l) / (r - l) with hg
    have hgb : ∀ w ∈ unitInterval, l ≤ T + Real.log (x1 + (x2 - x1) * w) ∧
        T + Real.log (x1 + (x2 - x1) * w) ≤ r := by
      intro w hw
      have a1 := haff w hw
      have a2 := Real.log_le_log hx10 a1.1
      have a3 := Real.log_le_log (hx10.trans_le a1.1) a1.2
      exact ⟨by linarith, by linarith⟩
    have hmapg : ∀ w ∈ unitInterval, g w ∈ unitInterval := fun w hw =>
      ⟨div_nonneg (by linarith [(hgb w hw).1]) (sub_pos.2 hlr).le,
        (div_le_one (sub_pos.2 hlr)).2 (by linarith [(hgb w hw).2])⟩
    have hgc : ContinuousOn g unitInterval := by
      refine ContinuousOn.div_const (ContinuousOn.sub (continuousOn_const.add
        (ContinuousOn.log (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
          fun w hw => (hx10.trans_le (haff w hw).1).ne')) continuousOn_const) _
    have hgm : MonotoneOn g unitInterval := by
      intro w hw w' hw' hww
      have a1 : x1 + (x2 - x1) * w ≤ x1 + (x2 - x1) * w' :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hww (sub_pos.2 hx12).le)
      have a2 := Real.log_le_log (hx10.trans_le (haff w hw).1) a1
      exact div_le_div_of_nonneg_right (by linarith) (sub_pos.2 hlr).le
    have hg0 : g 0 = 0 := by
      simp only [hg, mul_zero, add_zero, ← hl, sub_self, zero_div]
    have hg1 : g 1 = 1 := by
      have : x1 + (x2 - x1) * 1 = x2 := by ring
      simp only [hg, this, ← hr]
      exact div_self (sub_pos.2 hlr).ne'
    have hFg : Curve.ofFun (fun w => Q (x1 + (x2 - x1) * w)) = Curve.ofFun (F ∘ g) := by
      refine N5_2.ofFun_congr fun w hw => ?_
      have a1 := haff w hw
      have hxp : 0 < x1 + (x2 - x1) * w := hx10.trans_le a1.1
      have hle : T + Real.log (x1 + (x2 - x1) * w) ≤ T := (hgb w hw).2.trans hrT.le
      have hw1 := hQX _ hle
      have : T + Real.log (x1 + (x2 - x1) * w) - T = Real.log (x1 + (x2 - x1) * w) := by ring
      rw [this, Real.exp_log hxp] at hw1
      rw [hw1]
      show pt (u.pos (T + Real.log (x1 + (x2 - x1) * w))) = pt (u.pos (l + (r - l) * g w))
      congr 2
      have : (r - l) * g w = T + Real.log (x1 + (x2 - x1) * w) - l := by
        simp only [hg]
        exact mul_div_cancel₀ _ (sub_pos.2 hlr).ne'
      rw [this]
      ring
    have hJ : J = Curve.ofFun (fun w => Q (x1 + (x2 - x1) * w)) := by
      rw [← hpart, ← h1, ← h2, StrongMarkov.part_ofRaw hL hx1 hx2 hx12.le]
      refine N5_2.ofFun_congr fun w hw => ?_
      exact hqx _ (StrongMarkov.affine_mem hx1 hx2 hx12.le hw)
    rw [hJ, hFg, StrongMarkov.ofFun_comp' hFc hmapg hgc hgm hg0 hg1]
    rfl
  refine ⟨l, r, hlr, hsubI, hinj, hpiece, fun w hw => ?_⟩
  have hwlr : w ∈ Icc l r := Ioo_subset_Icc_self hw
  have hwT : w ≤ T := hwlr.2.trans hrT.le
  refine ⟨hlocal w (hsubI hwlr), ⟨hsubI hwlr, mem_Iic.2 le_rfl⟩, fun N hN hcl => ?_⟩
  obtain ⟨δ0, hδ0, hball⟩ := Metric.mem_nhds_iff.1 hN
  set δ := min δ0 (w - l) with hδdef
  have hδ : 0 < δ := lt_min hδ0 (by linarith [hw.1])
  set x3 := Real.exp (w - δ - T) with hx3
  have hx3mem : x3 ∈ Icc x1 x2 :=
    hX (w - δ) ⟨by linarith [min_le_right δ0 (w - l)], by linarith [hwlr.2]⟩
  have hx3w : x3 < Real.exp (w - T) := Real.exp_lt_exp.2 (by linarith)
  have hsub : (fun c : ℂ => pt c) '' (u.pos '' ((u.I ∩ Iic w) \ N)) ⊆ Q '' Icc 0 x3 := by
    rintro _ ⟨_, ⟨y, ⟨⟨-, hyw⟩, hyN⟩, rfl⟩, rfl⟩
    have hyw' : y ≤ w - δ := by
      by_contra hcon
      push Not at hcon
      refine hyN (hball ?_)
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have := min_le_left δ0 (w - l)
      have hyw1 : y ≤ w := hyw
      exact ⟨by linarith, by linarith⟩
    refine ⟨Real.exp (y - T), ⟨(Real.exp_pos _).le, Real.exp_le_exp.2 (by linarith)⟩, ?_⟩
    exact hQX y (by linarith)
  have hmem : pt (u.pos w) ∈ Q '' Icc 0 x3 :=
    closure_minimal hsub (isCompact_Icc.image hQc).isClosed
      (image_closure_subset_closure_image OnePoint.continuous_coe ⟨_, hcl, rfl⟩)
  obtain ⟨a, ha, he⟩ := hmem
  have haI : a ∈ unitInterval := ⟨ha.1, ha.2.trans (hIcc01 hx3mem).2⟩
  have haw : a < Real.exp (w - T) := ha.2.trans_lt hx3w
  have hXw := hX w hwlr
  have e1 : (Curve.ofRaw q).run (StrongMarkov.phr q a)
      = (Curve.ofRaw q).run (StrongMarkov.phr q (Real.exp (w - T))) := by
    rw [hrun a haI, hrun _ (hIcc01 hXw), he, hQX w hwT]
  rcases lt_or_ge (StrongMarkov.phr q a) s with has | has
  · have h0 : 0 ≤ StrongMarkov.phr q a := by
      rw [← StrongMarkov.phr_zero hL]
      exact StrongMarkov.monotone_phr q ha.1
    refine Set.disjoint_left.1 hdis ⟨_, ⟨h0, has⟩, e1⟩ ?_
    have hpc : ContinuousOn (fun w => pt (u.pos (l + (r - l) * w))) unitInterval := by
      refine OnePoint.continuous_coe.comp_continuousOn (hcont.comp
        (continuous_const.add (continuous_const.mul continuous_id)).continuousOn fun x hx => ?_)
      have a1 := mul_le_of_le_one_right (sub_pos.2 hlr).le hx.2
      have a2 := mul_nonneg (sub_pos.2 hlr).le hx.1
      exact ⟨by show l ≤ l + (r - l) * x; linarith, by show l + (r - l) * x ≤ r; linarith⟩
    rw [← hpiece, show u.piece l r = Curve.ofFun (fun w => pt (u.pos (l + (r - l) * w))) from rfl,
      N5_2.trace_ofFun hpc, hrun _ (hIcc01 hXw), hQX w hwT]
    refine ⟨(w - l) / (r - l), ⟨div_nonneg (by linarith [hw.1]) (sub_pos.2 hlr).le,
      (div_le_one (sub_pos.2 hlr)).2 (by linarith [hw.2])⟩, ?_⟩
    show pt (u.pos (l + (r - l) * ((w - l) / (r - l)))) = pt (u.pos w)
    rw [mul_div_cancel₀ _ (sub_pos.2 hlr).ne', add_sub_cancel]
  · have haIcc : StrongMarkov.phr q a ∈ Icc s t := by
      refine ⟨has, ?_⟩
      rw [← h2]
      exact StrongMarkov.monotone_phr q (haw.le.trans hXw.2)
    have e2 := hinjc haIcc (hphrmem _ hXw) e1
    exact haw.ne (hmono.injOn haI (hIcc01 hXw) e2)

end IGBlueprint.Lib.N27_5
