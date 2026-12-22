import IGBlueprint.Lib.N6_5Meas
import IGBlueprint.Lib.N61_1F
import IGBlueprint.Lib.N6_4Paste
import IGBlueprint.Lib.N6_6Exchange

/-!
# Node 6.5, part 3: dilation invariance of `sideD`, `sideTilt`, and normalizers

* `holder_unique_of_noRealInterval`: uniqueness of `HolderLaw` for any simple half-chord with
  `noRealInterval c side` (via `N6_4.holder_eq_map`).
* `sideD_dilation`: for `a > 0` and simple half-chord `c` missing `realPt x`,
  `sideD (c.map (dilation a)) (a * x) = sideD c x`.
* `sideTilt_wdil`: `sideTilt k (wdil a w).atSide s (c.map (dilation a⁻¹)) = sideTilt k (w.atSide s) c`.
* `check_wdil_cum`: `(wdil a w).check` has the same cumulatives as `wdil a⁻¹ w.check`.
* `isTilt_wdil_side`: dilation transports one-sided `IsTilt` with the **exact same** normalizing
  integral (independent of the mark position `x > 0`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N6_5

open IGBlueprint IGBlueprint.Lib

/-- Uniqueness of `HolderLaw` for any simple half-chord tracing no open genuine interval. -/
theorem holder_unique_of_noRealInterval {k b : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal)
    (hb : -2 < b) {side : Side} {c : Curve} (hc : c.Simple ∧ halfChord c)
    (hn : noRealInterval c side) {P Q : Measure Curve}
    (hP : HolderLaw k w side b c P) (hQ : HolderLaw k w side b c Q) : P = Q := by
  haveI := N5_3.countable_disks (side := side) hc
  obtain ⟨F, hF, hFa, hPF⟩ := N6_4.holder_eq_map hk hw hb hc hn hP
  obtain ⟨G, hG, hGa, hQG⟩ := N6_4.holder_eq_map hk hw hb hc hn hQ
  set R := Measure.infinitePi (N5_3.sideDiskLaw (side := side) (c := c) k w b) with hR
  have hFG : F =ᵐ[R] G := by
    filter_upwards [hFa, hGa] with Y h1 h2
    obtain ⟨hY1, hFY⟩ := h1
    obtain ⟨hY2, hGY⟩ := h2
    rw [hFY, hGY]
  rw [hPF, hQG, Measure.map_congr hFG]

theorem holderDraw_eq_of_holderLaw {k b : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal)
    (hb : -2 < b) {side : Side} {c : Curve} (hc : c.Simple ∧ halfChord c)
    (hn : noRealInterval c side) {P : Measure Curve} (hP : HolderLaw k w side b c P) :
    holderDraw k w side b c = P :=
  holder_unique_of_noRealInterval hk hw hb hc hn
    (Classical.epsilon_spec ⟨P, hP⟩) hP

/-! ### Dilation invariance of `sideD` -/

theorem dilation_pt (a : ℝ) (z : ℂ) : dilation a (pt z) = pt ((a : ℂ) * z) := rfl

theorem dilation_realPt (a x : ℝ) : dilation a (realPt x) = realPt (a * x) := by
  unfold realPt
  rw [dilation_pt]
  push_cast
  rfl

theorem dilation_pole (a : ℝ) : dilation a pole = pole := rfl

theorem value_dilation (a : ℝ) (z : Sph) : value (dilation a z) = (a : ℂ) * value z := by
  induction z using OnePoint.rec with
  | infty =>
    show value pole = (a : ℂ) * value pole
    simp [value, pole]
  | coe w => rfl

theorem dilation_inj {a : ℝ} (ha : a ≠ 0) : Function.Injective (dilation a) := by
  intro x y h
  have := congrArg (dilation a⁻¹) h
  have hc : dilation a⁻¹ ∘ dilation a = id := N61_1.dil_inv_comp ha
  simpa only [← Function.comp_apply (f := dilation a⁻¹), hc, id_eq] using this

theorem dilation_mapsTo_half {a : ℝ} (ha : 0 < a) : MapsTo (dilation a) half half := by
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨(a : ℂ) * z, ?_, rfl⟩
  show 0 < ((a : ℂ) * z).im
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  exact mul_pos ha hz

theorem dilation_mapsTo_closure_half {a : ℝ} (ha : 0 < a) :
    MapsTo (dilation a) (closure half) (closure half) :=
  (dilation_mapsTo_half ha).closure (N17_2Rev.continuous_dilation ha)

theorem simple_map_dilation {c : Curve} (hs : c.Simple) {a : ℝ} (ha : 0 < a) :
    (c.map (dilation a)).Simple := by
  rw [N17_2Chart.map_eq isCompact_univ (subset_univ _)
    (N17_2Rev.continuous_dilation ha).continuousOn]
  refine N4_5B.simple_ofRaw fun u v he => ?_
  have he' := dilation_inj ha.ne' he
  have hrun : c.run u = c.run v := by
    rw [N17_2Chart.run_coe, N17_2Chart.run_coe]; exact he'
  exact Subtype.ext (hs u.2 v.2 hrun)

theorem trace_map_dilation (c : Curve) {a : ℝ} (ha : 0 < a) :
    (c.map (dilation a)).trace = dilation a '' c.trace := by
  rw [N17_2Chart.map_eq isCompact_univ (subset_univ _)
    (N17_2Rev.continuous_dilation ha).continuousOn, N19_2.trace_ofRaw]
  ext p
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨c.rep u, N17_2Chart.rep_mem_trace c u, rfl⟩
  · rintro ⟨_, h, rfl⟩
    rw [N19_2.trace_eq_range] at h
    obtain ⟨u, rfl⟩ := h
    exact ⟨u, rfl⟩

theorem halfChord_map_dilation {c : Curve} (hc : halfChord c) {a : ℝ} (ha : 0 < a) :
    halfChord (c.map (dilation a)) := by
  have hd := N17_2Rev.continuous_dilation ha
  rw [N17_2Chart.map_eq isCompact_univ (subset_univ _) hd.continuousOn]
  refine ⟨?_, ?_, ?_⟩
  · rw [N4_3Rep.start_ofRaw]
    show dilation a (c.rep 0) = pt 0
    rw [← N17_2Chart.run_coe, show ((0 : unitInterval) : ℝ) = 0 from rfl,
      show c.run 0 = c.start from rfl, hc.1, dilation_pt, mul_zero]
  · rw [N4_3Rep.finish_ofRaw]
    show dilation a (c.rep 1) = pole
    rw [← N17_2Chart.run_coe, show ((1 : unitInterval) : ℝ) = 1 from rfl,
      show c.run 1 = c.finish from rfl, hc.2.1, dilation_pole]
  · refine N17_2Comp.trace_ofRaw_subset isClosed_closure fun u => ?_
    exact dilation_mapsTo_closure_half ha (hc.2.2 (N17_2Chart.rep_mem_trace c u))

/-- For a simple half-chord `c` missing `realPt x` and `a > 0`, the incident pocket of
`c.map (dilation a)` at `a * x` has chart `dilation a ∘ p.chart` on `closure half`. -/
theorem dilation_ispec_chart {c : Curve} {x a : ℝ} (ha : 0 < a) {p q : Pocket}
    (hp : N9_8.ispec c x p) (hq : N9_8.ispec (c.map (dilation a)) (a * x) q) :
    EqOn q.chart (dilation a ∘ p.chart) (closure half) := by
  have htr := trace_map_dilation c ha
  have hd := N17_2Rev.continuous_dilation ha
  have hdinv := N17_2Rev.continuous_dilation (inv_pos.2 ha)
  have hside : q.side = p.side := by
    refine N6_6.side_eq_of_sign (N6_6.ispec_sign hq) ?_
    have h1 := N6_6.ispec_sign hp
    show 0 < p.side.sign * (a * x)
    rw [← mul_assoc, mul_comm p.side.sign a, mul_assoc]
    exact mul_pos ha h1
  have hdom : dilation a '' onSphere p.dom = onSphere q.dom := by
    have hopen : IsOpenMap (dilation a) := by
      intro U hU
      have he : dilation a '' U = dilation a⁻¹ ⁻¹' U := by
        ext z
        constructor
        · rintro ⟨w, hw, rfl⟩
          change dilation a⁻¹ (dilation a w) ∈ U
          have h1 : (dilation a⁻¹ ∘ dilation a) w = w := congrFun (N61_1.dil_inv_comp ha.ne') w
          rwa [show dilation a⁻¹ (dilation a w) = (dilation a⁻¹ ∘ dilation a) w from rfl, h1]
        · intro hz
          refine ⟨dilation a⁻¹ z, hz, ?_⟩
          have h1 : (dilation a ∘ dilation a⁻¹) z = z := by
            have := N61_1.dil_inv_comp (inv_ne_zero ha.ne')
            rw [inv_inv] at this
            exact congrFun this z
          exact h1
      rw [he]
      exact hU.preimage hdinv
    have hmapH : MapsTo (dilation a) (half \ c.trace) (half \ (c.map (dilation a)).trace) := by
      rintro z ⟨hz, hzn⟩
      refine ⟨dilation_mapsTo_half ha hz, fun hm => hzn ?_⟩
      rw [htr] at hm
      obtain ⟨w, hw, hwz⟩ := hm
      rwa [dilation_inj ha.ne' hwz] at hw
    have hcl_eq : closure (dilation a '' onSphere p.dom) = dilation a '' closure (onSphere p.dom) := by
      refine Subset.antisymm ?_ (image_closure_subset_closure_image hd)
      intro z hz
      refine ⟨dilation a⁻¹ z, ?_, ?_⟩
      · have hm : MapsTo (dilation a⁻¹) (dilation a '' onSphere p.dom) (onSphere p.dom) := by
          rintro _ ⟨w, hw, rfl⟩
          have h1 : (dilation a⁻¹ ∘ dilation a) w = w := congrFun (N61_1.dil_inv_comp ha.ne') w
          rwa [show dilation a⁻¹ (dilation a w) = (dilation a⁻¹ ∘ dilation a) w from rfl, h1]
        exact hm.closure hdinv hz
      · have := congrFun (N61_1.dil_inv_comp (inv_ne_zero ha.ne')) z
        rwa [inv_inv] at this
    refine N6_6Region.region_at ⟨hopen _ (N6_6Region.dom_region hp.1).1,
      (N6_6Region.dom_region hp.1).2.image _ hd.continuousOn⟩
      (N6_6Region.dom_region hq.1)
      ((image_mono (N6_6Region.dom_in hp.1)).trans hmapH.image_subset)
      (N6_6Region.dom_in hq.1) ?_ (N6_6Region.dom_closed hq.1) (N6_6.not_mem_trace hq) ?_
      (N6_6Region.base_closure hq.1 hq.2.1)
    · rw [hcl_eq]
      rintro _ ⟨⟨z, hz, rfl⟩, hm⟩
      refine mem_image_of_mem _ (N6_6Region.dom_closed hp.1 ⟨hz, ?_, ?_⟩)
      · have h1 := dilation_mapsTo_half (inv_pos.2 ha) hm.1
        have h2 : (dilation a⁻¹ ∘ dilation a) z = z := congrFun (N61_1.dil_inv_comp ha.ne') z
        rwa [show dilation a⁻¹ (dilation a z) = (dilation a⁻¹ ∘ dilation a) z from rfl, h2] at h1
      · intro hzt
        exact hm.2 (htr ▸ mem_image_of_mem _ hzt)
    · rw [hcl_eq, ← dilation_realPt a x]
      exact mem_image_of_mem _ (N6_6Region.base_closure hp.1 hp.2.1)
  have hpU := hp.1.2.2.2.2.1.1.1
  have hcomp_ext : Extended (dilation a ∘ p.chart) half (onSphere q.dom) := by
    refine ⟨⟨hpU.1.1, N6_6Region.dom_region hq.1, ?_, hd.comp_continuousOn hpU.1.2.2.2.1, ?_⟩,
      hd.comp_continuousOn hpU.2⟩
    · rw [← hdom]
      refine ⟨fun z hz => mem_image_of_mem _ (hpU.1.2.2.1.mapsTo hz),
        fun z hz w hw h => hpU.1.2.2.1.injOn hz hw (dilation_inj ha.ne' h),
        fun y hy => ?_⟩
      obtain ⟨u, hu, rfl⟩ := hy
      obtain ⟨z, hz, rfl⟩ := hpU.1.2.2.1.surjOn hu
      exact ⟨z, hz, rfl⟩
    · intro z hz hne
      have hp_ne : p.chart (pt z) ≠ pole := fun h =>
        hne (by simp [Function.comp_apply, h, dilation_pole])
      have hdiff := hpU.1.2.2.2.2 z hz hp_ne
      have heq : localCoord (dilation a ∘ p.chart) = fun w => (a : ℂ) * localCoord p.chart w := by
        funext w
        exact value_dilation a (p.chart (pt w))
      rw [heq]
      exact hdiff.const_mul (a : ℂ)
  have hqc := hq.1.2.2.2.2.1
  refine EqOn.symm (N6_6.eqOn_of_signs (σ := p.side.sign) (T := (c.map (dilation a)).trace)
    (N6_6.sign_mul_self _) hcomp_ext hqc.1.1 hqc.2
    (fun _ hu => by obtain ⟨z, -, rfl⟩ := hu; exact OnePoint.coe_ne_infty z)
    ?_ ?_ ?_ ?_ ?_ ?_)
  · intro t ht hmem
    rw [htr] at hmem
    obtain ⟨w, hw, hwz⟩ := hmem
    rw [dilation_inj ha.ne' hwz] at hw
    exact Set.disjoint_left.1 hp.1.2.2.2.2.2.2.1 ⟨realPt t, N9_8.mem_physicalRay.2 ht, rfl⟩ hw
  · intro t ht
    rw [htr]
    refine mem_image_of_mem _ ?_
    have hm : realPt t ∈ p.side.opp.physicalRay :=
      N9_8.mem_physicalRay.2 (by rw [N6_6.opp_sign]; linarith)
    have hb : p.chart (realPt t) ∈ bank p.chart p.side.opp := ⟨_, hm, rfl⟩
    rw [hp.1.2.2.2.2.2.2.2.1] at hb
    exact N9_8.openTrace_part_subset c _ _ hb
  · intro t ht hmem
    rw [← hside] at ht
    exact Set.disjoint_left.1 hq.1.2.2.2.2.2.2.1 ⟨realPt t, N9_8.mem_physicalRay.2 ht, rfl⟩ hmem
  · intro t ht
    rw [← hside] at ht
    have hm : realPt t ∈ q.side.opp.physicalRay :=
      N9_8.mem_physicalRay.2 (by rw [N6_6.opp_sign]; linarith)
    have hb : q.chart (realPt t) ∈ bank q.chart q.side.opp := ⟨_, hm, rfl⟩
    rw [hq.1.2.2.2.2.2.2.2.1] at hb
    exact N9_8.openTrace_part_subset _ _ _ hb
  · rw [hqc.1.2.1]
    exact N9_8.run_mem_trace _ _
  · rw [Function.comp_apply, hp.2.2.1, dilation_realPt, ← hside, hq.2.2.1]

/-- **Dilation invariance of `sideD`**: `sideD (c.map (dilation a)) (a * x) = sideD c x`. -/
theorem sideD_dilation {c : Curve} (hs : c.Simple) (hc : halfChord c) {x a : ℝ} (ha : 0 < a)
    (hx : realPt x ∉ c.trace) :
    sideD (c.map (dilation a)) (a * x) = sideD c x := by
  obtain ⟨p, hp⟩ := N6_6Pocket.exists_ispec hs hc.1 hc.2.1 hc.2.2 hx
  have hax : realPt (a * x) ∉ (c.map (dilation a)).trace := by
    rw [trace_map_dilation c ha, ← dilation_realPt a x]
    rintro ⟨w, hw, hwe⟩
    exact hx (dilation_inj ha.ne' hwe ▸ hw)
  have hsd := simple_map_dilation hs ha
  have hcd := halfChord_map_dilation hc ha
  obtain ⟨q, hq⟩ := N6_6Pocket.exists_ispec hsd hcd.1 hcd.2.1 hcd.2.2 hax
  have heq := dilation_ispec_chart ha hp hq
  have hside : q.side = p.side := by
    refine N6_6.side_eq_of_sign (N6_6.ispec_sign hq) ?_
    have h1 := N6_6.ispec_sign hp
    show 0 < p.side.sign * (a * x)
    rw [← mul_assoc, mul_comm p.side.sign a, mul_assoc]
    exact mul_pos ha h1
  have hsign_ray : p.side.sign ∈ p.side.ray := by
    show 0 < p.side.sign * p.side.sign
    rw [N6_6.sign_mul_self]; exact one_pos
  obtain ⟨dp, hdp_pos, hdp_at, hdp_inv⟩ := N6_6.realDerivatives hp.1 hsign_ray hp.2.2.1
  have hqat : q.atReal = fun u => a * p.atReal u := by
    funext u
    unfold Pocket.atReal
    rw [heq (N9_8.realPt_mem_closure_half u), Function.comp_apply, value_dilation]
    simp
  have hqderiv : HasDerivAt q.atReal (a * dp) q.side.sign := by
    rw [hqat, hside]
    exact hdp_at.const_mul a
  obtain ⟨dq, hdq_pos, hdq_at, hdq_inv⟩ := N6_6.realDerivatives hq.1
    (hside ▸ hsign_ray) hq.2.2.1
  have hdq_eq : dq = a * dp := hdq_at.unique hqderiv
  rw [N6_6.sideD_eq hp, N6_6.sideD_eq hq, N6_6.realInv_at hp, N6_6.realInv_at hq,
    hdp_inv.deriv, hdq_inv.deriv, hdq_eq]
  have habs_p : |p.side.sign| = 1 := by cases p.side <;> norm_num [Side.sign]
  have habs_q : |q.side.sign| = 1 := by cases q.side <;> norm_num [Side.sign]
  rw [abs_div, abs_div, habs_p, habs_q, div_one, div_one, abs_mul, abs_mul, abs_mul, abs_inv,
    abs_inv, abs_mul, abs_of_pos ha, mul_inv]
  field_simp [ha.ne', hdp_pos.ne']

/-- `sideTilt` scales with `wdil`: evaluating on `c.map (dilation a⁻¹)` equals the original tilt. -/
theorem sideTilt_wdil {k a : ℝ} (ha : 0 < a) {w : Word} (s : Side) {c : Curve} (hs : c.Simple)
    (hc : halfChord c) (hmiss : ∀ m ∈ w.atSide s, m.1 ≠ 0 → realPt (-(m.1)⁻¹) ∉ c.trace) :
    sideTilt k ((N61_1.wdil a w).atSide s) (c.map (dilation a⁻¹)) = sideTilt k (w.atSide s) c := by
  have hprod : ∀ (l : Marks) (d : Curve), sideTilt k l d =
      (l.map fun m => if m.1 = 0 then (1 : ℝ) else
        sideD d (-(m.1)⁻¹) ^ reversalExponent k (-m.2)).prod := fun l d => by
    unfold sideTilt
    simp only [List.get_eq_getElem]
    exact Fin.prod_univ_fun_getElem (M := ℝ) l
      (fun m => if m.1 = 0 then (1 : ℝ) else sideD d (-(m.1)⁻¹) ^ reversalExponent k (-m.2))
  rw [hprod, hprod]
  have hat : (N61_1.wdil a w).atSide s = (w.atSide s).map (fun m => (a * m.1, m.2)) := by
    cases s <;> rfl
  rw [hat, List.map_map]
  congr 1
  refine List.map_congr_left fun m hm => ?_
  simp only [Function.comp_apply]
  by_cases hm0 : m.1 = 0
  · simp [hm0]
  · have ham0 : a * m.1 ≠ 0 := mul_ne_zero ha.ne' hm0
    rw [if_neg ham0, if_neg hm0]
    have he : -((a * m.1)⁻¹) = a⁻¹ * (-(m.1)⁻¹) := by
      rw [mul_inv, neg_mul_eq_mul_neg]
    rw [he, sideD_dilation hs hc (inv_pos.2 ha) (hmiss m hm hm0)]

/-- `(wdil a w).check` has the same cumulatives as `wdil a⁻¹ w.check`. -/
theorem check_wdil_cum {a : ℝ} (ha : 0 < a) (w : Word) (s : Side) {r : ℝ} (hr : 0 ≤ r) :
    (N61_1.wdil a w).check.cum s r = (N61_1.wdil a⁻¹ w.check).cum s r := by
  have h1 : (N61_1.wdil a w).check.atSide s = (N61_1.wdil a w).checkSide s.opp := by cases s <;> rfl
  have h2 : (N61_1.wdil a⁻¹ w.check).atSide s =
      (w.checkSide s.opp).map (fun m => (a⁻¹ * m.1, m.2)) := by cases s <;> rfl
  rw [N14_1.cum_list', N14_1.cum_list', h1, h2, List.map_map]
  have htot : (N61_1.wdil a w).total s.opp = w.total s.opp := by
    rw [N7_1H.total_eq, N7_1H.total_eq]
    have : (N61_1.wdil a w).atSide s.opp = (w.atSide s.opp).map (fun m => (a * m.1, m.2)) := by
      cases s <;> rfl
    rw [this, List.map_map]; rfl
  unfold Word.checkSide
  rw [htot]
  have hat : (N61_1.wdil a w).atSide s.opp = (w.atSide s.opp).map (fun m => (a * m.1, m.2)) := by
    cases s <;> rfl
  rw [hat]
  simp only [List.map_cons, List.sum_cons, Function.comp_apply, mul_zero, abs_zero, if_pos hr]
  congr 1
  have hfilt : ((w.atSide s.opp).map (fun m => (a * m.1, m.2))).filter (fun m => m.1 ≠ 0) =
      ((w.atSide s.opp).filter (fun m => m.1 ≠ 0)).map (fun m => (a * m.1, m.2)) := by
    rw [List.filter_map]
    congr 1
    congr 1
    funext m
    simp [ha.ne']
  rw [hfilt, ← List.map_reverse, List.map_map, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun m _ => ?_
  simp only [Function.comp_apply]
  have he : -((a * m.1)⁻¹) = a⁻¹ * -(m.1)⁻¹ := by rw [mul_inv, neg_mul_eq_mul_neg]
  rw [he]

theorem ordered_wdil {a : ℝ} (ha : 0 < a) {w : Word} (hw : w.ordered) :
    (N61_1.wdil a w).ordered := by
  rw [N7_1K.ordered_iff] at hw ⊢
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [show (N61_1.wdil a w).left = w.left.map (fun m => (a * m.1, m.2)) from rfl,
      List.pairwise_map]
    exact hw.1.1.imp fun h => mul_le_mul_of_nonneg_left h ha.le
  · intro m hm
    obtain ⟨m0, hm0, rfl⟩ := List.mem_map.1 hm
    exact mul_nonpos_of_nonneg_of_nonpos ha.le (hw.1.2 m0 hm0)
  · rw [show (N61_1.wdil a w).right = w.right.map (fun m => (a * m.1, m.2)) from rfl,
      List.pairwise_map]
    exact hw.2.1.imp fun h => mul_le_mul_of_nonneg_left h ha.le
  · intro m hm
    obtain ⟨m0, hm0, rfl⟩ := List.mem_map.1 hm
    exact mul_nonneg ha.le (hw.2.2 m0 hm0)

theorem chordal_check_wdil {k a : ℝ} (hk : 0 < k) (ha : 0 < a) {w : Word} (hw : w.ordered) :
    chordal k (N61_1.wdil a w).check =
      (chordal k w.check).map (fun c => c.map (dilation a⁻¹)) := by
  have h1 := N14_1.chordal_eq_of_cum hk (N7_1K.ordered_check (ordered_wdil ha hw))
    (ordered_wdil (inv_pos.2 ha) (N7_1K.ordered_check hw))
    (fun s _ hr => check_wdil_cum ha w s hr)
  rw [h1, N61_1.chordal_wdil' hk (N7_1K.ordered_check hw) (inv_pos.2 ha)]

/-- **Dilation invariance of `ReversalByPowers` and its normalizing integral.** -/
theorem reversalByPowers_wdil {k a : ℝ} (hk : ordinary k) (ha : 0 < a) {w : Word}
    (hw : w.legal) (hrev : ReversalByPowers k w) :
    ReversalByPowers k (N61_1.wdil a w) ∧
      (∫ c, powers k (N61_1.wdil a w) c ∂chordal k (N61_1.wdil a w).check) =
        ∫ c, powers k w c ∂chordal k w.check := by
  have hmd : Measurable (fun c : Curve => c.map (dilation a⁻¹)) :=
    (N17_2Chart.continuous_mapCurve (N17_2Rev.continuous_dilation (inv_pos.2 ha))).measurable
  have hmd' : Measurable (fun c : Curve => c.map (dilation a)) :=
    (N17_2Chart.continuous_mapCurve (N17_2Rev.continuous_dilation ha)).measurable
  have hchk := chordal_check_wdil hk.1 ha hw.1
  have hleg := N7_1K.legal_check hw
  have hcomp_pow : ∀ᵐ c ∂chordal k w.check,
      powers k (N61_1.wdil a w) (c.map (dilation a⁻¹)) = powers k w c := by
    have hmiss : ∀ s : Side, ∀ᵐ c ∂chordal k w.check,
        ∀ m ∈ w.atSide s, m.1 ≠ 0 → realPt (-(m.1)⁻¹) ∉ c.trace := by
      intro s
      have h1 : ∀ᵐ c ∂chordal k w.check, ∀ m ∈ ((w.atSide s).toFinset : Set (ℝ × ℝ)), m.1 ≠ 0 →
          realPt (-(m.1)⁻¹) ∉ c.trace := by
        rw [ae_ball_iff (Finset.countable_toSet _)]
        intro m hm
        have hm' : m ∈ (w.atSide s).toFinset := Finset.mem_coe.1 hm
        by_cases hm0 : m.1 = 0
        · exact ae_of_all _ fun _ h => absurd hm0 h
        · have hray : -(m.1)⁻¹ ∈ s.opp.ray := by
            cases s with
            | left =>
              have hlt := lt_of_le_of_ne (N14_1.left_nonpos hw.1 (List.mem_toFinset.1 hm')) hm0
              show 0 < (1 : ℝ) * (-(m.1)⁻¹)
              rw [one_mul, neg_pos, inv_lt_zero]; exact hlt
            | right =>
              have hgt := lt_of_le_of_ne (N14_1.right_nonneg hw.1 (List.mem_toFinset.1 hm')) (Ne.symm hm0)
              show 0 < (-1 : ℝ) * (-(m.1)⁻¹)
              rw [neg_one_mul, neg_neg, inv_pos]; exact hgt
          exact (N5_3.ae_ordinary_word_polar hk hleg hray).mono fun _ h _ => h
      exact h1.mono fun c hc m hm => hc m (Finset.mem_coe.2 (List.mem_toFinset.2 hm))
    filter_upwards [N5_3.ae_ordinary_holder hk hleg .right, hmiss .right, hmiss .left] with c hc hr hl
    unfold powers
    change sideTilt k ((N61_1.wdil a w).atSide .right) (c.map (dilation a⁻¹)) *
      sideTilt k ((N61_1.wdil a w).atSide .left) (c.map (dilation a⁻¹)) =
      sideTilt k (w.atSide .right) c * sideTilt k (w.atSide .left) c
    rw [sideTilt_wdil ha .right hc.1.1 hc.1.2 hr, sideTilt_wdil ha .left hc.1.1 hc.1.2 hl]
  obtain ⟨hI, h0, hpos, hν⟩ := hrev
  have hwdil_legal : (N61_1.wdil a w).legal := by
    refine ⟨ordered_wdil ha hw.1, fun s r hr => ?_⟩
    have hcum : (N61_1.wdil a w).cum s r = w.cum s (a⁻¹ * r) := by
      rw [N14_1.cum_list', N14_1.cum_list']
      have hat : (N61_1.wdil a w).atSide s = (w.atSide s).map (fun m => (a * m.1, m.2)) := by
        cases s <;> rfl
      rw [hat, List.map_map]
      congr 1
      refine List.map_congr_left fun m _ => ?_
      simp only [Function.comp_apply, abs_mul, abs_of_pos ha]
      have hiff : a * |m.1| ≤ r ↔ |m.1| ≤ a⁻¹ * r := by
        rw [← le_div_iff₀' ha, div_eq_inv_mul]
      exact if_congr hiff rfl rfl
    rw [hcum]
    exact hw.2 s (a⁻¹ * r) (mul_nonneg (inv_pos.2 ha).le hr)
  have hpow_aem : AEMeasurable (powers k (N61_1.wdil a w)) (chordal k (N61_1.wdil a w).check) :=
    aemeasurable_powers_check hk hwdil_legal
  have hI' : Integrable (powers k (N61_1.wdil a w)) (chordal k (N61_1.wdil a w).check) := by
    rw [hchk, integrable_map_measure (hchk ▸ hpow_aem).aestronglyMeasurable hmd.aemeasurable]
    exact hI.congr (hcomp_pow.mono fun _ h => h.symm)
  have hint_eq : (∫ c, powers k (N61_1.wdil a w) c ∂chordal k (N61_1.wdil a w).check) =
      ∫ c, powers k w c ∂chordal k w.check := by
    rw [hchk, integral_map hmd.aemeasurable (hchk ▸ hpow_aem).aestronglyMeasurable]
    exact integral_congr_ae hcomp_pow
  refine ⟨⟨hI', ae_of_all _ (powers_nonneg k _), hint_eq.symm ▸ hpos, ?_⟩, hint_eq⟩
  -- Compare `reverseLaw (chordal k (wdil a w))` with `normalize (weight (chordal k (wdil a w).check) ...)`.
  have hrev_map : reverseLaw (chordal k (N61_1.wdil a w)) =
      (reverseLaw (chordal k w)).map (fun c => c.map (dilation a⁻¹)) := by
    unfold reverseLaw
    rw [N61_1.chordal_wdil' hk.1 hw.1 ha, Measure.map_map N17_2Rev.measurable_changeEnds hmd',
      Measure.map_map hmd N17_2Rev.measurable_changeEnds]
    congr 1
    funext c
    simp only [Function.comp_apply]
    have h1 := N17_2Rev.changeEnds_dil (inv_pos.2 ha) c
    rw [inv_inv] at h1
    exact h1.symm
  rw [hrev_map, hν, hchk]
  unfold normalize weight
  rw [Measure.map_smul _ hmd.aemeasurable]
  have hwd_map : (Measure.map (fun c : Curve => c.map (dilation a⁻¹)) (chordal k w.check)).withDensity
      (fun c => ENNReal.ofReal (powers k (N61_1.wdil a w) c)) =
      ((chordal k w.check).withDensity (fun c => ENNReal.ofReal (powers k w c))).map
        (fun c => c.map (dilation a⁻¹)) := by
    have hae_meas : powers k (N61_1.wdil a w) =ᵐ[Measure.map (fun c : Curve => c.map (dilation a⁻¹))
        (chordal k w.check)] powersMeas k (N61_1.wdil a w) := by
      rw [← hchk]
      filter_upwards [ae_sideTiltMeas_eq_check hk hwdil_legal .right,
        ae_sideTiltMeas_eq_check hk hwdil_legal .left] with c hr hl
      unfold powers powersMeas
      change sideTilt k ((N61_1.wdil a w).atSide .right) c *
        sideTilt k ((N61_1.wdil a w).atSide .left) c =
        sideTiltMeas k ((N61_1.wdil a w).atSide .right) c *
        sideTiltMeas k ((N61_1.wdil a w).atSide .left) c
      rw [hr, hl]
    rw [withDensity_congr_ae (hae_meas.mono fun _ h => congrArg ENNReal.ofReal h)]
    ext s hs
    rw [withDensity_apply _ hs, Measure.map_apply hmd hs, withDensity_apply _ (hmd hs),
      setLIntegral_map hs (measurable_powersMeas k _).ennreal_ofReal hmd]
    refine setLIntegral_congr_fun_ae (hmd hs) ?_
    have hae_back : ∀ᵐ c ∂chordal k w.check,
        powersMeas k (N61_1.wdil a w) (c.map (dilation a⁻¹)) = powers k (N61_1.wdil a w) (c.map (dilation a⁻¹)) := by
      have h1 := ae_of_ae_map (p := fun c => powers k (N61_1.wdil a w) c = powersMeas k (N61_1.wdil a w) c)
        hmd.aemeasurable hae_meas
      exact h1.mono fun _ h => h.symm
    filter_upwards [hae_back, hcomp_pow] with c h1 h2 _
    rw [h1, h2]
  rw [hwd_map, Measure.map_apply hmd MeasurableSet.univ, preimage_univ]

end IGBlueprint.Lib.N6_5
