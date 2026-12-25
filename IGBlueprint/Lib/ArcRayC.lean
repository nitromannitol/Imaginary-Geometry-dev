import IGBlueprint.Lib.ArcRay
import IGBlueprint.Lib.N21_2OldOrder
import IGBlueprint.Lib.N17_2Chart

/-! # The ray of a simple arc: separator, geometry, banks and reading

Proofs of the pieces `Passive`, `Geometric`, `Reading`, `Banks` and `LineForm` of `ArcRay`. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.ArcRay
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N24_3Fin (Hull capOf ext Trans DiskStep Fam E circle_E cis_eq_E cis_mul_neg)
open IGBlueprint.Lib.N24_5Scale (cis_add cis_fracTurn)

/-! ## Piece 11: the separator -/

section Passive
variable {α : ℝ → ℂ} {x y : ℝ → ℂ} {P : ℝ → ℝ → ℂ → ℂ} {T : ℝ} {u W : ℝ → ℝ}

theorem arc_ne (hα : Arc α) {v : ℝ} (hv : v ∈ Ioc (0 : ℝ) 1) : α v ≠ 0 := fun h =>
  hv.1.ne' (hα.inj ⟨hv.1.le, hv.2⟩ ⟨le_rfl, zero_le_one⟩ (h.trans hα.zero.symm))

/-- The root is not the tip. -/
theorem root_ne_tip (hα : Arc α) (ha : Access α x y) {v : ℝ} (hv : v ∈ Ioc (0 : ℝ) 1) :
    y v ≠ x v := fun h => arc_ne hα hv (by rw [← ha.tip v hv, ← h, ha.root v hv])

/-- The root is never opened: a step sends the root of the longer arc to the root of the shorter. -/
theorem root_step (hα : Arc α) (ha : Access α x y) (hP : Steps α P) {v w : ℝ} (hv : 0 < v)
    (hvw : v ≤ w) (hw : w ≤ 1) : P v w (y w) = y v := by
  have hw' : w ∈ Ioc (0 : ℝ) 1 := ⟨hv.trans_le hvw, hw⟩
  have hn := ha.root_norm w hw'
  have hy0 : y w ≠ 0 := by
    intro h
    rw [h, norm_zero] at hn
    exact zero_ne_one hn
  have ht := hP.trans v w hv hvw hw
  refine ha.root_only v ⟨hv, hvw.trans hw⟩ _ (le_antisymm (ht.le hn.le) ?_) ?_
  · by_contra! hlt
    obtain ⟨r, hr, h0⟩ := (hP.opened v w hv hvw hw _ hn).1 hlt
    rw [ha.root w hw'] at h0
    exact arc_ne hα ⟨hv.trans hr.1, hr.2.trans hw⟩ h0
  · rw [ht.rel _ hn.le hy0, ha.root w hw']

/-- The angle from the tip to the root, in `(0, 2π)`. -/
def rootAng (y : ℝ → ℂ) (u W : ℝ → ℝ) (s : ℝ) : ℝ := π + (-(y (u s) * cis (-W s))).arg

theorem neg_slit {q : ℂ} (h : ‖q‖ = 1) (h1 : q ≠ 1) : -q ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff_arg.2 ⟨fun ha => h1 ?_, fun h0 => ?_⟩
  · have h2 := circle_E (y := -q) (by rw [norm_neg, h])
    rw [ha, ← cis_eq_E, cis, Complex.exp_pi_mul_I] at h2
    exact neg_injective h2
  · rw [neg_eq_zero] at h0
    rw [h0, norm_zero] at h
    exact zero_ne_one h

theorem rootAng_spec (hα : Arc α) (ha : Access α x y) (hu : Clock α T u) (hW : Driver T u x W)
    {s : ℝ} (hs : s ≤ T) :
    -(y (u s) * cis (-W s)) ∈ Complex.slitPlane ∧ rootAng y u W s ∈ Ioo 0 (2 * π) ∧
      cis (W s + rootAng y u W s) = y (u s) := by
  have hm := hu.mem s hs
  have hq : ‖y (u s) * cis (-W s)‖ = 1 := by
    rw [norm_mul, ha.root_norm _ hm, N24_3Fin.norm_cis', one_mul]
  have hq1 : y (u s) * cis (-W s) ≠ 1 := by
    intro h
    refine root_ne_tip hα ha hm ?_
    have h2 := congrArg (· * cis (W s)) h
    simp only [mul_assoc, one_mul] at h2
    rw [mul_comm (cis (-W s)), cis_mul_neg, mul_one] at h2
    rw [h2, hW.tip s hs]
  have hsl := neg_slit hq hq1
  have h1 := Complex.neg_pi_lt_arg (-(y (u s) * cis (-W s)))
  have h2 := (Complex.arg_le_pi (-(y (u s) * cis (-W s)))).lt_of_ne
    (Complex.mem_slitPlane_iff_arg.1 hsl).1
  refine ⟨hsl, ⟨?_, ?_⟩, ?_⟩
  · unfold rootAng; linarith
  · unfold rootAng; linarith
  · have h3 := circle_E (y := -(y (u s) * cis (-W s))) (by rw [norm_neg, hq])
    have hpi : cis π = -1 := by rw [cis, Complex.exp_pi_mul_I]
    rw [rootAng, cis_add, cis_add, hpi, cis_eq_E (Complex.arg _), ← h3]
    linear_combination (y (u s)) * cis_mul_neg (W s)

/-- The angle of the root solves the boundary equation, so it is itself an old point. -/
theorem root_old (hα : Arc α) (ha : Access α x y) (hP : Steps α P) (hu : Clock α T u)
    (hW : Driver T u x W) (hF : Driven P T u W) (X : ℝ → ℝ) {s t : ℝ} (hst : s < t) (ht : t ≤ T) :
    (rayOf α u W X).oldPoint s t (rootAng y u W s) (rootAng y u W t) := by
  have F := hF s (hst.le.trans ht)
  set w := t - s with hw
  have hw0 : 0 ≤ w := sub_nonneg.2 hst.le
  have hwA : w ≤ T - s := sub_le_sub_right ht _
  have hsa : ∀ a ∈ Icc 0 w, s + a ≤ T := fun a h => by have := h.2; linarith
  have hyP : ∀ a ∈ Icc 0 w, P (u (s + a)) (u (s + w)) (y (u (s + w))) = y (u (s + a)) :=
    fun a h => root_step hα ha hP (hu.mem _ (hsa a h)).1
      (hu.strict.monotoneOn (hsa a h) (hsa w ⟨hw0, le_rfl⟩) (by linarith [h.2]))
      (hu.mem _ (hsa w ⟨hw0, le_rfl⟩)).2
  have hyc : ContinuousOn (fun a => y (u (s + a))) (Icc 0 w) :=
    (F.cts w hw0 hwA (y (u (s + w))) (ha.root_norm _ (hu.mem _ (hsa w ⟨hw0, le_rfl⟩))).le).congr
      fun a h => (hyP a h).symm
  have hWc : ContinuousOn (fun a => W (s + a)) (Icc 0 w) := F.drv.mono (Icc_subset_Icc_right hwA)
  have hcis : ContinuousOn (fun a => cis (-W (s + a))) (Icc 0 w) := by
    unfold cis
    exact Complex.continuous_exp.comp_continuousOn
      ((Complex.continuous_ofReal.comp_continuousOn hWc.neg).mul continuousOn_const)
  have hθ : ContinuousOn (fun a => rootAng y u W (s + a)) (Icc 0 w) := by
    refine continuousOn_const.add fun a h => ?_
    have h5 : ContinuousWithinAt (fun a => -(y (u (s + a)) * cis (-W (s + a)))) (Icc 0 w) a :=
      (hyc.mul hcis).neg a h
    exact ContinuousAt.comp_continuousWithinAt (g := Complex.arg)
      (f := fun a => -(y (u (s + a)) * cis (-W (s + a))))
      (Complex.continuousAt_arg (rootAng_spec hα ha hu hW (hsa a h)).1) h5
  have hode := F.real_ode hw0 hwA (γ := fun a => W (s + a) + rootAng y u W (s + a)) (hWc.add hθ)
    (fun a h => by
      rw [← cis_eq_E, ← cis_eq_E, (rootAng_spec hα ha hu hW (hsa a h)).2.2,
        (rootAng_spec hα ha hu hW (hsa w ⟨hw0, le_rfl⟩)).2.2]
      exact (hyP a h).symm)
    (fun a h => by
      rw [add_sub_cancel_left]
      exact (rootAng_spec hα ha hu hW (hsa a h)).2.1)
  have hmap : MapsTo (fun r => r - s) (Icc s t) (Icc 0 w) := fun r hr =>
    ⟨sub_nonneg.2 hr.1, sub_le_sub_right hr.2 _⟩
  refine ⟨fun r => W r + rootAng y u W r, ?_, ?_, fun r hr => ⟨?_, ?_⟩⟩
  · show W s + rootAng y u W s + -W s = _
    ring
  · show W t + rootAng y u W t + -W t = _
    ring
  · show W r + rootAng y u W r + -W r ∈ _
    rw [show W r + rootAng y u W r + -W r = rootAng y u W r by ring]
    exact (rootAng_spec hα ha hu hW (hr.2.trans ht)).2.1
  · have h1 := (hode _ (hmap hr)).comp r (((hasDerivAt_id r).sub_const s).hasDerivWithinAt) hmap
    have h2 : HasDerivWithinAt (fun r => W r + rootAng y u W r) _ (Icc s t) r :=
      h1.congr (fun v _ => by simp only [Function.comp, id, add_sub_cancel])
        (by simp only [Function.comp, id, add_sub_cancel])
    refine h2.congr_deriv ?_
    show Real.cot ((W (s + (r - s)) + rootAng y u W (s + (r - s)) - W (s + (r - s))) / 2) * 1 =
      Real.cot ((W r + rootAng y u W r + -W r) / 2)
    rw [add_sub_cancel, mul_one, ← sub_eq_add_neg]

/-- If the cut itself solves the boundary equation, the ray is passive. -/
theorem passive_of_old {e : PlaneRay} (hU : ContinuousOn e.U (Iic T))
    (H : ∀ s t, s < t → t ≤ T → e.oldPoint s t (e.cut s) (e.cut t)) : e.passiveTo T := by
  have hc : Continuous fun s => e.U (min s T) :=
    hU.comp_continuous (continuous_id.min continuous_const) fun s => mem_Iic.2 (min_le_right _ _)
  have key : ∀ s t, s < t → t ≤ T → ∀ f g : ℝ → ℝ,
      (∀ v ∈ Icc s t, f v + e.U v ∈ Ioo 0 fullTurn ∧
        HasDerivWithinAt f (Real.cot ((f v + e.U v) / 2)) (Icc s t) v) →
      (∀ v ∈ Icc s t, g v + e.U v ∈ Ioo 0 fullTurn ∧
        HasDerivWithinAt g (Real.cot ((g v + e.U v) / 2)) (Icc s t) v) →
      f s < g s → f t < g t := by
    intro s t hst ht f g hf hg h
    refine N21_2.oldPoint_strict_order (e := ⟨fun s => e.U (min s T), e.X, e.η⟩) hst.le hc
      (fun v hv => ?_) (fun v hv => ?_) h t ⟨hst.le, le_rfl⟩
    · simpa only [min_eq_left (hv.2.trans ht)] using hf v hv
    · simpa only [min_eq_left (hv.2.trans ht)] using hg v hv
  refine ⟨fun s t hst ht a b ho => ?_, fun s t hst ht => ?_⟩
  · obtain ⟨g, rfl, rfl, hg⟩ := ho
    obtain ⟨G, hGs, hGt, hG⟩ := H s t hst ht
    rw [← hGs, ← hGt]
    exact ⟨fun h => by linarith [key s t hst ht g G hg hG (by linarith)],
      fun h => by linarith [key s t hst ht G g hG hg (by linarith)]⟩
  · intro S _
    refine ⟨subset_closure ⟨_, H s t hst ht⟩, fun b ho => ?_⟩
    obtain ⟨g, hgs, rfl, hg⟩ := ho
    obtain ⟨G, hGs, hGt, hG⟩ := H s t hst ht
    rw [← hGt, N21_2.oldPoint_eq_of_start_eq hst.le hG hg (add_right_cancel (hGs.trans hgs.symm)) t
      ⟨hst.le, le_rfl⟩]

/-- **Piece 11.** -/
theorem passive : Passive := by
  intro α x y P T u W hα ha hP hu hW hF
  refine ⟨fun s => fullTurn - rootAng y u W (min s T), fun s => ?_, ?_⟩
  · have h := (rootAng_spec hα ha hu hW (min_le_right s T)).2.1
    unfold fullTurn
    exact ⟨by linarith [h.2], by linarith [h.1]⟩
  · refine passive_of_old hW.cont.neg fun s t hst ht => ?_
    have hcut : ∀ r ≤ T, (rayOf α u W fun s => fullTurn - rootAng y u W (min s T)).cut r =
        rootAng y u W r := fun r hr => by
      show fullTurn - (fullTurn - rootAng y u W (min r T)) = _
      rw [min_eq_left hr, sub_sub_cancel]
    rw [hcut s (hst.le.trans ht), hcut t ht]
    exact root_old hα ha hP hu hW hF _ hst ht

end Passive

/-! ## Piece 13: the trace and the prefix -/

section Reading
variable {α : ℝ → ℂ} {T : ℝ} {u : ℝ → ℝ}

/-- Every parameter up to `u s` is reached at a time up to `s`. -/
theorem exists_time (hu : Clock α T u) {s v : ℝ} (hs : s ≤ T) (hv : v ∈ Ioc 0 (u s)) :
    ∃ r ≤ s, u r = v := by
  obtain ⟨r₀, h1, h2⟩ := ((hu.bot.eventually (Iio_mem_nhds hv.1)).and (Iic_mem_atBot s)).exists
  obtain ⟨r, hr, hr'⟩ := intermediate_value_Icc h2 (hu.cont.mono fun q hq => hq.2.trans hs)
    ⟨le_of_lt h1, hv.2⟩
  exact ⟨r, hr.2, hr'⟩

theorem trace_eq (hα : Arc α) (hu : Clock α T u) (W X : ℝ → ℝ) {s : ℝ} (hs : s ≤ T) :
    (rayOf α u W X).trace s = Kp α (u s) := by
  have h0 := hu.mem s hs
  ext z
  constructor
  · rintro (rfl | ⟨r, hr, rfl⟩)
    · exact ⟨0, ⟨le_rfl, h0.1.le⟩, hα.zero⟩
    · have hr' : r ≤ s := hr
      exact ⟨u r, ⟨(hu.mem r (hr'.trans hs)).1.le, hu.strict.monotoneOn (hr'.trans hs) hs hr'⟩, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    rcases hv.1.eq_or_lt with rfl | h1
    · exact Or.inl hα.zero
    · obtain ⟨r, hr, rfl⟩ := exists_time hu hs ⟨h1, hv.2⟩
      exact Or.inr ⟨r, hr, rfl⟩

/-- The parameter of the arc at the time `t` of the prefix. -/
def pre (T : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ := if t ≤ 0 then 0 else u (T + Real.log t)

theorem pre_zero {t : ℝ} (ht : t ≤ 0) : pre T u t = 0 := ite_eq_left ht

theorem pre_pos {t : ℝ} (ht : 0 < t) : pre T u t = u (T + Real.log t) := ite_eq_right (not_le.2 ht)

theorem log_le {t : ℝ} (ht : 0 < t) (h1 : t ≤ 1) : T + Real.log t ≤ T := by
  linarith [Real.log_nonpos ht.le h1]

theorem pre_mem (hu : Clock α T u) (t : unitInterval) : pre T u t ∈ unitInterval := by
  rcases t.2.1.eq_or_lt with h | h
  · rw [pre_zero h.symm.le]; exact ⟨le_rfl, zero_le_one⟩
  · rw [pre_pos h]
    have := hu.mem _ (log_le (T := T) h t.2.2)
    exact ⟨this.1.le, this.2⟩

/-- The change of time as an order isomorphism of the unit interval. -/
theorem exists_iso (hu : Clock α T u) :
    ∃ e : unitInterval ≃o unitInterval, ∀ t, (e t : ℝ) = pre T u t := by
  let φ : unitInterval → unitInterval := fun t => ⟨pre T u t, pre_mem hu t⟩
  have hm : StrictMono φ := by
    intro s t hst
    have hst' : (s : ℝ) < t := hst
    show pre T u s < pre T u t
    have ht : (0 : ℝ) < t := s.2.1.trans_lt hst'
    rw [pre_pos ht]
    rcases s.2.1.eq_or_lt with h | h
    · rw [pre_zero h.symm.le]; exact (hu.mem _ (log_le ht t.2.2)).1
    · rw [pre_pos h]
      exact hu.strict (log_le h s.2.2) (log_le ht t.2.2) (by linarith [Real.log_lt_log h hst'])
  have hs : Function.Surjective φ := by
    intro v
    rcases v.2.1.eq_or_lt with h | h
    · refine ⟨0, Subtype.ext ?_⟩
      show pre T u ((0 : unitInterval) : ℝ) = v
      rw [pre_zero (by simp), h]
    · obtain ⟨r, hr, hr'⟩ := exists_time hu le_rfl (v := v) ⟨h, by rw [hu.last]; exact v.2.2⟩
      refine ⟨⟨Real.exp (r - T), (Real.exp_pos _).le,
        Real.exp_le_one_iff.2 (sub_nonpos.2 hr)⟩, Subtype.ext ?_⟩
      show pre T u (Real.exp (r - T)) = v
      rw [pre_pos (Real.exp_pos _), Real.log_exp, add_sub_cancel, hr']
  exact ⟨StrictMono.orderIsoOfSurjective φ hm hs, fun t => rfl⟩

/-- A change of time does not change the curve. -/
theorem ofRaw_iso (p : RawCurve) (e : unitInterval ≃o unitInterval) :
    Curve.ofRaw (p.comp ⟨e, e.continuous⟩) = Curve.ofRaw p := by
  refine Quot.sound (le_antisymm ((CurveBorel.matchCost_le_mc _ _ e).trans
    (CurveBorel.mc_le _ _ _ fun v => ?_)) (CurveBorel.matchCost_nonneg _ _))
  exact (CurveBorel.sdist_self _).le

theorem arc_raw (hα : Arc α) : Continuous fun v : unitInterval => pt (α v) :=
  OnePoint.continuous_coe.comp (hα.cont.comp_continuous continuous_subtype_val fun v => v.2)

/-- **Piece 13.** -/
theorem reading : Reading := by
  intro α T u W X hα hu
  refine ⟨fun s hs => trace_eq hα hu W X hs, ?_⟩
  obtain ⟨e, he⟩ := exists_iso hu
  let p : RawCurve := ⟨fun v => pt (α v), arc_raw hα⟩
  have h1 : Curve.ofFun (fun v => pt (α v)) = Curve.ofRaw p := N17_2Chart.ofFun_eq fun v => rfl
  rw [h1, ← ofRaw_iso p e]
  refine N17_2Chart.ofFun_eq fun t => ?_
  show pt (α (e t)) = if (t : ℝ) ≤ 0 then pt 0 else pt (α (u (T + Real.log t)))
  rw [he t]
  rcases t.2.1.eq_or_lt with h | h
  · rw [pre_zero h.symm.le, hα.zero, ite_eq_left h.symm.le]
  · rw [pre_pos h, ite_eq_right (not_le.2 h)]

end Reading

/-! ## Piece 10: the ray is geometric -/

section Geometric
variable {α : ℝ → ℂ} {x y : ℝ → ℂ} {P : ℝ → ℝ → ℂ → ℂ} {T : ℝ} {u W : ℝ → ℝ}

theorem not_mem_Kp (hα : Arc α) {v w : ℝ} (hv : 0 < v) (hvw : v < w) (hw : w ≤ 1) :
    α w ∉ Kp α v := by
  rintro ⟨q, hq, h⟩
  have := hα.inj ⟨hq.1, hq.2.trans (hvw.le.trans hw)⟩ ⟨(hv.trans hvw).le, hw⟩ h
  linarith [hq.2]

theorem tip_mem {v : ℝ} (hv : 0 < v) : α v ∈ Kp α v := ⟨v, ⟨hv.le, le_rfl⟩, rfl⟩

/-- The tip at time `r` in the chart of time `s`. -/
def tipP (x : ℝ → ℂ) (P : ℝ → ℝ → ℂ → ℂ) (u : ℝ → ℝ) (s r : ℝ) : ℂ := P (u s) (u r) (x (u r))

section Tip
variable (h1 : Hulls) (hα : Arc α) (ha : Access α x y) (hP : Steps α P) (hu : Clock α T u)

include hu in
theorem clock_le {s r : ℝ} (hsr : s ≤ r) (hr : r ≤ T) : u s ≤ u r :=
  hu.strict.monotoneOn (hsr.trans hr) hr hsr

include hP hu in
theorem trans_u {s r : ℝ} (hsr : s ≤ r) (hr : r ≤ T) :
    Trans (Kp α (u s)) (Kp α (u r)) (P (u s) (u r)) :=
  hP.trans _ _ (hu.mem s (hsr.trans hr)).1 (clock_le hu hsr hr) (hu.mem r hr).2

include ha in
theorem x_ne {v : ℝ} (hv : v ∈ Ioc (0 : ℝ) 1) : x v ≠ 0 := by
  intro h
  have := ha.tip_norm v hv
  rw [h, norm_zero] at this
  exact zero_ne_one this

include ha hP hu in
theorem tipP_spec {s r : ℝ} (hsr : s ≤ r) (hr : r ≤ T) : ‖tipP x P u s r‖ ≤ 1 ∧
    tipP x P u s r ≠ 0 ∧ N24_3Fin.F (Kp α (u s)) (tipP x P u s r) = α (u r) := by
  have t := trans_u hP hu hsr hr
  have hm := hu.mem r hr
  have hn := (ha.tip_norm _ hm).le
  exact ⟨t.le hn, t.ne _ hn (x_ne ha hm), (t.rel _ hn (x_ne ha hm)).trans (ha.tip _ hm)⟩

include h1 hα ha hP hu in
/-- A later tip lies inside, and is the image of the point of the arc under the chart. -/
theorem tipP_in {s r : ℝ} (hsr : s < r) (hr : r ≤ T) : ‖tipP x P u s r‖ < 1 ∧
    α (u r) ∈ ext (Kp α (u s)) ∧ N24_3Fin.J (Kp α (u s)) (α (u r)) = tipP x P u s r := by
  have hs := hsr.le.trans hr
  obtain ⟨hK, he⟩ := h1 α hα _ (hu.mem s hs)
  obtain ⟨t1, t2, t3⟩ := tipP_spec ha hP hu hsr.le hr
  have hnot := not_mem_Kp hα (hu.mem s hs).1 (hu.strict hs hr hsr) (hu.mem r hr).2
  have hlt : ‖tipP x P u s r‖ < 1 := lt_of_le_of_ne t1 fun h => hnot (t3 ▸ hK.F_circle h)
  refine ⟨hlt, by rw [he]; exact hnot, ?_⟩
  rw [← t3]
  exact hK.J_F (N24_3Fin.mem_punc.2 ⟨hlt, t2⟩)

include hα hu in
theorem eta_cont : ContinuousOn (fun s => α (u s)) (Iic T) :=
  hα.cont.comp hu.cont fun s hs => ⟨(hu.mem s hs).1.le, (hu.mem s hs).2⟩

include h1 hα ha hP hu in
theorem tipP_cont (hF : Driven P T u W) {s : ℝ} (hs : s ≤ T) :
    ContinuousOn (tipP x P u s) (Icc s T) := by
  obtain ⟨hK, he⟩ := h1 α hα _ (hu.mem s hs)
  have hm := hu.mem s hs
  have hη : ContinuousOn (fun s => α (u s)) (Icc s T) := (eta_cont hα hu).mono Icc_subset_Iic_self
  intro r₀ hr₀
  rcases hr₀.1.eq_or_lt with rfl | hlt
  · -- at the start: compactness and the uniqueness of the point over the tip
    have hself : tipP x P u s s = x (u s) := by
      have := (hF s hs).self 0 le_rfl (sub_nonneg.2 hs) (x (u s)) (ha.tip_norm _ hm).le
      rw [add_zero] at this
      exact this
    have hηs : Tendsto (fun r => α (u r)) (𝓝[Icc s T] s) (𝓝 (α (u s))) := hη s hr₀
    have hnear : ∀ ρ < 1, ∀ᶠ r in 𝓝[Icc s T] s, ρ < ‖tipP x P u s r‖ := by
      intro ρ hρ
      obtain ⟨ε, hε, hJ⟩ := hK.J_near hρ
      filter_upwards [self_mem_nhdsWithin, hηs.eventually (ball_mem_nhds _ hε)] with r hr hd
      rcases hr.1.eq_or_lt with rfl | h
      · rw [hself, ha.tip_norm _ hm]; exact hρ
      · obtain ⟨-, h2, h3⟩ := tipP_in h1 hα ha hP hu h hr.2
        rw [← h3]
        exact hJ _ h2 ⟨_, tip_mem hm.1, hd⟩
    unfold ContinuousWithinAt
    rw [hself]
    refine (isCompact_closedBall (0 : ℂ) 1).tendsto_nhds_of_unique_mapClusterPt ?_
      fun z hz hcl => ?_
    · filter_upwards [self_mem_nhdsWithin] with r hr
      simpa using (tipP_spec ha hP hu hr.1 hr.2).1
    · obtain ⟨V, hV, hlim⟩ := mapClusterPt_iff_ultrafilter.1 hcl
      have hz1 : ‖z‖ ≤ 1 := by simpa using hz
      have hn : ‖z‖ = 1 := by
        refine le_antisymm hz1 ?_
        by_contra! hlt
        have h2 : (‖z‖ + 1) / 2 ≤ ‖z‖ := ge_of_tendsto hlim.norm
          ((hnear ((‖z‖ + 1) / 2) (by linarith)).filter_mono hV |>.mono fun r hr => hr.le)
        linarith
      have hz0 : z ≠ 0 := by
        intro h
        rw [h, norm_zero] at hn
        exact zero_ne_one hn
      refine ha.tip_only _ hm z hn ?_
      have h3 : Tendsto (tipP x P u s) V (𝓝[closedBall 0 1 \ {0}] z) := by
        refine tendsto_nhdsWithin_iff.2 ⟨hlim, ?_⟩
        filter_upwards [hV self_mem_nhdsWithin] with r hr
        obtain ⟨t1, t2, -⟩ := tipP_spec ha hP hu hr.1 hr.2
        exact ⟨by simpa using t1, t2⟩
      have h4 : Tendsto (fun r => N24_3Fin.F (Kp α (u s)) (tipP x P u s r)) V
          (𝓝 (N24_3Fin.F (Kp α (u s)) z)) := (hK.F_cont z ⟨hz, hz0⟩).tendsto.comp h3
      refine tendsto_nhds_unique h4 ((hηs.mono_left hV).congr' ?_)
      filter_upwards [hV self_mem_nhdsWithin] with r hr
      exact (tipP_spec ha hP hu hr.1 hr.2).2.2.symm
  · -- later: the chart is continuous off the hull
    obtain ⟨-, h2, h3⟩ := tipP_in h1 hα ha hP hu hlt hr₀.2
    have hJ : ContinuousAt (N24_3Fin.J (Kp α (u s))) (α (u r₀)) :=
      (hK.J_diff.differentiableAt (hK.isOpen_ext.mem_nhds h2)).continuousAt
    have h4 := ContinuousAt.comp_continuousWithinAt (g := N24_3Fin.J (Kp α (u s)))
      (f := fun s => α (u s)) hJ (hη r₀ hr₀)
    refine h4.congr_of_eventuallyEq ?_ h3.symm
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hlt)]
      with r hr hr'
    exact (tipP_in h1 hα ha hP hu hr' hr.2).2.2.symm

include h1 hα ha hP hu in
/-- The step fills the complement of the tips. -/
theorem comp_P {s t : ℝ} (hst : s ≤ t) (ht : t ≤ T) :
    P (u s) (u t) '' D = connectedComponentIn (D \ tipP x P u s '' Icc s t) 0 := by
  have hs := hst.trans ht
  obtain ⟨hHs, hes⟩ := h1 α hα _ (hu.mem s hs)
  obtain ⟨hHt, -⟩ := h1 α hα _ (hu.mem t ht)
  have tr := trans_u hP hu hst ht
  have hd : DifferentiableOn ℂ (P (u s) (u t)) D := tr.diff hHs hHt
  have hinj : InjOn (P (u s) (u t)) D :=
    hP.inj _ _ (hu.mem s hs).1 (clock_le hu hst ht) (hu.mem t ht).2
  have hopen : IsOpen (P (u s) (u t) '' D) := N24_3Fin.isOpen_image N24_3Fin.isOpen_D hd hinj
  have hTc : (Dᶜ ∪ tipP x P u s '' Icc s t)ᶜ = D \ tipP x P u s '' Icc s t := by
    rw [compl_union, compl_compl]; rfl
  rw [← hTc]
  refine IGBlueprint.Lib.N20_0.component_eq_of_frontier hopen ?_
    ⟨0, mem_ball_self one_pos, tr.zero⟩ ?_ ?_
  · exact (convex_ball (0 : ℂ) 1).isPreconnected.image _ hd.continuousOn
  · rintro _ ⟨z, hz, rfl⟩ h
    have hz1 : ‖z‖ < 1 := by simpa [D] using hz
    rcases h with h | ⟨r, hr, hr'⟩
    · exact h (by show _ ∈ ball _ _; simpa using tr.maps z hz1)
    · obtain ⟨-, t2, t3⟩ := tipP_spec ha hP hu hr.1 (hr.2.trans ht)
      have hz0 : z ≠ 0 := by
        rintro rfl; rw [tr.zero] at hr'; exact t2 hr'
      rw [hr', tr.rel z hz1.le hz0] at t3
      refine Hull.ext_disjoint (hHt.F_mem (N24_3Fin.mem_punc.2 ⟨hz1, hz0⟩)) ?_
      rw [t3]
      exact ⟨u r, ⟨(hu.mem r (hr.2.trans ht)).1.le, clock_le hu hr.2 ht⟩, rfl⟩
  · intro z hz
    rw [hopen.frontier_eq] at hz
    have h : closure (P (u s) (u t) '' D) ⊆ P (u s) (u t) '' closedBall 0 1 :=
      closure_minimal (image_mono ball_subset_closedBall)
        ((isCompact_closedBall _ _).image_of_continuousOn tr.cont).isClosed
    obtain ⟨z, hz', rfl⟩ := h hz.1
    have hz1 : ‖z‖ ≤ 1 := by simpa using hz'
    have hz2 : ‖z‖ = 1 := le_antisymm hz1
      (not_lt.1 fun h => hz.2 ⟨z, by show z ∈ ball _ _; simpa using h, rfl⟩)
    have hz0 : z ≠ 0 := by rintro rfl; simp at hz2
    by_cases hlt : ‖P (u s) (u t) z‖ < 1
    · right
      have hp := N24_3Fin.mem_punc.2 ⟨hlt, tr.ne z hz1 hz0⟩
      obtain ⟨v, hv, hv'⟩ := (hP.opened _ _ (hu.mem s hs).1 (clock_le hu hst ht)
        (hu.mem t ht).2 z hz2).1 hlt
      obtain ⟨r, hr, rfl⟩ := exists_time hu ht ⟨(hu.mem s hs).1.trans hv.1, hv.2⟩
      have hsr : s < r := by
        by_contra! h4
        exact absurd (clock_le hu h4 hs) (not_le.2 hv.1)
      refine ⟨r, ⟨hsr.le, hr⟩, ?_⟩
      obtain ⟨-, t2, t3⟩ := tipP_spec ha hP hu hsr.le (hr.trans ht)
      have t1 := (tipP_in h1 hα ha hP hu hsr (hr.trans ht)).1
      refine hHs.F_inj (N24_3Fin.mem_punc.2 ⟨t1, t2⟩) hp ?_
      rw [t3, hv', tr.rel z hz1 hz0]
    · left; intro h2; exact hlt (by simpa [D] using h2)

end Tip

/-- The inward driver of the ray of the arc at time `s`. -/
def drv (W : ℝ → ℝ) (s r : ℝ) : ℝ := -fracTurn (-W s) - (-W (s + r) - -W s)

theorem ang_drv (α : ℝ → ℂ) (u W X : ℝ → ℝ) (s : ℝ) :
    N24_3Fin.ang (drv W s) = ((rayOf α u W X).inward s).W := rfl

/-- It differs from `W` by a constant whole number of turns. -/
theorem cis_drv (W : ℝ → ℝ) (s r : ℝ) : cis (W (s + r)) = cis (drv W s r) := by
  unfold drv
  rw [sub_eq_add_neg, cis_add, N24_3Fin.cis_neg_frac, ← cis_add]
  congr 1
  ring

theorem fam_drv (hF : Driven P T u W) {s : ℝ} (hs : s ≤ T) :
    Fam (T - s) (fun a b => P (u (s + a)) (u (s + b))) (drv W s) :=
  (hF s hs).congr_drv (continuousOn_const.sub ((hF s hs).drv.neg.sub continuousOn_const))
    fun r _ => cis_drv W s r

theorem radial_eq (hF : Driven P T u W) (X : ℝ → ℝ) {s : ℝ} (hs : s ≤ T) {r : ℝ≥0}
    (hr : s + r ≤ T) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ((rayOf α u W X).inward s).inv r z = P (u s) (u (s + r)) z := by
  have h := (fam_drv hF hs).radialInv_eq (w := r) (by linarith) hz
  simp only [add_zero] at h
  exact h

theorem tip_eq (hW : Driver T u x W) (hF : Driven P T u W) (X : ℝ → ℝ) {s : ℝ} (hs : s ≤ T)
    {r : ℝ≥0} (hr : s + r ≤ T) :
    ((rayOf α u W X).inward s).tip r = tipP x P u s (s + r) := by
  show ((rayOf α u W X).inward s).inv r (cis (((rayOf α u W X).inward s).W r)) = _
  rw [radial_eq hF X hs hr (N24_3Fin.norm_cis' _).le]
  have h : cis (((rayOf α u W X).inward s).W r) = x (u (s + r)) :=
    (cis_drv W s r).symm.trans (hW.tip _ hr)
  rw [h]
  rfl

theorem gen_eq (h1 : Hulls) (hα : Arc α) (ha : Access α x y) (hP : Steps α P)
    (hu : Clock α T u) (hW : Driver T u x W) (hF : Driven P T u W) (X : ℝ → ℝ) {s : ℝ}
    (hs : s ≤ T) {r : ℝ≥0} (hr : s + r ≤ T) :
    diskGenerated ((rayOf α u W X).inward s).W r := by
  have hc := (fam_drv hF hs).ang_cont (w := r) (by linarith)
  rw [ang_drv α u W X] at hc
  have hsr : s ≤ s + r := le_add_of_nonneg_right r.coe_nonneg
  have hrad : ∀ z ∈ closure D, radialInv ((rayOf α u W X).inward s).W r z =
      P (u s) (u (s + r)) z := fun z hz =>
    radial_eq hF X hs hr (by rw [N24_3Fin.closure_D] at hz; simpa using hz)
  refine ⟨?_, radialInv_differentiableOn hc, RadGen.bijOn_radialInv hc,
    RadGen.invOn_radial hc, RadGen.deriv_radialMap_zero hc, ?_⟩
  · refine ContinuousOn.congr ?_ hrad
    rw [N24_3Fin.closure_D]
    exact (trans_u hP hu hsr hr).cont
  · rw [← (RadGen.bijOn_radialInv hc).image_eq,
      image_congr fun z hz => hrad z (subset_closure hz), comp_P h1 hα ha hP hu hsr hr]
    congr 2
    ext z
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨p, hp⟩ : ∃ p : ℝ≥0, (p : ℝ) = q - s := ⟨⟨q - s, sub_nonneg.2 hq.1⟩, rfl⟩
      have hq' : s + (p : ℝ) = q := by rw [hp]; exact add_sub_cancel s q
      refine ⟨p, ⟨bot_le, NNReal.coe_le_coe.1 ?_⟩, ?_⟩
      · linarith [hq.2]
      · have h := tip_eq (α := α) hW hF X hs (r := p) (by rw [hq']; exact hq.2.trans hr)
        rw [hq'] at h
        exact h
    · rintro ⟨p, hp, rfl⟩
      have hpr : (p : ℝ) ≤ r := hp.2
      exact ⟨s + p, ⟨le_add_of_nonneg_right p.coe_nonneg, by linarith⟩,
        (tip_eq (α := α) hW hF X hs (by linarith)).symm⟩

/-- **Piece 10.** -/
theorem geometric (h1 : Hulls) : Geometric := by
  intro α x y P T u W X hα ha hP hu hW hF hX
  have hinv : ∀ s ≤ T, (rayOf α u W X).inv s = N24_3Fin.mapOf (Kp α (u s)) := fun s hs => by
    show exteriorInverse ((rayOf α u W X).trace s) s =
      exteriorInverse (Kp α (u s)) (capOf (Kp α (u s)))
    rw [trace_eq hα hu W X hs, hu.cap s hs]
  refine ⟨?_, hW.cont.neg, eta_cont (α := α) (u := u) hα hu,
    fun s hs => ⟨hX s, ⟨?_, ?_⟩, ?_, fun t ht => ?_⟩⟩
  · have h0 : Tendsto u atBot (𝓝[Icc 0 1] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hu.bot, ?_⟩
      filter_upwards [Iic_mem_atBot T] with s hs
      exact ⟨(hu.mem s hs).1.le, (hu.mem s hs).2⟩
    have h := (hα.cont 0 ⟨le_rfl, zero_le_one⟩).tendsto.comp h0
    rw [hα.zero] at h
    exact h
  · have h := (h1 α hα _ (hu.mem s hs)).1.spec
    rw [hu.cap s hs] at h
    rw [hinv s hs, trace_eq hα hu W X hs]
    exact h
  · have hm := hu.mem s hs
    rw [hinv s hs]
    show N24_3Fin.mapOf _ (pt (cis (-fracTurn (-W s)))) = pt (α (u s))
    rw [N24_3Fin.cis_neg_frac, neg_neg, hW.tip s hs,
      (h1 α hα _ hm).1.mapOf_eq (ha.tip_norm _ hm).le (x_ne ha hm), ha.tip _ hm]
  · have h : ContinuousOn (fun t : ℝ≥0 => tipP x P u s (s + t)) {t : ℝ≥0 | s + t ≤ T} :=
      (tipP_cont h1 hα ha hP hu hF hs).comp
        (continuous_const.add NNReal.continuous_coe).continuousOn
        fun t ht => ⟨le_add_of_nonneg_right t.coe_nonneg, ht⟩
    exact h.congr fun t ht => tip_eq hW hF X hs ht
  · have hst : s ≤ s + t := le_add_of_nonneg_right t.coe_nonneg
    have tr := trans_u hP hu hst ht
    have hHs := (h1 α hα _ (hu.mem s hs)).1
    have hHt := (h1 α hα _ (hu.mem _ ht)).1
    obtain ⟨t1, t2, t3⟩ := tipP_spec ha hP hu hst ht
    refine ⟨gen_eq h1 hα ha hP hu hW hF X hs ht, ?_, fun z hz => ?_⟩
    · rw [tip_eq hW hF X hs ht, hinv s hs, hHs.mapOf_eq t1 t2, t3]
      rfl
    · have hz1 : ‖z‖ ≤ 1 := by rw [N24_3Fin.closure_D] at hz; simpa using hz
      rw [radial_eq hF X hs ht hz1, hinv s hs, hinv _ ht]
      rcases eq_or_ne z 0 with rfl | h0
      · rw [tr.zero, hHs.spec.2.1, hHt.spec.2.1]
      · rw [hHs.mapOf_eq (tr.le hz1) (tr.ne z hz1 h0), hHt.mapOf_eq hz1 h0, tr.rel z hz1 h0]

end Geometric

/-! ## Piece 12: the bank values -/

/-- **Piece 12.** Off the trace there is only the exterior, where the mean is `extMean`. -/
theorem banks : Banks := by
  intro e T hg he k hk
  have hx : e.outside T = e.exterior T := by
    rw [(N24_3Fin.ray_trace hg le_rfl).2.1, he]
    rfl
  refine ⟨?_, fun z hz => absurd (hx ▸ hz.1) hz.2⟩
  have hh := N24_3Fin.extMean_harmonic hg le_rfl (N24_3Fin.flat_flow hk)
  have ho := (N24_3Fin.hull_trace hg le_rfl).isOpen_ext
  rw [← (N24_3Fin.ray_trace hg le_rfl).2.1] at hh ho
  rw [hx]
  intro z hz
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 (hh z hz)
  filter_upwards [ho.mem_nhds hz] with v hv
  exact ite_eq_left hv

/-! ## Piece 14: a piece of a line -/

/-- **Piece 14.** -/
theorem lineForm : LineForm := by
  intro h a s r hsr hc hi
  have hd : 0 < r - s := sub_pos.2 hsr
  have hm : ∀ v ∈ Icc (0 : ℝ) 1, s + (r - s) * v ∈ Icc s r := fun v hv =>
    ⟨by nlinarith [hv.1], by nlinarith [hv.2]⟩
  have hc' : ContinuousOn (fun v => a.pos (s + (r - s) * v)) (Icc 0 1) :=
    hc.comp (by fun_prop) hm
  have hα : Arc fun v => a.pos (s + (r - s) * v) - a.pos s := by
    refine ⟨hc'.sub continuousOn_const, fun v hv w hw hvw => ?_, by simp⟩
    have hvw' : a.pos (s + (r - s) * v) - a.pos s = a.pos (s + (r - s) * w) - a.pos s := hvw
    have := hi (hm v hv) (hm w hw) (sub_left_inj.1 hvw')
    exact mul_left_cancel₀ hd.ne' (add_left_cancel this)
  obtain ⟨e, T, h1, h2, h3⟩ := h _ hα
  refine ⟨e, T, h1, h2, h3.trans ?_⟩
  let p : RawCurve := ⟨fun v => pt (a.pos (s + (r - s) * v)),
    OnePoint.continuous_coe.comp (hc'.comp_continuous continuous_subtype_val fun v => v.2)⟩
  have hp : a.piece s r = Curve.ofRaw p :=
    N17_2Chart.ofFun_eq (p := p) (F := fun v => pt (a.pos (s + (r - s) * v))) fun v => rfl
  have ht : Continuous (translate (-a.pos s)) :=
    (Homeomorph.addRight (-a.pos s)).onePointCongr.continuous
  rw [hp, N17_2Chart.map_ofRaw isCompact_univ (fun _ => mem_univ _) ht.continuousOn]
  refine N17_2Chart.ofFun_eq fun v => ?_
  show pt (a.pos (s + (r - s) * v) + -a.pos s) = pt (a.pos (s + (r - s) * v) - a.pos s)
  exact congrArg pt (sub_eq_add_neg _ _).symm

end IGBlueprint.Lib.ArcRay
