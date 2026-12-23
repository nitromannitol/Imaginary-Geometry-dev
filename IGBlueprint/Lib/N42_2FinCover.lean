import IGBlueprint.Lib.N42_2FinSlit
import IGBlueprint.Lib.N42_1FinSkel
import IGBlueprint.Lib.N35_3PolePush
import IGBlueprint.Lib.N7_3Pocket
import IGBlueprint.Lib.N9_8D

/-!
# Node 42.2: the retained chart in the inverted coordinates

`inv422 f` is the retained chart `f` read in the coordinates in which the retained tip is at `∞`.
A real point `r` is seen (`Vis422`) when the chart sends `-1/r` to a real point off the past `q`.

* `Vis422.shrink`, `exists_vis`, `Vis422.grow`: on each side the seen points form an open interval
  from `0`;
* `slit_chart`: over the half plane and an interval of seen points, the inverted chart is a univalent
  map of the disc which is real on the real diameter;
* `exists_window`: a compact set of the half plane and of seen points is covered by such an interval
  with rational ends.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N42_2

open IGBlueprint IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N35_3 (exchange_pt exchange_zero exchange_pole continuous_exchange)

/-- The chart in the inverted coordinates. -/
def inv422 (f : SphereMap) : SphereMap := exchange ∘ f ∘ exchange

/-- The real point `r` is seen: the chart sends `-1/r` to a real point off `q`. -/
def Vis422 (f : SphereMap) (q : Curve) (r : ℝ) : Prop :=
  r ≠ 0 ∧ ∃ y : ℝ, f (realPt (-r⁻¹)) = realPt y ∧ realPt y ∉ q.trace

variable {f : SphereMap} {q : Curve}

theorem ray_inv {s : Side} {r : ℝ} (h : r ∈ s.ray) : -r⁻¹ ∈ s.opp.ray := by
  cases s
  · have h1 : 0 < (-1 : ℝ) * r := h
    show 0 < (1 : ℝ) * -r⁻¹
    have : r⁻¹ < 0 := inv_lt_zero.2 (by linarith)
    linarith
  · have h1 : 0 < (1 : ℝ) * r := h
    show 0 < (-1 : ℝ) * -r⁻¹
    have : 0 < r⁻¹ := inv_pos.2 (by linarith)
    linarith

theorem exchange_real {x : ℝ} (hx : x ≠ 0) : exchange (realPt x) = realPt (-x⁻¹) := by
  show exchange (pt (x : ℂ)) = pt ((-x⁻¹ : ℝ) : ℂ)
  rw [exchange_pt (Complex.ofReal_ne_zero.2 hx)]
  push_cast
  rfl

theorem inv_neg_inv (x : ℝ) : -(-x⁻¹)⁻¹ = x := by rw [inv_neg, neg_neg, inv_inv]

/-- The value of the inverted chart at a seen point, on the same side. -/
theorem Vis422.value (hG : Geo f q) {r : ℝ} (h : Vis422 f q r) {s : Side} (hs : r ∈ s.ray) :
    ∃ y ∈ s.opp.ray, f (realPt (-r⁻¹)) = realPt y ∧ realPt y ∉ q.trace ∧
      inv422 f (realPt r) = realPt (-y⁻¹) ∧ -y⁻¹ ∈ s.ray := by
  obtain ⟨h0, y, hy, hyq⟩ := h
  rcases hG.bd s.opp _ (ray_inv hs) with h1 | ⟨y', hy', h1⟩
  · exact absurd (hy ▸ h1) hyq
  · have e : y' = y := Complex.ofReal_injective (OnePoint.coe_injective (h1.symm.trans hy))
    subst e
    have hy0 : y' ≠ 0 := fun h => by
      have h2 : 0 < s.opp.sign * y' := hy'
      rw [h, mul_zero] at h2
      exact lt_irrefl _ h2
    refine ⟨y', hy', hy, hyq, ?_, ?_⟩
    · show exchange (f (exchange (realPt r))) = _
      rw [exchange_real h0, hy, exchange_real hy0]
    · have := ray_inv hy'
      cases s <;> exact this

theorem inv422_zero (hG : Geo f q) : inv422 f (pt 0) = pt 0 := by
  show exchange (f (exchange (pt 0))) = _
  rw [exchange_zero, hG.inf, exchange_pole]

theorem jinv_mem {z : ℂ} (hz : z ∈ IGBlueprint.H) : -z⁻¹ ∈ IGBlueprint.H := by
  have hz' : (0 : ℝ) < z.im := hz
  show (0 : ℝ) < (-z⁻¹).im
  have h0 : z ≠ 0 := by rintro rfl; simp at hz'
  rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_pos hz' (Complex.normSq_pos.2 h0)

theorem ne_zero_of_H {z : ℂ} (hz : z ∈ IGBlueprint.H) : z ≠ 0 := by
  rintro rfl
  have : (0 : ℝ) < (0 : ℂ).im := hz
  simp at this

/-- The inverted chart inside. -/
theorem inv422_up (hG : Geo f q) {z : ℂ} (hz : z ∈ IGBlueprint.H) :
    inv422 f (pt z) = pt (-(localCoord f (-z⁻¹))⁻¹) ∧
      localCoord (inv422 f) z = -(localCoord f (-z⁻¹))⁻¹ ∧
      localCoord (inv422 f) z ∈ IGBlueprint.H := by
  have h1 := hG.pt_coord (jinv_mem hz)
  have h2 : inv422 f (pt z) = pt (-(localCoord f (-z⁻¹))⁻¹) := by
    show exchange (f (exchange (pt z))) = _
    rw [exchange_pt (ne_zero_of_H hz), h1.2, exchange_pt (ne_zero_of_H h1.1)]
  have h3 : localCoord (inv422 f) z = -(localCoord f (-z⁻¹))⁻¹ := by
    show value (inv422 f (pt z)) = _
    rw [h2]
    rfl
  exact ⟨h2, h3, h3 ▸ jinv_mem h1.1⟩

theorem conf_jinv : Conf fun z : ℂ => -z⁻¹ :=
  ⟨(differentiableOn_id.inv fun _ hz => ne_zero_of_H hz).neg,
    fun _ _ _ _ he => inv_injective (neg_injective he), fun _ hz => jinv_mem hz⟩

/-- The inverted chart is conformal. -/
theorem conf_inv (hG : Geo f q) (hf : Hol f) : Conf (localCoord (inv422 f)) := by
  have hc := hG.conf hf
  have e : EqOn (localCoord (inv422 f)) ((fun z => -z⁻¹) ∘ localCoord f ∘ fun z => -z⁻¹)
      IGBlueprint.H := fun z hz => (inv422_up hG hz).2.1
  refine ⟨(conf_jinv.hol.comp (hc.hol.comp conf_jinv.hol conf_jinv.maps)
    (hc.maps.comp conf_jinv.maps)).congr e, ?_, fun z hz => (inv422_up hG hz).2.2⟩
  exact (conf_jinv.inj.comp (hc.inj.comp conf_jinv.inj conf_jinv.maps)
    (hc.maps.comp conf_jinv.maps)).congr e.symm

theorem mapsTo_exchange' : MapsTo exchange (closure half) (closure half) := N17_2Raw.mapsTo_exchange

theorem continuousOn_inv (hG : Geo f q) : ContinuousOn (inv422 f) (closure half) :=
  continuous_exchange.comp_continuousOn (hG.cont.comp continuous_exchange.continuousOn mapsTo_exchange')

/-! ### The seen interval -/

/-- A seen point stays seen when it moves towards `0`. -/
theorem Vis422.shrink (hG : Geo f q) {s : Side} {r r' : ℝ} (hs : r ∈ s.ray) (h : Vis422 f q r)
    (hs' : r' ∈ s.ray) (hr : s.sign * r' ≤ s.sign * r) : Vis422 f q r' := by
  rcases hr.eq_or_lt with h0 | h0
  · have : r' = r := mul_left_cancel₀ (N7_3Fin.sign_ne s) h0
    rwa [this]
  obtain ⟨hr0, y, hy, hyq⟩ := h
  have hr0' : r' ≠ 0 := by
    rintro rfl
    have : 0 < s.sign * 0 := hs'
    simp at this
  have hlt : s.opp.sign * -r⁻¹ < s.opp.sign * -r'⁻¹ := by
    cases s
    · have h1 : 0 < (-1 : ℝ) * r := hs
      have h2 : 0 < (-1 : ℝ) * r' := hs'
      have h3 : (-1 : ℝ) * r' < (-1 : ℝ) * r := h0
      show (1 : ℝ) * -r⁻¹ < 1 * -r'⁻¹
      have := (inv_lt_inv_of_neg (by linarith : r' < 0) (by linarith : r < 0)).2 (by linarith : r < r')
      linarith
    · have h1 : 0 < (1 : ℝ) * r := hs
      have h2 : 0 < (1 : ℝ) * r' := hs'
      have h3 : (1 : ℝ) * r' < (1 : ℝ) * r := h0
      show (-1 : ℝ) * -r⁻¹ < -1 * -r'⁻¹
      have := (inv_lt_inv₀ (by linarith : 0 < r) (by linarith : 0 < r')).2 (by linarith : r' < r)
      linarith
  obtain ⟨y', h1, h2, -⟩ := hG.mono s.opp _ (ray_inv hs) _ hlt y hy hyq
  exact ⟨hr0', y', h1, h2⟩

theorem vis_of_not (hG : Geo f q) {s : Side} {x : ℝ} (hx : x ∈ s.ray) (h : f (realPt x) ∉ q.trace) :
    Vis422 f q (-x⁻¹) := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    have : 0 < s.sign * 0 := hx
    simp at this
  rcases hG.bd s x hx with h1 | ⟨y, -, h1⟩
  · exact absurd h1 h
  · refine ⟨neg_ne_zero.2 (inv_ne_zero hx0), y, ?_, h1 ▸ h⟩
    rw [inv_neg_inv]
    exact h1

theorem continuous_real (hG : Geo f q) : Continuous fun x : ℝ => f (realPt x) :=
  hG.cont.comp_continuous (OnePoint.continuous_coe.comp Complex.continuous_ofReal)
    fun x => N7_3Fin.realPt_mem x

/-- On each side some points are seen. -/
theorem exists_vis (hG : Geo f q) (s : Side) : ∃ r ∈ s.ray, Vis422 f q r := by
  have h1 : Tendsto (fun x : ℝ => f (realPt (s.opp.sign * x))) atTop (𝓝 (f pole)) := by
    have h2 : Tendsto (fun x : ℝ => realPt (s.opp.sign * x)) atTop (𝓝[closure half] pole) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun x => N7_3Fin.realPt_mem _⟩
      have h3 : Tendsto (fun x : ℝ => ((s.opp.sign * x : ℝ) : ℂ)) atTop (cocompact ℂ) := by
        refine tendsto_norm_atTop_iff_cobounded.1 ?_ |>.mono_right Metric.cobounded_eq_cocompact.le
        refine tendsto_id.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with x hx
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
        cases s <;> simp [Side.opp, Side.sign, abs_of_pos hx]
      exact (OnePoint.tendsto_coe_infty.mono_left (by rw [Filter.coclosedCompact_eq_cocompact])).comp h3
    exact (hG.cont _ (N17_2Chart.pole_mem)).tendsto.comp h2
  rw [hG.inf] at h1
  have h2 := h1.eventually ((N9_8.isClosed_trace q).isOpen_compl.mem_nhds hG.fin)
  obtain ⟨x, hx, hx0⟩ := (h2.and (eventually_gt_atTop 0)).exists
  have hs : s.opp.sign * x ∈ s.opp.ray := by
    show 0 < s.opp.sign * (s.opp.sign * x)
    rw [← mul_assoc, N7_3Fin.sign_sq, one_mul]
    exact hx0
  have hs' := ray_inv hs
  exact ⟨_, by cases s <;> exact hs', vis_of_not hG hs hx⟩

/-- A little beyond a seen point there are seen points. -/
theorem Vis422.grow (hG : Geo f q) {s : Side} {r : ℝ} (hs : r ∈ s.ray) (h : Vis422 f q r) :
    ∃ r' ∈ s.ray, s.sign * r < s.sign * r' ∧ Vis422 f q r' := by
  obtain ⟨h0, y, hy, hyq⟩ := h
  have hO : IsOpen {x : ℝ | f (realPt x) ∉ q.trace} :=
    (N9_8.isClosed_trace q).isOpen_compl.preimage (continuous_real hG)
  have h1 : ∀ᶠ r' in 𝓝 r, f (realPt (-r'⁻¹)) ∉ q.trace := by
    have h2 : Tendsto (fun r' : ℝ => -r'⁻¹) (𝓝 r) (𝓝 (-r⁻¹)) := (tendsto_inv₀ h0).neg
    exact h2.eventually (hO.mem_nhds (by show f (realPt (-r⁻¹)) ∉ _; rwa [hy]))
  have h3 : Tendsto (fun ε : ℝ => r + s.sign * ε) (𝓝[>] 0) (𝓝 r) := by
    have : Tendsto (fun ε : ℝ => r + s.sign * ε) (𝓝 0) (𝓝 (r + s.sign * 0)) :=
      (continuous_const.add (continuous_const.mul continuous_id)).tendsto 0
    rw [mul_zero, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨ε, hε, hε0⟩ := ((h3.eventually h1).and self_mem_nhdsWithin).exists
  have hε0 : 0 < ε := hε0
  have hlt : s.sign * r < s.sign * (r + s.sign * ε) := by
    rw [mul_add, ← mul_assoc, N7_3Fin.sign_sq, one_mul]
    linarith
  have hr' : r + s.sign * ε ∈ s.ray := lt_trans (show 0 < s.sign * r from hs) hlt
  refine ⟨_, hr', hlt, ?_⟩
  have := vis_of_not hG (ray_inv hr') hε
  rwa [inv_neg_inv] at this

end IGBlueprint.Lib.N42_2
