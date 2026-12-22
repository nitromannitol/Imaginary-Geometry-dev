import IGBlueprint.S25Bank
import IGBlueprint.Lib.N29_7TerminalMeanConv
import IGBlueprint.Lib.N21_2ChartRead
import IGBlueprint.Lib.ArcNonconstancy
import IGBlueprint.Lib.N29_6Arms
import IGBlueprint.Lib.N24_5ScaleCore
import IGBlueprint.Lib.N25_6GroundedCollars
import IGBlueprint.Lib.N25_1GermLimit

/-! Bank charts read from a ground ray, for node 29.7.

A rotated half-disk chart is composed with the exterior map of a hull of the ray. The chart is
a measurable function of the ray, it is a bank chart of the complement of the hull, and odd
reflection across the real segment in these countably many charts gives the boundary limit on the
circle. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric TopologicalSpace
open scoped ENNReal Real Classical NNReal N25Bank

namespace IGBlueprint.Lib.N29_7.Bank
open IGBlueprint IGBlueprint.Lib N21_3

attribute [local instance] N21_3.ncSigma N21_3.ncBorel

/-! ### The rotated half-plane chart of the disk -/

def mob (θ : ℝ) (w : ℂ) : ℂ := cis θ * ((Complex.I - w) / (Complex.I + w))

def unmob (θ : ℝ) (z : ℂ) : ℂ := Complex.I * ((cis θ - z) / (cis θ + z))

theorem norm_cis (θ : ℝ) : ‖cis θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ

theorem cis_ne (θ : ℝ) : cis θ ≠ 0 := Complex.exp_ne_zero _

theorem add_I_ne {w : ℂ} (h : 0 ≤ w.im) : Complex.I + w ≠ 0 := by
  intro h0
  have := congrArg Complex.im h0
  simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at this
  linarith

theorem norm_mob_lt (θ : ℝ) {w : ℂ} (h : 0 < w.im) : ‖mob θ w‖ < 1 := by
  rw [mob, norm_mul, norm_cis, one_mul, norm_div,
    div_lt_one (norm_pos_iff.2 (add_I_ne h.le))]
  have h2 : ‖Complex.I - w‖ ^ 2 < ‖Complex.I + w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.I_re, Complex.I_im]
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h2

theorem norm_mob_real (θ : ℝ) {w : ℂ} (h : w.im = 0) : ‖mob θ w‖ = 1 := by
  have h2 : ‖Complex.I - w‖ ^ 2 = ‖Complex.I + w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.I_re, Complex.I_im, h]
    ring
  have h3 : ‖Complex.I - w‖ = ‖Complex.I + w‖ := by
    nlinarith [norm_nonneg (Complex.I - w), norm_nonneg (Complex.I + w)]
  rw [mob, norm_mul, norm_cis, one_mul, norm_div, h3,
    div_self (norm_ne_zero_iff.2 (add_I_ne h.ge))]

theorem mob_ne_zero (θ : ℝ) {w : ℂ} (h : 0 ≤ w.im) (hw : ‖w‖ < 1) : mob θ w ≠ 0 := by
  refine mul_ne_zero (cis_ne θ) (div_ne_zero (fun h0 => ?_) (add_I_ne h))
  rw [← sub_eq_zero.1 h0, Complex.norm_I] at hw
  exact lt_irrefl _ hw

theorem differentiableAt_mob (θ : ℝ) {w : ℂ} (h : Complex.I + w ≠ 0) :
    DifferentiableAt ℂ (mob θ) w :=
  (((differentiableAt_const _).sub differentiableAt_id).div
    ((differentiableAt_const _).add differentiableAt_id) h).const_mul _

theorem mob_inj (θ : ℝ) {a b : ℂ} (ha : Complex.I + a ≠ 0) (hb : Complex.I + b ≠ 0)
    (h : mob θ a = mob θ b) : a = b := by
  have h1 := mul_left_cancel₀ (cis_ne θ) h
  rw [div_eq_div_iff ha hb] at h1
  have h2 : 2 * Complex.I * (b - a) = 0 := by linear_combination h1
  have h3 : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  exact (sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left h3)).symm

theorem unmob_mob (θ : ℝ) {w : ℂ} (h : Complex.I + w ≠ 0) : unmob θ (mob θ w) = w := by
  set q := (Complex.I - w) / (Complex.I + w) with hq
  have e1 : (cis θ - cis θ * q) / (cis θ + cis θ * q) = (1 - q) / (1 + q) := by
    rw [← mul_one_sub, ← mul_one_add, mul_div_mul_left _ _ (cis_ne θ)]
  have e2 : 1 - q = 2 * w / (Complex.I + w) := by
    rw [hq, eq_div_iff h, sub_mul, div_mul_cancel₀ _ h]; ring
  have e3 : 1 + q = 2 * Complex.I / (Complex.I + w) := by
    rw [hq, eq_div_iff h, add_mul, div_mul_cancel₀ _ h]; ring
  change Complex.I * ((cis θ - cis θ * q) / (cis θ + cis θ * q)) = w
  rw [e1, e2, e3, div_div_div_cancel_right₀ h, mul_div_mul_left _ _ (two_ne_zero' ℂ),
    mul_div_cancel₀ _ Complex.I_ne_zero]

theorem mob_unmob (θ : ℝ) {z : ℂ} (h : cis θ + z ≠ 0) : mob θ (unmob θ z) = z := by
  set q := (cis θ - z) / (cis θ + z) with hq
  have e1 : (Complex.I - Complex.I * q) / (Complex.I + Complex.I * q) = (1 - q) / (1 + q) := by
    rw [← mul_one_sub, ← mul_one_add, mul_div_mul_left _ _ Complex.I_ne_zero]
  have e2 : 1 - q = 2 * z / (cis θ + z) := by
    rw [hq, eq_div_iff h, sub_mul, div_mul_cancel₀ _ h]; ring
  have e3 : 1 + q = 2 * cis θ / (cis θ + z) := by
    rw [hq, eq_div_iff h, add_mul, div_mul_cancel₀ _ h]; ring
  change cis θ * ((Complex.I - Complex.I * q) / (Complex.I + Complex.I * q)) = z
  rw [e1, e2, e3, div_div_div_cancel_right₀ h, mul_div_mul_left _ _ (two_ne_zero' ℂ),
    mul_div_cancel₀ _ (cis_ne θ)]

theorem unmob_im_pos (θ : ℝ) {z : ℂ} (hz : ‖z‖ < 1) : 0 < (unmob θ z).im := by
  have hne : cis θ + z ≠ 0 := by
    intro h
    rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_cis] at hz
    exact lt_irrefl _ hz
  have hN : 0 < Complex.normSq (cis θ + z) := Complex.normSq_pos.2 hne
  have h1 : Complex.normSq (cis θ) = 1 := by rw [Complex.normSq_eq_norm_sq, norm_cis, one_pow]
  have h2 : Complex.normSq z < 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
  have e : (unmob θ z).im
      = (Complex.normSq (cis θ) - Complex.normSq z) / Complex.normSq (cis θ + z) := by
    rw [unmob, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
      Complex.div_re, ← add_div]
    congr 1
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im]
    ring
  rw [e, h1]
  exact div_pos (by linarith) hN

theorem mob_tan (θ β : ℝ) (hβ : Real.cos β ≠ 0) :
    mob θ (Real.tan β : ℂ) = cis (θ + 2 * β) := by
  have hc : (Real.cos β : ℂ) ≠ 0 := by exact_mod_cast hβ
  have hne : Complex.I + (Real.tan β : ℂ) ≠ 0 := add_I_ne (by simp)
  have key : Complex.I - (Real.tan β : ℂ) = cis (2 * β) * (Complex.I + (Real.tan β : ℂ)) := by
    have hm : (Real.cos β : ℂ) * (Real.tan β : ℂ) = (Real.sin β : ℂ) := by
      rw [← Complex.ofReal_mul, mul_comm, Real.tan_mul_cos hβ]
    have e1 : cis β = (Real.cos β : ℂ) + (Real.sin β : ℂ) * Complex.I := by
      rw [cis, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have e2 : cis (-β) = (Real.cos β : ℂ) - (Real.sin β : ℂ) * Complex.I := by
      rw [cis, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
        Real.sin_neg, Complex.ofReal_neg]
      ring
    have e3 : cis (2 * β) * cis (-β) = cis β := by
      rw [cis, cis, cis, ← Complex.exp_add]
      congr 1
      push_cast; ring
    have l1 : (Real.cos β : ℂ) * (Complex.I - (Real.tan β : ℂ)) = Complex.I * cis β := by
      rw [mul_sub, hm, e1]
      linear_combination (-(Real.sin β : ℂ)) * Complex.I_sq
    have l2 : (Real.cos β : ℂ) * (Complex.I + (Real.tan β : ℂ)) = Complex.I * cis (-β) := by
      rw [mul_add, hm, e2]
      linear_combination (Real.sin β : ℂ) * Complex.I_sq
    refine mul_left_cancel₀ hc ?_
    rw [mul_left_comm, l1, l2, mul_left_comm, e3]
  rw [mob, key, mul_div_cancel_right₀ _ hne, cis, cis, cis, ← Complex.exp_add]
  congr 1
  push_cast; ring

/-! ### The chart of a ray, measurable in the ray -/

instance nonemptyNC : Nonempty (NonemptyCompacts ℂ) := ⟨finNC (m := 0) Fin.elim0⟩

def hullLim (t : ℝ) (a : PlaneRay) : NonemptyCompacts ℂ :=
  limUnder atTop fun n => gridNC a t n

theorem measurable_hullLim (t : ℝ) : Measurable (hullLim t) := by
  have h (n : ℕ) : Measurable fun a : PlaneRay => gridNC a t n :=
    (continuous_finNC _).measurable.comp (Measurable.of_eval fun i =>
      (measurable_pi_apply (tq t i)).comp N20_0.measurable_planeη)
  exact (StronglyMeasurable.limUnder (l := atTop) fun n => (h n).stronglyMeasurable).measurable

def chartAt (t : ℝ) (w : ℂ) : NonemptyCompacts ℂ → ℂ :=
  if h : w ∈ ball (0 : ℂ) 1 then (exists_measurable_chartFn t h).choose else fun _ => 0

theorem measurable_chartAt (t : ℝ) (w : ℂ) : Measurable (chartAt t w) := by
  unfold chartAt
  split_ifs with h
  · exact (exists_measurable_chartFn t h).choose_spec.1
  · exact measurable_const

def chartRead (t : ℝ) (a : PlaneRay) (w : ℂ) : ℂ := (chartAt t w (hullLim t a))⁻¹

theorem measurable_chartRead (t : ℝ) (w : ℂ) : Measurable fun a => chartRead t a w :=
  ((measurable_chartAt t w).comp (measurable_hullLim t)).inv

section Generated

variable {a : PlaneRay} (ha : a.generated) (t : ℝ)

include ha

theorem reciprocal_of_generated : reciprocalDisk (a.trace t) t (a.inv t) :=
  (N24_5Scale.inv_spec ha t).1

theorem coe_hull : (hullNC a t : Set ℂ) = a.trace t := N21_2.hull_of_generated_eq ha t

theorem isCompact_trace : IsCompact (a.trace t) := coe_hull ha t ▸ (hullNC a t).isCompact

theorem chartRead_eq {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (h0 : w ≠ 0) :
    chartRead t a w = localCoord (a.inv t) w := by
  have hg : GoodRay a := ⟨(N20_0.continuous_of_generated ha).2, (ha t).1⟩
  have hK : hullLim t a = hullNC a t := (tendsto_gridNC hg t).limUnder_eq
  have hc := coe_hull ha t
  have hr := reciprocal_of_generated ha t
  have hmem : hullNC a t ∈ chartSet t := by
    refine ⟨?_, ?_⟩
    · rw [hc]; exact zero_mem_trace _ _
    · rw [hc]; exact hr
  have e : chartAt t w (hullNC a t) = recipChart (a.inv t) w := by
    rw [chartAt, dif_pos hw, (exists_measurable_chartFn t hw).choose_spec.2 _ hmem, chartFn,
      hc]
    rfl
  rw [chartRead, hK, e, recipChart_eq hr ⟨hw, h0⟩, inv_inv]
  rfl

theorem inv_circle {ξ : ℂ} (hξ : ‖ξ‖ = 1) : ∃ z ∈ a.trace t, a.inv t (pt ξ) = pt z := by
  have hr := reciprocal_of_generated ha t
  have h1 := ArcNonconstancy.mapsTo_frontier hr.1
    (show pt ξ ∈ pt '' Metric.sphere (0 : ℂ) 1 from
      mem_image_of_mem pt (mem_sphere_zero_iff_norm.2 hξ))
  obtain ⟨z, hz, e⟩ := N29_6.frontier_unboundedComp_subset (isCompact_trace ha t) h1
  exact ⟨z, hz, e.symm⟩

theorem tendsto_localCoord {ξ : ℂ} (hξ : ‖ξ‖ = 1) :
    Tendsto (localCoord (a.inv t)) (𝓝[closure D] ξ) (𝓝 (localCoord (a.inv t) ξ)) := by
  have hr := reciprocal_of_generated ha t
  have hpt : Continuous pt := OnePoint.continuous_coe
  have hmaps : MapsTo pt (closure D) (closure disc) := fun z hz =>
    image_closure_subset_closure_image hpt (mem_image_of_mem pt hz)
  have hξD : ξ ∈ closure D := by
    rw [D, closure_ball (0 : ℂ) one_ne_zero]
    exact mem_closedBall_zero_iff.2 hξ.le
  have h1 : ContinuousWithinAt (a.inv t ∘ pt) (closure D) ξ :=
    (hr.1.2 (pt ξ) (hmaps hξD)).comp hpt.continuousWithinAt hmaps
  obtain ⟨z, -, e⟩ := inv_circle ha t hξ
  have hv : ContinuousAt value (a.inv t (pt ξ)) := by
    rw [e]
    exact OnePoint.isOpenEmbedding_coe.continuousAt_iff.1 (continuousAt_id (x := z))
  exact hv.tendsto.comp h1.tendsto

end Generated

/-- The reading of the chart up to `t` does not see the ray after `t`. -/
theorem chartRead_absolute (t : ℝ) (a : PlaneRay) (w : ℂ) :
    chartRead t (a.absolute t) w = chartRead t a w := by
  have h (n : ℕ) : gridNC (a.absolute t) t n = gridNC a t n := by
    unfold gridNC
    congr 1
    funext i
    change a.η (min t (tq t i)) = a.η (tq t i)
    rw [min_eq_right (tq_le t i)]
  unfold chartRead hullLim
  simp only [h]

/-! ### The bank chart -/

def realSeg (ρ : ℝ) : Set ℂ := {w | w.im = 0 ∧ |w.re| < ρ}

/-- The chart of the ray on the half disk of radius `ρ`, with its values on the real segment. -/
def bankMap (t θ ρ : ℝ) (a : PlaneRay) (w : ℂ) : ℂ :=
  if w ∈ halfDisk ρ then chartRead t a (mob θ w)
  else if w ∈ realSeg ρ then
    limUnder atTop fun k : ℕ => chartRead t a (mob θ (w + Complex.I / ((k : ℂ) + 2)))
  else 0

theorem bankMap_absolute (t θ ρ : ℝ) (a : PlaneRay) :
    bankMap t θ ρ (a.absolute t) = bankMap t θ ρ a := by
  funext w
  simp only [bankMap, chartRead_absolute]

theorem measurable_bankMap (t θ ρ : ℝ) : Measurable (bankMap t θ ρ) := by
  refine measurable_pi_iff.2 fun w => ?_
  unfold bankMap
  split_ifs
  · exact measurable_chartRead t _
  · exact (StronglyMeasurable.limUnder (l := atTop) fun k : ℕ =>
      (measurable_chartRead t (mob θ (w + Complex.I / ((k : ℂ) + 2)))).stronglyMeasurable).measurable
  · exact measurable_const

theorem halfDisk_im {ρ : ℝ} {w : ℂ} (h : w ∈ halfDisk ρ) : 0 < w.im := h.1

theorem halfDisk_norm {ρ : ℝ} {w : ℂ} (h : w ∈ halfDisk ρ) : ‖w‖ < ρ :=
  mem_ball_zero_iff.1 h.2

theorem mob_mem_puncDisc (θ : ℝ) {ρ : ℝ} (hρ : ρ < 1) {w : ℂ} (h : w ∈ halfDisk ρ) :
    mob θ w ∈ (puncDisc : Set ℂ) :=
  ⟨mem_ball_zero_iff.2 (norm_mob_lt θ (halfDisk_im h)),
    mob_ne_zero θ (halfDisk_im h).le ((halfDisk_norm h).trans hρ)⟩

section BankChart

variable {a : PlaneRay} (ha : a.generated) (t θ : ℝ) {ρ : ℝ} (hρ : ρ < 1)

include ha hρ

theorem bankMap_interior {w : ℂ} (hw : w ∈ halfDisk ρ) :
    bankMap t θ ρ a w = localCoord (a.inv t) (mob θ w) := by
  rw [bankMap, if_pos hw]
  exact chartRead_eq ha t (mob_mem_puncDisc θ hρ hw).1 (mob_mem_puncDisc θ hρ hw).2

theorem tendsto_boundary {s : ℝ} (hs : |s| < ρ) :
    Tendsto (fun w => localCoord (a.inv t) (mob θ w)) (𝓝[halfDisk ρ] (s : ℂ))
      (𝓝 (localCoord (a.inv t) (mob θ s))) := by
  have h1 : Tendsto (mob θ) (𝓝[halfDisk ρ] (s : ℂ)) (𝓝[closure D] (mob θ s)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact (differentiableAt_mob θ (add_I_ne (by simp))).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact subset_closure (mob_mem_puncDisc θ hρ hw).1
  exact (tendsto_localCoord ha t (norm_mob_real θ (by simp))).comp h1

theorem bankMap_real {s : ℝ} (hs : |s| < ρ) :
    bankMap t θ ρ a s = localCoord (a.inv t) (mob θ s) := by
  have hn : (s : ℂ) ∉ halfDisk ρ := fun h => by
    have := halfDisk_im h
    simp at this
  have hr : (s : ℂ) ∈ realSeg ρ := ⟨by simp, by simpa using hs⟩
  rw [bankMap, if_neg hn, if_pos hr]
  refine Tendsto.limUnder_eq ?_
  have h1 : Tendsto (fun k : ℕ => (s : ℂ) + Complex.I / ((k : ℂ) + 2)) atTop (𝓝 (s : ℂ)) := by
    have h0 : Tendsto (fun k : ℕ => Complex.I / ((k : ℂ) + 2)) atTop (𝓝 0) := by
      have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℂ)).comp (tendsto_add_atTop_nat 2)
      have h' := h.const_mul Complex.I
      rw [mul_zero] at h'
      refine h'.congr fun k => ?_
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat, mul_one_div]
    simpa using h0.const_add (s : ℂ)
  have h2 : ∀ᶠ k : ℕ in atTop, (s : ℂ) + Complex.I / ((k : ℂ) + 2) ∈ halfDisk ρ := by
    have hb : ∀ᶠ z in 𝓝 (s : ℂ), z ∈ ball (0 : ℂ) ρ :=
      isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (by simpa using hs))
    filter_upwards [h1.eventually hb] with k hk
    refine ⟨?_, hk⟩
    have e : Complex.I / ((k : ℂ) + 2) = (((1 : ℝ) / ((k : ℝ) + 2) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    change 0 < ((s : ℂ) + Complex.I / ((k : ℂ) + 2)).im
    rw [e, Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_I_im, Complex.ofReal_re]
    positivity
  refine ((tendsto_boundary ha t θ hρ hs).comp
    (tendsto_nhdsWithin_iff.2 ⟨h1, h2⟩)).congr' ?_
  filter_upwards [h2] with k hk
  exact (chartRead_eq ha t (mob_mem_puncDisc θ hρ hk).1 (mob_mem_puncDisc θ hρ hk).2).symm

theorem bankChart_bankMap (hρ0 : 0 < ρ) :
    bankChart (a.trace t)ᶜ ρ (bankMap t θ ρ a) := by
  have hr := reciprocal_of_generated ha t
  have hF := isConformalBijection_chart hr
  have hopen : IsOpen (a.trace t)ᶜ := (isCompact_trace ha t).isClosed.isOpen_compl
  have hA : points (win (a.trace t)ᶜ) = (a.trace t)ᶜ := hopen.interior_eq
  have hmaps : MapsTo (mob θ) (halfDisk ρ) (puncDisc : Set ℂ) := fun w hw =>
    mob_mem_puncDisc θ hρ hw
  rw [← hA]
  refine N25_6.bank_chart_of_boundary (A := win (a.trace t)ᶜ) hρ0 ?_ ?_ ?_ ?_ ?_
  · have hd : DifferentiableOn ℂ (chart (a.inv t) ∘ mob θ) (halfDisk ρ) :=
      hF.1.comp (fun w hw =>
        (differentiableAt_mob θ (add_I_ne (halfDisk_im hw).le)).differentiableWithinAt) hmaps
    exact hd.congr fun w hw => bankMap_interior ha t θ hρ hw
  · intro w hw w' hw' h
    rw [bankMap_interior ha t θ hρ hw, bankMap_interior ha t θ hρ hw'] at h
    exact mob_inj θ (add_I_ne (halfDisk_im hw).le) (add_I_ne (halfDisk_im hw').le)
      (hF.2.injOn (hmaps hw) (hmaps hw') h)
  · intro w hw
    rw [hA, bankMap_interior ha t θ hρ hw]
    intro hmem
    exact connectedComponentIn_subset _ _ (hF.2.mapsTo (hmaps hw)) (mem_image_of_mem pt hmem)
  · intro s hs
    have hs' : |s| < ρ := abs_lt.2 hs
    rw [bankMap_real ha t θ hρ hs']
    refine (tendsto_boundary ha t θ hρ hs').congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (bankMap_interior ha t θ hρ hw).symm
  · intro s hs
    have hs' : |s| < ρ := abs_lt.2 hs
    rw [hA, bankMap_real ha t θ hρ hs']
    obtain ⟨z, hz, e⟩ := inv_circle ha t (norm_mob_real θ (w := (s : ℂ)) (by simp))
    have e' : localCoord (a.inv t) (mob θ s) = z := by
      change value (a.inv t (pt (mob θ s))) = z
      rw [e]; rfl
    rw [e']
    exact fun h => h hz

end BankChart

/-! ### The boundary limit from odd reflection in countably many charts -/

def rad (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)

theorem rad_pos (n : ℕ) : 0 < rad n := by unfold rad; positivity

theorem rad_lt_one (n : ℕ) : rad n < 1 := by
  unfold rad
  rw [div_lt_one (by positivity)]
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

theorem tendsto_of_odd {a : PlaneRay} (ha : a.generated) (t : ℝ) {S : Set ℂ} {g : ℂ → ℝ}
    (h : ∀ θ : ℚ, ∀ n : ℕ, MapsTo (bankMap t θ (rad n) a) (halfDisk (rad n)) S →
      ∀ u ∈ Ioo 0 (rad n), oddAcross u (g ∘ bankMap t θ (rad n) a))
    {ξ : ℂ} (hξ : ξ ∈ circle) (hS : ∀ᶠ z in 𝓝[D] ξ, localCoord (a.inv t) z ∈ S) :
    Tendsto (fun z => g (localCoord (a.inv t) z)) (𝓝[D] ξ) (𝓝 0) := by
  have hξ1 : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.1 hξ
  obtain ⟨ε, hε, hεS⟩ := Metric.mem_nhdsWithin_iff.1 hS
  set α := Complex.arg ξ with hα
  have hξα : cis α = ξ := by
    have := Complex.norm_mul_exp_arg_mul_I ξ
    rwa [hξ1, Complex.ofReal_one, one_mul] at this
  -- the radius
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 2 * rad n / (1 - rad n) < ε / 2 := by
    have hr : Tendsto rad atTop (𝓝 0) := by
      have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 2)
      refine h.congr fun k => ?_
      simp only [Function.comp_apply, rad, Nat.cast_add, Nat.cast_ofNat]
    have h2 : Tendsto (fun n => 2 * rad n / (1 - rad n)) atTop (𝓝 (2 * 0 / (1 - 0))) :=
      (hr.const_mul 2).div (hr.const_sub 1) (by norm_num)
    rw [mul_zero, zero_div] at h2
    exact (h2.eventually (gt_mem_nhds (half_pos hε))).exists
  have hρ0 := rad_pos n
  have hρ1 := rad_lt_one n
  -- the rotation
  have hθ : ∀ᶠ θ : ℝ in 𝓝 α, ‖cis θ - ξ‖ < ε / 2 ∧ |Real.tan ((α - θ) / 2)| < rad n ∧
      Real.cos ((α - θ) / 2) ≠ 0 ∧ cis θ + ξ ≠ 0 := by
    have hcis : Continuous cis := by unfold cis; fun_prop
    have h0 : Tendsto (fun θ : ℝ => (α - θ) / 2) (𝓝 α) (𝓝 0) := by
      have := ((continuous_const.sub continuous_id).div_const (2 : ℝ)).tendsto
        (X := ℝ) (f := fun θ : ℝ => (α - θ) / 2) α
      simpa using this
    have h1 : ∀ᶠ θ : ℝ in 𝓝 α, ‖cis θ - ξ‖ < ε / 2 := by
      have := (hcis.tendsto α).sub_const ξ
      rw [hξα, sub_self] at this
      exact (this.norm.eventually (gt_mem_nhds (by rw [norm_zero]; exact half_pos hε)))
    have h2 : ∀ᶠ θ : ℝ in 𝓝 α, |Real.tan ((α - θ) / 2)| < rad n := by
      have ht : Tendsto Real.tan (𝓝 0) (𝓝 0) := by
        have := ((Real.continuousAt_tan (x := 0)).2 (by simp)).tendsto
        rwa [Real.tan_zero] at this
      exact ((ht.comp h0).abs.eventually (gt_mem_nhds (by rw [abs_zero]; exact hρ0)))
    have h3 : ∀ᶠ θ : ℝ in 𝓝 α, Real.cos ((α - θ) / 2) ≠ 0 := by
      have := (Real.continuous_cos.tendsto 0).comp h0
      rw [Real.cos_zero] at this
      exact this.eventually_ne one_ne_zero
    have h4 : ∀ᶠ θ : ℝ in 𝓝 α, cis θ + ξ ≠ 0 := by
      have := (hcis.tendsto α).add_const ξ
      rw [hξα] at this
      refine this.eventually_ne fun h => ?_
      have h2 : (2 : ℂ) * ξ = 0 := by rw [two_mul]; exact h
      rcases mul_eq_zero.1 h2 with h' | h'
      · exact two_ne_zero h'
      · rw [h', norm_zero] at hξ1; exact zero_ne_one hξ1
    filter_upwards [h1, h2, h3, h4] with θ a1 a2 a3 a4 using ⟨a1, a2, a3, a4⟩
  obtain ⟨θ, h1, h2, h3, h4⟩ : ∃ θ : ℚ, ‖cis θ - ξ‖ < ε / 2 ∧
      |Real.tan ((α - θ) / 2)| < rad n ∧ Real.cos ((α - θ) / 2) ≠ 0 ∧ cis θ + ξ ≠ 0 := by
    obtain ⟨V, hV, hVo, hαV⟩ := _root_.mem_nhds_iff.1 hθ
    obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open hVo ⟨α, hαV⟩
    exact ⟨q, hV hq⟩
  set x := Real.tan ((α - θ) / 2) with hx
  have hmx : mob θ x = ξ := by
    rw [hx, mob_tan _ _ h3, ← hξα]
    congr 1; ring
  have hmaps : MapsTo (bankMap t θ (rad n) a) (halfDisk (rad n)) S := by
    intro w hw
    rw [bankMap_interior ha t θ hρ1 hw]
    refine hεS ⟨?_, (mob_mem_puncDisc θ hρ1 hw).1⟩
    have hwn := halfDisk_norm hw
    have hne := add_I_ne (halfDisk_im hw).le
    have e : mob θ w - cis θ = cis θ * (-(2 * w) / (Complex.I + w)) := by
      have e' : (Complex.I - w) / (Complex.I + w) - 1 = -(2 * w) / (Complex.I + w) := by
        rw [div_sub_one hne]; congr 1; ring
      rw [← e', mul_sub, mul_one, mob]
    have hden : 1 - rad n ≤ ‖Complex.I + w‖ := by
      have := norm_sub_norm_le Complex.I (-w)
      rw [sub_neg_eq_add, Complex.norm_I, norm_neg] at this
      linarith
    have hb : ‖mob θ w - cis θ‖ ≤ 2 * rad n / (1 - rad n) := by
      rw [e, norm_mul, norm_cis, one_mul, norm_div, norm_neg, norm_mul, Complex.norm_two]
      exact div_le_div₀ (by positivity) (by linarith) (by linarith) hden
    rw [mem_ball, dist_eq_norm]
    have := norm_sub_le_norm_sub_add_norm_sub (mob θ w) (cis θ) ξ
    linarith
  set u := (|x| + rad n) / 2 with hu
  have hxu : |x| < u := by rw [hu]; linarith
  have huρ : u < rad n := by rw [hu]; linarith
  have hu0 : 0 < u := lt_of_le_of_lt (abs_nonneg x) hxu
  obtain ⟨v, hv, heq, hodd⟩ := h θ n hmaps u ⟨hu0, huρ⟩
  have hxball : (x : ℂ) ∈ ball (0 : ℂ) u := mem_ball_zero_iff.2 (by simpa using hxu)
  have hv0 : v x = 0 := by
    have := hodd x hxball
    rw [Complex.star_def, Complex.conj_ofReal] at this
    linarith
  have hlim : Tendsto (g ∘ bankMap t θ (rad n) a) (𝓝[halfDisk u] (x : ℂ)) (𝓝 0) := by
    have hc : ContinuousAt v x := (hv x hxball).1.continuousAt
    have h5 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := halfDisk u))
    rw [hv0] at h5
    refine h5.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw using heq hw
  have hunx : unmob θ ξ = x := by
    rw [← hmx, unmob_mob θ (add_I_ne (by simp))]
  have hcont : Tendsto (unmob θ) (𝓝 ξ) (𝓝 (x : ℂ)) := by
    have hc : ContinuousAt (unmob θ) ξ :=
      ((continuousAt_const.sub continuousAt_id).div
        (continuousAt_const.add continuousAt_id) h4).const_mul _
    rw [← hunx]; exact hc.tendsto
  have hin : ∀ᶠ z in 𝓝[D] ξ, unmob θ z ∈ halfDisk u := by
    have hb : ∀ᶠ z in 𝓝 ξ, unmob θ z ∈ ball (0 : ℂ) u :=
      hcont.eventually (isOpen_ball.mem_nhds hxball)
    filter_upwards [nhdsWithin_le_nhds hb, self_mem_nhdsWithin] with z hz hzD
    exact ⟨unmob_im_pos θ (mem_ball_zero_iff.1 hzD), hz⟩
  have hne : ∀ᶠ z in 𝓝[D] ξ, cis θ + z ≠ 0 :=
    nhdsWithin_le_nhds ((tendsto_const_nhds.add tendsto_id).eventually_ne h4)
  refine (hlim.comp (tendsto_nhdsWithin_iff.2
    ⟨hcont.mono_left nhdsWithin_le_nhds, hin⟩)).congr' ?_
  filter_upwards [hin, hne] with z hz hz'
  have hzρ : unmob θ z ∈ halfDisk (rad n) :=
    ⟨hz.1, ball_subset_ball huρ.le hz.2⟩
  change g (bankMap t θ (rad n) a (unmob θ z)) = g (localCoord (a.inv t) z)
  rw [bankMap_interior ha t θ hρ1 hzρ, mob_unmob θ hz']

/-! ### Windows and records -/

theorem measurable_window_compl {α : Type} [MeasurableSpace α] {S : α → Set ℂ}
    (h : ∀ U : Set ℂ, IsOpen U → MeasurableSet {a | (U ∩ S a).Nonempty}) :
    Measurable fun a => win (S a)ᶜ := by
  refine measurable_generateFrom ?_
  rintro _ ⟨U, hU, rfl⟩
  have e : (fun a => win (S a)ᶜ) ⁻¹' {V : Window | (U \ points V).Nonempty}
      = {a | (U ∩ S a).Nonempty} := by
    ext a
    change (U \ interior (S a)ᶜ).Nonempty ↔ (U ∩ S a).Nonempty
    rw [interior_compl, diff_compl, inter_comm, closure_inter_open_nonempty_iff hU, inter_comm]
  rw [e]
  exact h U hU

theorem recorded_of_ae_comp {Ω H X : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace H]
    [MeasurableSpace X] {P : Measure Ω} {F : Ω → H} (hF : AEMeasurable F P) {Φ : H → X}
    (hΦ : Measurable Φ) {Y : Ω → X} (h : ∀ᵐ x ∂P, Y x = Φ (F x)) :
    Recorded P (readSigma P F) Y := by
  refine ⟨(hΦ.comp_aemeasurable hF).congr (h.mono fun x hx => hx.symm), fun B hB => ?_⟩
  obtain ⟨E, hE, hEe⟩ := N25_1.known_readSigma_preimage hF (hΦ hB)
  refine ⟨E, hE, ?_⟩
  filter_upwards [h, hEe.mem_iff] with x hx hm
  rw [mem_preimage, hx]
  exact hm

end IGBlueprint.Lib.N29_7.Bank
