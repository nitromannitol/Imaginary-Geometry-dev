import IGBlueprint.Lib.N72_4FinPul
import IGBlueprint.Lib.N21_2FinTriple
import IGBlueprint.Lib.N21_2FinRestart
import IGBlueprint.Lib.N48_4FinInv
import IGBlueprint.Lib.N34_5FinDskId
import IGBlueprint.Lib.N25_6FinRed
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N51_3FinCro

/-!
# Node 72.4: the field of the disk, read in the logarithm of the plane

`field_read`: the field after a full turn of the inverted ray, read in turns, is the field of the plane read through `exp ∘ Φ` with the angle term of 46.3, up to one
constant. `Φ` is any logarithm of the inverse of the exterior chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N21_2Fin (rd rawBack chart_conf contOn_chart_back isOpen_exterior)
open IGBlueprint.Lib.N4_6FieldCompose (pullAdd_comp)
open IGBlueprint.Lib.N34_5FinDsk (pull_neg)

/-- Step 1: the lifts of the two reductions. -/
theorem ext_rest {q : Seed} (hr : 0 < q.r) {e : PlaneRay} (he : e.generated) (s : ℝ) {y : WPField q.r} {k : PlaneField}
    (hy : invertedField q y = reduceField q.r k) {g : DiskField}
    (hg : reduceField q.r (restrictField punctured g) = e.rechart q s (invertedField q y)) :
    ∃ c : ℝ, restrictField punctured g = shift (rawBack q e s k) c := by
  rw [hy, N21_2Fin.rechart_eq] at hg
  obtain ⟨n, hn⟩ := N25_2Pin.reduce_eq_iff.1 hg.symm
  obtain ⟨m, hm⟩ := N21_2.reduce_eq_iff.1 (N21_2.reduce_rep hr (reduceField q.r k)).symm
  obtain ⟨c1, c2, c3⟩ := chart_conf he s
  refine ⟨m * q.r + n * q.r, ?_⟩
  rw [hn, hm, rawBack, N21_2.pullAdd_shift_window (U := ⊤) c1 c2 (fun _ _ => mem_univ _) (contOn_chart_back he q s)]
  refine N25_2.fld_ext fun φ => ?_
  rw [N25_2Pin.shift_apply, N25_2Pin.shift_apply, N25_2Pin.shift_apply]
  unfold rawBack
  ring

theorem ext_ne {e : PlaneRay} {s : ℝ} {z : ℂ} (hz : z ∈ e.exterior s) : z ≠ 0 := fun h => by
  have h1 : pt z ∈ unboundedComp (e.trace s) := hz
  exact connectedComponentIn_subset _ _ h1 ⟨0, mem_insert _ _, by rw [h]⟩

/-- The point of the exterior domain. -/
def xc (e : PlaneRay) (s θ : ℝ) (z : ℂ) : ℂ := localCoord (e.inv s) (crc θ z)

section Read
variable {q : Seed} {e : PlaneRay} (he : e.generated) {s θ : ℝ} {V : Window} (hV : points V ⊆ H) (hi : InjOn (crc θ) (points V))

include hV in
theorem crc_punc : MapsTo (crc θ) (points V) (points punctured) := fun z hz => by
  rw [N26_4Fin.points_punctured]
  exact ⟨by have := crc_maps (w := θ) hV hz; rwa [show points dWin = D from N40_2Rep.points_dWin] at this, Complex.exp_ne_zero _⟩

include he hV in
theorem xc_diff : DifferentiableOn ℂ (xc e s θ) (points V) := (chart_conf he s).1.comp (crc_diff θ).differentiableOn (crc_punc hV)

include he hV hi in
theorem xc_inj : InjOn (xc e s θ) (points V) := (chart_conf he s).2.1.comp hi (crc_punc hV)

include he hV in
theorem xc_mem : MapsTo (xc e s θ) (points V) (e.exterior s) := (chart_conf he s).2.2.comp (crc_punc hV)

include he hV in
theorem xc_ne {z : ℂ} (hz : z ∈ points V) : xc e s θ z ≠ 0 := ext_ne (xc_mem he hV hz)

include he hV hi in
/-- Step 2: the transport. -/
theorem read_trans {g : DiskField} {k Y : PlaneField} {c : ℝ} (hg : restrictField punctured g = shift (rawBack q e s k) c)
    (hk : restrictField deletedPlane k = pullAdd deletedPlane (fun z => z⁻¹) (fun _ => q.σ * π) (-Y)) {B : ℂ → ℝ} (hB : ContinuousOn B (points V)) :
    pullAdd V (crc θ) B (-g) = shift (pullAdd V (fun z => (xc e s θ z)⁻¹) (fun z => B z + e.chartTerm q s (xc e s θ z) - q.σ * π) Y) (-c) := by
  have a1 := (crc_diff θ).differentiableOn (s := points V)
  have a2 := crc_punc (θ := θ) hV
  obtain ⟨b1, b2, b3⟩ := chart_conf he s
  have b4 := contOn_chart_back he q s
  have x1 := xc_diff (s := s) (θ := θ) he hV
  have x2 := xc_inj (s := s) he hV hi
  have x3 := xc_mem (s := s) (θ := θ) he hV
  have x4 : MapsTo (xc e s θ) (points V) (points deletedPlane) := fun z hz => N48_4Fin.mem_del.2 (ext_ne (x3 hz))
  have b5 : ContinuousOn (fun z => e.chartTerm q s (xc e s θ z)) (points V) := by
    refine (b4.comp a1.continuousOn a2).neg.congr fun z _ => ?_
    exact (neg_neg _).symm
  have hc1 : ContinuousOn (fun z => -e.chartTerm q s (xc e s θ z) + -B z) (points V) := b5.neg.add hB.neg
  have hc2 : ContinuousOn (fun z => q.σ * π + (-e.chartTerm q s (xc e s θ z) + -B z)) (points V) := continuousOn_const.add hc1
  have y1 : DifferentiableOn ℂ ((fun z : ℂ => z⁻¹) ∘ xc e s θ) (points V) := N48_4Fin.inv_diff.comp x1 x4
  have y2 : InjOn ((fun z : ℂ => z⁻¹) ∘ xc e s θ) (points V) := N48_4Fin.inv_inj.comp x2 x4
  have hp : (punctured : Window) ≤ dWin := fun z hz => by
    have h1 : z ∈ points punctured := hz
    rw [N26_4Fin.points_punctured] at h1
    show z ∈ points dWin
    rw [N40_2Rep.points_dWin]; exact h1.1
  have hB' : ContinuousOn (fun z => -B z) (points V) := hB.neg
  rw [pull_neg a1 hi (crc_maps hV) hB, ← N25_6Fin.pullAdd_restr a1 hi a2 hp hB', hg, N21_2.pullAdd_shift_window a1 hi a2 hB', rawBack,
    pullAdd_comp b1 b2 (fun _ _ => mem_univ _) b4 a1 hi a2 hB']
  change -(shift (pullAdd V (xc e s θ) (fun z => -e.chartTerm q s (xc e s θ z) + -B z) k) c) = _
  rw [← N25_6Fin.pullAdd_restr x1 x2 x4 le_top hc1, hk,
    pullAdd_comp N48_4Fin.inv_diff N48_4Fin.inv_inj (fun _ _ => mem_univ _) continuousOn_const x1 x2 x4 hc1, pull_neg y1 y2 (fun _ _ => mem_univ _) hc2]
  have e1 : pullAdd V ((fun z : ℂ => z⁻¹) ∘ xc e s θ) (fun z => -(q.σ * π + (-e.chartTerm q s (xc e s θ z) + -B z))) Y =
      pullAdd V (fun z => (xc e s θ z)⁻¹) (fun z => B z + e.chartTerm q s (xc e s θ z) - q.σ * π) Y :=
    congrArg (fun b => pullAdd V (fun z => (xc e s θ z)⁻¹) b Y) (funext fun z => by ring)
  rw [e1]
  generalize pullAdd V (fun z => (xc e s θ z)⁻¹) (fun z => B z + e.chartTerm q s (xc e s θ z) - q.σ * π) Y = A
  refine N25_2.fld_ext fun φ => ?_
  rw [N25_2Pin.shift_apply]
  show -(shift (-_) c φ) = _
  rw [N25_2Pin.shift_apply]
  show -(-(A φ) + c * mass φ) = A φ + -c * mass φ
  ring
include he hV in
/-- Step 3: the angle terms. -/
theorem read_term {Φ : ℂ → ℂ} (hc : IsPreconnected (points V)) (hd : DifferentiableOn ℂ Φ (points V))
    (hΦ : ∀ z ∈ points V, Complex.exp (Φ z) = (xc e s θ z)⁻¹) :
    ∃ (α : ℂ → ℝ) (c : ℝ), Lift (points V) Φ α ∧ ∀ z ∈ points V,
      e.chartTerm q s (xc e s θ z) = q.σ * α z - (q.a - q.σ) * (Φ z).im - q.b * (Φ z).re + (q.a - q.σ) * (fullTurn * z.re) - q.b * (fullTurn * z.im) + c := by
  obtain ⟨Q1, -, Q3⟩ := N21_3.extLog_Q_spec (rd he s)
  obtain ⟨L1, -, L3⟩ := N21_3.extLog_L_spec (rd he s)
  set Q := e.extLog s (fun x => x * e.jCoord s x / Real.exp s) with hQ
  set L := e.extLog s (fun x => -x ^ 2 * deriv (e.jCoord s) x / Real.exp s) with hL
  have x1 := xc_diff (s := s) (θ := θ) he hV
  have x3 := xc_mem (s := s) (θ := θ) he hV
  have x0 : ∀ z ∈ points V, xc e s θ z ≠ 0 := fun z hz => ext_ne (x3 hz)
  have hj : ∀ z ∈ points V, e.jCoord s (xc e s θ z) = crc θ z := fun z hz =>
    N21_3.jCoord_chart (rd he s) (by rw [← N21_2Fin.points_punctured]; exact crc_punc hV hz)
  have hs : (Real.exp s : ℂ) = Complex.exp s := Complex.ofReal_exp s
  have hx : ∀ z ∈ points V, xc e s θ z = Complex.exp (-Φ z) := fun z hz => by rw [Complex.exp_neg, hΦ z hz, inv_inv]
  -- the logarithm of the quotient
  set F : ℂ → ℂ := fun z => Q (xc e s θ z) + Φ z - Complex.I * ((θ : ℂ) + fullTurn * z) + s with hF
  have hFc : ContinuousOn F (points V) :=
    (((Q1.continuousOn.comp x1.continuousOn x3).add hd.continuousOn).sub (by fun_prop)).add continuousOn_const
  have hF1 : ∀ z ∈ points V, Complex.exp (F z) = 1 := fun z hz => by
    have h1 := Q3 _ (x3 hz)
    rw [hj z hz, hx z hz] at h1
    have h2 : F z = Q (xc e s θ z) + (Φ z - Complex.I * ((θ : ℂ) + fullTurn * z) + s) := by simp only [hF]; ring
    rw [h2, Complex.exp_add, hx z hz, h1, hs, crc, ← Complex.exp_add, ← Complex.exp_sub, ← Complex.exp_add]
    rw [show -Φ z + Complex.I * ((θ : ℂ) + fullTurn * z) - s + (Φ z - Complex.I * ((θ : ℂ) + fullTurn * z) + s) = 0 by ring, Complex.exp_zero]
  obtain ⟨n, hn⟩ : ∃ n : ℤ, ∀ z ∈ points V, F z = n * (2 * π * Complex.I) := by
    rcases (points V).eq_empty_or_nonempty with h | ⟨a, ha⟩
    · exact ⟨0, fun z hz => absurd hz (by rw [h]; exact notMem_empty z)⟩
    · obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (hF1 a ha)
      exact ⟨n, fun z hz => (N51_3Fin.log_const hc hFc hF1 hz ha).trans hn⟩
  have q1 : ∀ z ∈ points V, (Q (xc e s θ z)).im = -(Φ z).im + θ + fullTurn * z.re + 2 * π * n := fun z hz => by
    have h1 := congrArg Complex.im (hn z hz)
    simp [hF] at h1; linarith
  have q2 : ∀ z ∈ points V, (Q (xc e s θ z)).re = -(Φ z).re - fullTurn * z.im - s := fun z hz => by
    have h1 := congrArg Complex.re (hn z hz)
    simp [hF] at h1; linarith
  -- the lift
  set α : ℂ → ℝ := fun z => π / 2 + θ + fullTurn * z.re - (Φ z).im - (L (xc e s θ z)).im with hα
  refine ⟨α, q.a * (θ + 2 * π * n) - q.σ * (π / 2 + θ) - π * q.σ, ⟨?_, fun z hz => ?_⟩, fun z hz => ?_⟩
  · refine ContinuousOn.sub (ContinuousOn.sub (by fun_prop) (Complex.continuous_im.comp_continuousOn hd.continuousOn)) ?_
    exact Complex.continuous_im.comp_continuousOn (L1.continuousOn.comp x1.continuousOn x3)
  · have hz' := V.isOpen.mem_nhds hz
    have d1 : HasDerivAt Φ (deriv Φ z) z := (hd.differentiableAt hz').hasDerivAt
    have d2 : HasDerivAt (xc e s θ) (Complex.exp (-Φ z) * -deriv Φ z) z :=
      d1.neg.cexp.congr_of_eventuallyEq (eventuallyEq_of_mem hz' fun y hy => hx y hy)
    have d3 : HasDerivAt (crc θ) (crc θ z * (Complex.I * fullTurn)) z := by
      have h1 : HasDerivAt (fun z : ℂ => Complex.I * ((θ : ℂ) + fullTurn * z)) (Complex.I * fullTurn) z := by
        simpa using (((hasDerivAt_id z).const_mul (fullTurn : ℂ)).const_add (θ : ℂ)).const_mul Complex.I
      exact h1.cexp
    have d4 : HasDerivAt (crc θ) (deriv (e.jCoord s) (xc e s θ z) * (Complex.exp (-Φ z) * -deriv Φ z)) z := by
      have h1 : HasDerivAt (e.jCoord s) (deriv (e.jCoord s) (xc e s θ z)) (xc e s θ z) :=
        ((N21_3.differentiableOn_jCoord (rd he s)).differentiableAt ((isOpen_exterior he s).mem_nhds (x3 hz))).hasDerivAt
      exact (h1.comp z d2).congr_of_eventuallyEq (eventuallyEq_of_mem hz' fun y hy => (hj y hy).symm)
    have h2 := d3.unique d4
    have h3 := L3 _ (x3 hz)
    have hne : deriv Φ z ≠ 0 := fun h => by
      rw [h, neg_zero, mul_zero, mul_zero] at h2
      exact mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero Complex.I_ne_zero (by unfold fullTurn; simp [Real.pi_ne_zero])) h2
    have h4 : deriv Φ z = Complex.exp ((Real.log fullTurn : ℝ) + π / 2 * Complex.I + Complex.I * ((θ : ℂ) + fullTurn * z) - Φ z - L (xc e s θ z) - s) := by
      have e1 : Complex.exp ((Real.log fullTurn : ℝ) : ℂ) = fullTurn := by
        rw [← Complex.ofReal_exp, Real.exp_log (by unfold fullTurn; positivity)]
      have e2 : Complex.exp (π / 2 * Complex.I) = Complex.I := Complex.exp_pi_div_two_mul_I
      rw [Complex.exp_sub, Complex.exp_sub, h3, Complex.exp_sub, Complex.exp_add, Complex.exp_add, e1, e2, ← hs]
      have h5 : Complex.exp (Complex.I * ((θ : ℂ) + fullTurn * z)) = crc θ z := rfl
      have hs0 : (Real.exp s : ℂ) ≠ 0 := by rw [hs]; exact Complex.exp_ne_zero _
      have h6 : Complex.exp (Φ z) = (Complex.exp (-Φ z))⁻¹ := by rw [Complex.exp_neg, inv_inv]
      have h7 : Complex.exp (-Φ z) ≠ 0 := Complex.exp_ne_zero _
      have h8 : deriv (e.jCoord s) (xc e s θ z) ≠ 0 := fun h => by
        rw [h, zero_mul] at h2
        exact mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero Complex.I_ne_zero (by unfold fullTurn; simp [Real.pi_ne_zero])) h2
      rw [h5, h6, hx z hz] at *
      field_simp
      linear_combination h2
    rw [h4]
    have h5 := N21_2Fin.argOf_exp_im_copy ((Real.log fullTurn : ℝ) + π / 2 * Complex.I + Complex.I * ((θ : ℂ) + fullTurn * z) - Φ z - L (xc e s θ z) - s)
    convert h5 using 1
    simp [hα]; ring
  · show q.a * (Q _).im - q.σ * (L _).im + q.b * (Q _).re + q.b * s - π * q.σ = _
    rw [q1 z hz, q2 z hz]
    simp only [hα]
    ring

include he hV hi in
/-- **The field of the disk is the field of the plane, read in the logarithm.** -/
theorem field_read (hr : 0 < q.r) {x : PlaneField} (hx : inversionPair q (reduceField q.r x).rep (Classical.epsilon (inversionPair q (reduceField q.r x).rep)))
    {g : DiskField} (hg : reduceField q.r (restrictField punctured g) = e.rechart q s (invertedField q (reduceField q.r x)))
    {Φ : ℂ → ℂ} (hc : IsPreconnected (points V)) (hd : DifferentiableOn ℂ Φ (points V))
    (hΦ : ∀ z ∈ points V, Complex.exp (Φ z) = (xc e s θ z)⁻¹) :
    ∃ α : ℂ → ℝ, Lift (points V) Φ α ∧ ∀ B₀ : ℝ, ∃ c : ℝ,
      pullAdd V (crc θ) (fun z => B₀ - (q.a - q.σ) * (fullTurn * z.re) + q.b * (fullTurn * z.im)) (-g) =
        shift (pullAdd V (fun z => Complex.exp (Φ z)) (fun z => q.σ * α z - (q.a - q.σ) * (Φ z).im - q.b * (Φ z).re) x) c := by
  obtain ⟨c1, h1⟩ := ext_rest hr he s rfl hg
  obtain ⟨m, hm⟩ := N21_2.reduce_eq_iff.1 (N21_2.reduce_rep hr (reduceField q.r x)).symm
  obtain ⟨α, c2, hα, h2⟩ := read_term (q := q) he hV hc hd hΦ
  refine ⟨α, hα, fun B₀ => ⟨m * q.r - c1 + (B₀ + c2 - q.σ * π), ?_⟩⟩
  have x1 := xc_diff (s := s) (θ := θ) he hV
  have x2 := xc_inj (s := s) he hV hi
  have x3 := xc_mem (s := s) (θ := θ) he hV
  have d1 : DifferentiableOn ℂ (fun z => Complex.exp (Φ z)) (points V) := hd.cexp
  have d2 : InjOn (fun z => Complex.exp (Φ z)) (points V) := fun a ha b hb h => x2 ha hb (inv_injective ((hΦ a ha).symm.trans (h.trans (hΦ b hb))))
  have hG : ContinuousOn (fun z => q.σ * α z - (q.a - q.σ) * (Φ z).im - q.b * (Φ z).re) (points V) :=
    ((continuousOn_const.mul hα.1).sub (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hd.continuousOn))).sub
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hd.continuousOn))
  rw [read_trans he hV hi h1 hx.2 (by fun_prop), hm]
  rw [N21_2Fin.pullAdd_congr_window (g := fun z => Complex.exp (Φ z)) (b := fun z => (q.σ * α z - (q.a - q.σ) * (Φ z).im - q.b * (Φ z).re) - -(B₀ + c2 - q.σ * π)) _
    (fun z hz => (hΦ z hz).symm) (fun z hz => by simp only; rw [h2 z hz]; ring)]
  rw [N21_2Fin.pullAdd_shift d1 d2 (fun _ _ => mem_univ _) hG (m * q.r) (-(B₀ + c2 - q.σ * π)) (fun _ _ => rfl)]
  refine N25_2.fld_ext fun φ => ?_
  rw [N25_2Pin.shift_apply, N25_2Pin.shift_apply, N25_2Pin.shift_apply]
  ring

end Read

end IGBlueprint.Lib.N72_4Fin
