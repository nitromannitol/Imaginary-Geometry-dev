import IGBlueprint.Marks
import IGBlueprint.DiskMean
import IGBlueprint.Lib.N21_3ExtLog
import IGBlueprint.Lib.N22_1MdualSmooth

/-!
# Theorem 1.6: the two angles along all of the boundary

`K > 4` is the parameter of the counterflow line, `p = Seed.counter K α β` its seed (which reads
`-h`), `χ' = chi (dual K)`. In the disk chart at a time the curve's tip is `cis (-U)`, the marked
point is `cis (-(U + X))`, and the field is minus the harmonic function of the word and minus its
argument insertion. The word, not the curve, carries the values: they are read in the chart, not
at points of a rough boundary. The left side of the curve is the arc `(-U - X, -U)`, the right side the arc
`(-U, -U + 2π - X)`. At `cis x` a flow line of angle `π / 2` which runs from the tip back along the
left side has the direction `x + 3π/2`, one of angle `-π / 2` along the right side the direction
`x + π/2`. The statements allow `X = 0` and `X = 2π` (marked point at the tip): then one arc is
empty.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical Real

namespace IGBlueprint.PrintedIV

/-- The value next to a flow line of angle `θ` running in the direction `d`; `s = 1` is its right
side, `s = -1` its left side. (Same as in the angle corollary at the tip.) -/
def flowSide' (K θ d s : ℝ) : ℝ :=
  s * lam K - θ * chi (dual K) + chi (dual K) * (d - π / 2)

/-- The field of the chart on the unit circle. -/
def chartData (K α β U X x : ℝ) : ℝ :=
  let p := Seed.counter K α β
  let a := CircleWord.reciprocal (-U) (-(U + X)) p.ρ;
  -(a.harmonic p.q p.C (cis x) + a.strength p.q * x)

private theorem arg_one_sub_cis {φ : ℝ} (h : φ ∈ Ioo 0 (2 * π)) :
    (1 - cis φ).arg = (φ - π) / 2 := by
  have hs : 0 < Real.sin (φ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [h.1]) (by linarith [h.2])
  have e : 1 - cis φ = ((2 * Real.sin (φ / 2) : ℝ) : ℂ) *
      (Complex.cos (((φ - π) / 2 : ℝ) : ℂ) + Complex.sin (((φ - π) / 2 : ℝ) : ℂ) * Complex.I) := by
    have h1 : (φ - π) / 2 = φ / 2 - π / 2 := by ring
    have h2 : φ = 2 * (φ / 2) := by ring
    rw [h1, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_sub_pi_div_two,
      Real.sin_sub_pi_div_two, cis, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hc : Real.cos φ = 1 - 2 * Real.sin (φ / 2) ^ 2 := by
      conv_lhs => rw [h2]
      rw [Real.cos_two_mul, Real.cos_sq']; ring
    have hsn : Real.sin φ = 2 * Real.sin (φ / 2) * Real.cos (φ / 2) := by
      conv_lhs => rw [h2]
      rw [Real.sin_two_mul]
    rw [hc, hsn]; push_cast; ring
  rw [e, Complex.arg_mul_cos_add_sin_mul_I (by positivity)]
  exact ⟨by linarith [h.1, Real.pi_pos], by linarith [h.2, Real.pi_pos]⟩

private theorem cis_mul (a b : ℝ) : cis a * cis b = cis (a + b) := by
  simp only [cis, ← Complex.exp_add]; congr 1; push_cast; ring

private theorem cis_turn (a : ℝ) : cis (a + 2 * π) = cis a := by
  rw [← cis_mul]
  have : cis (2 * π) = 1 := by
    simp only [cis]; push_cast; exact Complex.exp_two_pi_mul_I
  rw [this, mul_one]

private theorem word_eq (q C w v ρ x : ℝ) :
    (CircleWord.reciprocal w v ρ).harmonic q C (cis x)
        + (CircleWord.reciprocal w v ρ).strength q * x
      = C - (w + ρ * v / 2) / Real.sqrt q - 2 / Real.sqrt q * (1 - cis (x - w)).arg
        - ρ / Real.sqrt q * (1 - cis (x - v)).arg + (chi q + (2 + ρ) / (2 * Real.sqrt q)) * x := by
  have e : ∀ a : ℝ, cis x * cis (-a) = cis (x - a) := fun a => by
    rw [cis_mul]; ring_nf
  have hs : ∀ f : (CircleWord.reciprocal w v ρ).Idx → ℝ, ∑ i, f i = f (0 : Fin 1) :=
    fun f => Fin.sum_univ_one f
  simp only [CircleWord.harmonic, CircleWord.strength, CircleWord.total, hs]
  rw [← e, ← e]
  rfl

private theorem chi_dual {K : ℝ} (hK : 4 < K) : chi (dual K) = -chi K := by
  have h0 : 0 < Real.sqrt K := Real.sqrt_pos.2 (by linarith)
  have h4 : Real.sqrt (dual K) = 4 / Real.sqrt K := by
    have h16 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [dual, Real.sqrt_div (by norm_num), h16]
  simp only [chi, QuantumZipper.chiC, h4]
  field_simp; ring

/-- All of both sides, every position of the marked point. -/
theorem arc_data (K α β U X : ℝ) (hK : 4 < K) (hX : X ∈ Icc 0 fullTurn) :
    (∀ x ∈ Ioo (-U - X) (-U), chartData K α β U X x = flowSide' K (π / 2) (x + 3 * π / 2) 1) ∧
    (∀ x ∈ Ioo (-U) (-U + fullTurn - X),
      chartData K α β U X x = flowSide' K (-(π / 2)) (x + π / 2) (-1)) := by
  have hX0 := hX.1
  have hX1 : X ≤ 2 * π := hX.2
  have hπ := Real.pi_pos
  have h0 : 0 < Real.sqrt K := Real.sqrt_pos.2 (by linarith)
  constructor
  · intro x hx
    have a1 : (1 - cis (x - -U)).arg = (x + U + 2 * π - π) / 2 := by
      rw [show x - -U = x + U by ring, ← cis_turn]
      exact arg_one_sub_cis ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have a2 : (1 - cis (x - -(U + X))).arg = (x + U + X - π) / 2 := by
      rw [show x - -(U + X) = x + U + X by ring]
      exact arg_one_sub_cis ⟨by linarith [hx.1], by linarith [hx.2]⟩
    simp only [chartData, word_eq, a1, a2, flowSide', chi_dual hK]
    simp only [Seed.counter, Seed.C, Seed.σ, lam, chi, QuantumZipper.chiC, InteractingSLE.sleLambda]
    field_simp
    ring
  · intro x hx
    have hx2 : x < -U + 2 * π - X := hx.2
    have a1 : (1 - cis (x - -U)).arg = (x + U - π) / 2 := by
      rw [show x - -U = x + U by ring]
      exact arg_one_sub_cis ⟨by linarith [hx.1], by linarith⟩
    have a2 : (1 - cis (x - -(U + X))).arg = (x + U + X - π) / 2 := by
      rw [show x - -(U + X) = x + U + X by ring]
      exact arg_one_sub_cis ⟨by linarith [hx.1], by linarith⟩
    simp only [chartData, word_eq, a1, a2, flowSide', chi_dual hK]
    simp only [Seed.counter, Seed.C, Seed.σ, lam, chi, QuantumZipper.chiC, InteractingSLE.sleLambda]
    field_simp
    ring

private theorem slit_one_sub {w x : ℝ} (h : cis x ≠ cis w) :
    1 - cis x * cis (-w) ∈ Complex.slitPlane := by
  have h1 : cis x * cis (-w) ≠ 1 := fun h' => by
    apply h
    have : cis x * cis (-w) * cis w = cis w := by rw [h', one_mul]
    rwa [mul_assoc, cis_mul (-w), neg_add_cancel,
      show cis 0 = 1 by simp [cis], mul_one] at this
  have hn : ‖cis x * cis (-w)‖ = 1 := by
    rw [cis_mul]; exact Complex.norm_exp_ofReal_mul_I _
  generalize cis x * cis (-w) = u at h1 hn
  have hsq : u.re ^ 2 + u.im ^ 2 = 1 := by
    have := Complex.sq_norm u
    rw [hn, Complex.normSq_apply] at this
    nlinarith
  rw [Complex.mem_slitPlane_iff]
  left
  rw [Complex.sub_re, Complex.one_re]
  rcases lt_or_ge u.re 1 with hlt | hge
  · linarith
  · exfalso
    have hre : u.re = 1 := by nlinarith [sq_nonneg u.im]
    have him : u.im = 0 := by
      have : u.im ^ 2 = 0 := by rw [hre] at hsq; linarith
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    exact h1 (Complex.ext (by simpa using hre) (by simpa using him))

/-- The values on the circle are the limits from inside the disk, off the tip and the marked
point. -/
theorem arc_limit (K α β U X x : ℝ) (hw : cis x ≠ cis (-U))
    (hv : cis x ≠ cis (-(U + X))) :
    let p := Seed.counter K α β
    let a := CircleWord.reciprocal (-U) (-(U + X)) p.ρ
    Tendsto (a.harmonic p.q p.C) (𝓝[Metric.ball 0 1] (cis x))
      (𝓝 (a.harmonic p.q p.C (cis x))) := by
  intro p a
  refine tendsto_nhdsWithin_of_tendsto_nhds ?_
  have hs : ∀ f : a.Idx → ℝ, ∑ i, f i = f (0 : Fin 1) := fun f => Fin.sum_univ_one f
  have c : ∀ w : ℝ, cis x ≠ cis w →
      ContinuousAt (fun z : ℂ => (1 - z * cis (-w)).arg) (cis x) := fun w h =>
    (Complex.continuousAt_arg (slit_one_sub h)).comp
      (f := fun z : ℂ => 1 - z * cis (-w)) (by fun_prop)
  have e : a.harmonic p.q p.C = fun z => p.C - (-U + p.ρ * (-(U + X)) / 2) / Real.sqrt p.q
      - 2 / Real.sqrt p.q * (1 - z * cis (-(-U))).arg
      - p.ρ / Real.sqrt p.q * (1 - z * cis (-(-(U + X)))).arg := by
    funext z
    simp only [CircleWord.harmonic, hs]
    rfl
  rw [e]
  exact ((tendsto_const_nhds.sub ((c _ hw).tendsto.const_mul _)).sub
    ((c _ hv).tendsto.const_mul _))

/-- The strength of the lifted word is the coefficient of the chart argument. -/
theorem strength_lifted (p : Seed) (hp : p.good) (e : PlaneRay) (s : ℝ) :
    (e.lifted p.ρ s).strength p.q = p.a := by
  have h0 : 0 < Real.sqrt p.q := Real.sqrt_pos.2 hp.1
  have hs : ∀ f : (e.lifted p.ρ s).Idx → ℝ, ∑ i, f i = f (0 : Fin 1) :=
    fun f => Fin.sum_univ_one f
  have ht : (e.lifted p.ρ s).total = p.ρ := by
    simp only [CircleWord.total, hs]; rfl
  have hπ := Real.pi_pos
  simp only [CircleWord.strength, ht, Seed.a, Seed.A, Seed.r, Seed.σ, fullTurn, lam,
    InteractingSLE.sleLambda]
  field_simp
  ring

/-- The mean of the coupling in the chart: on the exterior of the hull, the mean less the two
insertions at the seed is the harmonic function of the word plus the two insertions read in the
disk, less `χ(q)` times the argument of the derivative of the chart, up to the two periods. -/
theorem mean_in_chart (p : Seed) (e : PlaneRay) (he : e.admissible) (s : ℝ)
    (z : ℂ) (hz : z ∈ e.exterior s) :
    ∃ m n : ℤ, e.mean p s z - (p.A * z.arg + p.b * Real.log ‖z‖) =
      (e.lifted p.ρ s).harmonic p.q p.C (e.jCoord s z) + p.a * (e.jCoord s z).arg
        + p.b * Real.log ‖e.jCoord s z‖ - p.σ * (deriv (e.jCoord s) z).arg
        + m * p.r + n * (2 * π * p.σ) := by
  have hf := Lib.N22_1Mdual.rd_of (he.2 s).1 le_rfl
  have hQ := (Lib.N21_3.extLog_Q_spec hf).2.2 z hz
  have hL := (Lib.N21_3.extLog_L_spec hf).2.2 z hz
  have hz0 : z ≠ 0 := by
    intro h
    have h1 := (Lib.N21_3.jCoord_mem hf hz).2
    have h2 : e.jCoord s z ≠ 0 := by simpa using h1
    rw [h, zero_mul, zero_div] at hQ
    exact Complex.exp_ne_zero _ hQ
  have hy : e.jCoord s z ≠ 0 := by simpa using (Lib.N21_3.jCoord_mem hf hz).2
  have hexp : (Real.exp s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos s).ne'
  have hd : deriv (e.jCoord s) z ≠ 0 := by
    intro h
    rw [h, mul_zero, zero_div] at hL
    exact Complex.exp_ne_zero _ hL
  have eQ : Complex.exp (Complex.log z + Complex.log (e.jCoord s z) - s) =
      z * e.jCoord s z / Real.exp s := by
    rw [Complex.exp_sub, Complex.exp_add, Complex.exp_log hz0, Complex.exp_log hy,
      Complex.ofReal_exp]
  have eL : Complex.exp (π * Complex.I + Complex.log z + Complex.log z
      + Complex.log (deriv (e.jCoord s) z) - s) =
      -z ^ 2 * deriv (e.jCoord s) z / Real.exp s := by
    rw [Complex.exp_sub, Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I,
      Complex.exp_log hz0, Complex.exp_log hd, Complex.ofReal_exp]
    ring
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hQ.trans eQ.symm)
  obtain ⟨l, hl⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hL.trans eL.symm)
  have kim := congrArg Complex.im hk
  have kre := congrArg Complex.re hk
  have lim := congrArg Complex.im hl
  simp only [Complex.add_im, Complex.add_re, Complex.sub_im, Complex.sub_re, Complex.mul_im,
    Complex.mul_re, Complex.log_im, Complex.log_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat,
    Complex.im_ofNat, mul_zero, mul_one, zero_mul, add_zero, sub_zero, sub_self]
    at kim kre lim
  refine ⟨k, k - l - 1, ?_⟩
  have ha : p.a = p.σ + p.r / (2 * π) := by
    simp only [Seed.a, Seed.A, fullTurn]; ring
  have hA : p.A = p.r / (2 * π) - p.σ := by simp only [Seed.A, fullTurn]
  have hr : p.r = 2 * π * (p.a - p.σ) := by
    rw [ha]; field_simp; ring
  have hA' : p.A = p.a - 2 * p.σ := by rw [hA, ha]; ring
  rw [PlaneRay.mean, ite_eq_left hz, PlaneRay.extMean, PlaneRay.chartTerm]
  simp only [kim, kre, lim]
  rw [hA', hr]
  push_cast
  ring

/-- The word of the hull at time `s` is the word of `chartData`, with the marked point in the
closed range. -/
theorem lifted_eq (e : PlaneRay) (ρ s : ℝ) :
    e.lifted ρ s = CircleWord.reciprocal (-e.U s) (-(e.U s + e.X s)) ρ := by
  rfl

theorem mark_mem (e : PlaneRay) (he : e.admissible) (s : ℝ) : e.X s ∈ Icc 0 fullTurn :=
  (((he.2 s).1).2.2.2 s le_rfl).1

/-- **The link to the coupled field.** For every plane prescription and every stopping time of the
record, the conditional mean of the field outside the hull is, on the exterior, the word of the hull
read in the chart, with the two insertions and the coordinate change. It applies to the law of a
counterflow coupling after the field is negated. -/
theorem coupled_mean_in_chart (p : Seed) (J : Measure (PlanePair p)) (h : PlanePrescription p J)
    (τ : PlaneRay → ℝ) (hτ : RecordStop (J.map Prod.fst) PlaneRay.past τ) :
    ∃ M : PlanePair p → PlaneField,
      (∀ᵐ x ∂J, ∃ n : ℤ, Represents (M x) (x.1.outside (τ x.1))
          (fun z => x.1.mean p (τ x.1) z + n * p.r) ∧
        ∀ z ∈ x.1.exterior (τ x.1), ∃ m k : ℤ,
          x.1.mean p (τ x.1) z + n * p.r - (p.A * z.arg + p.b * Real.log ‖z‖) =
            (x.1.lifted p.ρ (τ x.1)).harmonic p.q p.C (x.1.jCoord (τ x.1) z)
              + p.a * (x.1.jCoord (τ x.1) z).arg + p.b * Real.log ‖x.1.jCoord (τ x.1) z‖
              - p.σ * (deriv (x.1.jCoord (τ x.1)) z).arg + m * p.r + k * (2 * π * p.σ)) ∧
      ModGreenGiven J (readSigma J (fun x : PlanePair p => x.1.record p.ρ (τ x.1))) Prod.snd M
        (fun x => x.1.outside (τ x.1)) := by
  obtain ⟨M, hM, hG⟩ := h.2.2.2 τ hτ
  refine ⟨M, ?_, hG⟩
  filter_upwards [hM, h.2.2.1] with x hx ha
  obtain ⟨-, n, hR⟩ := hx
  refine ⟨n, hR, fun z hz => ?_⟩
  obtain ⟨m, k, e⟩ := mean_in_chart p x.1 ha (τ x.1) z hz
  refine ⟨m + n, k, ?_⟩
  push_cast
  linear_combination e

end IGBlueprint.PrintedIV
