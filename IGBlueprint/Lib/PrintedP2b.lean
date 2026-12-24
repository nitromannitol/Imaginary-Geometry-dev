import IGBlueprint.Lib.PrintedIVPlane
import IGBlueprint.Lib.PrintedP11

/-!
# Theorem 1.6 of Imaginary Geometry IV: the angle `π/2` on the left side and `-π/2` on the right side

The counterflow line is given by the seed `Seed.counter K α β` for the field of the other sign.
Here its boundary data is read for the field `h` itself, at the tip of the curve, and compared with
the data of two flow lines of `h`: the one of angle `π/2`, whose right side is seen on the left of
the curve, and the one of angle `-π/2`, whose left side is seen on the right.

**The direction of the two lines.**  Both flow lines run from the tip back towards the starting
point of the curve, as the flow lines which bound a counterflow line are drawn from its target.  So
their direction at the tip is the direction of the curve turned by `π`, turned to the left for the
first and to the right for the second.  If the words of the theorem are read forward along the
curve, with the angles measured from its direction of travel, the sign comes out opposite
(`-λ` on the left instead of `λ`).  The reading used here is the one under which the statement is
true.

`K > 4` is the parameter of the counterflow line, `16 / K` that of the flow lines.

**What is not said here**, and remains open as a formal statement although it is part of
Theorem 1.6:

* The values are given beside the tip only, in the disk chart of the curve.  The data along the
  rest of `η'([0, τ])` is carried by the word of the chart and is not restated as flow line
  boundary conditions.
* The gap `X` to the marked point is taken in `(0, 2π)`.  Times at which the force point is at the
  tip are not covered.
* `TipAngles` is a statement about the words which occur in the mean of the coupling (the clause on
  `lifted` identifies them).  That the mean of the coupled field has these boundary values near the
  tip is not derived from the coupling.

It is also not said that the two sides of the curve *are* flow lines of `h`.  That is Theorem 4.1
and the duality theorem, not Theorem 1.6.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical Real

namespace IGBlueprint.PrintedIV

/-- The value of the field next to a flow line of angle `θ` which runs in the direction `d`
(measured counterclockwise, `π / 2` is upward).  `s = 1` is the right side of the line and
`s = -1` its left side. -/
def flowSide (K θ d s : ℝ) : ℝ :=
  s * lam K - θ * chi (dual K) + chi (dual K) * (d - π / 2)

private theorem sqrt_dual (K : ℝ) : Real.sqrt (dual K) = 4 / Real.sqrt K := by
  unfold dual
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 16),
    show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]

private theorem lam_eq (K : ℝ) : lam K = π / Real.sqrt K := rfl

private theorem chi_eq (K : ℝ) : chi K = 2 / Real.sqrt K - Real.sqrt K / 2 := rfl

private theorem chi_dual {K : ℝ} (hK : 0 < K) : chi (dual K) = -chi K := by
  have hs : Real.sqrt K ≠ 0 := (Real.sqrt_pos.2 hK).ne'
  rw [chi_eq, chi_eq, sqrt_dual]
  field_simp
  ring

private theorem lam_dual {K : ℝ} (hK : 0 < K) :
    lam (dual K) = lam K - π * chi K / 2 := by
  have hs : Real.sqrt K ≠ 0 := (Real.sqrt_pos.2 hK).ne'
  rw [lam_eq, lam_eq, chi_eq, sqrt_dual]
  field_simp
  ring

/-- The two sides of the counterflow line, which runs in the direction `d`: the data is `λ` on the
left and `-λ` on the right of an upward segment, `λ` the constant of the flow lines. -/
theorem flowSide_counter (K d : ℝ) (hK : 4 < K) :
    flowSide K (π / 2) (d + π) 1 = lam (dual K) + chi (dual K) * (d - π / 2) ∧
    flowSide K (-(π / 2)) (d - π) (-1) = -lam (dual K) + chi (dual K) * (d - π / 2) := by
  have h0 : (0 : ℝ) < K := by linarith
  unfold flowSide
  rw [lam_dual h0, chi_dual h0]
  constructor <;> ring

private theorem arg_of_polar {z : ℂ} {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioc (-π) π)
    (h : z = (r : ℂ) * (Complex.cos θ + Complex.sin θ * Complex.I)) : z.arg = θ := by
  rw [h]
  exact Complex.arg_mul_cos_add_sin_mul_I hr hθ

private theorem one_sub_cis (t : ℝ) :
    1 - cis t = ((2 * Real.sin (t / 2) : ℝ) : ℂ) *
      (Complex.cos ((t - π) / 2 : ℝ) + Complex.sin ((t - π) / 2 : ℝ) * Complex.I) := by
  have h1 : Real.cos ((t - π) / 2) = Real.sin (t / 2) := by
    rw [show (t - π) / 2 = t / 2 - π / 2 by ring, Real.cos_sub_pi_div_two]
  have h2 : Real.sin ((t - π) / 2) = -Real.cos (t / 2) := by
    rw [show (t - π) / 2 = t / 2 - π / 2 by ring, Real.sin_sub_pi_div_two]
  have h3 : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
    have h := Real.cos_two_mul (t / 2)
    rw [show 2 * (t / 2) = t by ring] at h
    have h' := Real.sin_sq_add_cos_sq (t / 2)
    nlinarith
  have h4 : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
    have h := Real.sin_two_mul (t / 2)
    rwa [show 2 * (t / 2) = t by ring] at h
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, h1, h2]
  unfold cis
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, h3, h4]
  push_cast
  ring

private theorem arg_one_sub_cis {t : ℝ} (ht : t ∈ Ioo 0 (2 * π)) :
    (1 - cis t).arg = (t - π) / 2 := by
  have hs : 0 < Real.sin (t / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])
  exact arg_of_polar (mul_pos two_pos hs)
    ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2, Real.pi_pos]⟩ (one_sub_cis t)

private theorem arg_one_sub_cis_neg {t : ℝ} (ht : t ∈ Ioo (-(2 * π)) 0) :
    (1 - cis t).arg = (t + π) / 2 := by
  have hs : 0 < -Real.sin (t / 2) := by
    have h := Real.sin_pos_of_pos_of_lt_pi (x := -(t / 2)) (by linarith [ht.2])
      (by linarith [ht.1])
    rwa [Real.sin_neg] at h
  refine arg_of_polar (mul_pos two_pos hs)
    ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2, Real.pi_pos]⟩ ?_
  have hθ : (t + π) / 2 = (t - π) / 2 + π := by ring
  rw [one_sub_cis, hθ, ← Complex.ofReal_cos, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_sin, Real.cos_add_pi, Real.sin_add_pi]
  push_cast
  ring

private theorem cis_mul_cis (a b : ℝ) : cis a * cis b = cis (a + b) := by
  unfold cis
  rw [← Complex.exp_add]
  push_cast
  ring_nf

private theorem harmonic_reciprocal (U X ρ q C x : ℝ) :
    (CircleWord.reciprocal (-U) (-(U + X)) ρ).harmonic q C (cis x) =
      C - (-U + ρ * (-(U + X)) / 2) / Real.sqrt q -
        2 / Real.sqrt q * (1 - cis (x + U)).arg -
        ρ / Real.sqrt q * (1 - cis (x + U + X)).arg := by
  have h1 : cis x * cis (- -U) = cis (x + U) := by rw [cis_mul_cis, neg_neg]
  have h2 : cis x * cis (- -(U + X)) = cis (x + U + X) := by
    rw [cis_mul_cis, neg_neg, add_assoc]
  unfold CircleWord.harmonic CircleWord.reciprocal CircleWord.ρ CircleWord.v
  erw [Fin.sum_univ_one, Fin.sum_univ_one]
  simp only [List.get_eq_getElem, Fin.val_eq_zero, List.getElem_cons_zero, h1, h2]

private theorem strength_reciprocal (U X ρ q : ℝ) :
    (CircleWord.reciprocal (-U) (-(U + X)) ρ).strength q =
      chi q + (2 + ρ) / (2 * Real.sqrt q) := by
  unfold CircleWord.strength CircleWord.total CircleWord.reciprocal CircleWord.ρ
  erw [Fin.sum_univ_one]
  simp only [List.get_eq_getElem, Fin.val_eq_zero, List.getElem_cons_zero]

/-- The one-sided limits of the harmonic function of the word at the tip `cis (-U)`: the argument
belonging to the tip jumps, the one belonging to the marked point is continuous there. -/
private theorem tendsto_harmonic {U X : ℝ} (hX : X ∈ Ioo 0 fullTurn) (ρ q C : ℝ) :
    Tendsto (fun x => (CircleWord.reciprocal (-U) (-(U + X)) ρ).harmonic q C (cis x))
        (𝓝[<] (-U)) (𝓝 (C - (-U + ρ * (-(U + X)) / 2) / Real.sqrt q -
          2 / Real.sqrt q * (π / 2) - ρ / Real.sqrt q * ((X - π) / 2))) ∧
    Tendsto (fun x => (CircleWord.reciprocal (-U) (-(U + X)) ρ).harmonic q C (cis x))
        (𝓝[>] (-U)) (𝓝 (C - (-U + ρ * (-(U + X)) / 2) / Real.sqrt q -
          2 / Real.sqrt q * (-(π / 2)) - ρ / Real.sqrt q * ((X - π) / 2))) := by
  have hX1 : 0 < X := hX.1
  have hX2 : X < 2 * π := hX.2
  have key : ∀ e : ℝ,
      Tendsto (fun x => C - (-U + ρ * (-(U + X)) / 2) / Real.sqrt q -
        2 / Real.sqrt q * ((x + U + e) / 2) - ρ / Real.sqrt q * ((x + U + X - π) / 2))
      (𝓝 (-U)) (𝓝 (C - (-U + ρ * (-(U + X)) / 2) / Real.sqrt q -
        2 / Real.sqrt q * (e / 2) - ρ / Real.sqrt q * ((X - π) / 2))) := by
    intro e
    have hc : Continuous (fun x : ℝ => C - (-U + ρ * (-(U + X)) / 2) / Real.sqrt q -
        2 / Real.sqrt q * ((x + U + e) / 2) - ρ / Real.sqrt q * ((x + U + X - π) / 2)) := by
      fun_prop
    have h := hc.tendsto (-U)
    simpa only [neg_add_cancel, zero_add] using h
  constructor
  · refine ((key π).mono_left nhdsWithin_le_nhds).congr' ?_
    have hlo : -U - min X (2 * π - X) < -U := by
      have : 0 < min X (2 * π - X) := lt_min hX1 (by linarith)
      linarith
    filter_upwards [Ioo_mem_nhdsLT hlo] with x hx
    have h1 := min_le_left X (2 * π - X)
    have h2 := min_le_right X (2 * π - X)
    have ht : x + U ∈ Ioo (-(2 * π)) 0 :=
      ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2]⟩
    have ht' : x + U + X ∈ Ioo 0 (2 * π) :=
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [harmonic_reciprocal, arg_one_sub_cis_neg ht, arg_one_sub_cis ht']
  · have e : -π / 2 = -(π / 2) := by ring
    rw [← e]
    refine ((key (-π)).mono_left nhdsWithin_le_nhds).congr' ?_
    have hhi : -U < -U + (2 * π - X) := by linarith
    filter_upwards [Ioo_mem_nhdsGT hhi] with x hx
    have ht : x + U ∈ Ioo 0 (2 * π) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have ht' : x + U + X ∈ Ioo 0 (2 * π) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [harmonic_reciprocal, arg_one_sub_cis ht, arg_one_sub_cis ht', ← sub_eq_add_neg]

/-- The exponent of the force point in terms of the two constants. -/
private theorem counter_rho {K : ℝ} (hK : 0 < K) (α β : ℝ) :
    (Seed.counter K α β).ρ = 2 * Real.sqrt K * (chi K - α) - 2 := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 < s ∧ K = s ^ 2 :=
    ⟨Real.sqrt K, Real.sqrt_pos.2 hK, (Real.sq_sqrt hK.le).symm⟩
  change 2 - s ^ 2 - fullTurn * α / lam (s ^ 2) = _
  rw [lam_eq, chi_eq, Real.sqrt_sq hs.le]
  unfold fullTurn
  have hs' : s ≠ 0 := hs.ne'
  have hπ : π ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- The value of a one-sided limit of the harmonic function at the tip; `e = 1` on the left and
`e = -1` on the right. -/
private theorem tip_value {K : ℝ} (hK : 0 < K) (α β U X e : ℝ) :
    let p := Seed.counter K α β
    p.C - (-U + p.ρ * (-(U + X)) / 2) / Real.sqrt p.q -
        2 / Real.sqrt p.q * (e * (π / 2)) - p.ρ / Real.sqrt p.q * ((X - π) / 2) =
      π * chi K / 2 + U * (chi K - α) - e * lam K := by
  intro p
  have hs : Real.sqrt K ≠ 0 := (Real.sqrt_pos.2 hK).ne'
  have hC : p.C = π * chi K / 2 - p.ρ * π / (2 * Real.sqrt K) := rfl
  have hq : p.q = K := rfl
  have hρ : p.ρ = 2 * Real.sqrt K * (chi K - α) - 2 := counter_rho hK α β
  rw [hC, hq, hρ, lam_eq]
  field_simp
  ring

/-- On the curve itself.  `U` is the direction of the curve at its tip and `X` the gap to the
marked point.  At the tip of a straight segment the two branches in the chart term of the mean take
the values `0` and `∓ π / 2`; the logarithmic term cancels against `β`.  What remains of the mean
of `h - α arg - β log ‖·‖` is the data of the two flow lines. -/
theorem counter_angles_curve (K α β U X : ℝ) (hK : 4 < K) (hX : X ∈ Ioo 0 fullTurn) :
    let p := Seed.counter K α β
    let a := CircleWord.reciprocal (-U) (-(U + X)) p.ρ
    ∃ hl hr : ℝ,
      Tendsto (fun x => a.harmonic p.q p.C (cis x)) (𝓝[<] (-U)) (𝓝 hl) ∧
      Tendsto (fun x => a.harmonic p.q p.C (cis x)) (𝓝[>] (-U)) (𝓝 hr) ∧
      -(hl + p.σ * (π / 2) - π * p.σ) - α * U = flowSide K (π / 2) (U + π) 1 ∧
      -(hr - p.σ * (π / 2) - π * p.σ) - α * U = flowSide K (-(π / 2)) (U - π) (-1) := by
  intro p a
  have h0 : (0 : ℝ) < K := by linarith
  have hσ : p.σ = chi K := rfl
  obtain ⟨hl, hr⟩ := tendsto_harmonic (U := U) hX p.ρ p.q p.C
  refine ⟨_, _, hl, hr, ?_, ?_⟩
  · have v := tip_value h0 α β U X 1
    rw [one_mul, one_mul] at v
    rw [v, hσ, (flowSide_counter K U hK).1, lam_dual h0, chi_dual h0]
    ring
  · have v := tip_value h0 α β U X (-1)
    rw [neg_one_mul, neg_one_mul] at v
    rw [v, hσ, (flowSide_counter K U hK).2, lam_dual h0, chi_dual h0]
    ring

/-- In the disk chart of the curve, for every configuration of the driving point and the marked
point.  The tip is `cis (-U)`, the curve runs from there into the disk, in the direction `-U + π`,
and the field in this chart is minus the harmonic function of the word and minus its argument
insertion.  The change of chart turns each side of the curve by `π / 2`.  No constant is left over,
and `α` does not appear. -/
def TipAngles (K α β : ℝ) : Prop :=
  ∀ U X : ℝ, X ∈ Ioo 0 fullTurn →
    let p := Seed.counter K α β
    let a := CircleWord.reciprocal (-U) (-(U + X)) p.ρ
    let h := fun x : ℝ => -(a.harmonic p.q p.C (cis x) + a.strength p.q * x)
    let d := -U + π
    Tendsto h (𝓝[<] (-U)) (𝓝 (flowSide K (π / 2) (d + π) 1 - chi (dual K) * (π / 2))) ∧
    Tendsto h (𝓝[>] (-U)) (𝓝 (flowSide K (-(π / 2)) (d - π) (-1) + chi (dual K) * (π / 2)))

theorem tip_angles (K α β : ℝ) (hK : 4 < K) : TipAngles K α β := by
  intro U X hX p a h d
  have h0 : (0 : ℝ) < K := by linarith
  obtain ⟨hl, hr, tl, tr, el, er⟩ := counter_angles_curve K α β U X hK hX
  have hσ : p.σ = chi K := rfl
  have hstr : a.strength p.q = 2 * chi K - α := by
    have hq : p.q = K := rfl
    have hρ : p.ρ = 2 * Real.sqrt K * (chi K - α) - 2 := counter_rho h0 α β
    have hs : Real.sqrt K ≠ 0 := (Real.sqrt_pos.2 h0).ne'
    rw [strength_reciprocal, hq, hρ]
    field_simp
    ring
  have hlin : ∀ l : Filter ℝ, l ≤ 𝓝 (-U) →
      Tendsto (fun x => a.strength p.q * x) l (𝓝 (a.strength p.q * (-U))) :=
    fun l hle => ((continuous_const_mul (a.strength p.q)).tendsto (-U)).mono_left hle
  rw [(flowSide_counter K U hK).1, lam_dual h0, chi_dual h0, hσ] at el
  rw [(flowSide_counter K U hK).2, lam_dual h0, chi_dual h0, hσ] at er
  constructor
  · have t := (tl.add (hlin _ nhdsWithin_le_nhds)).neg
    have e : flowSide K (π / 2) (d + π) 1 - chi (dual K) * (π / 2) =
        -(hl + a.strength p.q * (-U)) := by
      rw [(flowSide_counter K d hK).1, lam_dual h0, chi_dual h0, hstr]
      simp only [d]
      linear_combination (-1 : ℝ) * el
    rw [e]
    exact t
  · have t := (tr.add (hlin _ nhdsWithin_le_nhds)).neg
    have e : flowSide K (-(π / 2)) (d - π) (-1) + chi (dual K) * (π / 2) =
        -(hr + a.strength p.q * (-U)) := by
      rw [(flowSide_counter K d hK).2, lam_dual h0, chi_dual h0, hstr]
      simp only [d]
      linear_combination (-1 : ℝ) * er
    rw [e]
    exact t

/-- Theorem 1.6 in the plane, with the two angles.  The word of `TipAngles` at time `s` is the one
in the mean of the coupling, `x.1.lifted p.ρ s`. -/
theorem counter_plane_angles (K α β : ℝ) (hK : 4 < K) (ha : α < chi K) (z : ℂ) :
    let p := Seed.counter K α β
    p.good ∧ TipAngles K α β ∧
      (∀ (e : PlaneRay) (s : ℝ),
        e.lifted p.ρ s = CircleWord.reciprocal (-e.U s) (-(e.U s + e.X s)) p.ρ) ∧
      ∃ J : Measure (PlanePair p), CounterAt p z J ∧ J.map Prod.snd = wpField p.r ∧
        J.map Prod.fst = p.rayLaw ∧ PlaneLaw p.q p.ρ p.μ p.rayLaw ∧
        (∀ J', CounterAt p z J' → J'.map (markless p) = J.map (markless p)) ∧
        (α ≤ -3*chi (dual K)/2 → Recovers J Prod.snd (PlaneRay.path ∘ Prod.fst)) := by
  intro p
  obtain ⟨hg, hJ⟩ := counter_plane K α β hK ha z
  exact ⟨hg, tip_angles K α β hK, fun _ _ => rfl, hJ⟩

/-- Theorem 1.6 in a proper domain, with the two angles.  The mean there is the mean of the plane
word plus a correction.  That the correction vanishes on the curve, so that the data at the tip is
the same, is not part of this statement. -/
theorem counter_domain_angles (K α β : ℝ) (hK : 4 < K) (ha : α < chi K)
    (U : Window) (m : ℂ → ℝ) (z : ℂ) (hG : Greenian U) (hU : U ≠ ⊤) (hc : IsConnected (points U))
    (hm : Harmonic (points U) m) (hz : z ∈ points U) :
    let p := Seed.counter K α β
    let D := around U z
    let m' := fun w => -m (w+z)
    p.good ∧ TipAngles K α β ∧
      (∀ (e : PlaneRay) (s : ℝ),
        e.lifted p.ρ s = CircleWord.reciprocal (-e.U s) (-(e.U s + e.X s)) p.ρ) ∧
      ∃ J : Measure (Ray × Fld U), CounterDomainAt p U m z J ∧ GFF J Prod.snd m ∧
        Exhausts D (exhauster D) ∧
        (∀ V, exitWindow V D → ExitPrescription p m' V (exitJoint p m' V D) ∧
          ∀ J'' : Measure (ExitPair D), ExitPrescription p m' V J'' → J'' = exitJoint p m' V D) ∧
        (∀ J', CounterDomainAt p U m z J' → J' = J) ∧
        (α ≤ -3*chi (dual K)/2 → Recovers J Prod.snd (fun x => Ray.code D x.1)) := by
  intro p D m'
  obtain ⟨hg, hJ⟩ := counter_domain K α β hK ha U m z hG hU hc hm hz
  exact ⟨hg, tip_angles K α β hK, fun _ _ => rfl, hJ⟩

end IGBlueprint.PrintedIV
