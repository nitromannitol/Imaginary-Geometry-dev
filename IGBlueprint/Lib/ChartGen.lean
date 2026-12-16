import InteractingSLE.Spec.Zhan.StripNoncollisionGen
import InteractingSLE.Spec.Ito.Observable

set_option autoImplicit false
noncomputable section

open Set Filter Topology

/-! # The chart observable has no drift

The chart state is `Λ = (Θ, A, K, U)` and the Brownian coordinate is `b`; the relative pole is
`Y = Θ - √q b`, with `Z = cot(Y/2)`. The chart observable is

  `Φ = exp(H)`, `H = ν/√q (A cot((Θ - √q b)/2) + K) - ν²/2 U`.

`itoGen_chartΦ`: if the state density `(Θ', A', K', U')` satisfies

  `A' = -A/(2 sin²)`, `U' = A²/(4 sin⁴)`, `A' Z - A Θ'/(2 sin²) + K' = -(q/4) A cos/sin³`

(sines and cosines of `Y/2`), then the Itô generator of `Φ` vanishes. -/

namespace IGBlueprint.Lib.ChartGen

open InteractingSLE

/-- The chart state `(Θ, A, K, U)`. -/
abbrev St := ℝ × ℝ × ℝ × ℝ

/-- The exponent of the chart observable. -/
def chartH (q ν : ℝ) (p : St × ℝ) : ℝ :=
  ν / Real.sqrt q * (p.1.2.1 * Real.cot ((p.1.1 - Real.sqrt q * p.2) / 2) + p.1.2.2.1) -
    ν ^ 2 / 2 * p.1.2.2.2

/-- The chart observable. -/
def chartΦ (q ν : ℝ) (p : St × ℝ) : ℝ := Real.exp (chartH q ν p)

/-- Where the relative pole is off the zeros of `sin`. -/
def region (q : ℝ) : Set (St × ℝ) := {p | Real.sin ((p.1.1 - Real.sqrt q * p.2) / 2) ≠ 0}

theorem isOpen_region (q : ℝ) : IsOpen (region q) :=
  isOpen_ne_fun (Real.continuous_sin.comp (by fun_prop)) continuous_const

theorem hasDerivAt_cot_half {v : ℝ} (hs : Real.sin (v / 2) ≠ 0) :
    HasDerivAt (fun v => Real.cot (v / 2)) (-(1 / (2 * Real.sin (v / 2) ^ 2))) v := by
  have e : (fun v => Real.cot (v / 2)) = fun v => Real.cos (v / 2) / Real.sin (v / 2) :=
    funext fun v => Real.cot_eq_cos_div_sin _
  rw [e]
  have h2 : HasDerivAt (fun v : ℝ => v / 2) (1 / 2) v := (hasDerivAt_id v).div_const 2
  have hc := (Real.hasDerivAt_cos (v / 2)).comp v h2
  have hsn := (Real.hasDerivAt_sin (v / 2)).comp v h2
  refine (hc.div hsn hs).congr_deriv ?_
  have hsc := Real.sin_sq_add_cos_sq (v / 2)
  simp only [Function.comp_apply]
  field_simp
  linear_combination (-1 : ℝ) * hsc

theorem contDiffAt_cotY (q : ℝ) {n : WithTop ℕ∞} {p : St × ℝ} (hp : p ∈ region q) :
    ContDiffAt ℝ n (fun p : St × ℝ => Real.cot ((p.1.1 - Real.sqrt q * p.2) / 2)) p := by
  have hY : ContDiffAt ℝ n (fun p : St × ℝ => (p.1.1 - Real.sqrt q * p.2) / 2) p := by fun_prop
  have e : (fun p : St × ℝ => Real.cot ((p.1.1 - Real.sqrt q * p.2) / 2)) =
      fun p => Real.cos ((p.1.1 - Real.sqrt q * p.2) / 2) /
        Real.sin ((p.1.1 - Real.sqrt q * p.2) / 2) :=
    funext fun p => Real.cot_eq_cos_div_sin _
  rw [e]
  exact (Real.contDiff_cos.contDiffAt.comp p hY).div (Real.contDiff_sin.contDiffAt.comp p hY) hp

theorem contDiffAt_chartH (q ν : ℝ) {n : WithTop ℕ∞} {p : St × ℝ} (hp : p ∈ region q) :
    ContDiffAt ℝ n (chartH q ν) p := by
  have hA : ContDiffAt ℝ n (fun p : St × ℝ => p.1.2.1) p := by fun_prop
  have hK : ContDiffAt ℝ n (fun p : St × ℝ => p.1.2.2.1) p := by fun_prop
  have hU : ContDiffAt ℝ n (fun p : St × ℝ => p.1.2.2.2) p := by fun_prop
  exact (contDiffAt_const.mul ((hA.mul (contDiffAt_cotY q hp)).add hK)).sub
    (contDiffAt_const.mul hU)

theorem contDiffAt_chartΦ (q ν : ℝ) {n : WithTop ℕ∞} {p : St × ℝ} (hp : p ∈ region q) :
    ContDiffAt ℝ n (chartΦ q ν) p :=
  Real.contDiff_exp.contDiffAt.comp p (contDiffAt_chartH q ν hp)

theorem contDiffOn_chartΦ (q ν : ℝ) {n : WithTop ℕ∞} : ContDiffOn ℝ n (chartΦ q ν) (region q) :=
  fun _ hp => (contDiffAt_chartΦ q ν hp).contDiffWithinAt

/-- **The chart observable has no drift.** -/
theorem itoGen_chartΦ {q : ℝ} (hq : 0 < q) (ν : ℝ) {Θ A K U b : ℝ}
    (hs : Real.sin ((Θ - Real.sqrt q * b) / 2) ≠ 0) {vΘ vA vK vU : ℝ}
    (hvA : vA = -(A / (2 * Real.sin ((Θ - Real.sqrt q * b) / 2) ^ 2)))
    (hvU : vU = A ^ 2 / (4 * Real.sin ((Θ - Real.sqrt q * b) / 2) ^ 4))
    (hvK : vA * Real.cot ((Θ - Real.sqrt q * b) / 2) -
        A * vΘ / (2 * Real.sin ((Θ - Real.sqrt q * b) / 2) ^ 2) + vK =
      -(q / 4) * A * Real.cos ((Θ - Real.sqrt q * b) / 2) /
        Real.sin ((Θ - Real.sqrt q * b) / 2) ^ 3) :
    Ito.itoGen (chartΦ q ν) ((Θ, A, K, U), b) (vΘ, vA, vK, vU) = 0 := by
  have hp : (((Θ, A, K, U), b) : St × ℝ) ∈ region q := hs
  have hsq : Real.sqrt q ≠ 0 := Real.sqrt_ne_zero'.2 hq
  have hsq2 : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq.le
  have hH2 : ContDiffAt ℝ 2 (chartH q ν) ((Θ, A, K, U), b) := contDiffAt_chartH q ν hp
  -- the first partial along the state
  have hfst : Ito.partialFst (chartH q ν) ((Θ, A, K, U), b) (vΘ, vA, vK, vU) =
      ν / Real.sqrt q * (vA * Real.cot ((Θ - Real.sqrt q * b) / 2) +
        A * (-(1 / (2 * Real.sin ((Θ - Real.sqrt q * b) / 2) ^ 2)) * vΘ) + vK) -
      ν ^ 2 / 2 * vU := by
    refine Ito.partialFst_eq_of_hasDerivAt (hH2.differentiableAt (by norm_num)) ?_
    have hg : HasDerivAt (fun t : ℝ => Θ + t * vΘ - Real.sqrt q * b) vΘ 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).mul_const vΘ).const_add Θ).sub_const (Real.sqrt q * b)
      simpa using this
    have hcot' : HasDerivAt (fun t : ℝ => Real.cot ((Θ + t * vΘ - Real.sqrt q * b) / 2))
        (-(1 / (2 * Real.sin ((Θ - Real.sqrt q * b) / 2) ^ 2)) * vΘ) 0 :=
      (hasDerivAt_cot_half hs).comp_of_eq 0 hg (by ring)
    have hA' : HasDerivAt (fun t : ℝ => A + t * vA) vA 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const vA).const_add A
    have hK' : HasDerivAt (fun t : ℝ => K + t * vK) vK 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const vK).const_add K
    have hU' : HasDerivAt (fun t : ℝ => U + t * vU) vU 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const vU).const_add U
    have h := (((hA'.mul hcot').add hK').const_mul (ν / Real.sqrt q)).sub
      (hU'.const_mul (ν ^ 2 / 2))
    have e : (fun t : ℝ => chartH q ν ((((Θ, A, K, U), b) : St × ℝ).1 + t • (vΘ, vA, vK, vU),
        (((Θ, A, K, U), b) : St × ℝ).2)) =
        fun t => ν / Real.sqrt q * ((A + t * vA) * Real.cot ((Θ + t * vΘ - Real.sqrt q * b) / 2) +
          (K + t * vK)) - ν ^ 2 / 2 * (U + t * vU) := by
      funext t
      simp only [chartH, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    rw [e]
    refine h.congr_deriv ?_
    simp only [zero_mul, add_zero]
  -- the partial in `b` near `b`
  have hsnd : ∀ᶠ y in 𝓝 b, Ito.partialSnd (chartH q ν) ((Θ, A, K, U), y) =
      ν * A / (2 * Real.sin ((Θ - Real.sqrt q * y) / 2) ^ 2) := by
    have hopen : ∀ᶠ y in 𝓝 b, Real.sin ((Θ - Real.sqrt q * y) / 2) ≠ 0 :=
      (isOpen_ne_fun (Real.continuous_sin.comp (by fun_prop)) continuous_const).mem_nhds hs
    filter_upwards [hopen] with y hy
    have hpy : (((Θ, A, K, U), y) : St × ℝ) ∈ region q := hy
    refine Ito.partialSnd_eq_of_hasDerivAt
      ((contDiffAt_chartH q ν (n := 1) hpy).differentiableAt (by norm_num)) ?_
    have hg : HasDerivAt (fun y' : ℝ => Θ - Real.sqrt q * y') (-(Real.sqrt q * 1)) y :=
      ((hasDerivAt_id y).const_mul (Real.sqrt q)).const_sub Θ
    have hcy := (hasDerivAt_cot_half hy).comp y hg
    have h := (((hcy.const_mul A).add_const K).const_mul (ν / Real.sqrt q)).sub_const
      (ν ^ 2 / 2 * U)
    refine h.congr_deriv ?_
    field_simp
  -- the second partial in `b`
  have hss : Ito.partialSndSnd (chartH q ν) ((Θ, A, K, U), b) =
      ν * Real.sqrt q * A * Real.cos ((Θ - Real.sqrt q * b) / 2) /
        (2 * Real.sin ((Θ - Real.sqrt q * b) / 2) ^ 3) := by
    refine Ito.partialSndSnd_eq_of_hasDerivAt hH2 hsnd ?_
    have hg : HasDerivAt (fun y : ℝ => (Θ - Real.sqrt q * y) / 2) (-(Real.sqrt q * 1) / 2) b :=
      (((hasDerivAt_id b).const_mul (Real.sqrt q)).const_sub Θ).div_const 2
    have hsin := (Real.hasDerivAt_sin ((Θ - Real.sqrt q * b) / 2)).comp b hg
    have hden := (hsin.pow 2).const_mul 2
    have h := (hasDerivAt_const b (ν * A)).div hden (by
      show 2 * Real.sin ((Θ - Real.sqrt q * b) / 2) ^ 2 ≠ 0
      positivity)
    refine h.congr_deriv ?_
    norm_num
    field_simp
  -- assemble
  have hexp := Zhan.itoGen_comp_of_hasDerivAt (φ := Real.exp) (φ' := Real.exp)
    (d2 := Real.exp (chartH q ν ((Θ, A, K, U), b))) Real.contDiff_exp.contDiffAt hH2
    (Eventually.of_forall fun x => Real.hasDerivAt_exp x) (Real.hasDerivAt_exp _)
    (vΘ, vA, vK, vU)
  have e : chartΦ q ν = fun p => Real.exp (chartH q ν p) := rfl
  rw [e, hexp, Ito.itoGen, hfst, hss, hsnd.self_of_nhds]
  have hK2 : vK = -(q / 4) * A * Real.cos ((Θ - Real.sqrt q * b) / 2) /
        Real.sin ((Θ - Real.sqrt q * b) / 2) ^ 3 - vA * Real.cot ((Θ - Real.sqrt q * b) / 2) +
      A * vΘ / (2 * Real.sin ((Θ - Real.sqrt q * b) / 2) ^ 2) := by
    linear_combination hvK
  rw [hK2, hvU]
  generalize Real.exp (chartH q ν ((Θ, A, K, U), b)) = E
  generalize Real.sin ((Θ - Real.sqrt q * b) / 2) = s at hs ⊢
  generalize Real.sqrt q = r at hsq hsq2 ⊢
  subst hsq2
  field_simp
  ring

end IGBlueprint.Lib.ChartGen
