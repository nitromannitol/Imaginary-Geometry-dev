import IGBlueprint.Lib.N10_6WidthStop

/-!
# Node 10.6: the test function of the width bound

`P` and `M` are the outermost right and left coordinates, `G = P - M`, `a = P - W`, `c = W - M`
and `S` is the weighted sum of the distances of the other coordinates to `P` and `M`. The function
`G^λ - G^(λ-2) a c + G^(λ-1) S / 2 - K A G^λ / (A + G^λ)` has a nonpositive generator as long as
the width is below the lower scale or one of the two gaps is a small part of the width.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint IGBlueprint.Lib
open N2_6

namespace IGBlueprint.Lib.N10_6

variable {nL nR : ℕ}

/-- The data of the test function. -/
structure WD (nL nR : ℕ) where
  q : ℝ
  lam : ℝ
  K : ℝ
  A : ℝ
  iP : Fin nR
  jM : Fin nL
  ρL : Fin nL → ℝ
  ρR : Fin nR → ℝ

variable (S : WD nL nR)

def wG (z : Co nL nR × ℝ) : ℝ := z.1.2.2 S.iP - z.1.2.1 S.jM
def wa (z : Co nL nR × ℝ) : ℝ := z.1.2.2 S.iP - cW S.q z
def wc (z : Co nL nR × ℝ) : ℝ := cW S.q z - z.1.2.1 S.jM
def wS (z : Co nL nR × ℝ) : ℝ :=
  ∑ i, |S.ρR i| * (z.1.2.2 S.iP - z.1.2.2 i) + ∑ j, |S.ρL j| * (z.1.2.1 j - z.1.2.1 S.jM)

/-- The test function. -/
def wPhi (z : Co nL nR × ℝ) : ℝ :=
  wG S z ^ S.lam - wG S z ^ (S.lam - 2) * (wa S z * wc S z)
    + 1 / 2 * (wG S z ^ (S.lam - 1) * wS S z)
    - S.K * (S.A * wG S z ^ S.lam / (S.A + wG S z ^ S.lam))

/-- The gauge: nonpositive exactly when the width is at most `g₁` and either the width is at most
`g₀` or one of the gaps is at most `ε` times the width. -/
def wQ (ε g0 g1 : ℝ) (z : Co nL nR × ℝ) : ℝ :=
  max (wG S z - g1) (min (wG S z - g0) (min (wa S z - ε * wG S z) (wc S z - ε * wG S z)))

theorem wa_add_wc (z : Co nL nR × ℝ) : wa S z + wc S z = wG S z := by
  unfold wa wc wG
  ring

/-! ### Smoothness -/

theorem contDiff_cW {n : WithTop ℕ∞} (q : ℝ) :
    ContDiff ℝ n (cW q : Co nL nR × ℝ → ℝ) :=
  contDiff_fst.fst.add (contDiff_const.mul contDiff_snd)

theorem contDiff_wG {n : WithTop ℕ∞} : ContDiff ℝ n (wG S) :=
  (contDiff_VR S.iP).sub (contDiff_VL S.jM)

theorem contDiff_wa {n : WithTop ℕ∞} : ContDiff ℝ n (wa S) :=
  (contDiff_VR S.iP).sub (contDiff_cW S.q)

theorem contDiff_wc {n : WithTop ℕ∞} : ContDiff ℝ n (wc S) :=
  (contDiff_cW S.q).sub (contDiff_VL S.jM)

theorem contDiff_wS {n : WithTop ℕ∞} : ContDiff ℝ n (wS S) :=
  (ContDiff.sum fun i _ => contDiff_const.mul ((contDiff_VR S.iP).sub (contDiff_VR i))).add
    (ContDiff.sum fun j _ => contDiff_const.mul ((contDiff_VL j).sub (contDiff_VL S.jM)))

theorem contDiffAt_wPhi (hA : 0 < S.A) {z : Co nL nR × ℝ} (hz : 0 < wG S z)
    {n : WithTop ℕ∞} : ContDiffAt ℝ n (wPhi S) z := by
  have hp : ∀ e : ℝ, ContDiffAt ℝ n (fun w => wG S w ^ e) z := fun e =>
    (contDiff_wG S (n := n)).contDiffAt.rpow_const_of_ne (p := e) (x := z) hz.ne'
  have hne : S.A + wG S z ^ S.lam ≠ 0 := (add_pos hA (Real.rpow_pos_of_pos hz _)).ne'
  exact (((hp S.lam).sub ((hp (S.lam - 2)).mul
    ((contDiff_wa S).contDiffAt.mul (contDiff_wc S).contDiffAt))).add
    (contDiffAt_const.mul ((hp (S.lam - 1)).mul (contDiff_wS S).contDiffAt))).sub
    (contDiffAt_const.mul ((contDiffAt_const.mul (hp S.lam)).div
      (contDiffAt_const.add (hp S.lam)) hne))

theorem isOpen_wU : IsOpen {z : Co nL nR × ℝ | 0 < wG S z} :=
  isOpen_lt continuous_const (contDiff_wG S (n := 0)).continuous

theorem measurable_wPhi : Measurable (wPhi S) := by
  have hG := (contDiff_wG S (n := 0)).continuous.measurable
  have ha := (contDiff_wa S (n := 0)).continuous.measurable
  have hc := (contDiff_wc S (n := 0)).continuous.measurable
  have hS := (contDiff_wS S (n := 0)).continuous.measurable
  exact (((hG.pow_const _).sub ((hG.pow_const _).mul (ha.mul hc))).add
    (((hG.pow_const _).mul hS).const_mul _)).sub
    ((((hG.pow_const _).const_mul _).div ((hG.pow_const _).const_add _)).const_mul _)

theorem continuous_wQ (ε g0 g1 : ℝ) : Continuous (wQ S ε g0 g1) := by
  have hG := (contDiff_wG S (n := 0)).continuous
  have ha := (contDiff_wa S (n := 0)).continuous
  have hc := (contDiff_wc S (n := 0)).continuous
  exact (hG.sub continuous_const).max ((hG.sub continuous_const).min
    ((ha.sub (continuous_const.mul hG)).min (hc.sub (continuous_const.mul hG))))

/-! ### Derivatives -/

theorem hasDerivAt_lin (c b x : ℝ) : HasDerivAt (fun t : ℝ => c + t * b) b x := by
  simpa using ((hasDerivAt_id x).mul_const b).const_add c

/-- **The derivative along the coordinates.** -/
theorem partialFst_wPhi (hA : 0 < S.A) {z : Co nL nR × ℝ} (hz : 0 < wG S z) (v : Co nL nR)
    {bG ba bc bS : ℝ} (hbG : bG = v.2.2 S.iP - v.2.1 S.jM) (hba : ba = v.2.2 S.iP - v.1)
    (hbc : bc = v.1 - v.2.1 S.jM)
    (hbS : bS = ∑ i, |S.ρR i| * (v.2.2 S.iP - v.2.2 i) +
      ∑ j, |S.ρL j| * (v.2.1 j - v.2.1 S.jM)) :
    InteractingSLE.Ito.partialFst (wPhi S) z v =
      bG * (S.lam * wG S z ^ (S.lam - 1))
        - (bG * ((S.lam - 2) * wG S z ^ (S.lam - 2 - 1)) * (wa S z * wc S z)
          + wG S z ^ (S.lam - 2) * (ba * wc S z + wa S z * bc))
        + 1 / 2 * (bG * ((S.lam - 1) * wG S z ^ (S.lam - 1 - 1)) * wS S z
          + wG S z ^ (S.lam - 1) * bS)
        - S.K * (S.A ^ 2 / (S.A + wG S z ^ S.lam) ^ 2 * (bG * (S.lam * wG S z ^ (S.lam - 1)))) := by
  refine InteractingSLE.Ito.partialFst_eq_of_hasDerivAt
    ((contDiffAt_wPhi S hA hz (n := 1)).differentiableAt one_ne_zero) ?_
  have e1 : ∀ t : ℝ, wG S (z.1 + t • v, z.2) = wG S z + t * bG := fun t => by
    simp only [wG, hbG, Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have e2 : ∀ t : ℝ, wa S (z.1 + t • v, z.2) = wa S z + t * ba := fun t => by
    simp only [wa, cW, hba, Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have e3 : ∀ t : ℝ, wc S (z.1 + t • v, z.2) = wc S z + t * bc := fun t => by
    simp only [wc, cW, hbc, Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have e4 : ∀ t : ℝ, wS S (z.1 + t • v, z.2) = wS S z + t * bS := fun t => by
    simp only [wS, hbS, Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
    rw [add_add_add_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> ring
  have h1 := N10_5.hasDerivAt_rpowLin (c := wG S z) (b := bG) (e := S.lam) hz
  have h2 := N10_5.hasDerivAt_rpowLin (c := wG S z) (b := bG) (e := S.lam - 2) hz
  have h3 := N10_5.hasDerivAt_rpowLin (c := wG S z) (b := bG) (e := S.lam - 1) hz
  have hne : S.A + (wG S z + 0 * bG) ^ S.lam ≠ 0 := by
    rw [zero_mul, add_zero]
    exact (add_pos hA (Real.rpow_pos_of_pos hz _)).ne'
  have hsum := ((h1.sub (h2.mul ((hasDerivAt_lin (wa S z) ba 0).mul
    (hasDerivAt_lin (wc S z) bc 0)))).add
    ((h3.mul (hasDerivAt_lin (wS S z) bS 0)).const_mul (1 / 2))).sub
    (((h1.const_mul S.A).div (h1.const_add S.A) hne).const_mul S.K)
  refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv ?_
  · simp only [wPhi, e1, e2, e3, e4, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply]
  · simp only [Pi.mul_apply, zero_mul, add_zero]
    ring

theorem hasDerivAt_cW_vert (z : Co nL nR × ℝ) :
    HasDerivAt (fun y : ℝ => cW S.q ((z.1, y) : Co nL nR × ℝ)) (Real.sqrt S.q) z.2 := by
  have h := ((hasDerivAt_id z.2).const_mul (Real.sqrt S.q)).const_add z.1.1
  simpa [cW] using h

theorem hasDerivAt_wa_vert (z : Co nL nR × ℝ) :
    HasDerivAt (fun y : ℝ => wa S (z.1, y)) (-Real.sqrt S.q) z.2 :=
  (hasDerivAt_cW_vert S z).const_sub (z.1.2.2 S.iP)

theorem hasDerivAt_wc_vert (z : Co nL nR × ℝ) :
    HasDerivAt (fun y : ℝ => wc S (z.1, y)) (Real.sqrt S.q) z.2 :=
  (hasDerivAt_cW_vert S z).sub_const (z.1.2.1 S.jM)

/-- The vertical derivative. -/
theorem hasDerivAt_wPhi_vert (z : Co nL nR × ℝ) :
    HasDerivAt (fun y : ℝ => wPhi S (z.1, y))
      (-(wG S z ^ (S.lam - 2) * (Real.sqrt S.q * (wa S z - wc S z)))) z.2 := by
  have h := ((((hasDerivAt_wa_vert S z).mul (hasDerivAt_wc_vert S z)).const_mul
    (wG S z ^ (S.lam - 2))).const_sub (wG S z ^ S.lam)).add_const
    (1 / 2 * (wG S z ^ (S.lam - 1) * wS S z)
      - S.K * (S.A * wG S z ^ S.lam / (S.A + wG S z ^ S.lam)))
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).congr_deriv ?_
  · have e1 : wG S (z.1, y) = wG S z := rfl
    have e2 : wS S (z.1, y) = wS S z := rfl
    simp only [wPhi, e1, e2, Pi.mul_apply]
    ring
  · have e : ((z.1, z.2) : Co nL nR × ℝ) = z := rfl
    simp only [e]
    ring

theorem partialSnd_wPhi (hA : 0 < S.A) {z : Co nL nR × ℝ} (hz : 0 < wG S z) :
    InteractingSLE.Ito.partialSnd (wPhi S) z =
      -(wG S z ^ (S.lam - 2) * (Real.sqrt S.q * (wa S z - wc S z))) :=
  InteractingSLE.Ito.partialSnd_eq_of_hasDerivAt
    ((contDiffAt_wPhi S hA hz (n := 1)).differentiableAt one_ne_zero) (hasDerivAt_wPhi_vert S z)

/-- **The second vertical derivative.** -/
theorem partialSndSnd_wPhi (hq : 0 ≤ S.q) (hA : 0 < S.A) {z : Co nL nR × ℝ} (hz : 0 < wG S z) :
    InteractingSLE.Ito.partialSndSnd (wPhi S) z = 2 * (S.q * wG S z ^ (S.lam - 2)) := by
  refine InteractingSLE.Ito.partialSndSnd_eq_of_hasDerivAt (contDiffAt_wPhi S hA hz)
    (g := fun y => -(wG S z ^ (S.lam - 2) *
      (Real.sqrt S.q * (wa S (z.1, y) - wc S (z.1, y))))) ?_ ?_
  · exact Eventually.of_forall fun y => partialSnd_wPhi S hA (z := (z.1, y)) hz
  · have h := ((((hasDerivAt_wa_vert S z).sub (hasDerivAt_wc_vert S z)).const_mul
      (Real.sqrt S.q)).const_mul (wG S z ^ (S.lam - 2))).neg
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).congr_deriv ?_
    · simp only [Pi.sub_apply, Pi.neg_apply]
    · have hsq : Real.sqrt S.q * Real.sqrt S.q = S.q := Real.mul_self_sqrt hq
      linear_combination (2 * wG S z ^ (S.lam - 2)) * hsq

/-! ### The real inequalities -/

/-- The generator of the test function in the reduced variables. -/
theorem gen_alg {a c q l K R D E Sg X rl rr : ℝ} (ha : 0 < a) (hc : 0 < c) (hX : 0 < X)
    (hl1 : l ≤ 1) (hS : 0 ≤ Sg) (hD : |D - (rl / c - rr / a)| ≤ E) :
    (2 / a + 2 / c) * (l * (X / (a + c)))
        - ((2 / a + 2 / c) * ((l - 2) * (X / (a + c) / (a + c) / (a + c))) * (a * c)
          + X / (a + c) / (a + c) * ((2 / a - D) * c + a * (D + 2 / c)))
        + 1 / 2 * ((2 / a + 2 / c) * ((l - 1) * (X / (a + c) / (a + c))) * Sg
          + X / (a + c) * (-2 * E))
        - K * (R * ((2 / a + 2 / c) * (l * (X / (a + c)))))
        + 1 / 2 * (2 * (q * (X / (a + c) / (a + c)))) ≤
      X / (a + c) / (a + c) * ((2 * l + 4 + q + rr + rl) - (2 + rl - 2 * l) * (a / c)
        - (2 + rr - 2 * l) * (c / a) - 2 * K * l * ((a + c) ^ 2 / (a * c)) * R) := by
  have hG : 0 < a + c := add_pos ha hc
  have hH : 0 < X / (a + c) / (a + c) := div_pos (div_pos hX hG) hG
  have key : (2 / a + 2 / c) * (l * (X / (a + c)))
        - ((2 / a + 2 / c) * ((l - 2) * (X / (a + c) / (a + c) / (a + c))) * (a * c)
          + X / (a + c) / (a + c) * ((2 / a - D) * c + a * (D + 2 / c)))
        + 1 / 2 * ((2 / a + 2 / c) * ((l - 1) * (X / (a + c) / (a + c))) * Sg
          + X / (a + c) * (-2 * E))
        - K * (R * ((2 / a + 2 / c) * (l * (X / (a + c)))))
        + 1 / 2 * (2 * (q * (X / (a + c) / (a + c)))) =
      X / (a + c) / (a + c) * (2 * l * (a / c + 2 + c / a) - 2 * (l - 2)
        - (2 * (c / a) + 2 * (a / c) + D * (a - c)) + (l - 1) * ((a + c) / (a * c)) * Sg
        - (a + c) * E + q - 2 * K * l * ((a + c) ^ 2 / (a * c)) * R) := by
    field_simp
    ring
  rw [key]
  refine mul_le_mul_of_nonneg_left ?_ hH.le
  have h1 : (l - 1) * ((a + c) / (a * c)) * Sg ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith)
      (div_pos hG (mul_pos ha hc)).le) hS
  have h2 : (rl / c - rr / a) * (a - c) = rl * (a / c) - rl - rr + rr * (c / a) := by
    field_simp
    ring
  have h3 : -((D - (rl / c - rr / a)) * (a - c)) ≤ (a + c) * E := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul, mul_comm]
    refine mul_le_mul ?_ hD (abs_nonneg _) hG.le
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have h4 : D * (a - c) = (D - (rl / c - rr / a)) * (a - c) +
      (rl * (a / c) - rl - rr + rr * (c / a)) := by
    rw [← h2]
    ring
  rw [h4]
  linarith

theorem four_le_ratio {a c : ℝ} (ha : 0 < a) (hc : 0 < c) : 4 ≤ (a + c) ^ 2 / (a * c) := by
  rw [le_div_iff₀ (mul_pos ha hc)]
  nlinarith [sq_nonneg (a - c)]

/-- The bracket is nonpositive while the width is below the lower scale. -/
theorem bracket_low {a c l K R C0 ml mr : ℝ} (ha : 0 < a) (hc : 0 < c) (hml : 0 ≤ ml)
    (hmr : 0 ≤ mr) (hC0 : 0 ≤ C0) (hK : 2 * K * l = C0) (hR : 1 / 4 ≤ R) :
    C0 - ml * (a / c) - mr * (c / a) - 2 * K * l * ((a + c) ^ 2 / (a * c)) * R ≤ 0 := by
  have h1 : 0 ≤ ml * (a / c) := mul_nonneg hml (div_pos ha hc).le
  have h2 : 0 ≤ mr * (c / a) := mul_nonneg hmr (div_pos hc ha).le
  have h3 : 1 ≤ (a + c) ^ 2 / (a * c) * R := by
    have h4 := four_le_ratio ha hc
    nlinarith
  rw [hK, mul_assoc]
  nlinarith

/-- A small gap gives a large ratio. -/
theorem ratio_large {a c ε m C0 : ℝ} (ha : 0 < a) (hε : 0 < ε) (hm : 0 ≤ m)
    (hεm : C0 * ε ≤ m * (1 - ε)) (h : a ≤ ε * (a + c)) : C0 ≤ m * (c / a) := by
  rw [← mul_div_assoc, le_div_iff₀ ha]
  have h1 : C0 * ε * a ≤ m * (1 - ε) * a := mul_le_mul_of_nonneg_right hεm ha.le
  have h2 : m * ((1 - ε) * a) ≤ m * (ε * c) := mul_le_mul_of_nonneg_left (by linarith) hm
  have h3 : ε * (C0 * a) ≤ ε * (m * c) := by nlinarith
  exact le_of_mul_le_mul_left h3 hε

/-- The bracket is nonpositive while one gap is small. -/
theorem bracket_gap {a c l K R C0 ml mr m ε : ℝ} (ha : 0 < a) (hc : 0 < c) (hm : 0 ≤ m)
    (hml : m ≤ ml) (hmr : m ≤ mr) (hC0 : 0 ≤ C0) (hK : 2 * K * l = C0) (hR : 0 ≤ R) (hε : 0 < ε)
    (hεm : C0 * ε ≤ m * (1 - ε)) (h : a ≤ ε * (a + c) ∨ c ≤ ε * (a + c)) :
    C0 - ml * (a / c) - mr * (c / a) - 2 * K * l * ((a + c) ^ 2 / (a * c)) * R ≤ 0 := by
  have h1 : 0 ≤ 2 * K * l * ((a + c) ^ 2 / (a * c)) * R := by
    rw [hK]
    exact mul_nonneg (mul_nonneg hC0 (by positivity)) hR
  have hx : 0 < a / c := div_pos ha hc
  have hy : 0 < c / a := div_pos hc ha
  have h2 : m * (a / c) ≤ ml * (a / c) := mul_le_mul_of_nonneg_right hml hx.le
  have h3 : m * (c / a) ≤ mr * (c / a) := mul_le_mul_of_nonneg_right hmr hy.le
  have h4 : 0 ≤ m * (a / c) := mul_nonneg hm hx.le
  have h5 : 0 ≤ m * (c / a) := mul_nonneg hm hy.le
  rcases h with h | h
  · have := ratio_large (c := c) ha hε hm hεm h
    linarith
  · have := ratio_large (c := a) hc hε hm hεm (by rwa [add_comm c a])
    linarith

/-! ### The weighted sums -/

/-- The two bounds on the weighted sum: it is nonnegative for ordered coordinates. -/
theorem wS_nonneg (hiP : ∀ i, i ≤ S.iP) (hjM : ∀ j, j ≤ S.jM) {z : Co nL nR × ℝ}
    (hL : Antitone z.1.2.1) (hR : Monotone z.1.2.2) : 0 ≤ wS S z :=
  add_nonneg
    (Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (sub_nonneg.2 (hR (hiP i))))
    (Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (sub_nonneg.2 (hL (hjM j))))

/-- The drift of the driver differs from the one with all weights at the outermost coordinates by
at most half of the decrease of the weighted sum. -/
theorem drift_err (hiP : ∀ i, i ≤ S.iP) (hjM : ∀ j, j ≤ S.jM) {z : Co nL nR × ℝ}
    (hz : StrictOrd S.q z) :
    |(cdens S.q S.ρL S.ρR z).1 - ((∑ j, S.ρL j) / wc S z - (∑ i, S.ρR i) / wa S z)| ≤
      -(∑ i, |S.ρR i| * ((cdens S.q S.ρL S.ρR z).2.2 S.iP - (cdens S.q S.ρL S.ρR z).2.2 i) +
        ∑ j, |S.ρL j| * ((cdens S.q S.ρL S.ρR z).2.1 j - (cdens S.q S.ρL S.ρR z).2.1 S.jM)) /
        2 := by
  obtain ⟨hl, hr, hL, hR⟩ := hz
  have ha : 0 < wa S z := sub_pos.2 (hr S.iP)
  have hc : 0 < wc S z := sub_pos.2 (hl S.jM)
  have e1 : (cdens S.q S.ρL S.ρR z).1 - ((∑ j, S.ρL j) / wc S z - (∑ i, S.ρR i) / wa S z) =
      ∑ j, S.ρL j * (1 / (cW S.q z - z.1.2.1 j) - 1 / wc S z) +
        ∑ i, S.ρR i * (1 / wa S z - 1 / (z.1.2.2 i - cW S.q z)) := by
    simp only [cdens, mul_sub, Finset.sum_sub_distrib, Finset.sum_div, mul_one_div]
    have : ∑ i, S.ρR i / (cW S.q z - z.1.2.2 i) = -∑ i, S.ρR i / (z.1.2.2 i - cW S.q z) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← div_neg, neg_sub]
    rw [this]
    ring
  have e2 : -(∑ i, |S.ρR i| * ((cdens S.q S.ρL S.ρR z).2.2 S.iP - (cdens S.q S.ρL S.ρR z).2.2 i) +
        ∑ j, |S.ρL j| * ((cdens S.q S.ρL S.ρR z).2.1 j - (cdens S.q S.ρL S.ρR z).2.1 S.jM)) / 2 =
      ∑ j, |S.ρL j| * (1 / (cW S.q z - z.1.2.1 j) - 1 / wc S z) +
        ∑ i, |S.ρR i| * (1 / (z.1.2.2 i - cW S.q z) - 1 / wa S z) := by
    have h1 : ∀ i, |S.ρR i| * ((cdens S.q S.ρL S.ρR z).2.2 S.iP - (cdens S.q S.ρL S.ρR z).2.2 i) =
        -2 * (|S.ρR i| * (1 / (z.1.2.2 i - cW S.q z) - 1 / wa S z)) := fun i => by
      simp only [cdens, wa]
      ring
    have h2 : ∀ j, |S.ρL j| * ((cdens S.q S.ρL S.ρR z).2.1 j - (cdens S.q S.ρL S.ρR z).2.1 S.jM) =
        -2 * (|S.ρL j| * (1 / (cW S.q z - z.1.2.1 j) - 1 / wc S z)) := fun j => by
      simp only [cdens, wc]
      rw [← neg_sub (cW S.q z) (z.1.2.1 j), ← neg_sub (cW S.q z) (z.1.2.1 S.jM), div_neg, div_neg]
      ring
    simp only [h1, h2, ← Finset.mul_sum]
    ring
  rw [e1, e2]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left (abs_of_nonneg (sub_nonneg.2 ?_)).le (abs_nonneg _)
    exact one_div_le_one_div_of_le (sub_pos.2 (hl j)) (sub_le_sub_left (hL (hjM j)) _)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_sub_comm]
    refine mul_le_mul_of_nonneg_left (abs_of_nonneg (sub_nonneg.2 ?_)).le (abs_nonneg _)
    exact one_div_le_one_div_of_le (sub_pos.2 (hr i)) (sub_le_sub_right (hR (hiP i)) _)

/-! ### The generator inequality -/

/-- **The generator of the test function is nonpositive** at every strictly ordered point where
the gauge is nonpositive. -/
theorem itoGen_wPhi_le {ε m C0 g0 g1 : ℝ} (hq : 0 ≤ S.q) (hl : 0 < S.lam) (hl1 : S.lam ≤ 1)
    (hε : 0 < ε) (hg0 : 0 < g0) (hA : S.A = g0 ^ S.lam) (hiP : ∀ i, i ≤ S.iP)
    (hjM : ∀ j, j ≤ S.jM) (hC : C0 = 2 * S.lam + 4 + S.q + ∑ i, S.ρR i + ∑ j, S.ρL j)
    (hC0 : 0 ≤ C0) (hK : 2 * S.K * S.lam = C0) (hm : 0 ≤ m)
    (hml : m ≤ 2 + ∑ j, S.ρL j - 2 * S.lam) (hmr : m ≤ 2 + ∑ i, S.ρR i - 2 * S.lam)
    (hεm : C0 * ε ≤ m * (1 - ε)) {z : Co nL nR × ℝ} (hz : 0 < wG S z) (ho : StrictOrd S.q z)
    (hQ : wQ S ε g0 g1 z ≤ 0) :
    InteractingSLE.Ito.itoGen (wPhi S) z (cdens S.q S.ρL S.ρR z) ≤ 0 := by
  have hAp : 0 < S.A := hA ▸ Real.rpow_pos_of_pos hg0 _
  have ha : 0 < wa S z := sub_pos.2 (ho.2.1 S.iP)
  have hc : 0 < wc S z := sub_pos.2 (ho.1 S.jM)
  have hXp : 0 < wG S z ^ S.lam := Real.rpow_pos_of_pos hz _
  have hSn := wS_nonneg S hiP hjM ho.2.2.1 ho.2.2.2
  have hD := drift_err S hiP hjM ho
  set v := cdens S.q S.ρL S.ρR z with hv
  set bS := ∑ i, |S.ρR i| * (v.2.2 S.iP - v.2.2 i) + ∑ j, |S.ρL j| * (v.2.1 j - v.2.1 S.jM)
    with hbS
  have hvP : v.2.2 S.iP = 2 / wa S z := rfl
  have hvM : v.2.1 S.jM = -(2 / wc S z) := by
    show 2 / (z.1.2.1 S.jM - cW S.q z) = _
    rw [← neg_sub (cW S.q z), div_neg]
    rfl
  have h1 := partialFst_wPhi S hAp hz v (bG := 2 / wa S z + 2 / wc S z) (ba := 2 / wa S z - v.1)
    (bc := v.1 + 2 / wc S z) (bS := bS) (by rw [hvP, hvM]; ring) (by rw [hvP])
    (by rw [hvM]; ring) hbS
  have hbE : bS = -2 * (-bS / 2) := by ring
  have p1 : wG S z ^ (S.lam - 1) = wG S z ^ S.lam / wG S z := N10_5.rpow_sub_one_div hz
  have p2 : wG S z ^ (S.lam - 1 - 1) = wG S z ^ S.lam / wG S z / wG S z := by
    rw [N10_5.rpow_sub_one_div hz, p1]
  have p2' : wG S z ^ (S.lam - 2) = wG S z ^ S.lam / wG S z / wG S z := by
    rw [← p2]; congr 1; ring
  have p3 : wG S z ^ (S.lam - 2 - 1) = wG S z ^ S.lam / wG S z / wG S z / wG S z := by
    rw [N10_5.rpow_sub_one_div hz, p2']
  have hgen : InteractingSLE.Ito.itoGen (wPhi S) z v ≤
      wG S z ^ S.lam / wG S z / wG S z * (C0 - (2 + ∑ j, S.ρL j - 2 * S.lam) * (wa S z / wc S z)
        - (2 + ∑ i, S.ρR i - 2 * S.lam) * (wc S z / wa S z)
        - 2 * S.K * S.lam * ((wa S z + wc S z) ^ 2 / (wa S z * wc S z)) *
          (S.A ^ 2 / (S.A + wG S z ^ S.lam) ^ 2)) := by
    have h := gen_alg (q := S.q) (l := S.lam) (K := S.K)
      (R := S.A ^ 2 / (S.A + wG S z ^ S.lam) ^ 2) (D := v.1) (E := -bS / 2) (Sg := wS S z)
      (X := wG S z ^ S.lam) (rl := ∑ j, S.ρL j) (rr := ∑ i, S.ρR i) ha hc hXp hl1 hSn hD
    unfold InteractingSLE.Ito.itoGen
    rw [h1, partialSndSnd_wPhi S hq hAp hz, p3, p2, p2', p1, hC]
    rw [wa_add_wc] at h ⊢
    rw [← hbE] at h
    exact h
  refine hgen.trans (mul_nonpos_of_nonneg_of_nonpos (div_pos (div_pos hXp hz) hz).le ?_)
  have hR0 : 0 ≤ S.A ^ 2 / (S.A + wG S z ^ S.lam) ^ 2 := by positivity
  obtain ⟨-, hmin⟩ := max_le_iff.1 hQ
  rcases min_le_iff.1 hmin with h | h
  · refine bracket_low ha hc (hm.trans hml) (hm.trans hmr) hC0 hK ?_
    have hle : wG S z ^ S.lam ≤ S.A := by
      rw [hA]
      exact Real.rpow_le_rpow hz.le (by linarith) hl.le
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  · refine bracket_gap ha hc hm hml hmr hC0 hK hR0 hε hεm ?_
    rw [wa_add_wc]
    rcases min_le_iff.1 h with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)

/-! ### The lower and the upper bound -/

/-- **The lower bound**: for ordered coordinates the test function is at least three quarters of
the power of the width, up to a constant. -/
theorem wPhi_low (hK : 0 ≤ S.K) (hA : 0 < S.A) (hiP : ∀ i, i ≤ S.iP) (hjM : ∀ j, j ≤ S.jM)
    {z : Co nL nR × ℝ} (hz : 0 < wG S z) (ho : Ord S.q z) :
    3 / 4 * wG S z ^ S.lam ≤ wPhi S z + S.K * S.A := by
  have hXp : 0 < wG S z ^ S.lam := Real.rpow_pos_of_pos hz _
  have hSn := wS_nonneg S hiP hjM ho.2.2.1 ho.2.2.2
  have h1 : wG S z ^ (S.lam - 2) * (wa S z * wc S z) ≤ 1 / 4 * wG S z ^ S.lam := by
    have e : wG S z ^ S.lam = wG S z ^ (S.lam - 2) * wG S z ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hz]
      congr 1
      push_cast
      ring
    have hp : 0 < wG S z ^ (S.lam - 2) := Real.rpow_pos_of_pos hz _
    have h2 : wa S z * wc S z ≤ 1 / 4 * wG S z ^ 2 := by
      rw [← wa_add_wc]
      nlinarith [sq_nonneg (wa S z - wc S z)]
    calc wG S z ^ (S.lam - 2) * (wa S z * wc S z)
        ≤ wG S z ^ (S.lam - 2) * (1 / 4 * wG S z ^ 2) := mul_le_mul_of_nonneg_left h2 hp.le
      _ = 1 / 4 * wG S z ^ S.lam := by rw [e]; ring
  have h3 : 0 ≤ wG S z ^ (S.lam - 1) * wS S z := mul_nonneg (Real.rpow_pos_of_pos hz _).le hSn
  have h4 : S.A * wG S z ^ S.lam / (S.A + wG S z ^ S.lam) ≤ S.A := by
    rw [div_le_iff₀ (add_pos hA hXp)]
    nlinarith
  have h5 := mul_le_mul_of_nonneg_left h4 hK
  unfold wPhi
  linarith

/-- **The upper bound at the start.** -/
theorem wPhi_start (hK : 0 ≤ S.K) (hA : 0 < S.A) {z : Co nL nR × ℝ} {b N : ℝ} (hb : 0 < b)
    (hG : wG S z = 2 * b) (ha : 0 ≤ wa S z) (hc : 0 ≤ wc S z) (hS : wS S z ≤ b * N) :
    wPhi S z ≤ (2 * b) ^ S.lam * (1 + N / 4) := by
  have h2b : 0 < 2 * b := by linarith
  have hXp : 0 < (2 * b) ^ S.lam := Real.rpow_pos_of_pos h2b _
  have h1 : 0 ≤ (2 * b) ^ (S.lam - 2) * (wa S z * wc S z) :=
    mul_nonneg (Real.rpow_pos_of_pos h2b _).le (mul_nonneg ha hc)
  have h2 : (2 * b) ^ (S.lam - 1) * wS S z ≤ (2 * b) ^ S.lam * (N / 2) := by
    refine (mul_le_mul_of_nonneg_left hS (Real.rpow_pos_of_pos h2b _).le).trans (le_of_eq ?_)
    rw [N10_5.rpow_sub_one_div h2b]
    field_simp
  have h3 : 0 ≤ S.K * (S.A * (2 * b) ^ S.lam / (S.A + (2 * b) ^ S.lam)) := by positivity
  unfold wPhi
  rw [hG]
  linarith

/-! ### The test function is admissible -/

/-- **The test function satisfies the assumptions of the stopping theorem.** -/
theorem test_width {ε m C0 g0 g1 : ℝ} (hq : 0 ≤ S.q) (hl : 0 < S.lam) (hl1 : S.lam ≤ 1)
    (hε : 0 < ε) (hg0 : 0 < g0) (hA : S.A = g0 ^ S.lam) (hiP : ∀ i, i ≤ S.iP)
    (hjM : ∀ j, j ≤ S.jM) (hC : C0 = 2 * S.lam + 4 + S.q + ∑ i, S.ρR i + ∑ j, S.ρL j)
    (hC0 : 0 ≤ C0) (hK : 2 * S.K * S.lam = C0) (hm : 0 ≤ m)
    (hml : m ≤ 2 + ∑ j, S.ρL j - 2 * S.lam) (hmr : m ≤ 2 + ∑ i, S.ρR i - 2 * S.lam)
    (hεm : C0 * ε ≤ m * (1 - ε)) :
    Test S.q S.ρL S.ρR {z | 0 < wG S z} (wQ S ε g0 g1) (wPhi S) 0 (S.K * S.A) := by
  have hAp : 0 < S.A := hA ▸ Real.rpow_pos_of_pos hg0 _
  have hKn : 0 ≤ S.K := by
    by_contra h
    push Not at h
    nlinarith
  exact {
    isOpen := isOpen_wU S
    compl := ⟨0, by simp [wG]⟩
    contQ := (continuous_wQ S ε g0 g1).continuousOn
    smooth := fun z hz => (contDiffAt_wPhi S hAp hz).contDiffWithinAt
    meas := measurable_wPhi S
    gen := fun z hz ho hQ => itoGen_wPhi_le S hq hl hl1 hε hg0 hA hiP hjM hC hC0 hK hm hml hmr hεm
      hz ho hQ
    low := fun z hz ho => (by
      have h : 0 < wG S z ^ S.lam := Real.rpow_pos_of_pos hz _
      linarith : (0 : ℝ) ≤ 3 / 4 * wG S z ^ S.lam).trans
        (wPhi_low S hKn hAp hiP hjM hz ho) }

end IGBlueprint.Lib.N10_6
