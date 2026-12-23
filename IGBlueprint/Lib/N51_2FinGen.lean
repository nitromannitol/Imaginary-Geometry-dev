import IGBlueprint.Lib.N51_2FinObs

/-!
# Node 51.2: the observable is a supermartingale for every `κ < 8`

The generator of `wphi` (see `N51_2FinObs`) at the density of the coordinates, times
`(R - W)(P₁ - W)/2`, is `exp(a(ℓ - log H))` times `wgen`; and `wgen ≤ 0` when the left weights sum
to at most `B`, the right ones to at least `0`, `b = B/2`, `(1 + α) κ/4 < 2` and `a` is small.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N51_2Fin

open IGBlueprint.Lib.N10_1 IGBlueprint.Lib.N2_6

/-- The rate of `D = H/(P₁ - L)` in the clock of node 10.1. -/
theorem rate_D {W R L P₁ : ℝ} (hU : 0 < R - W) (hH : 0 < P₁ - R) (hV : 0 < W - L) :
    ((2 / (P₁ - W) - 2 / (R - W)) * (P₁ - L) - (P₁ - R) * (2 / (P₁ - W) - 2 / (L - W))) /
        (P₁ - L) ^ 2 * ((R - W) * (P₁ - W) / 2) =
      -((P₁ - R) / (P₁ - L) * (1 + (R - W) / (W - L))) := by
  have h1 : R - W ≠ 0 := hU.ne'
  have h2 : P₁ - R ≠ 0 := hH.ne'
  have h3 : W - L ≠ 0 := hV.ne'
  have h3' : L - W ≠ 0 := by intro h; apply h3; linarith
  have h4 : P₁ - W ≠ 0 := by linarith
  have h5 : P₁ - L ≠ 0 := by linarith
  field_simp
  ring

/-- The normalized generator. -/
def wgen (a α b ib Y D ζ p q : ℝ) : ℝ :=
  a * Y * (1 / 4 + Y ^ α + b * D ^ α) +
    α * Y ^ (α - 1) * (Y * ((2 * ib - 1) * (1 - Y) - (2 + q) / 2 + p * ζ / 2)) +
    b * (α * D ^ (α - 1) * -(D * (1 + ζ))) +
    1 / 2 * α * (α - 1) * Y ^ (α - 2) * (2 * Y ^ 2 * (1 - Y) * ib)

/-- **The bound.** -/
theorem wgen_le {a α b ib Y D ζ p q B : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (ha : 0 ≤ a)
    (hib : 1 ≤ ib) (hB : 0 ≤ B) (hb : b = B / 2) (hY : 0 < Y) (hY1 : Y ≤ 1) (hD : 0 < D)
    (hD1 : D ≤ 1) (hζ : 0 ≤ ζ) (hDY : ζ / (1 + ζ) * Y ≤ D) (hp : p ≤ B) (hq : 0 ≤ q)
    (hac : a * (5 / 4 + B / 2) ≤ α * (2 - (1 + α) * ib)) :
    wgen a α b ib Y D ζ p q ≤ 0 := by
  have hYα : 0 < Y ^ α := Real.rpow_pos_of_pos hY α
  have hDα : 0 < D ^ α := Real.rpow_pos_of_pos hD α
  have e1 : Y ^ (α - 1) * Y = Y ^ α := by
    rw [Real.rpow_sub_one hY.ne', div_mul_cancel₀ _ hY.ne']
  have e2 : Y ^ (α - 2) * Y ^ 2 = Y ^ α := by
    rw [show α - 2 = α - (2 : ℕ) by norm_num, Real.rpow_sub_natCast hY.ne',
      div_mul_cancel₀ _ (pow_ne_zero 2 hY.ne')]
  have e3 : D ^ (α - 1) * D = D ^ α := by
    rw [Real.rpow_sub_one hD.ne', div_mul_cancel₀ _ hD.ne']
  have hform : wgen a α b ib Y D ζ p q =
      a * (Y * (1 / 4 + Y ^ α + b * D ^ α)) +
        α * Y ^ α * ((2 * ib - 1) * (1 - Y) - (2 + q) / 2 - (1 - α) * (1 - Y) * ib) +
        (α * Y ^ α * (p * ζ / 2) - b * α * (D ^ α * (1 + ζ))) := by
    unfold wgen
    linear_combination (α * ((2 * ib - 1) * (1 - Y) - (2 + q) / 2 + p * ζ / 2)) * e1 +
      (α * (α - 1) * (1 - Y) * ib) * e2 - (b * α * (1 + ζ)) * e3
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  -- the reading of `Q`
  have hYY : Y ≤ Y ^ α := by
    have := Real.rpow_le_rpow_of_exponent_ge hY hY1 hα1
    rwa [Real.rpow_one] at this
  have hYα1 : Y ^ α ≤ 1 := Real.rpow_le_one hY.le hY1 hα0.le
  have hDα1 : D ^ α ≤ 1 := Real.rpow_le_one hD.le hD1 hα0.le
  have t1 : a * (Y * (1 / 4 + Y ^ α + b * D ^ α)) ≤ a * (5 / 4 + B / 2) * Y ^ α := by
    have h1 : 1 / 4 + Y ^ α + b * D ^ α ≤ 5 / 4 + B / 2 := by
      have := mul_le_mul_of_nonneg_left hDα1 hb0
      rw [hb] at this ⊢
      linarith
    have h2 : Y * (1 / 4 + Y ^ α + b * D ^ α) ≤ Y ^ α * (5 / 4 + B / 2) :=
      mul_le_mul hYY h1 (by positivity) hYα.le
    calc a * (Y * (1 / 4 + Y ^ α + b * D ^ α)) ≤ a * (Y ^ α * (5 / 4 + B / 2)) :=
          mul_le_mul_of_nonneg_left h2 ha
      _ = _ := by ring
  -- the drift of `Y ^ α`
  have t2 : (2 * ib - 1) * (1 - Y) - (2 + q) / 2 - (1 - α) * (1 - Y) * ib ≤
      -(2 - (1 + α) * ib) := by
    have h : 0 ≤ (1 + α) * ib - 1 := by nlinarith
    nlinarith [mul_nonneg h hY.le]
  -- the left weights
  have t3 : α * Y ^ α * (p * ζ / 2) - b * α * (D ^ α * (1 + ζ)) ≤ 0 := by
    have hr0 : 0 ≤ ζ / (1 + ζ) := by positivity
    have hr1 : ζ / (1 + ζ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h1 : ζ / (1 + ζ) * Y ^ α ≤ D ^ α := by
      calc ζ / (1 + ζ) * Y ^ α ≤ (ζ / (1 + ζ)) ^ α * Y ^ α := by
            refine mul_le_mul_of_nonneg_right ?_ hYα.le
            rcases hr0.eq_or_lt with h | h
            · rw [← h]
              exact Real.rpow_nonneg le_rfl _
            · have := Real.rpow_le_rpow_of_exponent_ge h hr1 hα1
              rwa [Real.rpow_one] at this
        _ = (ζ / (1 + ζ) * Y) ^ α := (Real.mul_rpow hr0 hY.le).symm
        _ ≤ D ^ α := Real.rpow_le_rpow (by positivity) hDY hα0.le
    have h2 : ζ * Y ^ α ≤ D ^ α * (1 + ζ) := by
      have := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ 1 + ζ)
      calc ζ * Y ^ α = ζ / (1 + ζ) * Y ^ α * (1 + ζ) := by field_simp
        _ ≤ _ := this
    have h3 : p * (ζ * Y ^ α) ≤ B * (D ^ α * (1 + ζ)) :=
      (mul_le_mul_of_nonneg_right hp (by positivity)).trans (mul_le_mul_of_nonneg_left h2 hB)
    rw [hb]
    nlinarith [mul_le_mul_of_nonneg_left h3 hα0.le]
  rw [hform]
  have t4 := mul_le_mul_of_nonneg_left t2 (mul_nonneg hα0.le hYα.le)
  have t5 := mul_le_mul_of_nonneg_right hac hYα.le
  nlinarith [t1, t3, t4, t5]

variable {nL nR : ℕ} {K : CapObs nL nR} {z : Pt nL nR}

/-- **The generator identity.** -/
theorem itoGen_wphi_eq (hz : z ∈ capRegion K) (hq : 0 ≤ K.q) :
    InteractingSLE.Ito.itoGen (wphi K) z (lamX K z) *
        ((cR K z - cW K z) * (c1 K z - cW K z) / 2) =
      cE K z * wgen K.a K.α K.b (K.q / 4) (cY K z) (wD K z)
        ((cR K z - cW K z) / (cW K z - cL K z)) (cp K z) (cq K z) := by
  have hU : 0 < cR K z - cW K z := hz.1
  have hH : 0 < c1 K z - cR K z := hz.2.1
  have hV : 0 < cW K z - cL K z := hz.2.2.1
  have h21 : 0 < c2 K z - c1 K z := hz.2.2.2
  have hl : z ∈ liveRegion K := ⟨hz.2.1, by linarith, h21⟩
  have hL : 0 < c1 K z - cL K z := by linarith
  unfold InteractingSLE.Ito.itoGen
  rw [partialFst_wphi hl hL, partialSndSnd_wphi hl hL hq]
  have hv0 : (lamX K z).1.1 = SL K z + SR K z := rfl
  have hvR : (lamX K z).1.2.2 K.iR = 2 / (cR K z - cW K z) := rfl
  have hv1 : (lamX K z).1.2.2 K.i1 = 2 / (c1 K z - cW K z) := rfl
  have hvL : (lamX K z).1.2.1 K.jL = 2 / (cL K z - cW K z) := rfl
  have hvl : (lamX K z).2 = -2 / (c1 K z - cW K z) ^ 2 := rfl
  rw [hv0, hvR, hv1, hvL, hvl]
  have h1 := rate_logQ hU hH
  have hD := rate_D hU hH hV
  have hsq : Real.sqrt K.q ^ 2 = K.q := Real.sq_sqrt hq
  have h4 : ((c1 K z - cR K z) * Real.sqrt K.q / (c1 K z - cW K z) ^ 2) ^ 2 *
        ((cR K z - cW K z) * (c1 K z - cW K z) / 2) =
      2 * ((c1 K z - cR K z) / (c1 K z - cW K z)) ^ 2 *
        (1 - (c1 K z - cR K z) / (c1 K z - cW K z)) * (K.q / 4) := by
    have e : ((c1 K z - cR K z) * Real.sqrt K.q / (c1 K z - cW K z) ^ 2) ^ 2 =
        4 * (K.q / 4) * ((c1 K z - cR K z) / (c1 K z - cW K z) ^ 2) ^ 2 := by
      linear_combination ((c1 K z - cR K z) / (c1 K z - cW K z) ^ 2) ^ 2 * hsq
    rw [e]
    exact var_Y hU hH
  have hU' := hU.ne'
  have hH' := hH.ne'
  have hV' := hV.ne'
  have hPW : c1 K z - cW K z ≠ 0 := hl.2.1.ne'
  have h2 : (((2 / (c1 K z - cW K z) - 2 / (cR K z - cW K z)) * (c1 K z - cW K z) -
        (c1 K z - cR K z) * (2 / (c1 K z - cW K z) - (SL K z + SR K z))) /
          (c1 K z - cW K z) ^ 2 +
        1 / 2 * (2 * K.q * (c1 K z - cR K z) / (c1 K z - cW K z) ^ 3)) *
          ((cR K z - cW K z) * (c1 K z - cW K z) / 2) =
      (c1 K z - cR K z) / (c1 K z - cW K z) *
        ((2 * (K.q / 4) - 1) * (1 - (c1 K z - cR K z) / (c1 K z - cW K z)) -
          (2 + cq K z) / 2 + cp K z * ((cR K z - cW K z) / (cW K z - cL K z)) / 2) := by
    have e : ((2 / (c1 K z - cW K z) - 2 / (cR K z - cW K z)) * (c1 K z - cW K z) -
          (c1 K z - cR K z) * (2 / (c1 K z - cW K z) - (SL K z + SR K z))) /
            (c1 K z - cW K z) ^ 2 +
          1 / 2 * (2 * K.q * (c1 K z - cR K z) / (c1 K z - cW K z) ^ 3) =
        (c1 K z - cR K z) / (c1 K z - cW K z) ^ 2 *
            (-(cq K z) / (cR K z - cW K z) + cp K z / (cW K z - cL K z)) +
          -1 / (c1 K z - cW K z) * (2 / (cR K z - cW K z)) +
          (cR K z - cW K z) / (c1 K z - cW K z) ^ 2 * (2 / (c1 K z - cW K z)) +
          1 / 2 * (4 * (K.q / 4)) * (2 * (c1 K z - cR K z) / (c1 K z - cW K z) ^ 3) := by
      unfold cp cq
      field_simp
      ring
    rw [e, rate_Y hU hH hV]
    have e5 : cp K z * ((cR K z - cW K z) / (c1 K z - cR K z)) /
        (2 * ((cR K z - cL K z) / (c1 K z - cR K z) -
          (cR K z - cW K z) / (c1 K z - cR K z))) =
        cp K z * ((cR K z - cW K z) / (cW K z - cL K z)) / 2 := by
      have : (cR K z - cL K z) / (c1 K z - cR K z) - (cR K z - cW K z) / (c1 K z - cR K z) =
          (cW K z - cL K z) / (c1 K z - cR K z) := by ring
      rw [this]
      field_simp
    rw [e5]
  unfold wgen
  rw [show cY K z = cH K z / (c1 K z - cW K z) from rfl,
    show wD K z = cH K z / (c1 K z - cL K z) from rfl,
    show cH K z = c1 K z - cR K z from rfl]
  set Yα := ((c1 K z - cR K z) / (c1 K z - cW K z)) ^ K.α
  set Yα1 := ((c1 K z - cR K z) / (c1 K z - cW K z)) ^ (K.α - 1)
  set Yα2 := ((c1 K z - cR K z) / (c1 K z - cW K z)) ^ (K.α - 2)
  set Dα := ((c1 K z - cR K z) / (c1 K z - cL K z)) ^ K.α
  set Dα1 := ((c1 K z - cR K z) / (c1 K z - cL K z)) ^ (K.α - 1)
  linear_combination cE K z * (K.a * (1 / 4 + Yα + K.b * Dα) * h1 + K.α * Yα1 * h2 +
    K.b * K.α * Dα1 * hD + 1 / 2 * K.α * (K.α - 1) * Yα2 * h4)

/-- **The generator of the observable is nonpositive.** -/
theorem itoGen_wPhi_le {x : ℝ} (hx : 0 < x) (hz : z ∈ capRegion K)
    (hPL : x ≤ c1 K z - cL K z) (hα0 : 0 < K.α) (hα1 : K.α ≤ 1) (ha : 0 ≤ K.a) (hq : 4 ≤ K.q)
    (hB : 0 ≤ K.B) (hb : K.b = K.B / 2) (hp : cp K z ≤ K.B) (hcq : 0 ≤ cq K z)
    (hac : K.a * (5 / 4 + K.B / 2) ≤ K.α * (2 - (1 + K.α) * (K.q / 4))) :
    InteractingSLE.Ito.itoGen (wPhi K x) z (lamX K z) ≤ 0 := by
  rw [InteractingSLE.Ito.itoGen_congr (wPhi_germ hx hPL)]
  have hU : 0 < cR K z - cW K z := hz.1
  have hH : 0 < c1 K z - cR K z := hz.2.1
  have hV : 0 < cW K z - cL K z := hz.2.2.1
  have h1 : 0 < c1 K z - cW K z := by linarith
  have hL : 0 < c1 K z - cL K z := by linarith
  have hY1 : cY K z ≤ 1 := by
    unfold cY cH
    rw [div_le_one h1]
    linarith
  have hD1 : wD K z ≤ 1 := by
    unfold wD cH
    rw [div_le_one hL]
    linarith
  have hDY : (cR K z - cW K z) / (cW K z - cL K z) /
      (1 + (cR K z - cW K z) / (cW K z - cL K z)) * cY K z ≤ wD K z := by
    have e : (cR K z - cW K z) / (cW K z - cL K z) /
        (1 + (cR K z - cW K z) / (cW K z - cL K z)) =
        (cR K z - cW K z) / (cR K z - cL K z) := by
      have h3 := hV.ne'
      have h4 : cR K z - cL K z ≠ 0 := by linarith
      have h5 : 1 + (cR K z - cW K z) / (cW K z - cL K z) =
          (cR K z - cL K z) / (cW K z - cL K z) := by
        field_simp
        ring
      rw [h5]
      field_simp
    rw [e]
    unfold cY wD cH
    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) h1) hL]
    nlinarith [mul_nonneg (mul_nonneg hH.le hH.le) hV.le]
  have hg := wgen_le (a := K.a) (α := K.α) (b := K.b) (ib := K.q / 4) (Y := cY K z)
    (D := wD K z) (ζ := (cR K z - cW K z) / (cW K z - cL K z)) (p := cp K z) (q := cq K z)
    (B := K.B) hα0 hα1 ha (by linarith) hB hb (div_pos hH h1) hY1 (div_pos hH hL) hD1
    (div_pos hU hV).le hDY hp hcq hac
  have hM : 0 < (cR K z - cW K z) * (c1 K z - cW K z) / 2 := div_pos (mul_pos hU h1) two_pos
  have hprod := itoGen_wphi_eq hz (by linarith : (0 : ℝ) ≤ K.q)
  have hneg := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos
    (K.a * (z.1.2 - Real.log (cH K z)))).le hg
  by_contra hc
  have h := mul_pos (not_le.mp hc) hM
  rw [hprod] at h
  exact absurd h (not_lt.2 hneg)

end IGBlueprint.Lib.N51_2Fin
