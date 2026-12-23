import IGBlueprint.Lib.N10_1Collisions

/-!
# Node 51.2: an observable for the one-point estimate above four

`N10_1.uniform_cap_estimate` bounds the probability that a chord comes near a boundary point for
`0 < κ ≤ 4`. Node 51.2 needs the same estimate for `4 < κ < 8`, where the power of `Y + D` of node
10.1 has the wrong sign of the drift. The present observable adds the two powers instead:

`Φ = Q^a (1/4 + Y^α + b D^α)`, `Y = H/(P₁ - W)`, `D = H/(P₁ - L)`, `H = P₁ - R`,

with the coordinates of `N10_1Obs` (`R`, `L` the opening images, `P₁` the image of the point).
With `ζ = (R - W)/(W - L)` the drift of `D^α` is `-α D^α (1 + ζ)`, the left weights contribute at
most `α Y^α B ζ/2` to the drift of `Y^α`, and `D^α (1 + ζ) ≥ ζ Y^α`; hence `b = B/2` is enough.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N51_2Fin

open IGBlueprint.Lib.N10_1 IGBlueprint.Lib.N2_6

variable {nL nR : ℕ} (K : CapObs nL nR)

/-- The third ratio `H/(P₁ - L)`. -/
def wD (z : Pt nL nR) : ℝ := cH K z / (c1 K z - cL K z)

/-- The observable near the states of a run. -/
def wphi (z : Pt nL nR) : ℝ := cE K z * (1 / 4 + cY K z ^ K.α + K.b * wD K z ^ K.α)

/-- A smooth positive function which is the identity above `x/2`. -/
def psi (x v : ℝ) : ℝ := x / 4 * liftRatio (4 / x * v)

/-- The observable, defined and smooth on the whole `liveRegion`. -/
def wPhi (x : ℝ) (z : Pt nL nR) : ℝ :=
  cE K z * (1 / 4 + cY K z ^ K.α + K.b * (cH K z / psi x (c1 K z - cL K z)) ^ K.α)

theorem psi_pos {x : ℝ} (hx : 0 < x) (v : ℝ) : 0 < psi x v :=
  mul_pos (by linarith) (zero_lt_one.trans_le (one_le_liftRatio _))

theorem psi_eq {x v : ℝ} (hx : 0 < x) (hv : x / 2 ≤ v) : psi x v = v := by
  unfold psi
  rw [liftRatio_of_two]
  · field_simp
  · rw [div_mul_eq_mul_div, le_div_iff₀ hx]
    linarith

theorem contDiff_psi (x : ℝ) : ContDiff ℝ 3 (psi x) :=
  contDiff_const.mul (contDiff_liftRatio.comp (contDiff_const.mul contDiff_id))

variable {K} {z : Pt nL nR}

theorem cY_pos (hz : z ∈ liveRegion K) : 0 < cY K z := div_pos hz.1 hz.2.1

theorem wPhi_pos {x : ℝ} (hx : 0 < x) (hz : z ∈ liveRegion K) (hb : 0 ≤ K.b) :
    0 < wPhi K x z := by
  refine mul_pos (Real.exp_pos _) ?_
  have h1 := Real.rpow_pos_of_pos (cY_pos hz) K.α
  have h2 := Real.rpow_nonneg (div_pos hz.1 (psi_pos hx (c1 K z - cL K z))).le K.α
  have := mul_nonneg hb h2
  linarith

theorem contDiffAt_cE {n : WithTop ℕ∞} (hH : 0 < cH K z) : ContDiffAt ℝ n (cE K) z := by
  have h : ContDiffAt ℝ n (fun z : Pt nL nR => K.a * (z.1.2 - Real.log (cH K z))) z :=
    contDiffAt_const.mul (contDiff_fst.snd.contDiffAt.sub
      ((contDiff_cH K).contDiffAt.log hH.ne'))
  exact Real.contDiff_exp.contDiffAt.comp z h

theorem contDiffAt_cY {n : WithTop ℕ∞} (h1 : 0 < c1 K z - cW K z) :
    ContDiffAt ℝ n (cY K) z :=
  (contDiff_cH K).contDiffAt.div ((contDiff_c1 K).sub (contDiff_cW K)).contDiffAt h1.ne'

theorem contDiffOn_wPhi {x : ℝ} (hx : 0 < x) : ContDiffOn ℝ 3 (wPhi K x) (liveRegion K) := by
  intro p hp
  have hD : ContDiffAt ℝ 3 (fun z => cH K z / psi x (c1 K z - cL K z)) p :=
    (contDiff_cH K).contDiffAt.div ((contDiff_psi x).comp
      ((contDiff_c1 K).sub (contDiff_cL K))).contDiffAt (psi_pos hx _).ne'
  exact ((contDiffAt_cE hp.1).mul ((contDiffAt_const.add
    ((contDiffAt_cY hp.2.1).rpow_const_of_ne (cY_pos hp).ne')).add (contDiffAt_const.mul
      (hD.rpow_const_of_ne (div_pos hp.1 (psi_pos hx _)).ne')))).contDiffWithinAt

theorem contDiffAt_wphi {n : WithTop ℕ∞} (hz : z ∈ liveRegion K) (hL : 0 < c1 K z - cL K z) :
    ContDiffAt ℝ n (wphi K) z := by
  have hD : ContDiffAt ℝ n (wD K) z :=
    (contDiff_cH K).contDiffAt.div ((contDiff_c1 K).sub (contDiff_cL K)).contDiffAt hL.ne'
  exact (contDiffAt_cE hz.1).mul ((contDiffAt_const.add
    ((contDiffAt_cY hz.2.1).rpow_const_of_ne (cY_pos hz).ne')).add (contDiffAt_const.mul
      (hD.rpow_const_of_ne (div_pos hz.1 hL).ne')))

theorem wPhi_germ {x : ℝ} (hx : 0 < x) (hL : x ≤ c1 K z - cL K z) :
    wPhi K x =ᶠ[𝓝 z] wphi K := by
  have hc : ContinuousAt (fun z => c1 K z - cL K z) z :=
    ((contDiff_c1 K (n := 0)).sub (contDiff_cL K)).continuous.continuousAt
  filter_upwards [hc.eventually (lt_mem_nhds (by linarith : x / 2 < c1 K z - cL K z))] with p hp
  unfold wPhi wphi wD
  rw [psi_eq hx hp.le]

/-! ### The derivatives -/

/-- **The derivative along the coordinates.** -/
theorem partialFst_wphi (hz : z ∈ liveRegion K) (hL : 0 < c1 K z - cL K z)
    (v : Co nL nR × ℝ) :
    InteractingSLE.Ito.partialFst (wphi K) z v =
      cE K z * (K.a * (v.2 - (v.1.2.2 K.i1 - v.1.2.2 K.iR) / cH K z) *
          (1 / 4 + cY K z ^ K.α + K.b * wD K z ^ K.α) +
        K.α * cY K z ^ (K.α - 1) *
          (((v.1.2.2 K.i1 - v.1.2.2 K.iR) * (c1 K z - cW K z) -
              cH K z * (v.1.2.2 K.i1 - v.1.1)) / (c1 K z - cW K z) ^ 2) +
        K.b * (K.α * wD K z ^ (K.α - 1) *
          (((v.1.2.2 K.i1 - v.1.2.2 K.iR) * (c1 K z - cL K z) -
              cH K z * (v.1.2.2 K.i1 - v.1.2.1 K.jL)) / (c1 K z - cL K z) ^ 2))) := by
  obtain ⟨hH, h1, -⟩ := id hz
  refine InteractingSLE.Ito.partialFst_eq_of_hasDerivAt
    ((contDiffAt_wphi (n := 1) hz hL).differentiableAt one_ne_zero) ?_
  have hu0 : ((z.1 + (0 : ℝ) • v, z.2) : Pt nL nR) = z := by simp
  have hWl := line_of (z := z) (v := v) (cW K) (cW K z) v.1.1 (fun t => by
    simp only [cW, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    ring)
  have hRl := line_of (z := z) (v := v) (cR K) (cR K z) (v.1.2.2 K.iR) (fun t => by simp [cR])
  have h1l := line_of (z := z) (v := v) (c1 K) (c1 K z) (v.1.2.2 K.i1) (fun t => by simp [c1])
  have hLl := line_of (z := z) (v := v) (cL K) (cL K z) (v.1.2.1 K.jL) (fun t => by simp [cL])
  have hℓl := line_of (z := z) (v := v) (fun z : Pt nL nR => z.1.2) z.1.2 v.2
    (fun t => by simp)
  have hHl := h1l.sub hRl
  have hH0 : c1 K (z.1 + (0 : ℝ) • v, z.2) - cR K (z.1 + (0 : ℝ) • v, z.2) ≠ 0 := by
    rw [hu0]
    exact hH.ne'
  have hPW0 : c1 K (z.1 + (0 : ℝ) • v, z.2) - cW K (z.1 + (0 : ℝ) • v, z.2) ≠ 0 := by
    rw [hu0]
    exact h1.ne'
  have hPL0 : c1 K (z.1 + (0 : ℝ) • v, z.2) - cL K (z.1 + (0 : ℝ) • v, z.2) ≠ 0 := by
    rw [hu0]
    exact hL.ne'
  have hY := hHl.div (h1l.sub hWl) hPW0
  have hD := hHl.div (h1l.sub hLl) hPL0
  have hY0 : (c1 K (z.1 + (0 : ℝ) • v, z.2) - cR K (z.1 + (0 : ℝ) • v, z.2)) /
      (c1 K (z.1 + (0 : ℝ) • v, z.2) - cW K (z.1 + (0 : ℝ) • v, z.2)) ≠ 0 := div_ne_zero hH0 hPW0
  have hD0 : (c1 K (z.1 + (0 : ℝ) • v, z.2) - cR K (z.1 + (0 : ℝ) • v, z.2)) /
      (c1 K (z.1 + (0 : ℝ) • v, z.2) - cL K (z.1 + (0 : ℝ) • v, z.2)) ≠ 0 := div_ne_zero hH0 hPL0
  have hYα := hY.rpow_const (p := K.α) (Or.inl hY0)
  have hDα := hD.rpow_const (p := K.α) (Or.inl hD0)
  have hE := ((hℓl.sub (hHl.log hH0)).const_mul K.a).exp
  have hall := hE.mul ((hYα.const_add (1 / 4)).add (hDα.const_mul K.b))
  refine (hall.congr_of_eventuallyEq (Eventually.of_forall fun t => rfl)).congr_deriv ?_
  simp only [Pi.sub_apply, Pi.div_apply, Pi.add_apply, Pi.mul_apply, zero_smul, add_zero,
    Prod.mk.eta]
  unfold cY wD cE cH
  ring

theorem hasDerivAt_cY_snd (h1 : 0 < c1 K z - cW K z) :
    HasDerivAt (fun y : ℝ => cY K (z.1, y))
      (cH K z * Real.sqrt K.q / (c1 K z - cW K z) ^ 2) z.2 := by
  have hW : HasDerivAt (fun y : ℝ => cW K (z.1, y)) (Real.sqrt K.q) z.2 := by
    have h := ((hasDerivAt_id' z.2).const_mul (Real.sqrt K.q)).const_add z.1.1.1
    simpa [cW] using h
  have hPW0 : c1 K z - cW K (z.1, z.2) ≠ 0 := by
    rw [Prod.mk.eta]
    exact h1.ne'
  have h := (hasDerivAt_const z.2 (cH K z)).div ((hasDerivAt_const z.2 (c1 K z)).sub hW) hPW0
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun y => rfl)).congr_deriv ?_
  simp only [Pi.sub_apply, Prod.mk.eta]
  ring

/-- **The first derivative in the Brownian coordinate.** -/
theorem partialSnd_wphi (hz : z ∈ liveRegion K) (hL : 0 < c1 K z - cL K z) :
    InteractingSLE.Ito.partialSnd (wphi K) z =
      cE K z * (K.α * cY K z ^ (K.α - 1) *
        (cH K z * Real.sqrt K.q / (c1 K z - cW K z) ^ 2)) := by
  refine InteractingSLE.Ito.partialSnd_eq_of_hasDerivAt
    ((contDiffAt_wphi (n := 1) hz hL).differentiableAt one_ne_zero) ?_
  have hY := hasDerivAt_cY_snd hz.2.1
  have hY0 : cY K (z.1, z.2) ≠ 0 := by
    rw [Prod.mk.eta]
    exact (cY_pos hz).ne'
  have h := (((hY.rpow_const (p := K.α) (Or.inl hY0)).const_add (1 / 4)).add_const
    (K.b * wD K z ^ K.α)).const_mul (cE K z)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun y => rfl)).congr_deriv ?_
  simp only [Prod.mk.eta]
  ring

/-- **The second derivative in the Brownian coordinate.** -/
theorem partialSndSnd_wphi (hz : z ∈ liveRegion K) (hL : 0 < c1 K z - cL K z) (hq : 0 ≤ K.q) :
    InteractingSLE.Ito.partialSndSnd (wphi K) z =
      cE K z * (K.α * (K.α - 1) * cY K z ^ (K.α - 2) *
          (cH K z * Real.sqrt K.q / (c1 K z - cW K z) ^ 2) ^ 2 +
        K.α * cY K z ^ (K.α - 1) *
          (2 * K.q * cH K z / (c1 K z - cW K z) ^ 3)) := by
  have h1 := hz.2.1
  refine InteractingSLE.Ito.partialSndSnd_eq_of_hasDerivAt (contDiffAt_wphi hz hL)
    (g := fun y => cE K z * (K.α * cY K (z.1, y) ^ (K.α - 1) *
      (cH K z * Real.sqrt K.q / (c1 K z - cW K (z.1, y)) ^ 2))) ?_ ?_
  · have hopen : ∀ᶠ y in 𝓝 z.2, ((z.1, y) : Pt nL nR) ∈ liveRegion K := by
      have hc : Continuous fun y : ℝ => ((z.1, y) : Pt nL nR) :=
        continuous_const.prodMk continuous_id
      exact hc.continuousAt.preimage_mem_nhds
        ((isOpen_liveRegion K).mem_nhds (by rw [Prod.mk.eta]; exact hz))
    exact hopen.mono fun y hy => partialSnd_wphi hy hL
  · have hW : HasDerivAt (fun y : ℝ => cW K (z.1, y)) (Real.sqrt K.q) z.2 := by
      have h := ((hasDerivAt_id' z.2).const_mul (Real.sqrt K.q)).const_add z.1.1.1
      simpa [cW] using h
    have hPW := (hasDerivAt_const z.2 (c1 K z)).sub hW
    have hPW0 : c1 K z - cW K (z.1, z.2) ≠ 0 := by
      rw [Prod.mk.eta]
      exact h1.ne'
    have hY0 : cY K (z.1, z.2) ≠ 0 := by
      rw [Prod.mk.eta]
      exact (cY_pos hz).ne'
    have hYα := (hasDerivAt_cY_snd h1).rpow_const (p := K.α - 1) (Or.inl hY0)
    have hfrac := (hasDerivAt_const z.2 (cH K z * Real.sqrt K.q)).div (hPW.pow 2)
      (pow_ne_zero 2 hPW0)
    have hall := ((hYα.const_mul K.α).mul hfrac).const_mul (cE K z)
    refine (hall.congr_of_eventuallyEq (Eventually.of_forall fun y => rfl)).congr_deriv ?_
    have hs : Real.sqrt K.q * Real.sqrt K.q = K.q := Real.mul_self_sqrt hq
    have e : K.α - 1 - 1 = K.α - 2 := by ring
    have h1' := h1.ne'
    have eq2 : 2 * K.q * cH K z = 2 * (Real.sqrt K.q * Real.sqrt K.q) * cH K z := by rw [hs]
    rw [eq2]
    simp only [Pi.sub_apply, Pi.div_apply, Pi.pow_apply, Prod.mk.eta, e, Nat.cast_ofNat,
      pow_one]
    field_simp
    ring

end IGBlueprint.Lib.N51_2Fin
