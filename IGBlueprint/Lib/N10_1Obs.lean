import IGBlueprint.Lib.N10_1Rates
import IGBlueprint.Lib.N2_6Obs

/-!
# Node 10.1: the Lyapunov observable on the coordinates of a run

Coordinates `z = ((Γ, VL, VR), ℓ), y)` with `W = Γ + √κ y` (`y = B`), the right opening image
`R = VR iR`, the passive images `P₁ = VR i1` (at `x`), `P₂ = VR i2` (at `2x`), the left opening
image `L = VL jL`, and `ℓ = log g'(x)`. With `H = P₁ - R`,

`phi = exp(a (ℓ - log H)) · (1/4 + J^α)`, `J = Y + B/(2α A) + b/(N - 1)`,

`Y = H/(P₁ - W)`, `A = (R - L)/H`, `N = (P₂ - R)/H`. This is `Q^a (1/4 + J^α)` of IG.tex 3638.

* `contDiffAt_phi`: smooth on `capRegion` (`R > W > L`, `P₂ > P₁ > R`).
* `partialFst_phi`, `partialSnd_phi`, `partialSndSnd_phi`: the derivatives. Only `Y` depends
  on `y`.
* `itoGen_phi_le`: at the density `lamX` of the coordinates
  (`dΓ = Σ ρ/(W - V)`, `dV = 2/(V - W)`, `dℓ = -2/(P₁ - W)²`), the generator times
  `U (P₁ - W)/2` is `exp(a(ℓ - log H))` times the left side of `gen_le`. Hence it is
  nonpositive under the coefficient bounds of IG.tex 3581.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Finset

namespace IGBlueprint.Lib.N10_1

open IGBlueprint.Lib.N2_6

/-- The parameters of the observable. -/
structure CapObs (nL nR : ℕ) where
  q : ℝ
  a : ℝ
  α : ℝ
  B : ℝ
  b : ℝ
  ρL : Fin nL → ℝ
  ρR : Fin nR → ℝ
  iR : Fin nR
  i1 : Fin nR
  i2 : Fin nR
  jL : Fin nL

/-- The state: coordinates and `ℓ`, and the Brownian value. -/
abbrev Pt (nL nR : ℕ) := (Co nL nR × ℝ) × ℝ

variable {nL nR : ℕ} (K : CapObs nL nR)

def cW (z : Pt nL nR) : ℝ := z.1.1.1 + Real.sqrt K.q * z.2
def cR (z : Pt nL nR) : ℝ := z.1.1.2.2 K.iR
def c1 (z : Pt nL nR) : ℝ := z.1.1.2.2 K.i1
def c2 (z : Pt nL nR) : ℝ := z.1.1.2.2 K.i2
def cL (z : Pt nL nR) : ℝ := z.1.1.2.1 K.jL
def cH (z : Pt nL nR) : ℝ := c1 K z - cR K z
def cY (z : Pt nL nR) : ℝ := cH K z / (c1 K z - cW K z)
def cD (z : Pt nL nR) : ℝ :=
  K.B / (2 * K.α * ((cR K z - cL K z) / cH K z)) + K.b / ((c2 K z - cR K z) / cH K z - 1)
def cE (z : Pt nL nR) : ℝ := Real.exp (K.a * (z.1.2 - Real.log (cH K z)))

/-- The observable. -/
def phi (z : Pt nL nR) : ℝ := cE K z * (1 / 4 + (cY K z + cD K z) ^ K.α)

/-- The open region. -/
def capRegion : Set (Pt nL nR) :=
  {z | 0 < cR K z - cW K z ∧ 0 < cH K z ∧ 0 < cW K z - cL K z ∧ 0 < c2 K z - c1 K z}

section Smooth

variable {n : WithTop ℕ∞}

theorem contDiff_cW : ContDiff ℝ n (cW K) :=
  contDiff_fst.fst.fst.add (contDiff_const.mul contDiff_snd)

theorem contDiff_VRi (i : Fin nR) : ContDiff ℝ n fun z : Pt nL nR => z.1.1.2.2 i :=
  (contDiff_apply ℝ ℝ i).comp contDiff_fst.fst.snd.snd

theorem contDiff_VLj (j : Fin nL) : ContDiff ℝ n fun z : Pt nL nR => z.1.1.2.1 j :=
  (contDiff_apply ℝ ℝ j).comp contDiff_fst.fst.snd.fst

theorem contDiff_cR : ContDiff ℝ n (cR K) := contDiff_VRi K.iR
theorem contDiff_c1 : ContDiff ℝ n (c1 K) := contDiff_VRi K.i1
theorem contDiff_c2 : ContDiff ℝ n (c2 K) := contDiff_VRi K.i2
theorem contDiff_cL : ContDiff ℝ n (cL K) := contDiff_VLj K.jL
theorem contDiff_cH : ContDiff ℝ n (cH K) := (contDiff_c1 K).sub (contDiff_cR K)

theorem isOpen_capRegion : IsOpen (capRegion K) := by
  have h : capRegion K = {z | 0 < cR K z - cW K z} ∩ {z | 0 < cH K z} ∩
      {z | 0 < cW K z - cL K z} ∩ {z | 0 < c2 K z - c1 K z} := by
    ext z
    simp [capRegion, and_assoc]
  rw [h]
  exact (((isOpen_lt continuous_const ((contDiff_cR K (n := 0)).sub
    (contDiff_cW K)).continuous).inter (isOpen_lt continuous_const
      (contDiff_cH K (n := 0)).continuous)).inter (isOpen_lt continuous_const
      ((contDiff_cW K (n := 0)).sub (contDiff_cL K)).continuous)).inter
    (isOpen_lt continuous_const ((contDiff_c2 K (n := 0)).sub (contDiff_c1 K)).continuous)

/-- The basic positivity facts on the region. -/
theorem region_pos {z : Pt nL nR} (hz : z ∈ capRegion K) (hα : 0 < K.α) (hB : 0 ≤ K.B)
    (hb : 0 ≤ K.b) :
    0 < c1 K z - cW K z ∧ 0 < (cR K z - cL K z) / cH K z ∧
      0 < (c2 K z - cR K z) / cH K z - 1 ∧ 0 < cY K z ∧ 0 ≤ cD K z ∧
      0 < cY K z + cD K z := by
  obtain ⟨hU, hH, hV, h21⟩ := hz
  have h1 : 0 < c1 K z - cW K z := by unfold cH at hH; linarith
  have hA : 0 < (cR K z - cL K z) / cH K z := div_pos (by linarith) hH
  have hN : 0 < (c2 K z - cR K z) / cH K z - 1 := by
    have e : (c2 K z - cR K z) / cH K z - 1 = (c2 K z - c1 K z) / cH K z := by
      rw [div_sub_one hH.ne']
      congr 1
      unfold cH
      ring
    rw [e]
    exact div_pos h21 hH
  have hY : 0 < cY K z := div_pos hH h1
  have hD : 0 ≤ cD K z := add_nonneg (div_nonneg hB (by positivity)) (div_nonneg hb hN.le)
  exact ⟨h1, hA, hN, hY, hD, by linarith⟩

theorem contDiffAt_phi {z : Pt nL nR} (hz : z ∈ capRegion K) (hα : 0 < K.α) (hB : 0 ≤ K.B)
    (hb : 0 ≤ K.b) : ContDiffAt ℝ n (phi K) z := by
  obtain ⟨h1, hA, hN, -, -, hJ⟩ := region_pos K hz hα hB hb
  have hH := hz.2.1
  have cH' := (contDiff_cH K (n := n)).contDiffAt (x := z)
  have cY' : ContDiffAt ℝ n (cY K) z :=
    cH'.div ((contDiff_c1 K).sub (contDiff_cW K)).contDiffAt h1.ne'
  have cA' : ContDiffAt ℝ n (fun z => (cR K z - cL K z) / cH K z) z :=
    ((contDiff_cR K).sub (contDiff_cL K)).contDiffAt.div cH' hH.ne'
  have cN' : ContDiffAt ℝ n (fun z => (c2 K z - cR K z) / cH K z - 1) z :=
    (((contDiff_c2 K).sub (contDiff_cR K)).contDiffAt.div cH' hH.ne').sub contDiffAt_const
  have cD' : ContDiffAt ℝ n (cD K) z :=
    (contDiffAt_const.div (contDiffAt_const.mul cA')
      (mul_ne_zero (mul_ne_zero two_ne_zero hα.ne') hA.ne')).add
      (contDiffAt_const.div cN' hN.ne')
  have cJ' : ContDiffAt ℝ n (fun z => (cY K z + cD K z) ^ K.α) z :=
    (cY'.add cD').rpow_const_of_ne hJ.ne'
  have cE' : ContDiffAt ℝ n (cE K) z := by
    have hin : ContDiffAt ℝ n (fun z : Pt nL nR => K.a * (z.1.2 - Real.log (cH K z))) z :=
      contDiffAt_const.mul (contDiff_fst.snd.contDiffAt.sub (cH'.log hH.ne'))
    exact Real.contDiff_exp.contDiffAt.comp z hin
  exact cE'.mul (contDiffAt_const.add cJ')

end Smooth

/-! ### The derivatives -/

theorem line_of {z : Pt nL nR} {v : Co nL nR × ℝ} (f : Pt nL nR → ℝ) (a b : ℝ)
    (hf : ∀ t : ℝ, f (z.1 + t • v, z.2) = a + t * b) :
    HasDerivAt (fun t : ℝ => f (z.1 + t • v, z.2)) b 0 := by
  have h := ((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add a
  rw [one_mul] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall hf)

/-- **The derivative along the coordinates.** -/
theorem partialFst_phi {z : Pt nL nR} (hz : z ∈ capRegion K) (hα : 0 < K.α) (hB : 0 ≤ K.B)
    (hb : 0 ≤ K.b) (v : Co nL nR × ℝ) :
    InteractingSLE.Ito.partialFst (phi K) z v =
      cE K z * (K.a * (v.2 - (v.1.2.2 K.i1 - v.1.2.2 K.iR) / cH K z) *
          (1 / 4 + (cY K z + cD K z) ^ K.α) +
        K.α * (cY K z + cD K z) ^ (K.α - 1) *
          (((v.1.2.2 K.i1 - v.1.2.2 K.iR) * (c1 K z - cW K z) -
              cH K z * (v.1.2.2 K.i1 - v.1.1)) / (c1 K z - cW K z) ^ 2 +
            -(K.B * (2 * K.α * (((v.1.2.2 K.iR - v.1.2.1 K.jL) * cH K z -
                (cR K z - cL K z) * (v.1.2.2 K.i1 - v.1.2.2 K.iR)) / cH K z ^ 2))) /
              (2 * K.α * ((cR K z - cL K z) / cH K z)) ^ 2 +
            -(K.b * (((v.1.2.2 K.i2 - v.1.2.2 K.iR) * cH K z -
                (c2 K z - cR K z) * (v.1.2.2 K.i1 - v.1.2.2 K.iR)) / cH K z ^ 2)) /
              ((c2 K z - cR K z) / cH K z - 1) ^ 2)) := by
  obtain ⟨h1, hA, hN, -, -, hJ⟩ := region_pos K hz hα hB hb
  have hH := hz.2.1
  refine InteractingSLE.Ito.partialFst_eq_of_hasDerivAt
    ((contDiffAt_phi K (n := 1) hz hα hB hb).differentiableAt one_ne_zero) ?_
  have hu0 : ((z.1 + (0 : ℝ) • v, z.2) : Pt nL nR) = z := by simp
  have hWl := line_of (z := z) (v := v) (cW K) (cW K z) v.1.1 (fun t => by
    simp only [cW, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    ring)
  have hRl := line_of (z := z) (v := v) (cR K) (cR K z) (v.1.2.2 K.iR) (fun t => by simp [cR])
  have h1l := line_of (z := z) (v := v) (c1 K) (c1 K z) (v.1.2.2 K.i1) (fun t => by simp [c1])
  have h2l := line_of (z := z) (v := v) (c2 K) (c2 K z) (v.1.2.2 K.i2) (fun t => by simp [c2])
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
  have hY := hHl.div (h1l.sub hWl) hPW0
  have hAd := (hRl.sub hLl).div hHl hH0
  have hA0 : 2 * K.α * ((cR K (z.1 + (0 : ℝ) • v, z.2) - cL K (z.1 + (0 : ℝ) • v, z.2)) /
      (c1 K (z.1 + (0 : ℝ) • v, z.2) - cR K (z.1 + (0 : ℝ) • v, z.2))) ≠ 0 := by
    rw [hu0]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hα.ne') hA.ne'
  have hDa := (hasDerivAt_const (0 : ℝ) K.B).div (hAd.const_mul (2 * K.α)) hA0
  have hNd := ((h2l.sub hRl).div hHl hH0).sub_const 1
  have hN0 : (c2 K (z.1 + (0 : ℝ) • v, z.2) - cR K (z.1 + (0 : ℝ) • v, z.2)) /
      (c1 K (z.1 + (0 : ℝ) • v, z.2) - cR K (z.1 + (0 : ℝ) • v, z.2)) - 1 ≠ 0 := by
    rw [hu0]
    exact hN.ne'
  have hDb := (hasDerivAt_const (0 : ℝ) K.b).div hNd hN0
  have hJd := hY.add (hDa.add hDb)
  have hJ0 : (c1 K (z.1 + (0 : ℝ) • v, z.2) - cR K (z.1 + (0 : ℝ) • v, z.2)) /
        (c1 K (z.1 + (0 : ℝ) • v, z.2) - cW K (z.1 + (0 : ℝ) • v, z.2)) +
      (K.B / (2 * K.α * ((cR K (z.1 + (0 : ℝ) • v, z.2) - cL K (z.1 + (0 : ℝ) • v, z.2)) /
          (c1 K (z.1 + (0 : ℝ) • v, z.2) - cR K (z.1 + (0 : ℝ) • v, z.2)))) +
        K.b / ((c2 K (z.1 + (0 : ℝ) • v, z.2) - cR K (z.1 + (0 : ℝ) • v, z.2)) /
          (c1 K (z.1 + (0 : ℝ) • v, z.2) - cR K (z.1 + (0 : ℝ) • v, z.2)) - 1)) ≠ 0 := by
    rw [hu0]
    exact hJ.ne'
  have hJα := hJd.rpow_const (p := K.α) (Or.inl hJ0)
  have hlog := hHl.log hH0
  have hE := ((hℓl.sub hlog).const_mul K.a).exp
  have hall := hE.mul (hJα.const_add (1 / 4))
  refine (hall.congr_of_eventuallyEq (Eventually.of_forall fun t => rfl)).congr_deriv ?_
  simp only [Pi.sub_apply, Pi.div_apply, Pi.add_apply, Pi.mul_apply, zero_smul, add_zero,
    Prod.mk.eta]
  unfold cY cD cE cH
  ring

/-- **The first derivative in the Brownian coordinate.** -/
theorem partialSnd_phi {z : Pt nL nR} (hz : z ∈ capRegion K) (hα : 0 < K.α) (hB : 0 ≤ K.B)
    (hb : 0 ≤ K.b) :
    InteractingSLE.Ito.partialSnd (phi K) z =
      cE K z * (K.α * (cY K z + cD K z) ^ (K.α - 1) *
        (cH K z * Real.sqrt K.q / (c1 K z - cW K z) ^ 2)) := by
  obtain ⟨h1, -, -, -, -, hJ⟩ := region_pos K hz hα hB hb
  refine InteractingSLE.Ito.partialSnd_eq_of_hasDerivAt
    ((contDiffAt_phi K (n := 1) hz hα hB hb).differentiableAt one_ne_zero) ?_
  have hW : HasDerivAt (fun y : ℝ => cW K (z.1, y)) (Real.sqrt K.q) z.2 := by
    have h := ((hasDerivAt_id' z.2).const_mul (Real.sqrt K.q)).const_add z.1.1.1
    simpa [cW] using h
  have hPW := (hasDerivAt_const z.2 (c1 K z)).sub hW
  have hPW0 : c1 K z - cW K (z.1, z.2) ≠ 0 := by
    rw [Prod.mk.eta]
    exact h1.ne'
  have hY := (hasDerivAt_const z.2 (cH K z)).div hPW hPW0
  have hJy := hY.add_const (cD K z)
  have hJ0 : cH K z / (c1 K z - cW K (z.1, z.2)) + cD K z ≠ 0 := by
    rw [Prod.mk.eta]
    exact hJ.ne'
  have hJα := (hJy.rpow_const (p := K.α) (Or.inl hJ0)).const_add (1 / 4) |>.const_mul (cE K z)
  refine (hJα.congr_of_eventuallyEq (Eventually.of_forall fun y => rfl)).congr_deriv ?_
  simp only [Pi.sub_apply, Pi.div_apply, Prod.mk.eta]
  unfold cY
  ring

/-- **The second derivative in the Brownian coordinate.** -/
theorem partialSndSnd_phi {z : Pt nL nR} (hz : z ∈ capRegion K) (hα : 0 < K.α) (hB : 0 ≤ K.B)
    (hb : 0 ≤ K.b) (hq : 0 ≤ K.q) :
    InteractingSLE.Ito.partialSndSnd (phi K) z =
      cE K z * (K.α * (K.α - 1) * (cY K z + cD K z) ^ (K.α - 2) *
          (cH K z * Real.sqrt K.q / (c1 K z - cW K z) ^ 2) ^ 2 +
        K.α * (cY K z + cD K z) ^ (K.α - 1) *
          (2 * K.q * cH K z / (c1 K z - cW K z) ^ 3)) := by
  obtain ⟨h1, -, -, -, -, hJ⟩ := region_pos K hz hα hB hb
  refine InteractingSLE.Ito.partialSndSnd_eq_of_hasDerivAt (contDiffAt_phi K hz hα hB hb)
    (g := fun y => cE K z * (K.α * (cY K (z.1, y) + cD K z) ^ (K.α - 1) *
      (cH K z * Real.sqrt K.q / (c1 K z - cW K (z.1, y)) ^ 2))) ?_ ?_
  · have hopen : ∀ᶠ y in 𝓝 z.2, ((z.1, y) : Pt nL nR) ∈ capRegion K := by
      have hc : Continuous fun y : ℝ => ((z.1, y) : Pt nL nR) :=
        continuous_const.prodMk continuous_id
      exact hc.continuousAt.preimage_mem_nhds
        ((isOpen_capRegion K).mem_nhds (by rw [Prod.mk.eta]; exact hz))
    exact hopen.mono fun y hy => partialSnd_phi K hy hα hB hb
  · have hW : HasDerivAt (fun y : ℝ => cW K (z.1, y)) (Real.sqrt K.q) z.2 := by
      have h := ((hasDerivAt_id' z.2).const_mul (Real.sqrt K.q)).const_add z.1.1.1
      simpa [cW] using h
    have hPW := (hasDerivAt_const z.2 (c1 K z)).sub hW
    have hPW0 : c1 K z - cW K (z.1, z.2) ≠ 0 := by
      rw [Prod.mk.eta]
      exact h1.ne'
    have hY := (hasDerivAt_const z.2 (cH K z)).div hPW hPW0
    have hJ0 : cH K z / (c1 K z - cW K (z.1, z.2)) + cD K z ≠ 0 := by
      rw [Prod.mk.eta]
      exact hJ.ne'
    have hJα := (hY.add_const (cD K z)).rpow_const (p := K.α - 1) (Or.inl hJ0)
    have hsq := (hPW.pow 2)
    have hfrac := (hasDerivAt_const z.2 (cH K z * Real.sqrt K.q)).div hsq
      (pow_ne_zero 2 hPW0)
    have hall := ((hJα.const_mul K.α).mul hfrac).const_mul (cE K z)
    refine (hall.congr_of_eventuallyEq (Eventually.of_forall fun y => rfl)).congr_deriv ?_
    have hs : Real.sqrt K.q * Real.sqrt K.q = K.q := Real.mul_self_sqrt hq
    have e : K.α - 1 - 1 = K.α - 2 := by ring
    have h1' := h1.ne'
    have eq2 : 2 * K.q * cH K z = 2 * (Real.sqrt K.q * Real.sqrt K.q) * cH K z := by rw [hs]
    rw [eq2]
    simp only [Pi.sub_apply, Pi.div_apply, Pi.pow_apply, Prod.mk.eta, e, Nat.cast_ofNat,
      pow_one]
    unfold cY
    field_simp
    ring

/-! ### The generator in plain variables -/

theorem aux_A {B α At A M X : ℝ} (hα : α ≠ 0) (hA : A ≠ 0) (h : At * M = X) :
    -(B * (2 * α * At)) / (2 * α * A) ^ 2 * M = -(B * X) / (2 * α * A ^ 2) := by
  rw [← h]
  field_simp

theorem aux_N {b Nt N1 M Yn : ℝ} (h : Nt * M = Yn) :
    -(b * Nt) / N1 ^ 2 * M = -(b * Yn) / N1 ^ 2 := by
  rw [← h]
  ring

/-- **The generator identity** in plain variables: the generator of the observable at the
density of the coordinates, times `U (P₁ - W)/2`, is `E` times the left side of `gen_le`
(with `ib = κ/4`, `q = -(R - W) S_R`, `p = (W - L) S_L`). -/
theorem gen_identity {W R P₁ P₂ L SL SR κ a α B b E Jα Jα1 Jα2 : ℝ} (hU : 0 < R - W)
    (hH : 0 < P₁ - R) (hV : 0 < W - L) (h21 : 0 < P₂ - P₁) (hα : α ≠ 0) (hκ : 0 ≤ κ) :
    (E * (a * (-2 / (P₁ - W) ^ 2 - (2 / (P₁ - W) - 2 / (R - W)) / (P₁ - R)) * (1 / 4 + Jα) +
        α * Jα1 *
          (((2 / (P₁ - W) - 2 / (R - W)) * (P₁ - W) -
              (P₁ - R) * (2 / (P₁ - W) - (SL + SR))) / (P₁ - W) ^ 2 +
            -(B * (2 * α * (((2 / (R - W) - 2 / (L - W)) * (P₁ - R) -
                (R - L) * (2 / (P₁ - W) - 2 / (R - W))) / (P₁ - R) ^ 2))) /
              (2 * α * ((R - L) / (P₁ - R))) ^ 2 +
            -(b * (((2 / (P₂ - W) - 2 / (R - W)) * (P₁ - R) -
                (P₂ - R) * (2 / (P₁ - W) - 2 / (R - W))) / (P₁ - R) ^ 2)) /
              ((P₂ - R) / (P₁ - R) - 1) ^ 2)) +
      1 / 2 * (E * (α * (α - 1) * Jα2 * ((P₁ - R) * Real.sqrt κ / (P₁ - W) ^ 2) ^ 2 +
        α * Jα1 * (2 * κ * (P₁ - R) / (P₁ - W) ^ 3)))) * ((R - W) * (P₁ - W) / 2) =
    E * (a * ((P₁ - R) / (P₁ - W)) * (1 / 4 + Jα) +
      α * Jα1 *
        ((P₁ - R) / (P₁ - W) * ((2 * (κ / 4) - 1) * (1 - (P₁ - R) / (P₁ - W)) -
            (2 + -((R - W) * SR)) / 2 +
            (W - L) * SL * ((R - W) / (P₁ - R)) /
              (2 * ((R - L) / (P₁ - R) - (R - W) / (P₁ - R)))) +
          -(B * ((R - L) / (P₁ - R) * ((R - L) / (P₁ - R) + 1) /
              ((R - L) / (P₁ - R) - (R - W) / (P₁ - R))) /
              (2 * α * ((R - L) / (P₁ - R)) ^ 2) +
            b * ((P₂ - R) / (P₁ - R) * ((P₂ - R) / (P₁ - R) - 1) * ((P₁ - R) / (P₁ - W)) /
              (1 + ((P₂ - R) / (P₁ - R) - 1) * ((P₁ - R) / (P₁ - W)))) /
              ((P₂ - R) / (P₁ - R) - 1) ^ 2)) +
      1 / 2 * α * (α - 1) * Jα2 *
        (2 * ((P₁ - R) / (P₁ - W)) ^ 2 * (1 - (P₁ - R) / (P₁ - W)) * (κ / 4))) := by
  have hU' := hU.ne'
  have hH' := hH.ne'
  have hV' := hV.ne'
  have hLW : L - W ≠ 0 := by intro h; apply hV'; linarith
  have hPW : P₁ - W ≠ 0 := by intro h; linarith
  have hP2 : 0 < P₂ - W := by linarith
  have hRL : R - L ≠ 0 := by intro h; linarith
  have hA0 : (R - L) / (P₁ - R) ≠ 0 := div_ne_zero hRL hH'
  have h1 := rate_logQ hU hH
  have hsq : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt hκ
  have h4 : ((P₁ - R) * Real.sqrt κ / (P₁ - W) ^ 2) ^ 2 * ((R - W) * (P₁ - W) / 2) =
      2 * ((P₁ - R) / (P₁ - W)) ^ 2 * (1 - (P₁ - R) / (P₁ - W)) * (κ / 4) := by
    have e : ((P₁ - R) * Real.sqrt κ / (P₁ - W) ^ 2) ^ 2 =
        4 * (κ / 4) * ((P₁ - R) / (P₁ - W) ^ 2) ^ 2 := by
      linear_combination ((P₁ - R) / (P₁ - W) ^ 2) ^ 2 * hsq
    rw [e]
    exact var_Y hU hH
  have h2 : (((2 / (P₁ - W) - 2 / (R - W)) * (P₁ - W) -
        (P₁ - R) * (2 / (P₁ - W) - (SL + SR))) / (P₁ - W) ^ 2 +
        1 / 2 * (2 * κ * (P₁ - R) / (P₁ - W) ^ 3)) * ((R - W) * (P₁ - W) / 2) =
      (P₁ - R) / (P₁ - W) * ((2 * (κ / 4) - 1) * (1 - (P₁ - R) / (P₁ - W)) -
        (2 + -((R - W) * SR)) / 2 + (W - L) * SL * ((R - W) / (P₁ - R)) /
          (2 * ((R - L) / (P₁ - R) - (R - W) / (P₁ - R)))) := by
    have e : ((2 / (P₁ - W) - 2 / (R - W)) * (P₁ - W) -
          (P₁ - R) * (2 / (P₁ - W) - (SL + SR))) / (P₁ - W) ^ 2 +
          1 / 2 * (2 * κ * (P₁ - R) / (P₁ - W) ^ 3) =
        (P₁ - R) / (P₁ - W) ^ 2 * (-(-((R - W) * SR)) / (R - W) + (W - L) * SL / (W - L)) +
          -1 / (P₁ - W) * (2 / (R - W)) + (R - W) / (P₁ - W) ^ 2 * (2 / (P₁ - W)) +
          1 / 2 * (4 * (κ / 4)) * (2 * (P₁ - R) / (P₁ - W) ^ 3) := by
      field_simp
      ring
    rw [e]
    exact rate_Y hU hH hV
  have hA' : ((2 / (R - W) - 2 / (L - W)) * (P₁ - R) -
        (R - L) * (2 / (P₁ - W) - 2 / (R - W))) / (P₁ - R) ^ 2 * ((R - W) * (P₁ - W) / 2) =
      (R - L) / (P₁ - R) * ((R - L) / (P₁ - R) + 1) /
        ((R - L) / (P₁ - R) - (R - W) / (P₁ - R)) := by
    have e : ((2 / (R - W) - 2 / (L - W)) * (P₁ - R) -
          (R - L) * (2 / (P₁ - W) - 2 / (R - W))) / (P₁ - R) ^ 2 =
        (P₁ - L) / (P₁ - R) ^ 2 * (2 / (R - W)) + -1 / (P₁ - R) * (2 / (L - W)) +
          -(R - L) / (P₁ - R) ^ 2 * (2 / (P₁ - W)) := by
      field_simp
      ring
    rw [e]
    exact rate_A hU hH hV
  have hN' : ((2 / (P₂ - W) - 2 / (R - W)) * (P₁ - R) -
        (P₂ - R) * (2 / (P₁ - W) - 2 / (R - W))) / (P₁ - R) ^ 2 * ((R - W) * (P₁ - W) / 2) =
      (P₂ - R) / (P₁ - R) * ((P₂ - R) / (P₁ - R) - 1) * ((P₁ - R) / (P₁ - W)) /
        (1 + ((P₂ - R) / (P₁ - R) - 1) * ((P₁ - R) / (P₁ - W))) := by
    have e : ((2 / (P₂ - W) - 2 / (R - W)) * (P₁ - R) -
          (P₂ - R) * (2 / (P₁ - W) - 2 / (R - W))) / (P₁ - R) ^ 2 =
        1 / (P₁ - R) * (2 / (P₂ - W)) + (P₂ - P₁) / (P₁ - R) ^ 2 * (2 / (R - W)) +
          -(P₂ - R) / (P₁ - R) ^ 2 * (2 / (P₁ - W)) := by
      field_simp
      ring
    rw [e]
    exact rate_N hU hH hP2
  have h3 : (-(B * (2 * α * (((2 / (R - W) - 2 / (L - W)) * (P₁ - R) -
          (R - L) * (2 / (P₁ - W) - 2 / (R - W))) / (P₁ - R) ^ 2))) /
          (2 * α * ((R - L) / (P₁ - R))) ^ 2 +
        -(b * (((2 / (P₂ - W) - 2 / (R - W)) * (P₁ - R) -
          (P₂ - R) * (2 / (P₁ - W) - 2 / (R - W))) / (P₁ - R) ^ 2)) /
          ((P₂ - R) / (P₁ - R) - 1) ^ 2) * ((R - W) * (P₁ - W) / 2) =
      -(B * ((R - L) / (P₁ - R) * ((R - L) / (P₁ - R) + 1) /
          ((R - L) / (P₁ - R) - (R - W) / (P₁ - R))) / (2 * α * ((R - L) / (P₁ - R)) ^ 2) +
        b * ((P₂ - R) / (P₁ - R) * ((P₂ - R) / (P₁ - R) - 1) * ((P₁ - R) / (P₁ - W)) /
          (1 + ((P₂ - R) / (P₁ - R) - 1) * ((P₁ - R) / (P₁ - W)))) /
          ((P₂ - R) / (P₁ - R) - 1) ^ 2) := by
    rw [add_mul, aux_A hα hA0 hA', aux_N hN']
    ring
  linear_combination E * (a * (1 / 4 + Jα) * h1 + α * Jα1 * h2 + α * Jα1 * h3 +
    1 / 2 * α * (α - 1) * Jα2 * h4)

/-! ### The generator of the observable -/

/-- The left drift sum `S_L = Σ ρ_L/(W - V_L)`. -/
def SL (z : Pt nL nR) : ℝ := ∑ j, K.ρL j / (cW K z - z.1.1.2.1 j)
/-- The right drift sum `S_R = Σ ρ_R/(W - V_R)`. -/
def SR (z : Pt nL nR) : ℝ := ∑ i, K.ρR i / (cW K z - z.1.1.2.2 i)
def cZ (z : Pt nL nR) : ℝ := (cR K z - cW K z) / cH K z
def cA (z : Pt nL nR) : ℝ := (cR K z - cL K z) / cH K z
def cN (z : Pt nL nR) : ℝ := (c2 K z - cR K z) / cH K z
def cp (z : Pt nL nR) : ℝ := (cW K z - cL K z) * SL K z
def cq (z : Pt nL nR) : ℝ := -((cR K z - cW K z) * SR K z)

/-- The density of the coordinates `((Γ, VL, VR), ℓ)` at a state:
`dΓ = S_L + S_R`, `dV = 2/(V - W)`, `dℓ = -2/(P₁ - W)²`. -/
def lamX (z : Pt nL nR) : Co nL nR × ℝ :=
  ((SL K z + SR K z, fun j => 2 / (z.1.1.2.1 j - cW K z),
    fun i => 2 / (z.1.1.2.2 i - cW K z)), -2 / (c1 K z - cW K z) ^ 2)

/-- The left side of `gen_le` at a state (with `ib = κ/4`). -/
def genL (z : Pt nL nR) : ℝ :=
  K.a * cY K z * (1 / 4 + (cY K z + cD K z) ^ K.α) +
    K.α * (cY K z + cD K z) ^ (K.α - 1) *
      (cY K z * ((2 * (K.q / 4) - 1) * (1 - cY K z) - (2 + cq K z) / 2 +
          cp K z * cZ K z / (2 * (cA K z - cZ K z))) +
        -(K.B * (cA K z * (cA K z + 1) / (cA K z - cZ K z)) / (2 * K.α * cA K z ^ 2) +
          K.b * (cN K z * (cN K z - 1) * cY K z / (1 + (cN K z - 1) * cY K z)) /
            (cN K z - 1) ^ 2)) +
    1 / 2 * K.α * (K.α - 1) * (cY K z + cD K z) ^ (K.α - 2) *
      (2 * cY K z ^ 2 * (1 - cY K z) * (K.q / 4))

/-- **The generator identity**: the generator of `phi` at the density `lamX`, times
`U (P₁ - W)/2`, is `exp(a(ℓ - log H))` times the left side of `gen_le`. -/
theorem itoGen_phi_eq {z : Pt nL nR} (hz : z ∈ capRegion K) (hα : 0 < K.α) (hB : 0 ≤ K.B)
    (hb : 0 ≤ K.b) (hq : 0 ≤ K.q) :
    InteractingSLE.Ito.itoGen (phi K) z (lamX K z) *
        ((cR K z - cW K z) * (c1 K z - cW K z) / 2) = cE K z * genL K z := by
  have hU : 0 < cR K z - cW K z := hz.1
  have hH : 0 < c1 K z - cR K z := hz.2.1
  have hV : 0 < cW K z - cL K z := hz.2.2.1
  have h21 : 0 < c2 K z - c1 K z := hz.2.2.2
  have gi := gen_identity (W := cW K z) (R := cR K z) (P₁ := c1 K z) (P₂ := c2 K z)
    (L := cL K z) (SL := SL K z) (SR := SR K z) (a := K.a) (B := K.B) (b := K.b)
    (E := cE K z) (Jα := (cY K z + cD K z) ^ K.α) (Jα1 := (cY K z + cD K z) ^ (K.α - 1))
    (Jα2 := (cY K z + cD K z) ^ (K.α - 2)) hU hH hV h21 hα.ne' hq
  unfold InteractingSLE.Ito.itoGen
  rw [partialFst_phi K hz hα hB hb, partialSndSnd_phi K hz hα hB hb hq]
  have hv0 : (lamX K z).1.1 = SL K z + SR K z := rfl
  have hvR : (lamX K z).1.2.2 K.iR = 2 / (cR K z - cW K z) := rfl
  have hv1 : (lamX K z).1.2.2 K.i1 = 2 / (c1 K z - cW K z) := rfl
  have hv2 : (lamX K z).1.2.2 K.i2 = 2 / (c2 K z - cW K z) := rfl
  have hvL : (lamX K z).1.2.1 K.jL = 2 / (cL K z - cW K z) := rfl
  have hvl : (lamX K z).2 = -2 / (c1 K z - cW K z) ^ 2 := rfl
  rw [hv0, hvR, hv1, hv2, hvL, hvl]
  unfold genL cZ cA cN cp cq
  set J := cY K z + cD K z with hJdef
  rw [show cY K z = cH K z / (c1 K z - cW K z) from rfl]
  rw [show cH K z = c1 K z - cR K z from rfl]
  linear_combination gi

/-- **The generator of the observable is nonpositive** under the coefficient bounds of
`gen_le` (IG.tex 3581, 3608-3639). -/
theorem itoGen_phi_le {z : Pt nL nR} (hz : z ∈ capRegion K) {d r C : ℝ}
    (hα0 : 0 < K.α) (hα1 : K.α ≤ 1) (hq0 : 0 ≤ K.q) (hq4 : K.q ≤ 4)
    (hαd : K.α * (K.q / 4) ≤ d / 2) (hd : d = (2 + r) / 2) (hd0 : 0 ≤ d)
    (hp : cp K z ≤ K.B) (hB : 0 ≤ K.B) (hC : 0 ≤ C)
    (hqb : r - C * (cZ K z / (cN K z + cZ K z)) ≤ cq K z) (hb : K.b = 0 ∨ 1 ≤ K.b)
    (hCb : C ≤ 2 * K.α * K.b)
    (ha : K.a * ((cY K z + cD K z) ^ (1 - K.α) / 4 + (cY K z + cD K z)) ≤ K.α * d / 2) :
    InteractingSLE.Ito.itoGen (phi K) z (lamX K z) ≤ 0 := by
  have hU : 0 < cR K z - cW K z := hz.1
  have hH : 0 < cH K z := hz.2.1
  have hV : 0 < cW K z - cL K z := hz.2.2.1
  have h21 : 0 < c2 K z - c1 K z := hz.2.2.2
  have h1 : 0 < c1 K z - cW K z := by unfold cH at hH; linarith
  have hb0 : 0 ≤ K.b := by rcases hb with h | h <;> linarith
  have hZ : 0 ≤ cZ K z := div_nonneg hU.le hH.le
  have hYZ : cY K z * (1 + cZ K z) = 1 := by
    have hH' : c1 K z - cR K z ≠ 0 := hH.ne'
    have h1' : c1 K z - cW K z ≠ 0 := h1.ne'
    unfold cY cZ cH
    rw [div_mul_eq_mul_div, div_eq_one_iff_eq h1', one_add_div hH']
    field_simp
    ring
  have hAZ : cZ K z < cA K z := by
    unfold cZ cA
    exact (div_lt_div_iff_of_pos_right hH).2 (by linarith)
  have hN : 1 < cN K z := by
    unfold cN
    exact (one_lt_div hH).2 (by unfold cH; linarith)
  have hg := gen_le (a := K.a) (α := K.α) (ib := K.q / 4) (d := d) (r := r) (C := C)
    (B := K.B) (b := K.b) (Y := cY K z) (Z := cZ K z) (A := cA K z) (N := cN K z)
    (p := cp K z) (q := cq K z) (by positivity) (by linarith) hα0 hα1 hαd hd hd0 hZ hYZ
    hAZ hN hp hB hC hqb hb hCb ha
  have hM : 0 < (cR K z - cW K z) * (c1 K z - cW K z) / 2 := div_pos (mul_pos hU h1) two_pos
  have hE : 0 ≤ cE K z := (Real.exp_pos _).le
  have hprod : InteractingSLE.Ito.itoGen (phi K) z (lamX K z) *
      ((cR K z - cW K z) * (c1 K z - cW K z) / 2) ≤ 0 := by
    rw [itoGen_phi_eq K hz hα0 hB hb0 hq0]
    exact mul_nonpos_of_nonneg_of_nonpos hE hg
  by_contra hc
  have := mul_pos (not_le.mp hc) hM
  linarith

end IGBlueprint.Lib.N10_1
