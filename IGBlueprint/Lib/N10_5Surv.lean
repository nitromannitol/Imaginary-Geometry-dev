import IGBlueprint.Lib.N10_5Safe

/-!
# Node 10.5, case (d): the group test

For a right total `r > -2` the stage dies only when the driver meets the nearest right point `V₀`
while the outer right point `P` is still apart. With `D = P - V₀` (the diameter of the right group),
`Y = P - W` and `G = P - M` (`M` the nearest left point), the test

`F = D^p · (Y^{-a} + (x G)^{-a})^{p/a} · G^ε`

has nonpositive generator wherever the group is small seen from the driver, `D ≤ q₀ Y`, uniformly in
the positions and for every `0 < q ≤ 4`. At death `D/Y → 1`.

* `sobs`: the test in the coordinates `(Γ, VL, VR, y)` of node 2.6 (written as an exponential);
* `contDiffAt_sobs`, `partialFst_sobs`, `partialSndSnd_sobs`: its smoothness and derivatives;
* `sdrift_le`: the real inequality behind the generator bound;
* `itoGen_sobs_le`: **the generator is nonpositive** at the coordinate density.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Finset

namespace IGBlueprint.Lib.N10_5

open N2_6

/-- The parameters of the group test. -/
structure SData (nL nR : ℕ) where
  q : ℝ
  p : ℝ
  a : ℝ
  x : ℝ
  ε : ℝ
  iP : Fin nR
  i0 : Fin nR
  jM : Fin nL

variable {nL nR : ℕ} (S : SData nL nR)

def sW (z : Co nL nR × ℝ) : ℝ := z.1.1 + Real.sqrt S.q * z.2
def sP (z : Co nL nR × ℝ) : ℝ := z.1.2.2 S.iP
def s0 (z : Co nL nR × ℝ) : ℝ := z.1.2.2 S.i0
def sM (z : Co nL nR × ℝ) : ℝ := z.1.2.1 S.jM
def sD (z : Co nL nR × ℝ) : ℝ := sP S z - s0 S z
def sY (z : Co nL nR × ℝ) : ℝ := sP S z - sW S z
def sG (z : Co nL nR × ℝ) : ℝ := sP S z - sM S z
def sS (z : Co nL nR × ℝ) : ℝ := sY S z ^ (-S.a) + (S.x * sG S z) ^ (-S.a)
def slam (z : Co nL nR × ℝ) : ℝ := sY S z ^ (-S.a) / sS S z

/-- **The group test.** -/
def sobs (z : Co nL nR × ℝ) : ℝ :=
  Real.exp (S.p * Real.log (sD S z) + S.p / S.a * Real.log (sS S z) + S.ε * Real.log (sG S z))

/-- The open region of smoothness. -/
def sRegion : Set (Co nL nR × ℝ) := {z | 0 < sD S z ∧ 0 < sY S z ∧ 0 < sG S z}

/-! ### Scalar derivatives -/

theorem hasDerivAt_logLin {c b : ℝ} (hc : 0 < c) :
    HasDerivAt (fun t : ℝ => Real.log (c + t * b)) (b / c) 0 := by
  have h : HasDerivAt (fun t : ℝ => c + t * b) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add c
  have := h.log (by simp [hc.ne'])
  simpa using this

theorem hasDerivAt_rpowLin {c b e : ℝ} (hc : 0 < c) :
    HasDerivAt (fun t : ℝ => (c + t * b) ^ e) (b * (e * c ^ (e - 1))) 0 := by
  have h : HasDerivAt (fun t : ℝ => c + t * b) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add c
  have := h.rpow_const (p := e) (Or.inl (by simp [hc.ne']))
  simp only [zero_mul, add_zero] at this
  exact this.congr_deriv (by ring)

theorem rpow_sub_one_div {c e : ℝ} (hc : 0 < c) : c ^ (e - 1) = c ^ e / c :=
  Real.rpow_sub_one hc.ne' e

/-- The derivative of the middle factor along a line. -/
theorem hasDerivAt_midLin {p a x Y G β γ : ℝ} (ha : 0 < a) (hx : 0 < x) (hY : 0 < Y)
    (hG : 0 < G) :
    HasDerivAt (fun t : ℝ => p / a * Real.log ((Y + t * β) ^ (-a) + (x * (G + t * γ)) ^ (-a)))
      (-p * (Y ^ (-a) / (Y ^ (-a) + (x * G) ^ (-a)) * β / Y +
        (x * G) ^ (-a) / (Y ^ (-a) + (x * G) ^ (-a)) * γ / G)) 0 := by
  have hxG : 0 < x * G := mul_pos hx hG
  have h1 := hasDerivAt_rpowLin (c := Y) (b := β) (e := -a) hY
  have h2 := hasDerivAt_rpowLin (c := x * G) (b := x * γ) (e := -a) hxG
  have h2' : HasDerivAt (fun t : ℝ => (x * (G + t * γ)) ^ (-a))
      (x * γ * (-a * (x * G) ^ (-a - 1))) 0 :=
    h2.congr_of_eventuallyEq (Eventually.of_forall fun t => by ring_nf)
  have hS0 : 0 < Y ^ (-a) + (x * G) ^ (-a) :=
    add_pos (Real.rpow_pos_of_pos hY _) (Real.rpow_pos_of_pos hxG _)
  have hsum : HasDerivAt (fun t : ℝ => (Y + t * β) ^ (-a) + (x * (G + t * γ)) ^ (-a))
      (β * (-a * Y ^ (-a - 1)) + x * γ * (-a * (x * G) ^ (-a - 1))) 0 := h1.add h2'
  have e0 : (Y + 0 * β) ^ (-a) + (x * (G + 0 * γ)) ^ (-a) = Y ^ (-a) + (x * G) ^ (-a) := by
    simp
  have hlog := hsum.log (by show (Y + 0 * β) ^ (-a) + (x * (G + 0 * γ)) ^ (-a) ≠ 0
                            rw [e0]; exact hS0.ne')
  have hfin := hlog.const_mul (p / a)
  beta_reduce at hfin
  rw [e0] at hfin
  refine hfin.congr_deriv ?_
  rw [rpow_sub_one_div hY, rpow_sub_one_div hxG]
  field_simp
  ring

/-! ### Smoothness -/

theorem contDiff_sW {n : WithTop ℕ∞} : ContDiff ℝ n (sW S) :=
  (contDiff_fst.fst).add (contDiff_const.mul contDiff_snd)

theorem contDiff_sP {n : WithTop ℕ∞} : ContDiff ℝ n (sP S) := contDiff_VR S.iP
theorem contDiff_s0 {n : WithTop ℕ∞} : ContDiff ℝ n (s0 S) := contDiff_VR S.i0
theorem contDiff_sM {n : WithTop ℕ∞} : ContDiff ℝ n (sM S) := contDiff_VL S.jM
theorem contDiff_sD {n : WithTop ℕ∞} : ContDiff ℝ n (sD S) := (contDiff_sP S).sub (contDiff_s0 S)
theorem contDiff_sY {n : WithTop ℕ∞} : ContDiff ℝ n (sY S) := (contDiff_sP S).sub (contDiff_sW S)
theorem contDiff_sG {n : WithTop ℕ∞} : ContDiff ℝ n (sG S) := (contDiff_sP S).sub (contDiff_sM S)

theorem sS_pos (hx : 0 < S.x) {z : Co nL nR × ℝ} (hz : z ∈ sRegion S) : 0 < sS S z :=
  add_pos (Real.rpow_pos_of_pos hz.2.1 _) (Real.rpow_pos_of_pos (mul_pos hx hz.2.2) _)

theorem contDiffAt_sobs (hx : 0 < S.x) {z : Co nL nR × ℝ} (hz : z ∈ sRegion S)
    {n : WithTop ℕ∞} : ContDiffAt ℝ n (sobs S) z := by
  have hY := (contDiff_sY S (n := n)).contDiffAt.rpow_const_of_ne (p := -S.a) (x := z) hz.2.1.ne'
  have hG' := ((contDiff_const (c := S.x)).mul (contDiff_sG S (n := n))).contDiffAt.rpow_const_of_ne
    (p := -S.a) (x := z) (mul_pos hx hz.2.2).ne'
  have hS : ContDiffAt ℝ n (sS S) z := hY.add hG'
  have h1 := ((contDiff_sD S (n := n)).contDiffAt.log hz.1.ne').const_smul S.p
  have h2 := (hS.log (sS_pos S hx hz).ne').const_smul (S.p / S.a)
  have h3 := ((contDiff_sG S (n := n)).contDiffAt.log hz.2.2.ne').const_smul S.ε
  exact Real.contDiff_exp.contDiffAt.comp z (((h1.add h2).add h3).congr_of_eventuallyEq
    (Eventually.of_forall fun w => by simp [smul_eq_mul]))

theorem isOpen_sRegion : IsOpen (sRegion S) :=
  (isOpen_lt continuous_const (contDiff_sD S (n := 0)).continuous).inter
    ((isOpen_lt continuous_const (contDiff_sY S (n := 0)).continuous).inter
    (isOpen_lt continuous_const (contDiff_sG S (n := 0)).continuous))

/-! ### First derivatives -/

theorem one_sub_slam (hx : 0 < S.x) {z : Co nL nR × ℝ} (hz : z ∈ sRegion S) :
    1 - slam S z = (S.x * sG S z) ^ (-S.a) / sS S z := by
  have h := (sS_pos S hx hz).ne'
  unfold slam
  field_simp
  unfold sS
  ring

/-- **The derivative along the coordinates.** -/
theorem partialFst_sobs (ha : 0 < S.a) (hx : 0 < S.x) {z : Co nL nR × ℝ} (hz : z ∈ sRegion S)
    (v : Co nL nR) :
    InteractingSLE.Ito.partialFst (sobs S) z v = sobs S z *
      (S.p * (v.2.2 S.iP - v.2.2 S.i0) / sD S z -
        S.p * (slam S z * (v.2.2 S.iP - v.1) / sY S z +
          (1 - slam S z) * (v.2.2 S.iP - v.2.1 S.jM) / sG S z) +
        S.ε * (v.2.2 S.iP - v.2.1 S.jM) / sG S z) := by
  refine InteractingSLE.Ito.partialFst_eq_of_hasDerivAt
    ((contDiffAt_sobs S hx hz (n := 1)).differentiableAt one_ne_zero) ?_
  set bD := v.2.2 S.iP - v.2.2 S.i0
  set bY := v.2.2 S.iP - v.1
  set bG := v.2.2 S.iP - v.2.1 S.jM
  have hline : ∀ t : ℝ, sobs S (z.1 + t • v, z.2) = Real.exp (S.p * Real.log (sD S z + t * bD) +
      S.p / S.a * Real.log ((sY S z + t * bY) ^ (-S.a) + (S.x * (sG S z + t * bG)) ^ (-S.a)) +
      S.ε * Real.log (sG S z + t * bG)) := fun t => by
    have e1 : sD S (z.1 + t • v, z.2) = sD S z + t * bD := by
      simp only [sD, sP, s0, Prod.snd_add, Prod.smul_snd, Prod.smul_fst,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, bD]
      ring
    have e2 : sY S (z.1 + t • v, z.2) = sY S z + t * bY := by
      simp only [sY, sP, sW, Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, bY]
      ring
    have e3 : sG S (z.1 + t • v, z.2) = sG S z + t * bG := by
      simp only [sG, sP, sM, Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, bG]
      ring
    simp only [sobs, sS, e1, e2, e3]
  have h1 := (hasDerivAt_logLin (b := bD) hz.1).const_mul S.p
  have h2 := hasDerivAt_midLin (p := S.p) (β := bY) (γ := bG) ha hx hz.2.1 hz.2.2
  have h3 := (hasDerivAt_logLin (b := bG) hz.2.2).const_mul S.ε
  have hsum := (h1.add h2).add h3
  have hexp := hsum.exp
  refine (hexp.congr_of_eventuallyEq (Eventually.of_forall fun t => hline t)).congr_deriv ?_
  simp only [Pi.add_apply, zero_mul, add_zero]
  rw [one_sub_slam S hx hz]
  simp only [sobs, slam, sS]
  ring

/-- The vertical derivative at every point of the region. -/
theorem hasDerivAt_vert_sobs (ha : 0 < S.a) (hx : 0 < S.x) {w : Co nL nR × ℝ}
    (hw : w ∈ sRegion S) :
    HasDerivAt (fun y : ℝ => sobs S (w.1, y))
      (Real.sqrt S.q * S.p * sobs S w * slam S w / sY S w) w.2 := by
  have hline : ∀ t : ℝ, sobs S (w.1, w.2 + t) = Real.exp (S.p * Real.log (sD S w) +
      S.p / S.a * Real.log ((sY S w + t * (-Real.sqrt S.q)) ^ (-S.a) +
        (S.x * (sG S w + t * 0)) ^ (-S.a)) + S.ε * Real.log (sG S w)) := fun t => by
    have e2 : sY S (w.1, w.2 + t) = sY S w + t * (-Real.sqrt S.q) := by
      simp only [sY, sP, sW]
      ring
    simp only [sobs, sS, e2, mul_zero, add_zero]
    rfl
  have h2 := hasDerivAt_midLin (p := S.p) (β := -Real.sqrt S.q) (γ := 0) ha hx hw.2.1 hw.2.2
  have hsum := ((h2.const_add (S.p * Real.log (sD S w))).add_const (S.ε * Real.log (sG S w))).exp
  have h0 : HasDerivAt (fun t => sobs S (w.1, w.2 + t))
      (Real.sqrt S.q * S.p * sobs S w * slam S w / sY S w) 0 := by
    refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun t => hline t)).congr_deriv ?_
    simp only [zero_mul, add_zero, mul_zero, sobs, slam, sS]
    ring
  have h0' : HasDerivAt (fun t => sobs S (w.1, w.2 + t))
      (Real.sqrt S.q * S.p * sobs S w * slam S w / sY S w) (w.2 - w.2) := by
    rw [sub_self]; exact h0
  have h1 := h0'.comp_sub_const w.2 w.2
  exact h1.congr_of_eventuallyEq (Eventually.of_forall fun y => by simp)

theorem partialSnd_sobs (ha : 0 < S.a) (hx : 0 < S.x) {w : Co nL nR × ℝ} (hw : w ∈ sRegion S) :
    InteractingSLE.Ito.partialSnd (sobs S) w =
      Real.sqrt S.q * S.p * sobs S w * slam S w / sY S w :=
  InteractingSLE.Ito.partialSnd_eq_of_hasDerivAt
    ((contDiffAt_sobs S hx hw (n := 1)).differentiableAt one_ne_zero)
    (hasDerivAt_vert_sobs S ha hx hw)

/-! ### The second vertical derivative -/

theorem hasDerivAt_sY_vert (z : Co nL nR × ℝ) :
    HasDerivAt (fun y : ℝ => sY S (z.1, y)) (-Real.sqrt S.q) z.2 := by
  have h : HasDerivAt (fun y : ℝ => sP S z - z.1.1 - Real.sqrt S.q * y) (-Real.sqrt S.q) z.2 := by
    simpa using ((hasDerivAt_id z.2).const_mul (Real.sqrt S.q)).const_sub (sP S z - z.1.1)
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  simp only [sY, sP, sW]
  ring

theorem hasDerivAt_slam_vert (hx : 0 < S.x) {z : Co nL nR × ℝ} (hz : z ∈ sRegion S) :
    HasDerivAt (fun y : ℝ => slam S (z.1, y))
      (S.a * Real.sqrt S.q * slam S z * (1 - slam S z) / sY S z) z.2 := by
  have hY := hz.2.1
  have hS := sS_pos S hx hz
  have hYr : HasDerivAt (fun y : ℝ => sY S (z.1, y) ^ (-S.a))
      (-Real.sqrt S.q * (-S.a) * sY S z ^ (-S.a - 1)) z.2 :=
    (hasDerivAt_sY_vert S z).rpow_const (p := -S.a) (Or.inl hY.ne')
  have hGc : ∀ y : ℝ, sG S (z.1, y) = sG S z := fun y => rfl
  have hden : HasDerivAt (fun y : ℝ => sY S (z.1, y) ^ (-S.a) + (S.x * sG S z) ^ (-S.a))
      (-Real.sqrt S.q * (-S.a) * sY S z ^ (-S.a - 1)) z.2 := hYr.add_const _
  have hq := hYr.div hden (by
    show sY S (z.1, z.2) ^ (-S.a) + (S.x * sG S z) ^ (-S.a) ≠ 0
    exact hS.ne')
  refine (hq.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).congr_deriv ?_
  · simp only [slam, sS, hGc, Pi.div_apply]
  · rw [one_sub_slam S hx hz]
    show _ = S.a * Real.sqrt S.q * (sY S z ^ (-S.a) / sS S z) * ((S.x * sG S z) ^ (-S.a) / sS S z) /
      sY S z
    rw [rpow_sub_one_div hY]
    have hS' : sY S (z.1, z.2) ^ (-S.a) + (S.x * sG S z) ^ (-S.a) = sS S z := rfl
    rw [hS']
    field_simp
    unfold sS
    ring

/-- **The second vertical derivative.** -/
theorem partialSndSnd_sobs (hq0 : 0 ≤ S.q) (ha : 0 < S.a) (hx : 0 < S.x) {z : Co nL nR × ℝ}
    (hz : z ∈ sRegion S) :
    InteractingSLE.Ito.partialSndSnd (sobs S) z = S.q * S.p * sobs S z *
      (S.p * slam S z ^ 2 + S.a * slam S z * (1 - slam S z) + slam S z) / sY S z ^ 2 := by
  have hY := hz.2.1
  refine InteractingSLE.Ito.partialSndSnd_eq_of_hasDerivAt (contDiffAt_sobs S hx hz)
    (g := fun y => Real.sqrt S.q * S.p * sobs S (z.1, y) * slam S (z.1, y) * (sY S (z.1, y))⁻¹)
    ?_ ?_
  · have hopen : ∀ᶠ y in 𝓝 z.2, ((z.1, y) : Co nL nR × ℝ) ∈ sRegion S := by
      have hc : Continuous fun y : ℝ => ((z.1, y) : Co nL nR × ℝ) :=
        continuous_const.prodMk continuous_id
      exact hc.continuousAt.preimage_mem_nhds ((isOpen_sRegion S).mem_nhds hz)
    filter_upwards [hopen] with y hy
    rw [partialSnd_sobs S ha hx hy, div_eq_mul_inv]
  · have h1 := ((hasDerivAt_vert_sobs S ha hx hz).const_mul (Real.sqrt S.q * S.p)).mul
      (hasDerivAt_slam_vert S hx hz)
    have h2 := h1.mul ((hasDerivAt_sY_vert S z).inv hY.ne')
    refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun y => by
      simp only [Pi.mul_apply, Pi.inv_apply])).congr_deriv ?_
    have e : (z.1, z.2) = z := rfl
    simp only [Pi.mul_apply, Pi.inv_apply, e]
    have hsq : Real.sqrt S.q ^ 2 = S.q := Real.sq_sqrt hq0
    set s := Real.sqrt S.q with hs
    rw [← hsq]
    field_simp

/-! ### The real inequality -/

/-- **The drift inequality of the group test**, in the reduced variables `u = Y/(V₀ - W)`,
`w = Y/(W - M)`, the weighted right sum `Sρ = Σ ρᵢ Y/(Vᵢ - W)` and the weighted left sum
`Lt = Σ ρⱼ (W - M)/(W - Vⱼ)`. -/
theorem sdrift_le {p a ε q l u w Sρ Lt r A Bc m q0 η0 : ℝ} (hp : 0 < p) (ha : 0 ≤ a)
    (hε : 0 ≤ ε) (hq : 0 < q) (hq4 : q ≤ 4) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hu1 : 1 ≤ u)
    (hu2 : u ≤ 1 + 2 * q0) (hw : 0 ≤ w) (hA : 0 ≤ A) (hB : 0 ≤ Bc) (hη : 0 ≤ η0)
    (hS : r - A * (u - 1) ≤ Sρ) (hL : Lt ≤ Bc) (hlw : l * w ≤ η0 * (w + 1))
    (hm0 : 0 < m) (hm2 : m ≤ 2) (hmr : m ≤ 2 + r) (hAq : 16 * (A * q0) ≤ m) (hpm : 16 * p ≤ m)
    (ham : 16 * a ≤ m) (hηm : 16 * ((Bc + 2) * η0) ≤ m) (hεm : 16 * ε ≤ p * m) :
    p * (-2 * u - l * (2 + Sρ) + l * w * Lt - 2 * w * (1 - l) +
      q / 2 * (p * l ^ 2 + a * l * (1 - l) + l)) + 2 * ε * w ≤ 0 := by
  -- the terms in `w`
  have hlwB : l * w * Lt ≤ l * w * Bc := mul_le_mul_of_nonneg_left hL (mul_nonneg hl0 hw)
  have hηp : p * (2 * η0 * (Bc + 2)) ≤ p * (m / 8) :=
    mul_le_mul_of_nonneg_left (by linarith) hp.le
  have hgrp : p * (l * w * Lt - 2 * w * (1 - l)) + 2 * ε * w ≤ p * m / 4 := by
    have e : -2 * w * (1 - l) = -2 * w + 2 * (l * w) := by ring
    rcases le_or_gt w 1 with hw1 | hw1
    · have hlw2 : l * w ≤ 2 * η0 := by
        have := mul_le_mul_of_nonneg_left (show w + 1 ≤ 2 by linarith) hη
        linarith
      have hB2 : l * w * Bc ≤ 2 * η0 * Bc := mul_le_mul_of_nonneg_right hlw2 hB
      have h1 : l * w * Lt - 2 * w * (1 - l) ≤ 2 * η0 * (Bc + 2) := by
        linarith [hlwB, hB2, e, hlw2, hw]
      have h1' := mul_le_mul_of_nonneg_left h1 hp.le
      have h2 : 2 * ε * w ≤ 2 * ε * 1 := mul_le_mul_of_nonneg_left hw1 (by linarith)
      have e8 : p * (m / 8) = p * m / 8 := by ring
      linarith
    · have hw0 : 0 < w := by linarith
      have hl2 : l ≤ 2 * η0 := by
        have h5 : η0 * (w + 1) ≤ η0 * (2 * w) :=
          mul_le_mul_of_nonneg_left (by linarith) hη
        have h6 : l * w ≤ 2 * η0 * w := by linarith
        exact le_of_mul_le_mul_right h6 hw0
      have h7 : l * w * Bc ≤ 2 * η0 * w * Bc := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl2 hw) hB
        linarith
      have h8 : l * w ≤ 2 * η0 * w := mul_le_mul_of_nonneg_right hl2 hw
      have e4 : w * (2 * η0 * (Bc + 2) - 2) = 2 * η0 * w * Bc + 2 * (2 * η0 * w) - 2 * w := by
        ring
      have h1 : l * w * Lt - 2 * w * (1 - l) ≤ w * (2 * η0 * (Bc + 2) - 2) := by
        linarith [hlwB, h7, h8, e, e4]
      have h9 : p * (2 * η0 * (Bc + 2) - 2) + 2 * ε ≤ 0 := by
        have hX : 2 * η0 * (Bc + 2) ≤ 1 / 4 := by
          have : 2 * η0 * (Bc + 2) = 2 * ((Bc + 2) * η0) := by ring
          linarith
        have hpX : p * (2 * η0 * (Bc + 2)) ≤ p * (1 / 4) := mul_le_mul_of_nonneg_left hX hp.le
        have hpm2 : p * m ≤ p * 2 := mul_le_mul_of_nonneg_left hm2 hp.le
        have e5 : p * (2 * η0 * (Bc + 2) - 2) = p * (2 * η0 * (Bc + 2)) - 2 * p := by ring
        linarith
      have h10 : w * (p * (2 * η0 * (Bc + 2) - 2) + 2 * ε) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hw h9
      have h1' := mul_le_mul_of_nonneg_left h1 hp.le
      have hpm4 : 0 ≤ p * m / 4 := by positivity
      have e6 : w * (p * (2 * η0 * (Bc + 2) - 2) + 2 * ε) =
          p * (w * (2 * η0 * (Bc + 2) - 2)) + 2 * ε * w := by ring
      linarith
  -- the main terms
  have hmain : -2 * u - l * (2 + Sρ) + q / 2 * (p * l ^ 2 + a * l * (1 - l) + l) ≤
      -m + 3 * m / 8 := by
    have h1 : l * (r - A * (u - 1)) ≤ l * Sρ := mul_le_mul_of_nonneg_left hS hl0
    have hl2 : l ^ 2 ≤ 1 := by
      have : l * l ≤ 1 * 1 := mul_le_mul hl1 hl1 hl0 zero_le_one
      rw [sq]; linarith
    have hpl : p * l ^ 2 ≤ p * 1 := mul_le_mul_of_nonneg_left hl2 hp.le
    have hll : l * (1 - l) ≤ 1 := by
      have : l * (1 - l) ≤ 1 * 1 := mul_le_mul hl1 (by linarith) (by linarith) zero_le_one
      linarith
    have hal : a * (l * (1 - l)) ≤ a * 1 := mul_le_mul_of_nonneg_left hll ha
    have hpos : 0 ≤ p * l ^ 2 + a * l * (1 - l) + l := by
      have h0 : 0 ≤ a * (l * (1 - l)) := mul_nonneg ha (mul_nonneg hl0 (by linarith))
      have h00 : 0 ≤ p * l ^ 2 := by positivity
      have e1 : a * l * (1 - l) = a * (l * (1 - l)) := by ring
      linarith
    have h2 : q / 2 * (p * l ^ 2 + a * l * (1 - l) + l) ≤
        2 * (p * l ^ 2 + a * l * (1 - l) + l) :=
      mul_le_mul_of_nonneg_right (by linarith) hpos
    have h3 : l * (A * (u - 1)) ≤ 2 * (A * q0) := by
      have h0 : 0 ≤ A * (u - 1) := mul_nonneg hA (by linarith)
      have : A * (u - 1) ≤ A * (2 * q0) := mul_le_mul_of_nonneg_left (by linarith) hA
      have : l * (A * (u - 1)) ≤ 1 * (A * (u - 1)) := mul_le_mul_of_nonneg_right hl1 h0
      linarith
    have h4 : -2 - l * r ≤ -m := by
      rcases le_or_gt 0 r with hr | hr
      · have : 0 ≤ l * r := mul_nonneg hl0 hr
        linarith
      · have : l * (-r) ≤ 1 * (-r) := mul_le_mul_of_nonneg_right hl1 (by linarith)
        linarith
    have e1 : a * l * (1 - l) = a * (l * (1 - l)) := by ring
    have e2 : l * (r - A * (u - 1)) = l * r - l * (A * (u - 1)) := by ring
    have e3 : l * (2 + Sρ) = 2 * l + l * Sρ := by ring
    linarith
  have hm' := mul_le_mul_of_nonneg_left hmain hp.le
  have e : p * (-2 * u - l * (2 + Sρ) + l * w * Lt - 2 * w * (1 - l) +
      q / 2 * (p * l ^ 2 + a * l * (1 - l) + l)) + 2 * ε * w =
      p * (-2 * u - l * (2 + Sρ) + q / 2 * (p * l ^ 2 + a * l * (1 - l) + l)) +
        (p * (l * w * Lt - 2 * w * (1 - l)) + 2 * ε * w) := by ring
  rw [e]
  have e7 : p * (-m + 3 * m / 8) = -(5 / 8) * (p * m) := by ring
  have hpm : 0 < p * m := mul_pos hp hm0
  have e9 : p * m / 4 = (1 / 4) * (p * m) := by ring
  linarith

/-- `λ Y ≤ x^a G`: the left weight of the test is small away from the group. -/
theorem slam_mul_le (ha1 : S.a ≤ 1) (hx : 0 < S.x) {z : Co nL nR × ℝ}
    (hz : z ∈ sRegion S) (hYG : sY S z ≤ sG S z) :
    slam S z * sY S z ≤ S.x ^ S.a * sG S z := by
  have hY := hz.2.1
  have hG := hz.2.2
  have hS := sS_pos S hx hz
  unfold slam
  rw [div_mul_eq_mul_div, div_le_iff₀ hS]
  have e1 : sY S z ^ (-S.a) * sY S z = sY S z ^ (1 - S.a) := by
    rw [Real.rpow_sub hY, Real.rpow_one, Real.rpow_neg hY.le]; field_simp
  have e2 : S.x ^ S.a * sG S z * (S.x * sG S z) ^ (-S.a) = sG S z ^ (1 - S.a) := by
    rw [Real.mul_rpow hx.le hG.le, Real.rpow_neg hx.le, Real.rpow_neg hG.le, Real.rpow_sub hG,
      Real.rpow_one]
    have : 0 < S.x ^ S.a := Real.rpow_pos_of_pos hx _
    have : 0 < sG S z ^ S.a := Real.rpow_pos_of_pos hG _
    field_simp
  have h3 : sY S z ^ (1 - S.a) ≤ sG S z ^ (1 - S.a) :=
    Real.rpow_le_rpow hY.le hYG (by linarith)
  have h4 : 0 ≤ S.x ^ S.a * sG S z * sY S z ^ (-S.a) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hx.le _) hG.le) (Real.rpow_nonneg hY.le _)
  unfold sS
  nlinarith

/-! ### The generator bound -/

/-- The time density of the coordinates with the given weights. -/
def sdens (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (z : Co nL nR × ℝ) : Co nL nR :=
  (∑ j, ρL j / (sW S z - z.1.2.1 j) + ∑ i, ρR i / (sW S z - z.1.2.2 i),
    fun j => 2 / (z.1.2.1 j - sW S z), fun i => 2 / (z.1.2.2 i - sW S z))

theorem slam_pos (hx : 0 < S.x) {z : Co nL nR × ℝ} (hz : z ∈ sRegion S) :
    0 < slam S z ∧ slam S z ≤ 1 := by
  have hS := sS_pos S hx hz
  have h1 : 0 < sY S z ^ (-S.a) := Real.rpow_pos_of_pos hz.2.1 _
  have h2 : 0 < (S.x * sG S z) ^ (-S.a) := Real.rpow_pos_of_pos (mul_pos hx hz.2.2) _
  refine ⟨div_pos h1 hS, (div_le_one hS).2 ?_⟩
  unfold sS
  linarith

/-- **The generator of the group test in reduced variables**: with `u = Y/(V₀ - W)`,
`w = Y/(W - M)`, `Sρ = Σ ρᵢ Y/(Vᵢ - W)` and `Lt = Σ ρⱼ (W - M)/(W - Vⱼ)`, at a state with the right
points in `[V₀, P]` beyond the driver and the left points at or left of `M` before it. -/
theorem itoGen_sobs_red (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (hq : 0 ≤ S.q) (ha : 0 < S.a)
    (ha1 : S.a ≤ 1) (hx : 0 < S.x) {z : Co nL nR × ℝ} (hz : z ∈ sRegion S)
    (hR : ∀ i, s0 S z ≤ z.1.2.2 i ∧ z.1.2.2 i ≤ sP S z) (h0W : sW S z < s0 S z)
    (hL : ∀ j, z.1.2.1 j ≤ sM S z) (hMW : sM S z < sW S z) :
    ∃ u w Sρ Lt : ℝ, InteractingSLE.Ito.itoGen (sobs S) z (sdens S ρL ρR z) =
      sobs S z / sY S z ^ 2 * (S.p * (-2 * u - slam S z * (2 + Sρ) + slam S z * w * Lt -
        2 * w * (1 - slam S z) + S.q / 2 * (S.p * slam S z ^ 2 + S.a * slam S z * (1 - slam S z) +
          slam S z)) + 2 * S.ε * w) ∧
      1 ≤ u ∧ u * (sY S z - sD S z) = sY S z ∧ 0 ≤ w ∧
      (∑ i, ρR i) - (∑ i, |ρR i|) * (u - 1) ≤ Sρ ∧ Lt ≤ ∑ j, |ρL j| ∧
      slam S z * w ≤ S.x ^ S.a * (w + 1) := by
  have hY := hz.2.1
  set W := sW S z with hW
  set Y := sY S z with hYd
  set V0W := s0 S z - W with hV0W
  set d0 := W - sM S z with hd0
  have hV0 : 0 < V0W := sub_pos.2 h0W
  have hd0p : 0 < d0 := sub_pos.2 hMW
  have hDY : sD S z = Y - V0W := by simp only [sD, hYd, sY, hV0W, hW]; ring
  have hGY : sG S z = Y + d0 := by simp only [sG, hYd, sY, hd0, hW]; ring
  set u := Y / V0W with hu
  set w := Y / d0 with hw
  set Sρ := ∑ i, ρR i * (Y / (z.1.2.2 i - W)) with hSρ
  set Lt := ∑ j, ρL j * (d0 / (W - z.1.2.1 j)) with hLt
  set l := slam S z with hl
  -- the density
  have hgapR : ∀ i, V0W ≤ z.1.2.2 i - W ∧ z.1.2.2 i - W ≤ Y := fun i => by
    constructor
    · simp only [hV0W]; linarith [(hR i).1]
    · simp only [hYd, sY]; linarith [(hR i).2]
  have hgapL : ∀ j, d0 ≤ W - z.1.2.1 j := fun j => by simp only [hd0]; linarith [hL j]
  have hsumR : ∑ i, ρR i / (W - z.1.2.2 i) = -(Sρ / Y) := by
    rw [hSρ, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : 0 < z.1.2.2 i - W := lt_of_lt_of_le hV0 (hgapR i).1
    have h2 : W - z.1.2.2 i = -(z.1.2.2 i - W) := by ring
    rw [h2]
    field_simp
  have hsumL : ∑ j, ρL j / (W - z.1.2.1 j) = Lt / d0 := by
    rw [hLt, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : 0 < W - z.1.2.1 j := lt_of_lt_of_le hd0p (hgapL j)
    field_simp
  have hv1 : (sdens S ρL ρR z).1 = Lt / d0 - Sρ / Y := by
    simp only [sdens, ← hW, hsumR, hsumL]; ring
  have hvP : (sdens S ρL ρR z).2.2 S.iP = 2 / Y := by
    simp only [sdens, ← hW, hYd, sY, sP]
  have hv0 : (sdens S ρL ρR z).2.2 S.i0 = 2 / V0W := by
    simp only [sdens, ← hW, hV0W, s0]
  have hvM : (sdens S ρL ρR z).2.1 S.jM = -(2 / d0) := by
    simp only [sdens, ← hW, hd0, sM]
    rw [show z.1.2.1 S.jM - W = -(W - z.1.2.1 S.jM) by ring, div_neg]
  have hYV : V0W < Y := by
    have := hz.1
    rw [hDY] at this
    linarith
  -- the hypotheses of the real inequality
  have hu1 : 1 ≤ u := by rw [hu, le_div_iff₀ hV0]; linarith
  have hw0 : 0 ≤ w := div_nonneg hY.le hd0p.le
  have hS : (∑ i, ρR i) - (∑ i, |ρR i|) * (u - 1) ≤ Sρ := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib, hSρ]
    refine Finset.sum_le_sum fun i _ => ?_
    have hg := hgapR i
    have hpos : 0 < z.1.2.2 i - W := lt_of_lt_of_le hV0 hg.1
    have hc1 : 1 ≤ Y / (z.1.2.2 i - W) := by rw [le_div_iff₀ hpos]; linarith [hg.2]
    have hc2 : Y / (z.1.2.2 i - W) ≤ u := by
      rw [hu]; exact div_le_div_of_nonneg_left hY.le hV0 hg.1
    have hab : -|ρR i| * (Y / (z.1.2.2 i - W) - 1) ≤ ρR i * (Y / (z.1.2.2 i - W) - 1) :=
      mul_le_mul_of_nonneg_right (neg_abs_le _) (by linarith)
    have hab2 : |ρR i| * (Y / (z.1.2.2 i - W) - 1) ≤ |ρR i| * (u - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    have e1 : ρR i * (Y / (z.1.2.2 i - W) - 1) = ρR i * (Y / (z.1.2.2 i - W)) - ρR i := by ring
    have e2 : -|ρR i| * (Y / (z.1.2.2 i - W) - 1) = -(|ρR i| * (Y / (z.1.2.2 i - W) - 1)) := by
      ring
    linarith
  have hLB : Lt ≤ ∑ j, |ρL j| := by
    rw [hLt]
    refine Finset.sum_le_sum fun j _ => ?_
    have hpos : 0 < W - z.1.2.1 j := lt_of_lt_of_le hd0p (hgapL j)
    have ht0 : 0 ≤ d0 / (W - z.1.2.1 j) := div_nonneg hd0p.le hpos.le
    have ht1 : d0 / (W - z.1.2.1 j) ≤ 1 := (div_le_one hpos).2 (hgapL j)
    calc ρL j * (d0 / (W - z.1.2.1 j)) ≤ |ρL j| * (d0 / (W - z.1.2.1 j)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) ht0
      _ ≤ |ρL j| * 1 := mul_le_mul_of_nonneg_left ht1 (abs_nonneg _)
      _ = |ρL j| := mul_one _
  have hlw : l * w ≤ S.x ^ S.a * (w + 1) := by
    have h1 := slam_mul_le S ha1 hx hz (by rw [hGY]; linarith)
    rw [hGY] at h1
    rw [hw, show S.x ^ S.a * (Y / d0 + 1) = S.x ^ S.a * (Y + d0) / d0 by field_simp,
      mul_div_assoc', div_le_div_iff_of_pos_right hd0p]
    exact h1
  have huY : u * (sY S z - sD S z) = sY S z := by
    rw [hDY, show Y - (Y - V0W) = V0W by ring, hu]
    exact div_mul_cancel₀ Y hV0.ne'
  refine ⟨u, w, Sρ, Lt, ?_, hu1, huY, hw0, hS, hLB, hlw⟩
  -- the generator in the reduced variables
  unfold InteractingSLE.Ito.itoGen
  rw [partialFst_sobs S ha hx hz, partialSndSnd_sobs S hq ha hx hz, hv1, hvP, hv0, hvM,
    hDY, hGY]
  have key : sobs S z * (S.p * (2 / Y - 2 / V0W) / (Y - V0W) -
        S.p * (l * (2 / Y - (Lt / d0 - Sρ / Y)) / Y + (1 - l) * (2 / Y - -(2 / d0)) / (Y + d0)) +
        S.ε * (2 / Y - -(2 / d0)) / (Y + d0)) +
      1 / 2 * (S.q * S.p * sobs S z * (S.p * l ^ 2 + S.a * l * (1 - l) + l) / Y ^ 2) =
      sobs S z / Y ^ 2 * (S.p * (-2 * u - l * (2 + Sρ) + l * w * Lt - 2 * w * (1 - l) +
        S.q / 2 * (S.p * l ^ 2 + S.a * l * (1 - l) + l)) + 2 * S.ε * w) := by
    rw [hu, hw]
    have h1 : Y - V0W ≠ 0 := (sub_pos.2 hYV).ne'
    have h2 : Y + d0 ≠ 0 := (add_pos hY hd0p).ne'
    field_simp
    ring
  rw [key]

/-- **The group test has nonpositive generator** at the coordinate density, at every state with
the right points in `[V₀, P]` beyond the driver, the left points at or left of `M` before it, and a
group small seen from the driver (`D ≤ q₀ Y`), for `0 < q ≤ 4` and a right total `r > -2`
(`m ≤ min 2 (2 + r)`), when the parameters are small. -/
theorem itoGen_sobs_le (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) {m q0 : ℝ} (hq : 0 < S.q)
    (hq4 : S.q ≤ 4) (hp : 0 < S.p) (ha : 0 < S.a) (ha1 : S.a ≤ 1) (hx : 0 < S.x)
    (hε : 0 ≤ S.ε) (hm0 : 0 < m) (hm2 : m ≤ 2) (hmr : m ≤ 2 + ∑ i, ρR i) (hq00 : 0 ≤ q0)
    (hq0 : q0 ≤ 1 / 2) (hAq : 16 * ((∑ i, |ρR i|) * q0) ≤ m) (hpm : 16 * S.p ≤ m)
    (ham : 16 * S.a ≤ m) (hηm : 16 * (((∑ j, |ρL j|) + 2) * S.x ^ S.a) ≤ m)
    (hεm : 16 * S.ε ≤ S.p * m) {z : Co nL nR × ℝ} (hz : z ∈ sRegion S)
    (hR : ∀ i, s0 S z ≤ z.1.2.2 i ∧ z.1.2.2 i ≤ sP S z) (h0W : sW S z < s0 S z)
    (hL : ∀ j, z.1.2.1 j ≤ sM S z) (hMW : sM S z < sW S z) (hQ : sD S z ≤ q0 * sY S z) :
    InteractingSLE.Ito.itoGen (sobs S) z (sdens S ρL ρR z) ≤ 0 := by
  obtain ⟨u, w, Sρ, Lt, he, hu1, huY, hw0, hS, hLB, hlw⟩ :=
    itoGen_sobs_red S ρL ρR hq.le ha ha1 hx hz hR h0W hL hMW
  rw [he]
  refine mul_nonpos_of_nonneg_of_nonpos (div_nonneg (Real.exp_pos _).le (sq_nonneg _)) ?_
  obtain ⟨hl0, hl1⟩ := slam_pos S hx hz
  have hY := hz.2.1
  have hu2 : u ≤ 1 + 2 * q0 := by
    have hYD : (1 - q0) * sY S z ≤ sY S z - sD S z := by linarith
    have h1 : u * ((1 - q0) * sY S z) ≤ sY S z := by
      have := mul_le_mul_of_nonneg_left hYD (by linarith : (0 : ℝ) ≤ u)
      linarith
    have h2 : u * (1 - q0) ≤ 1 := by
      have : u * (1 - q0) * sY S z ≤ 1 * sY S z := by linarith
      exact le_of_mul_le_mul_right this hY
    nlinarith
  exact sdrift_le hp ha.le hε hq hq4 hl0.le hl1 hu1 hu2 hw0
    (Finset.sum_nonneg fun i _ => abs_nonneg _) (Finset.sum_nonneg fun j _ => abs_nonneg _)
    (Real.rpow_nonneg hx.le _) hS hLB hlw hm0 hm2 hmr hAq hpm ham hηm hεm

/-! ### The state at death -/

open scoped NNReal ENNReal in
/-- **At a finite lifetime the driver sits at the nearest right point while the outer one is
apart**, so `D/Y = 1` there: on a path with continuous coordinates, left sums `> -2` at or right of
every left mark and right total `> -2`. -/
theorem death_group {Ω : Type*} {S' : Proc Ω nL nR} {ω : Ω} (h : S'.Path ω)
    (hW : Continuous fun t => S'.W t ω) (hVL : ∀ j, Continuous fun t => S'.VL j t ω)
    (hVR : ∀ i, Continuous fun t => S'.VR i t ω)
    (hord : InteractingSLE.IsOrderedForceWord S'.xL S'.xR)
    (hcum : ∀ j, -2 < ∑ i ∈ Finset.univ.filter (fun i => S'.xL j ≤ S'.xL i), S'.ρL i)
    (hr : -2 < ∑ i, S'.ρR i) {i0 iP : Fin nR} (hi0 : ∀ i, i0 ≤ i) (hiP : ∀ i, i ≤ iP)
    {T : ℝ≥0} (hT0 : 0 < T) (hT : (T : ℝ≥0∞) = S'.ζ ω) :
    S'.VR i0 T ω = S'.W T ω ∧ S'.W T ω < S'.VR iP T ω := by
  have hltT : ∀ t : ℝ≥0, t < T → (t : ℝ≥0∞) < S'.ζ ω := fun t ht => by
    rw [← hT]; exact_mod_cast ht
  have hpath := h
  obtain ⟨-, -, -, -, -, -, -, -, hwR, hmono, -, -, -, -, -, -, -, -, -, hthr⟩ := hpath
  have hlim : Tendsto (fun t => (S'.W t ω, fun j => S'.VL j t ω, fun i => S'.VR i t ω))
      (𝓝[<] T) (𝓝 (S'.W T ω, fun j => S'.VL j T ω, fun i => S'.VR i T ω)) :=
    ((hW.prodMk ((continuous_pi hVL).prodMk (continuous_pi hVR))).tendsto T).mono_left
      nhdsWithin_le_nhds
  have hWR : ∀ i, S'.W T ω ≤ S'.VR i T ω := fun i =>
    le_at_of_lt hW (hVR i) hT0 fun t _ ht => hwR t (hltT t ht) i
  have hmon : ∀ i j, i ≤ j → S'.VR i T ω ≤ S'.VR j T ω := fun i j hij =>
    le_at_of_lt (hVR i) (hVR j) hT0 fun t _ ht => hmono t (hltT t ht) hij
  rcases hthr T hT0 hT _ _ _ hlim with hL | hR
  · exact (not_left_threshold_at h hW hVL hord hcum hT0 hltT hL).elim
  · -- some right point is at the driver
    have hex : ∃ i, S'.VR i T ω = S'.W T ω := by
      by_contra hno
      push Not at hno
      rw [Finset.filter_false_of_mem fun i _ => hno i, Finset.sum_empty] at hR
      norm_num at hR
    obtain ⟨i1, hi1⟩ := hex
    have h0 : S'.VR i0 T ω = S'.W T ω :=
      le_antisymm (hi1 ▸ hmon i0 i1 (hi0 i1)) (hWR i0)
    refine ⟨h0, lt_of_le_of_ne (hWR iP) fun hP => ?_⟩
    have hall : ∀ i, S'.VR i T ω = S'.W T ω := fun i =>
      le_antisymm (hP ▸ hmon i iP (hiP i)) (hWR i)
    rw [Finset.filter_true_of_mem fun i _ => hall i] at hR
    linarith

end IGBlueprint.Lib.N10_5
