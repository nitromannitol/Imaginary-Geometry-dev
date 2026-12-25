/-
The function of the one point estimate with force points, `Υ^{-d} (1 + sin arg(g w - W))` corrected
by the arguments towards the force points, its derivatives and the sign of its generator.
-/
import InteractingSLE.Spec.Ito.Dynkin
import QuantumZipper.Proofs.Thm11.ForwardClock

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.PrintedIV.AreaRate

open InteractingSLE InteractingSLE.Ito

/-- The state: `g_t(w)`, `log |g_t'(w)|`, the force points and the drift part of the driving
function. -/
abbrev St (nL nR : ℕ) : Type := ℂ × ℝ × (Fin nL → ℝ) × (Fin nR → ℝ) × ℝ

variable {nL nR : ℕ}

/-- The real part of `g_t(w) - W_t`. -/
def xof (κ : ℝ) (p : St nL nR × ℝ) : ℝ := p.1.1.re - (Real.sqrt κ * p.2 + p.1.2.2.2.2)

/-- The factor which does not depend on the Brownian variable. -/
def env (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (d M : ℝ) (q : St nL nR) : ℝ :=
  Real.exp (-d * Real.log q.1.im + d * q.2.1
    + (∑ i, |ρL i| / 2 * (Complex.log (q.1 - (q.2.2.1 i : ℂ))).im)
    - (∑ i, |ρR i| / 2 * (Complex.log (q.1 - (q.2.2.2.1 i : ℂ))).im)
    + M * q.1.im / 2)

/-- The function of the one point estimate. -/
def phi (κ : ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (d M : ℝ) (p : St nL nR × ℝ) : ℝ :=
  env ρL ρR d M p.1 * (1 + p.1.1.im / Real.sqrt (xof κ p ^ 2 + p.1.1.im ^ 2))

/-- The domain: `g_t(w)` in the upper half plane. -/
def dom (nL nR : ℕ) : Set (St nL nR × ℝ) := {p | 0 < p.1.1.im}

theorem isOpen_dom : IsOpen (dom nL nR) :=
  isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_fst.comp continuous_fst))

theorem contDiffOn_phi (κ : ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (d M : ℝ) :
    ContDiffOn ℝ 3 (phi κ ρL ρR d M) (dom nL nR) := by
  intro p hp
  refine ContDiffAt.contDiffWithinAt ?_
  have hp' : 0 < p.1.1.im := hp
  have hG : ContDiffAt ℝ 3 (fun p : St nL nR × ℝ => p.1.1) p := by fun_prop
  have hY : ContDiffAt ℝ 3 (fun p : St nL nR × ℝ => p.1.1.im) p :=
    Complex.imCLM.contDiff.contDiffAt.comp p hG
  have hX : ContDiffAt ℝ 3 (fun p : St nL nR × ℝ => xof κ p) p := by
    unfold xof
    have h1 : ContDiffAt ℝ 3 (fun p : St nL nR × ℝ => p.1.1.re) p :=
      Complex.reCLM.contDiff.contDiffAt.comp p hG
    exact h1.sub (by fun_prop)
  have harg : ∀ f : St nL nR × ℝ → ℝ, ContDiffAt ℝ 3 f p →
      ContDiffAt ℝ 3 (fun p => (Complex.log (p.1.1 - (f p : ℂ))).im) p := by
    intro f hf
    have h1 : ContDiffAt ℝ 3 (fun p => p.1.1 - (f p : ℂ)) p :=
      hG.sub (Complex.ofRealCLM.contDiff.contDiffAt.comp p hf)
    have h2 : p.1.1 - (f p : ℂ) ∈ Complex.slitPlane := by
      refine Complex.mem_slitPlane_iff.2 (Or.inr ?_)
      simpa using hp'.ne'
    have h3 := ((Complex.contDiffAt_log h2 (n := 3)).restrict_scalars ℝ).comp p h1
    exact Complex.imCLM.contDiff.contDiffAt.comp p h3
  have hq : xof κ p ^ 2 + p.1.1.im ^ 2 ≠ 0 := by positivity
  have hsq : ContDiffAt ℝ 3
      (fun p : St nL nR × ℝ => Real.sqrt (xof κ p ^ 2 + p.1.1.im ^ 2)) p :=
    ((hX.pow 2).add (hY.pow 2)).sqrt hq
  have hsq0 : Real.sqrt (xof κ p ^ 2 + p.1.1.im ^ 2) ≠ 0 := by
    rw [Real.sqrt_ne_zero']
    positivity
  unfold phi env
  refine ContDiffAt.mul ?_ (contDiffAt_const.add (hY.div hsq hsq0))
  refine ContDiffAt.exp ?_
  refine ((((contDiffAt_const.mul (hY.log hp'.ne')).add
    (contDiffAt_const.mul (by fun_prop))).add ?_).sub ?_).add
    ((contDiffAt_const.mul hY).div_const 2)
  · exact ContDiffAt.sum fun i _ => contDiffAt_const.mul (harg _ (by fun_prop))
  · exact ContDiffAt.sum fun i _ => contDiffAt_const.mul (harg _ (by fun_prop))

theorem partialFst_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E × ℝ → ℝ}
    {p : E × ℝ} {v : E} {c : ℝ} (hF : DifferentiableAt ℝ F p)
    (h : HasDerivAt (fun h : ℝ => F (p.1 + h • v, p.2)) c 0) : partialFst F p v = c := by
  have hl : HasDerivAt (fun h : ℝ => ((p.1 + h • v, p.2) : E × ℝ)) (v, 0) 0 := by
    have h1 : HasDerivAt (fun h : ℝ => p.1 + h • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p.1
    exact h1.prodMk (hasDerivAt_const 0 p.2)
  have h0 : ((p.1 + (0 : ℝ) • v, p.2) : E × ℝ) = p := by simp
  have h3 : HasFDerivAt F (fderiv ℝ F p) ((p.1 + (0 : ℝ) • v, p.2)) := by
    rw [h0]
    exact hF.hasFDerivAt
  have h2 := h3.comp_hasDerivAt (0 : ℝ) hl
  exact h2.unique h

theorem partialSndSnd_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E × ℝ → ℝ}
    {U : Set (E × ℝ)} (hU : IsOpen U) (hF : ContDiffOn ℝ 3 F U) {p : E × ℝ} (hp : p ∈ U)
    {g : ℝ → ℝ} {c : ℝ}
    (h1 : ∀ᶠ h in 𝓝 (0 : ℝ), HasDerivAt (fun h => F (p.1, p.2 + h)) (g h) h)
    (h2 : HasDerivAt g c 0) : partialSndSnd F p = c := by
  set e : E × ℝ := (0, 1) with he
  have hl : ∀ h : ℝ, HasDerivAt (fun h : ℝ => p + h • e) e h := by
    intro h
    simpa using ((hasDerivAt_id h).smul_const e).const_add p
  have hpe : ∀ h : ℝ, p + h • e = (p.1, p.2 + h) := by
    intro h
    ext <;> simp [he]
  have h0 : p + (0 : ℝ) • e = p := by simp
  have hmem : ∀ᶠ h in 𝓝 (0 : ℝ), p + h • e ∈ U := by
    have hc : ContinuousAt (fun h : ℝ => p + h • e) 0 := (hl 0).continuousAt
    exact hc.preimage_mem_nhds (by rw [h0]; exact hU.mem_nhds hp)
  have hg : g =ᶠ[𝓝 0] fun h => fderiv ℝ F (p + h • e) e := by
    filter_upwards [h1, hmem] with h hh hm
    have hd : DifferentiableAt ℝ F (p + h • e) :=
      (hF.contDiffAt (hU.mem_nhds hm)).differentiableAt (by norm_num)
    have h3 := hd.hasFDerivAt.comp_hasDerivAt h (hl h)
    have h4 : (F ∘ fun h => p + h • e) = fun h => F (p.1, p.2 + h) := by
      funext h
      simp [hpe]
    rw [h4] at h3
    exact hh.unique h3
  have hd2 : DifferentiableAt ℝ (fderiv ℝ F) p :=
    ((hF.contDiffAt (hU.mem_nhds hp)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)
  have h7 : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) p) (p + (0 : ℝ) • e) := by
    rw [h0]
    exact hd2.hasFDerivAt
  have h5 : HasDerivAt (fun h : ℝ => fderiv ℝ F (p + h • e)) (fderiv ℝ (fderiv ℝ F) p e) 0 :=
    h7.comp_hasDerivAt (0 : ℝ) (hl 0)
  have h6 : HasDerivAt (fun h : ℝ => fderiv ℝ F (p + h • e) e)
      (fderiv ℝ (fderiv ℝ F) p e e) 0 := by
    simpa using h5.clm_apply (hasDerivAt_const (0 : ℝ) e)
  exact (h6.congr_of_eventuallyEq hg).unique h2

/-- The sign of the generator, after the factor `env` is divided out. -/
theorem gen_scalar {κ d X Y r lam M T : ℝ} (hκ : 0 < κ) (hκ4 : κ < 4)
    (hd : d = min (4 - κ) (κ / 2) / 8) (hr : 0 < r) (hY : 0 < Y) (hr2 : r ^ 2 = X ^ 2 + Y ^ 2)
    (hT : 0 ≤ T) (hM : 0 ≤ M) (hlam : |lam| ≤ T + M) :
    (1 + Y / r) * (4 * d * Y ^ 2 / r ^ 4 - T * Y / r ^ 2 - M * Y / r ^ 2)
      + (-(4 * X ^ 2 * Y) / r ^ 5 + lam * X * Y / r ^ 3)
      + κ / 2 * (Y * (2 * X ^ 2 - Y ^ 2) / r ^ 5) ≤ 0 := by
  set s := Y / r with hs
  have hs0 : 0 ≤ s := by positivity
  have hXr : |X| ≤ r := abs_le_of_sq_le_sq (by nlinarith) hr.le
  have hs1 : s ≤ 1 := by
    rw [hs, div_le_one hr]
    nlinarith
  have hX2 : X ^ 2 = r ^ 2 * (1 - s ^ 2) := by
    rw [hs]
    field_simp
    linarith
  have hYs : Y = r * s := by
    rw [hs]
    field_simp
  have hd0 : 0 ≤ d := by
    rw [hd]
    exact div_nonneg (le_min (by linarith) (by linarith)) (by norm_num)
  have hd1 : 8 * d ≤ 4 - κ := by
    have := min_le_left (4 - κ) (κ / 2)
    rw [hd]
    linarith
  have hd2 : 8 * d ≤ κ / 2 := by
    have := min_le_right (4 - κ) (κ / 2)
    rw [hd]
    linarith
  have hlx : lam * X * Y / r ^ 3 ≤ (T + M) * s / r := by
    have h1 : lam * X ≤ (T + M) * r := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul hlam hXr (abs_nonneg _) (by linarith)
    have h2 : lam * X * Y / r ^ 3 ≤ (T + M) * r * Y / r ^ 3 := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hY.le) (by positivity)
    refine h2.trans (le_of_eq ?_)
    rw [hs]
    field_simp
  have e1 : (1 + s) * (4 * d * Y ^ 2 / r ^ 4 - T * Y / r ^ 2 - M * Y / r ^ 2)
      = (1 + s) * (4 * d * s ^ 2 / r ^ 2) - (1 + s) * ((T + M) * s / r) := by
    rw [hYs]
    field_simp
    ring
  have e2 : -(4 * X ^ 2 * Y) / r ^ 5 + κ / 2 * (Y * (2 * X ^ 2 - Y ^ 2) / r ^ 5)
      = s / r ^ 2 * ((κ - 4) * (1 - s ^ 2) - κ / 2 * s ^ 2) := by
    rw [hX2, hYs]
    field_simp
    ring
  have hmono : (T + M) * s / r ≤ (1 + s) * ((T + M) * s / r) := by
    have : 0 ≤ (T + M) * s / r := by
      have : 0 ≤ T + M := by linarith
      positivity
    exact le_mul_of_one_le_left this (by linarith)
  have hmain : (1 + s) * (4 * d * s ^ 2 / r ^ 2)
      + s / r ^ 2 * ((κ - 4) * (1 - s ^ 2) - κ / 2 * s ^ 2) ≤ 0 := by
    have e3 : (1 + s) * (4 * d * s ^ 2 / r ^ 2)
          + s / r ^ 2 * ((κ - 4) * (1 - s ^ 2) - κ / 2 * s ^ 2)
        = s / r ^ 2 * (4 * d * s * (1 + s) - (4 - κ) * (1 - s ^ 2) - κ / 2 * s ^ 2) := by
      field_simp
      ring
    rw [e3]
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
    have h1 : 4 * d * s * (1 + s) ≤ 8 * d := by nlinarith [mul_le_mul_of_nonneg_left hs1 hs0]
    have h2 : 8 * d * (1 - s ^ 2) ≤ (4 - κ) * (1 - s ^ 2) :=
      mul_le_mul_of_nonneg_right hd1 (by nlinarith)
    have h3 : 8 * d * s ^ 2 ≤ κ / 2 * s ^ 2 := mul_le_mul_of_nonneg_right hd2 (sq_nonneg _)
    nlinarith
  rw [e1]
  linarith

/-- **The generator of `phi` is nonpositive** along the flow. -/
theorem gen_nonpos {κ d M : ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} (hκ : 0 < κ) (hκ4 : κ < 4)
    (hd : d = min (4 - κ) (κ / 2) / 8) (hM : 0 ≤ M) {p : St nL nR × ℝ} (hp : p ∈ dom nL nR)
    {Z : ℂ} (hZ : Z = p.1.1 - ((Real.sqrt κ * p.2 + p.1.2.2.2.2 : ℝ) : ℂ))
    (hL : ∀ i, p.1.2.2.1 i - (p.1.1 - Z).re < 0) (hR : ∀ i, 0 < p.1.2.2.2.1 i - (p.1.1 - Z).re)
    {v : St nL nR} (hv1 : v.1 = 2 / Z) (hv2 : v.2.1 = -(2 / Z ^ 2).re)
    (hvL : ∀ i, v.2.2.1 i = 2 / (p.1.2.2.1 i - (p.1.1 - Z).re))
    (hvR : ∀ i, v.2.2.2.1 i = 2 / (p.1.2.2.2.1 i - (p.1.1 - Z).re))
    (hlam : |v.2.2.2.2| ≤ (∑ i, |ρL i / (p.1.2.2.1 i - (p.1.1 - Z).re)|)
      + (∑ i, |ρR i / (p.1.2.2.2.1 i - (p.1.1 - Z).re)|) + M) :
    itoGen (phi κ ρL ρR d M) p v ≤ 0 := by
  have hp' : 0 < p.1.1.im := hp
  set X := xof κ p with hXdef
  set Y := p.1.1.im with hYdef
  have hZre : Z.re = X := by
    rw [hZ, hXdef, xof, Complex.sub_re, Complex.ofReal_re]
  have hZim : Z.im = Y := by
    rw [hZ, Complex.sub_im, Complex.ofReal_im, sub_zero]
  set W := (p.1.1 - Z).re with hWdef
  have hGZ : p.1.1 = Z + (W : ℂ) := by
    have h1 : p.1.1 - Z = ((Real.sqrt κ * p.2 + p.1.2.2.2.2 : ℝ) : ℂ) := by rw [hZ]; ring
    have h2 : (W : ℂ) = p.1.1 - Z := by rw [hWdef, h1, Complex.ofReal_re]
    rw [h2]; ring
  set r := Real.sqrt (X ^ 2 + Y ^ 2) with hrdef
  have hq0 : 0 < X ^ 2 + Y ^ 2 := by positivity
  have hr : 0 < r := Real.sqrt_pos.2 hq0
  have hr2 : r ^ 2 = X ^ 2 + Y ^ 2 := Real.sq_sqrt hq0.le
  have hnZ : Complex.normSq Z = r ^ 2 := by
    rw [Complex.normSq_apply, hZre, hZim, hr2]
    ring
  have hZ0 : Z ≠ 0 := fun h => by
    rw [h] at hZim
    simp at hZim
    exact hp'.ne hZim
  have hre2 : (2 / Z).re = 2 * X / r ^ 2 := by
    rw [div_eq_mul_inv, Complex.mul_re, Complex.inv_re, Complex.inv_im, hnZ, hZre]
    simp
    ring
  have him2 : (2 / Z).im = -(2 * Y) / r ^ 2 := by
    rw [div_eq_mul_inv, Complex.mul_im, Complex.inv_re, Complex.inv_im, hnZ, hZim]
    simp
    ring
  have hsq2 : (2 / Z ^ 2).re = 2 * (X ^ 2 - Y ^ 2) / r ^ 4 := by
    have h1 : (Z ^ 2).re = X ^ 2 - Y ^ 2 := by
      rw [sq, Complex.mul_re, hZre, hZim]
      ring
    have h2 : Complex.normSq (Z ^ 2) = r ^ 4 := by
      rw [map_pow, hnZ]
      ring
    rw [div_eq_mul_inv, Complex.mul_re, Complex.inv_re, Complex.inv_im, h1, h2]
    simp
    ring
  -- the arguments
  have harg : ∀ u : ℝ, u ≠ 0 → ((2 / Z - ((2 / u : ℝ) : ℂ)) / (p.1.1 - ((u + W : ℝ) : ℂ))).im
      = 2 * Y / (u * r ^ 2) := by
    intro u hu
    have h1 : p.1.1 - ((u + W : ℝ) : ℂ) = Z - (u : ℂ) := by
      rw [hGZ]; push_cast; ring
    have h2 : Z - (u : ℂ) ≠ 0 := fun h => by
      have := congrArg Complex.im h
      rw [Complex.sub_im, Complex.ofReal_im, sub_zero, hZim] at this
      exact hp'.ne' this
    have hu' : (u : ℂ) ≠ 0 := by exact_mod_cast hu
    have h3 : (2 / Z - ((2 / u : ℝ) : ℂ)) / (Z - (u : ℂ)) = ((-1 / u : ℝ) : ℂ) * (2 / Z) := by
      rw [div_eq_iff h2]
      push_cast
      field_simp
      ring
    rw [h1, h3, Complex.im_ofReal_mul, him2]
    field_simp
  set uL : Fin nL → ℝ := fun i => p.1.2.2.1 i - W with huL
  set uR : Fin nR → ℝ := fun i => p.1.2.2.2.1 i - W with huR
  set TL := ∑ i, |ρL i| / |uL i| with hTL
  set TR := ∑ i, |ρR i| / |uR i| with hTR
  set E := env ρL ρR d M p.1 with hE
  have hE0 : 0 < E := Real.exp_pos _
  set lam := v.2.2.2.2 with hlamdef
  have hvre : (v.1).re = 2 * X / r ^ 2 := by rw [hv1, hre2]
  have hvim : (v.1).im = -(2 * Y) / r ^ 2 := by rw [hv1, him2]
  have hv2' : v.2.1 = -(2 * (X ^ 2 - Y ^ 2) / r ^ 4) := by rw [hv2, hsq2]
  -- the derivative along the drift
  set Q : ℝ := -d * ((v.1).im / Y) + d * v.2.1
    + (∑ i, |ρL i| / 2 * ((v.1 - (v.2.2.1 i : ℂ)) / (p.1.1 - (p.1.2.2.1 i : ℂ))).im)
    - (∑ i, |ρR i| / 2 * ((v.1 - (v.2.2.2.1 i : ℂ)) / (p.1.1 - (p.1.2.2.2.1 i : ℂ))).im)
    + M * (v.1).im / 2 with hQ
  set ds : ℝ := (v.1).im / r - Y * (X * ((v.1).re - lam) + Y * (v.1).im) / r ^ 3 with hds
  have hQv : Q = 4 * d * Y ^ 2 / r ^ 4 - (TL + TR) * Y / r ^ 2 - M * Y / r ^ 2 := by
    have hsL : (∑ i, |ρL i| / 2 * ((v.1 - (v.2.2.1 i : ℂ)) / (p.1.1 - (p.1.2.2.1 i : ℂ))).im)
        = -(TL * Y / r ^ 2) := by
      rw [hTL, Finset.sum_mul, Finset.sum_div, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hu : uL i ≠ 0 := (hL i).ne
      have e : p.1.2.2.1 i = uL i + W := by simp [huL]
      rw [hvL i, hv1]
      change |ρL i| / 2 * ((2 / Z - ((2 / uL i : ℝ) : ℂ)) / (p.1.1 - (p.1.2.2.1 i : ℂ))).im = _
      rw [e, harg _ hu, abs_of_neg (show uL i < 0 from hL i)]
      field_simp
    have hsR : (∑ i, |ρR i| / 2 * ((v.1 - (v.2.2.2.1 i : ℂ)) / (p.1.1 - (p.1.2.2.2.1 i : ℂ))).im)
        = TR * Y / r ^ 2 := by
      rw [hTR, Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hu : uR i ≠ 0 := (hR i).ne'
      have e : p.1.2.2.2.1 i = uR i + W := by simp [huR]
      rw [hvR i, hv1]
      change |ρR i| / 2 * ((2 / Z - ((2 / uR i : ℝ) : ℂ)) / (p.1.1 - (p.1.2.2.2.1 i : ℂ))).im = _
      rw [e, harg _ hu, abs_of_pos (show 0 < uR i from hR i)]
      field_simp
    rw [hQ, hsL, hsR, hvim, hv2']
    have hY0 : Y ≠ 0 := hp'.ne'
    have e : -d * (-(2 * Y) / r ^ 2 / Y) + d * -(2 * (X ^ 2 - Y ^ 2) / r ^ 4)
        = 4 * d * Y ^ 2 / r ^ 4 := by
      field_simp
      rw [hr2]
      ring
    rw [e]
    ring
  have hdsv : ds = -(4 * X ^ 2 * Y) / r ^ 5 + lam * X * Y / r ^ 3 := by
    rw [hds, hvim, hvre]
    field_simp
    rw [hr2]
    ring
  have hcont : ContDiffOn ℝ 3 (phi κ ρL ρR d M) (dom nL nR) := contDiffOn_phi κ ρL ρR d M
  have hdiff : DifferentiableAt ℝ (phi κ ρL ρR d M) p :=
    (hcont.contDiffAt (isOpen_dom.mem_nhds hp)).differentiableAt (by norm_num)
  have hfst : partialFst (phi κ ρL ρR d M) p v = E * (Q * (1 + Y / r) + ds) := by
    refine partialFst_eq hdiff ?_
    have hlin : ∀ a b : ℝ, HasDerivAt (fun h : ℝ => a + h * b) b 0 := fun a b => by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
    have hG : HasDerivAt (fun h : ℝ => (p.1 + h • v).1) v.1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v.1).const_add p.1.1
    have hY' : HasDerivAt (fun h : ℝ => (p.1 + h • v).1.im) (v.1).im 0 :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hG
    have hRe : HasDerivAt (fun h : ℝ => (p.1 + h • v).1.re) (v.1).re 0 :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hG
    have hX' : HasDerivAt (fun h : ℝ => xof κ (p.1 + h • v, p.2)) ((v.1).re - lam) 0 := by
      unfold xof
      exact hRe.sub ((hlin p.1.2.2.2.2 lam).const_add (Real.sqrt κ * p.2))
    have hY0 : (p.1 + (0 : ℝ) • v).1.im = Y := by simp [hYdef]
    have hX0 : xof κ (p.1 + (0 : ℝ) • v, p.2) = X := by simp [hXdef]
    have hargd : ∀ a b : ℝ, HasDerivAt
        (fun h : ℝ => (Complex.log ((p.1 + h • v).1 - ((a + h * b : ℝ) : ℂ))).im)
        ((v.1 - (b : ℂ)) / (p.1.1 - (a : ℂ))).im 0 := by
      intro a b
      have h1 : HasDerivAt (fun h : ℝ => (p.1 + h • v).1 - ((a + h * b : ℝ) : ℂ))
          (v.1 - (b : ℂ)) 0 := hG.sub ((hlin a b).ofReal_comp)
      have h2 : (p.1 + (0 : ℝ) • v).1 - ((a + 0 * b : ℝ) : ℂ) = p.1.1 - (a : ℂ) := by simp
      have h3 : (p.1 + (0 : ℝ) • v).1 - ((a + 0 * b : ℝ) : ℂ) ∈ Complex.slitPlane := by
        rw [h2]
        refine Complex.mem_slitPlane_iff.2 (Or.inr ?_)
        simpa using hp'.ne'
      have h4 := h1.clog_real h3
      rw [h2] at h4
      exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h4
    have hexp : HasDerivAt (fun h : ℝ => -d * Real.log (p.1 + h • v).1.im + d * (p.1 + h • v).2.1
          + (∑ i, |ρL i| / 2 * (Complex.log ((p.1 + h • v).1 - ((p.1 + h • v).2.2.1 i : ℂ))).im)
          - (∑ i, |ρR i| / 2 *
              (Complex.log ((p.1 + h • v).1 - ((p.1 + h • v).2.2.2.1 i : ℂ))).im)
          + M * (p.1 + h • v).1.im / 2) Q 0 := by
      have h1 := (hY'.log (by rw [hY0]; exact hp'.ne')).const_mul (-d)
      rw [hY0] at h1
      have h2 := (hlin p.1.2.1 v.2.1).const_mul d
      have h3 := HasDerivAt.fun_sum (u := Finset.univ) fun (i : Fin nL) _ =>
        (hargd (p.1.2.2.1 i) (v.2.2.1 i)).const_mul (|ρL i| / 2)
      have h4 := HasDerivAt.fun_sum (u := Finset.univ) fun (i : Fin nR) _ =>
        (hargd (p.1.2.2.2.1 i) (v.2.2.2.1 i)).const_mul (|ρR i| / 2)
      have h5 := (hY'.const_mul M).div_const 2
      exact (((h1.add h2).add h3).sub h4).add h5
    have henv : HasDerivAt (fun h : ℝ => env ρL ρR d M (p.1 + h • v)) (E * Q) 0 := by
      have h := hexp.exp
      have e : Real.exp (-d * Real.log (p.1 + (0 : ℝ) • v).1.im + d * (p.1 + (0 : ℝ) • v).2.1
          + (∑ i, |ρL i| / 2 * (Complex.log ((p.1 + (0 : ℝ) • v).1
              - ((p.1 + (0 : ℝ) • v).2.2.1 i : ℂ))).im)
          - (∑ i, |ρR i| / 2 * (Complex.log ((p.1 + (0 : ℝ) • v).1
              - ((p.1 + (0 : ℝ) • v).2.2.2.1 i : ℂ))).im)
          + M * (p.1 + (0 : ℝ) • v).1.im / 2) = E := by
        rw [hE, env]
        simp only [zero_smul, add_zero]
      rw [e] at h
      exact h
    have hq : HasDerivAt
        (fun h : ℝ => xof κ (p.1 + h • v, p.2) ^ 2 + (p.1 + h • v).1.im ^ 2)
        (2 * X * ((v.1).re - lam) + 2 * Y * (v.1).im) 0 := by
      have h := (hX'.pow 2).add (hY'.pow 2)
      rw [hX0, hY0] at h
      refine h.congr_deriv ?_
      norm_num
    have hsq : HasDerivAt
        (fun h : ℝ => Real.sqrt (xof κ (p.1 + h • v, p.2) ^ 2 + (p.1 + h • v).1.im ^ 2))
        ((X * ((v.1).re - lam) + Y * (v.1).im) / r) 0 := by
      have h := hq.sqrt (by rw [hX0, hY0]; exact hq0.ne')
      rw [hX0, hY0, ← hrdef] at h
      refine h.congr_deriv ?_
      field_simp
    have hsin : HasDerivAt (fun h : ℝ => 1 + (p.1 + h • v).1.im /
        Real.sqrt (xof κ (p.1 + h • v, p.2) ^ 2 + (p.1 + h • v).1.im ^ 2)) ds 0 := by
      have h := (hY'.div hsq (by rw [hX0, hY0, ← hrdef]; exact hr.ne')).const_add 1
      rw [hX0, hY0, ← hrdef] at h
      refine h.congr_deriv ?_
      rw [hds]
      field_simp
    have h := henv.mul hsin
    refine h.congr_deriv ?_
    have e1 : env ρL ρR d M (p.1 + (0 : ℝ) • v) = E := by rw [hE, zero_smul, add_zero]
    rw [e1, hY0, hX0, ← hrdef]
    ring
  have hsnd : partialSndSnd (phi κ ρL ρR d M) p
      = E * (κ * (Y * (2 * X ^ 2 - Y ^ 2) / r ^ 5)) := by
    set q : ℝ → ℝ := fun h => Real.sqrt ((X - Real.sqrt κ * h) ^ 2 + Y ^ 2) with hqd
    have hq1 : ∀ h : ℝ, 0 < (X - Real.sqrt κ * h) ^ 2 + Y ^ 2 := fun h => by positivity
    have hqpos : ∀ h, 0 < q h := fun h => Real.sqrt_pos.2 (hq1 h)
    have hXh : ∀ h : ℝ, HasDerivAt (fun h => X - Real.sqrt κ * h) (-Real.sqrt κ) h := fun h => by
      simpa using ((hasDerivAt_id h).const_mul (Real.sqrt κ)).const_sub X
    have hqh : ∀ h : ℝ, HasDerivAt q (-(Real.sqrt κ * (X - Real.sqrt κ * h)) / q h) h := by
      intro h
      have h0 : HasDerivAt (fun h => (X - Real.sqrt κ * h) ^ 2 + Y ^ 2)
          (2 * (X - Real.sqrt κ * h) * -Real.sqrt κ) h := by
        refine (((hXh h).pow 2).add_const (Y ^ 2)).congr_deriv ?_
        push_cast
        ring
      have h1 := h0.sqrt (hq1 h).ne'
      refine h1.congr_deriv ?_
      simp only [hqd]
      ring
    set g : ℝ → ℝ := fun h =>
      E * (Y * Real.sqrt κ * (X - Real.sqrt κ * h) / q h ^ 3) with hg
    have h1 : ∀ h : ℝ, HasDerivAt (fun h => phi κ ρL ρR d M (p.1, p.2 + h)) (g h) h := by
      intro h
      have e : (fun h => phi κ ρL ρR d M (p.1, p.2 + h)) = fun h => E * (1 + Y / q h) := by
        funext h
        have ex : xof κ (p.1, p.2 + h) = X - Real.sqrt κ * h := by
          rw [hXdef]
          simp only [xof]
          ring
        simp only [phi, ex, hqd]
        rfl
      rw [e]
      have h2 := (((hasDerivAt_const h Y).div (hqh h) (hqpos h).ne').const_add 1).const_mul E
      refine h2.congr_deriv ?_
      simp only [hg]
      have := (hqpos h).ne'
      field_simp
      ring
    have h2 : HasDerivAt g (E * (κ * (Y * (2 * X ^ 2 - Y ^ 2) / r ^ 5))) 0 := by
      have hq0' : q 0 = r := by simp [hqd, hrdef]
      have h3 := (((hXh 0).const_mul (Y * Real.sqrt κ)).div ((hqh 0).pow 3)
        (pow_ne_zero 3 (hqpos 0).ne')).const_mul E
      refine h3.congr_deriv ?_
      have hk : Real.sqrt κ * Real.sqrt κ = κ := Real.mul_self_sqrt hκ.le
      simp only [Pi.pow_apply, hq0', mul_zero, sub_zero]
      have e : (Y * Real.sqrt κ * -Real.sqrt κ * r ^ 3
            - Y * Real.sqrt κ * X * (3 * r ^ 2 * (-(Real.sqrt κ * X) / r)))
          = (Real.sqrt κ * Real.sqrt κ) * (Y * r * (3 * X ^ 2 - r ^ 2)) := by
        field_simp
        ring
      congr 1
      push_cast
      rw [e, hk, hr2]
      have e2 : 3 * X ^ 2 - (X ^ 2 + Y ^ 2) = 2 * X ^ 2 - Y ^ 2 := by ring
      rw [e2]
      field_simp
    exact partialSndSnd_eq isOpen_dom hcont hp (Eventually.of_forall h1) h2
  have hlam' : |lam| ≤ TL + TR + M := by
    have e1 : (∑ i, |ρL i / (p.1.2.2.1 i - W)|) = TL := by
      rw [hTL]; exact Finset.sum_congr rfl fun i _ => abs_div _ _
    have e2 : (∑ i, |ρR i / (p.1.2.2.2.1 i - W)|) = TR := by
      rw [hTR]; exact Finset.sum_congr rfl fun i _ => abs_div _ _
    rw [e1, e2] at hlam
    exact hlam
  have hT0 : 0 ≤ TL + TR := by
    have h1 : 0 ≤ TL := Finset.sum_nonneg fun i _ => by positivity
    have h2 : 0 ≤ TR := Finset.sum_nonneg fun i _ => by positivity
    linarith
  have hsc := gen_scalar (X := X) (Y := Y) (r := r) (lam := lam) hκ hκ4 hd hr hp' hr2 hT0 hM hlam'
  have htot : itoGen (phi κ ρL ρR d M) p v
      = E * ((1 + Y / r) * (4 * d * Y ^ 2 / r ^ 4 - (TL + TR) * Y / r ^ 2 - M * Y / r ^ 2)
        + (-(4 * X ^ 2 * Y) / r ^ 5 + lam * X * Y / r ^ 3)
        + κ / 2 * (Y * (2 * X ^ 2 - Y ^ 2) / r ^ 5)) := by
    rw [itoGen, hfst, hsnd, hQv, hdsv]
    ring
  rw [htot]
  exact mul_nonpos_of_nonneg_of_nonpos hE0.le hsc

end IGBlueprint.PrintedIV.AreaRate
