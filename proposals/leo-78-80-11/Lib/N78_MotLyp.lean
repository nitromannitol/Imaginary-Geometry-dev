import InteractingSLE.Spec.Ito.Observable
import InteractingSLE.Spec.Ito.Bracket

/-!
# Node 78.1, `ContThinStep`: a bounded function for the one-point estimate of a chordal line with force points

In the coordinates of the Loewner flow at one point (`Ito.Coord`): `f` is the centred map at the point, `Q` its distances to the force points, `L` the
logarithm of the derivative. The function is `Im f / |f| - ∑ (|ρ|/2) arg Q` on the right side, `+ ∑ (|ρ|/2) arg Q` on the left side. It is bounded, and its
drift is at most `-c (Im f)² / |f|⁴`, for all weights and all positions (`gen_G`): the drift of the driver is singular where a force point meets the driver, but
there the arguments move with the same singular speed, always in the good direction. So with a small power of the conformal radius the product has a
nonpositive drift (`gen_F`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex InteractingSLE InteractingSLE.Ito
open scoped Real

namespace IGBlueprint.Lib.N78_Mot

variable {nL nR : ℕ} {κ : ℝ} {p : Coord nL nR × ℝ}

theorem coordF_ne (hp : p ∈ obsRegion κ) : coordF κ p ≠ 0 := fun h => by
  have := hp.1; rw [h] at this; simp at this

/-- The sine of the angle. -/
def sn (κ : ℝ) (p : Coord nL nR × ℝ) : ℝ := (coordF κ p).im / ‖coordF κ p‖

/-- The angles at the force points. -/
def an (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (p : Coord nL nR × ℝ) : ℝ :=
  (∑ i, |ρL i| / 2 * arg (p.1.2.1 i)) - ∑ i, |ρR i| / 2 * arg (p.1.2.2.1 i)

/-- The least value which makes the function at least `1`. -/
def base (ρR : Fin nR → ℝ) : ℝ := 1 + π * ∑ i, |ρR i| / 2

/-- The bounded function. -/
def G (κ : ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (p : Coord nL nR × ℝ) : ℝ := base ρR + (sn κ p + an ρL ρR p)

/-- The upper bound. -/
def top (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) : ℝ := base ρR + 1 + π * ∑ i, |ρL i| / 2

/-- The logarithm of the conformal radius. -/
def lcr (κ : ℝ) (p : Coord nL nR × ℝ) : ℝ := Real.log (coordF κ p).im - (p.1.2.2.2).re

/-- The function with a power of the conformal radius. -/
def F (κ a : ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (p : Coord nL nR × ℝ) : ℝ := Real.exp (-a * lcr κ p) * G κ ρL ρR p

/-! ### Bounds -/

theorem sn_mem (hp : p ∈ obsRegion κ) : sn κ p ∈ Icc 0 1 :=
  ⟨div_nonneg hp.1.le (norm_nonneg _), div_le_one_of_le₀ (Complex.im_le_norm _) (norm_nonneg _)⟩

theorem arg_mem {z : ℂ} (hz : 0 < z.im) : arg z ∈ Icc 0 π := ⟨arg_nonneg_iff.2 hz.le, arg_le_pi z⟩

theorem sum_arg {n : ℕ} (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) (Q : Fin n → ℂ) (hQ : ∀ i, 0 < (Q i).im) :
    ∑ i, c i * arg (Q i) ∈ Icc 0 (π * ∑ i, c i) := by
  refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (arg_mem (hQ i)).1, ?_⟩
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (arg_mem (hQ i)).2 (hc i)

theorem G_mem (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (hp : p ∈ obsRegion κ) : G κ ρL ρR p ∈ Icc 1 (top ρL ρR) := by
  have h1 := sn_mem hp
  have h2 := sum_arg (fun i => |ρL i| / 2) (fun i => by positivity) p.1.2.1 hp.2.1
  have h3 := sum_arg (fun i => |ρR i| / 2) (fun i => by positivity) p.1.2.2.1 hp.2.2
  unfold G top base an
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

theorem top_pos (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) : 1 ≤ top ρL ρR := by
  have h1 : 0 ≤ ∑ i, |ρL i| / 2 := Finset.sum_nonneg fun i _ => by positivity
  have h2 : 0 ≤ ∑ i, |ρR i| / 2 := Finset.sum_nonneg fun i _ => by positivity
  unfold top base
  nlinarith [Real.pi_pos]

/-! ### Smoothness -/

theorem cd_sn {n : WithTop ℕ∞} (hp : p ∈ obsRegion κ) : ContDiffAt ℝ n (sn κ : Coord nL nR × ℝ → ℝ) p := by
  have h := (contDiff_coordF (nL := nL) (nR := nR) κ (n := n)).contDiffAt (x := p)
  exact (imCLM.contDiff.contDiffAt.comp p h).div (h.norm ℝ (coordF_ne hp)) (norm_ne_zero_iff.2 (coordF_ne hp))

theorem cd_an {n : WithTop ℕ∞} (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (hp : p ∈ obsRegion κ) : ContDiffAt ℝ n (an ρL ρR) p :=
  (ContDiffAt.sum fun i _ => contDiffAt_const.mul ((contDiffAt_arg (mem_slitPlane_of_im_pos (hp.2.1 i))).comp p (contDiff_QL i).contDiffAt)).sub
    (ContDiffAt.sum fun i _ => contDiffAt_const.mul ((contDiffAt_arg (mem_slitPlane_of_im_pos (hp.2.2 i))).comp p (contDiff_QR i).contDiffAt))

theorem cd_G {n : WithTop ℕ∞} (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (hp : p ∈ obsRegion κ) : ContDiffAt ℝ n (G κ ρL ρR) p :=
  contDiffAt_const.add ((cd_sn hp).add (cd_an ρL ρR hp))

theorem cd_E {n : WithTop ℕ∞} (a : ℝ) (hp : p ∈ obsRegion κ) :
    ContDiffAt ℝ n (fun p : Coord nL nR × ℝ => Real.exp (-a * lcr κ p)) p := by
  have h := (contDiff_coordF (nL := nL) (nR := nR) κ (n := n)).contDiffAt (x := p)
  exact (contDiffAt_const.mul (((imCLM.contDiff.contDiffAt.comp p h).log hp.1.ne').sub
    ((reCLM.contDiff.comp contDiff_fst.snd.snd.snd).contDiffAt))).exp

/-! ### The generator -/

theorem line_F (κ : ℝ) (p : Coord nL nR × ℝ) (v : Coord nL nR) :
    HasDerivAt (fun t : ℝ => coordF κ ((p.1 + t • v, p.2) : Coord nL nR × ℝ)) v.1 0 := by
  have h1 := ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const v.1).const_add (coordF κ p)
  refine (h1.congr_deriv (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  simp [coordF, Complex.real_smul]; ring

theorem line_at (κ : ℝ) (p : Coord nL nR × ℝ) (v : Coord nL nR) : coordF κ ((p.1 + (0 : ℝ) • v, p.2) : Coord nL nR × ℝ) = coordF κ p := by simp

/-- The derivative of the sine along a path in the half-plane. -/
theorem deriv_sn {g : ℝ → ℂ} {g' : ℂ} {t : ℝ} (hg : HasDerivAt g g' t) (h0 : g t ≠ 0) :
    HasDerivAt (fun s => (g s).im / ‖g s‖) (g'.im / ‖g t‖ - (g t).im * ((g t).re * g'.re + (g t).im * g'.im) / ‖g t‖ ^ 3) t := by
  have hi : HasDerivAt (fun s => (g s).im) g'.im t := imCLM.hasFDerivAt.comp_hasDerivAt t hg
  have hr : HasDerivAt (fun s => (g s).re) g'.re t := reCLM.hasFDerivAt.comp_hasDerivAt t hg
  have hn0 : ‖g t‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have hsq : ∀ s, ‖g s‖ = Real.sqrt ((g s).re ^ 2 + (g s).im ^ 2) := fun s => by
    rw [Complex.norm_def, Complex.normSq_apply]; ring_nf
  have hq : (g t).re ^ 2 + (g t).im ^ 2 ≠ 0 := by
    rw [← Real.sqrt_ne_zero (by positivity), ← hsq]; exact hn0
  have h1 : HasDerivAt (fun s => ‖g s‖) (((g t).re * g'.re + (g t).im * g'.im) / ‖g t‖) t := by
    have := ((hr.pow 2).add (hi.pow 2)).sqrt hq
    simp only [Pi.add_apply, Pi.pow_apply] at this
    rw [← hsq] at this
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall hsq)
    push_cast
    field_simp
  refine (hi.div h1 hn0).congr_deriv ?_
  field_simp

theorem pf_sn (hp : p ∈ obsRegion κ) (v : Coord nL nR) : partialFst (sn κ) p v =
    v.1.im / ‖coordF κ p‖ - (coordF κ p).im * ((coordF κ p).re * v.1.re + (coordF κ p).im * v.1.im) / ‖coordF κ p‖ ^ 3 := by
  refine partialFst_eq_of_hasDerivAt ((cd_sn (n := 1) hp).differentiableAt one_ne_zero) ?_
  have h := deriv_sn (line_F κ p v) (by rw [line_at]; exact coordF_ne hp)
  rw [line_at] at h
  exact h

theorem ps_sn (hp : p ∈ obsRegion κ) : partialSnd (sn κ) p =
    Real.sqrt κ * ((coordF κ p).im * (coordF κ p).re) / ‖coordF κ p‖ ^ 3 := by
  refine partialSnd_eq_of_hasDerivAt ((cd_sn (n := 1) hp).differentiableAt one_ne_zero) ?_
  refine (deriv_sn (hasDerivAt_coordF_snd κ p.1 p.2) (coordF_ne hp)).congr_deriv ?_
  simp only [neg_im, neg_re, ofReal_im, ofReal_re, neg_zero, zero_div, mul_zero, add_zero, zero_sub, Prod.mk.eta]
  ring

theorem pss_sn (hκ : 0 ≤ κ) (hp : p ∈ obsRegion κ) : partialSndSnd (sn κ) p =
    κ * (coordF κ p).im * (2 * (coordF κ p).re ^ 2 - (coordF κ p).im ^ 2) / ‖coordF κ p‖ ^ 5 := by
  have hopen : ∀ᶠ y in 𝓝 p.2, ((p.1, y) : Coord nL nR × ℝ) ∈ obsRegion κ :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds ((isOpen_obsRegion κ).mem_nhds hp)
  refine partialSndSnd_eq_of_hasDerivAt (cd_sn hp) (hopen.mono fun y hy => ps_sn hy) ?_
  set f := coordF κ p
  have h0 : ‖f‖ ≠ 0 := norm_ne_zero_iff.2 (coordF_ne hp)
  have hg := hasDerivAt_coordF_snd κ p.1 p.2
  have hi := imCLM.hasFDerivAt.comp_hasDerivAt p.2 hg
  have hr := reCLM.hasFDerivAt.comp_hasDerivAt p.2 hg
  have hs := deriv_sn hg (coordF_ne hp)
  have hsq : f.re ^ 2 + f.im ^ 2 = ‖f‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  -- the norm
  have hn : HasDerivAt (fun y : ℝ => ‖coordF κ ((p.1, y) : Coord nL nR × ℝ)‖) (-(Real.sqrt κ * f.re) / ‖f‖) p.2 := by
    have h1 := (hr.pow 2).add (hi.pow 2)
    have h2 := h1.sqrt (by
      show f.re ^ 2 + f.im ^ 2 ≠ 0
      rw [hsq]; exact pow_ne_zero 2 h0)
    have e : ∀ y : ℝ, ‖coordF κ ((p.1, y) : Coord nL nR × ℝ)‖ = Real.sqrt ((coordF κ ((p.1, y) : Coord nL nR × ℝ)).re ^ 2 +
        (coordF κ ((p.1, y) : Coord nL nR × ℝ)).im ^ 2) := fun y => by
      rw [Complex.norm_def, Complex.normSq_apply]; ring_nf
    refine (h2.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall e)
    have e2 : Real.sqrt (f.re ^ 2 + f.im ^ 2) = ‖f‖ := by rw [hsq, Real.sqrt_sq (norm_nonneg _)]
    show _ / (2 * Real.sqrt (f.re ^ 2 + f.im ^ 2)) = _
    rw [e2]
    simp only [reCLM_apply, imCLM_apply, neg_re, neg_im, ofReal_re, ofReal_im, Function.comp_apply, Prod.mk.eta]
    push_cast
    field_simp
    ring
  have h3 := ((hi.mul hr).const_mul (Real.sqrt κ)).div (hn.pow 3) (pow_ne_zero 3 h0)
  refine h3.congr_deriv ?_
  simp only [reCLM_apply, imCLM_apply, neg_re, neg_im, ofReal_re, ofReal_im, Function.comp_apply, Prod.mk.eta, Pi.mul_apply, Pi.pow_apply]
  have hκ' : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt hκ
  have hk : κ * f.im * (2 * f.re ^ 2 - f.im ^ 2) = Real.sqrt κ ^ 2 * f.im * (3 * f.re ^ 2 - ‖f‖ ^ 2) := by rw [hκ', ← hsq]; ring
  rw [hk]
  change (Real.sqrt κ * (-0 * f.re + f.im * -Real.sqrt κ) * ‖f‖ ^ 3 - Real.sqrt κ * (f.im * f.re) *
    (((3 : ℕ) : ℝ) * ‖f‖ ^ 2 * (-(Real.sqrt κ * f.re) / ‖f‖))) / (‖f‖ ^ 3) ^ 2 = _
  generalize ‖f‖ = n at h0 ⊢
  push_cast
  field_simp
  ring

end IGBlueprint.Lib.N78_Mot
