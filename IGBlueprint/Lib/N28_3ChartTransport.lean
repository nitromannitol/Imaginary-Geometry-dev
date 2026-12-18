import IGBlueprint.Lib.N28_3BoundaryAtlas
import IGBlueprint.Lib.N28_3MobiusBank

set_option autoImplicit false
noncomputable section
open Set Filter Topology Function MeasureTheory
open TopologicalSpace (Opens)
open LQGMetric SupercriticalConformalCovariance SupercriticalConformalCovariance.Reversal
open SupercriticalConformalCovariance.ZBConformal SmallGammaGeodesics.CC QuantumZipper.CA

namespace IGBlueprint.Lib.N28_3
open IGBlueprint

/-- Exact composition of conformal test transports on their original
windows, when the forward chart identities hold on the source. -/
theorem confPushTest_eq_comp {U V W : Opens ℂ} {f g k : ℂ → ℂ}
    (hf : IsConformalBijection f U V) (hg : IsConformalBijection g V W)
    (hk : IsConformalBijection k U W) (h : EqOn k (g ∘ f) U) (φ : Test U) :
    confPushTest hk φ = confPushTest hg (confPushTest hf φ) := by
  let i := Function.invFunOn f U
  let j := Function.invFunOn g V
  let l := Function.invFunOn k U
  have hi := inverse_conformal hf
  have hj := inverse_conformal hg
  have hl := inverse_conformal hk
  have he : EqOn l (i ∘ j) W := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := hk.2.surjOn hz
    rw [show l (k x) = x from hk.2.injOn.leftInvOn_invFunOn hx,h hx]
    change x = i (j (g (f x)))
    rw [show j (g (f x)) = f x from hg.2.injOn.leftInvOn_invFunOn (hf.2.mapsTo hx),
      show i (f x) = x from hf.2.injOn.leftInvOn_invFunOn hx]
  ext z
  by_cases hz : z ∈ (W : Set ℂ)
  · have hjz : j z ∈ (V : Set ℂ) := hj.2.mapsTo hz
    have hd : deriv l z = deriv i (j z)*deriv j z := by
      have h₁ := (hi.1.differentiableAt (V.isOpen.mem_nhds hjz)).hasDerivAt
      have h₂ := (hj.1.differentiableAt (W.isOpen.mem_nhds hz)).hasDerivAt
      have hc := h₁.comp z h₂
      exact (hc.congr_of_eventuallyEq (by
        filter_upwards [W.isOpen.mem_nhds hz] with w hw
        exact he hw)).deriv
    change confPullFun l W φ z = confPullFun j W (confPushTest hf φ) z
    rw [confPullFun_of_mem hz,confPullFun_of_mem hz,he hz,hd,norm_mul,mul_pow]
    change ‖deriv i (j z)‖^2*‖deriv j z‖^2*φ (i (j z)) =
      ‖deriv j z‖^2 * confPullFun i V φ (j z)
    rw [confPullFun_of_mem hjz]
    ring
  · change confPullFun l W φ z = confPullFun j W (confPushTest hf φ) z
    rw [confPullFun_of_notMem hz,confPullFun_of_notMem hz]

/-- If a reference pole misses the physical bank, the real inverse
transition denominator stays nonzero on the entire bank interval.
The interior chart equation extends by continuity before the pole
test is taken. -/
theorem inverse_mobius_clear_on_bank (o₀ o : Opening) {a b c d : ℝ}
    (h₀ : 0 < o₀.z.im) (hz : 0 < o.z.im) (hdet : 0 < a*d-b*c)
    (hcomp : ∀ w ∈ points hWin, o₀.inv (o.f w) = realMobius d (-b) (-c) a w)
    (hclear : ∀ u ∈ o.interval, o.f (u : ℂ) ≠ o₀.poleImage) :
    ∀ u ∈ o.interval, -c*u+a ≠ 0 := by
  intro u hu hzero
  have hden : (u : ℂ)-star o.z ≠ 0 := by
    intro h
    have hh := congrArg Complex.im h
    simp at hh
    linarith
  have hf : ContinuousAt o.f (u : ℂ) := by
    unfold Opening.f
    exact ((continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).div
      (continuousAt_id.sub continuousAt_const) hden)
  have hne : o.f (u : ℂ)-o₀.poleImage ≠ 0 := sub_ne_zero.2 (hclear u hu)
  have hi : ContinuousAt o₀.inv (o.f (u : ℂ)) := by
    unfold Opening.inv
    exact ((continuousAt_id.mul continuousAt_const).sub continuousAt_const).div
      (continuousAt_id.sub continuousAt_const) hne
  let s := fun n : ℕ => (u : ℂ)+Complex.ofReal (((n : ℝ)+1)⁻¹)*Complex.I
  have hs : Tendsto s atTop (𝓝 (u : ℂ)) := by
    have hn : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have h := (tendsto_inv_atTop_zero.comp hn)
    have hl := Complex.continuous_ofReal.continuousAt.tendsto.comp h
    simpa only [s,Function.comp_apply,Complex.ofReal_zero,zero_mul,add_zero] using
      (tendsto_const_nhds (x := (u : ℂ))).add (hl.mul_const Complex.I)
  have hH (n : ℕ) : s n ∈ points hWin := by
    change 0 < (s n).im
    simp only [s,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_one,mul_zero,add_zero,zero_add]
    positivity
  have he (n : ℕ) : o₀.inv (o.f (s n))*(((-c : ℝ) : ℂ)*s n+a) = (d : ℂ)*s n-b := by
    have hm := hcomp (s n) (hH n)
    have hdet' : 0 < d*a-(-b)*(-c) := by nlinarith
    have hd := realMobius_denom_ne_zero hdet' (hH n)
    rw [hm,realMobius,div_mul_cancel₀ _ hd]
    push_cast
    ring
  have hl := (hi.comp hf).tendsto.comp hs
  have hleft : Tendsto (fun n => o₀.inv (o.f (s n))*(((-c : ℝ) : ℂ)*s n+a)) atTop
      (𝓝 (o₀.inv (o.f (u : ℂ))*(((-c : ℝ) : ℂ)*(u : ℂ)+a))) :=
    hl.mul (((tendsto_const_nhds (x := ((-c : ℝ) : ℂ))).mul hs).add tendsto_const_nhds)
  have hright : Tendsto (fun n => (d : ℂ)*s n-b) atTop (𝓝 ((d : ℂ)*(u : ℂ)-b)) :=
    ((tendsto_const_nhds (x := (d : ℂ))).mul hs).sub tendsto_const_nhds
  have heq := tendsto_nhds_unique (hleft.congr he) hright
  change o₀.inv (o.f (u : ℂ))*(((-c : ℝ) : ℂ)*(u : ℂ)+a) = (d : ℂ)*(u : ℂ)-b at heq
  have h0 : ((-c : ℝ) : ℂ)*(u : ℂ)+a = 0 := by exact_mod_cast hzero
  rw [h0,mul_zero] at heq
  have h1 : d*u-b = 0 := by exact_mod_cast heq.symm
  have ha : a = c*u := by linarith
  have hb : b = d*u := by linarith
  rw [ha,hb] at hdet
  nlinarith

end IGBlueprint.Lib.N28_3
