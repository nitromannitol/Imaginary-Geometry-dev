import IGBlueprint.Lib.N25_6TubeDifference
import IGBlueprint.Lib.N29_1TurnConstant
import QuantumZipper.Proofs.Complex.HoloLog

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open scoped Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib

/-- When both factors lie in the right half-plane, the difference of
their principal logarithms is the principal logarithm of their ratio. -/
theorem log_div_of_re_pos {u v : ℂ} (hu : 0<u.re) (hv : 0<v.re) :
    Complex.log (u/v)=Complex.log u-Complex.log v := by
  have hun : u≠0 := fun h=>by simp [h] at hu
  have hvn : v≠0 := fun h=>by simp [h] at hv
  have huarg := (abs_lt.1 ((Complex.abs_arg_lt_pi_div_two_iff).2 (Or.inl hu)))
  have hvarg := (abs_lt.1 ((Complex.abs_arg_lt_pi_div_two_iff).2 (Or.inl hv)))
  have him : -π<(Complex.log u-Complex.log v).im ∧ (Complex.log u-Complex.log v).im≤π := by
    simp only [Complex.sub_im,Complex.log_im]
    constructor <;> linarith
  rw [←Complex.log_exp him.1 him.2,Complex.exp_sub,Complex.exp_log hun,Complex.exp_log hvn]

/-- Continuous logarithms of the same nonzero function differ by one
constant integer multiple of the full turn on a connected set. -/
theorem log_sub_constant {U : Set ℂ} (hU : IsPreconnected U)
    {f g : ℂ→ℂ} (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (he : ∀ z∈U,Complex.exp (f z)=Complex.exp (g z))
    {x y : ℂ} (hx : x∈U) (hy : y∈U) : f x-g x=f y-g y := by
  have hturn (z : ℂ) (hz : z∈U) : ∃ n : ℤ, (f z-g z).im=n*fullTurn := by
    obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (he z hz)
    have h := congrArg Complex.im hn
    simp [Complex.mul_im] at h
    exact ⟨n,by unfold fullTurn; simp [Complex.sub_im];linarith⟩
  have hi := N29_1.connected_turn_constant hU
    (Complex.continuous_im.comp_continuousOn (hf.sub hg)) hturn hx hy
  have hre (z : ℂ) (hz : z∈U) : (f z-g z).re=0 := by
    have h := congrArg norm (he z hz)
    rw [Complex.norm_exp,Complex.norm_exp,Real.exp_eq_exp] at h
    simp [Complex.sub_re,h]
  exact Complex.ext ((hre x hx).trans (hre y hy).symm) hi

/-- The normalized divided-difference logarithm agrees with any two
specified continuous branches as soon as their difference is pinned
at a single point of the connected observation. -/
theorem log_difference_of_anchor {U : Set ℂ} (hU : IsPreconnected U)
    {a : ℂ} (ha : a∈U) {L P Q f g : ℂ→ℂ}
    (hL : ContinuousOn L U) (hP : ContinuousOn P U) (hQ : ContinuousOn Q U)
    (hExpL : ∀ z∈U,Complex.exp (L z)=f z/g z)
    (hExpP : ∀ z∈U,Complex.exp (P z)=f z)
    (hExpQ : ∀ z∈U,Complex.exp (Q z)=g z)
    (hAnchor : L a=P a-Q a) :
    EqOn L (fun z=>P z-Q z) U := by
  intro z hz
  have hExp : ∀ w∈U,Complex.exp (L w)=Complex.exp (P w-Q w) := by
    intro w hw
    rw [hExpL w hw,Complex.exp_sub,hExpP w hw,hExpQ w hw]
  exact sub_eq_zero.1 ((log_sub_constant hU hL (hP.sub hQ) hExp hz ha).trans
    (sub_eq_zero.2 hAnchor))

/-- The denominator target log is globally principal throughout a
half-plane slit domain. Its far-normalized logarithm needs no cut
or branch choice because both rotated factors have positive real part. -/
theorem lower_difference_globally {U : Set ℂ} (hU : IsPreconnected U)
    (hUH : U⊆{z : ℂ|0<z.im}) {k : ℂ→ℂ} (hk : ContinuousOn k U)
    (hkH : MapsTo k U {z : ℂ|0<z.im}) {a b : ℂ} (ha : 0<a.im) (hb : 0<b.im)
    {L : ℂ→ℂ} (hL : ContinuousOn L U)
    (hExp : ∀ z∈U,Complex.exp (L z)=(k z-star b)/(z-star a))
    {z₀ : ℂ} (hz₀ : z₀∈U) (hFar : L z₀=Complex.log ((k z₀-star b)/(z₀-star a))) :
    EqOn L (fun z=>lowerTargetLog b (k z)-lowerTargetLog a z) U := by
  let f (z : ℂ) := -I*(k z-star b)
  let g (z : ℂ) := -I*(z-star a)
  have hfr (z : ℂ) (hz : z∈U) : 0<(f z).re := by
    have : 0<(k z).im := hkH hz
    dsimp [f]
    simp [Complex.mul_re]
    linarith
  have hgr (z : ℂ) (hz : z∈U) : 0<(g z).re := by
    have : 0<z.im := hUH hz
    dsimp [g]
    simp [Complex.mul_re]
    linarith
  have hfc : ContinuousOn f U := (continuousOn_const.mul (hk.sub continuousOn_const))
  have hgc : ContinuousOn g U := (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  have hfLog : ContinuousOn (fun z=>Complex.log (f z)) U := fun z hz=>
    (continuousAt_clog (Or.inl (hfr z hz))).comp_continuousWithinAt (hfc z hz)
  have hgLog : ContinuousOn (fun z=>Complex.log (g z)) U := fun z hz=>
    (continuousAt_clog (Or.inl (hgr z hz))).comp_continuousWithinAt (hgc z hz)
  have hratio (z : ℂ) : f z/g z=(k z-star b)/(z-star a) := by
    dsimp [f,g]
    rw [mul_div_mul_left _ _ (neg_ne_zero.2 Complex.I_ne_zero)]
  exact log_difference_of_anchor hU hz₀ hL hfLog hgLog
    (fun z hz=>by rw [hratio];exact hExp z hz)
    (fun z hz=>Complex.exp_log (fun h=>by have hp : 0<(f z).re := hfr z hz; have h0 := congrArg Complex.re h; simp only [Complex.zero_re] at h0; linarith))
    (fun z hz=>Complex.exp_log (fun h=>by have hp : 0<(g z).re := hgr z hz; have h0 := congrArg Complex.re h; simp only [Complex.zero_re] at h0; linarith))
    (by rw [hFar,←hratio,log_div_of_re_pos (hfr z₀ hz₀) (hgr z₀ hz₀)]; try rfl)

end IGBlueprint.Lib.N25_6
