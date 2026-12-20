import IGBlueprint.Lib.N4_5X
import IGBlueprint.Lib.N4_1CompositeConjugation
import InteractingSLE.Spec.Ito.Loewner
import InteractingSLE.Spec.Coupling.MartMeans2Lemma71

/-! The winding terms on the two actual Loewner clocks are related
by the continuous derivative argument of the moving chart, calibrated
at the initial chart. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex QuantumZipper InteractingSLE
namespace IGBlueprint.Lib.N4_1
open N4_5X

theorem ambient_winding_chain {W U : ℝ → ℝ} (hW : Continuous W) (hU : Continuous U)
    {T S : ℝ} (hT : 0 ≤ T) (hS : 0 ≤ S)
    {z y : ℂ} (hz : z ∈ H \ fwdHull W T) (hy : y ∈ H \ fwdHull U S)
    {s : ℝ → ℝ} (hs : ContinuousOn s (Icc 0 T)) (hs0 : s 0 = 0)
    (hsI : MapsTo s (Icc 0 T) (Icc 0 S))
    {d₀ : ℂ} {a₀ : ℝ} (ha₀ : ArgOf a₀ d₀)
    {d : ℝ → ℂ} {A : ℝ → ℝ} (hA : ContinuousOn A (Icc 0 T)) (hA0 : A 0 = a₀)
    (harg : ∀ t ∈ Icc 0 T, ArgOf (A t) (d t))
    (hderiv : ∀ t ∈ Icc 0 T,
      deriv (fwdMap U (s t)) y * d₀ = d t * deriv (fwdMap W t) z) :
    ∀ t ∈ Icc 0 T, (logDerivFwd U (s t) y).im + a₀ = A t + (logDerivFwd W t z).im := by
  let p (t : ℝ) := (logDerivFwd U (s t) y).im + a₀
  let q (t : ℝ) := A t + (logDerivFwd W t z).im
  have hp : ContinuousOn p (Icc 0 T) :=
    ((Complex.continuous_im.comp_continuousOn (Ito.continuousOn_logDerivFwd hU hS hy)).comp hs hsI).add continuousOn_const
  have hq : ContinuousOn q (Icc 0 T) :=
    hA.add (Complex.continuous_im.comp_continuousOn (Ito.continuousOn_logDerivFwd hW hT hz))
  have hd : MapsTo (fun t => p t-q t) (Icc 0 T) N4_5.TT := by
    intro t ht
    have hz' : z ∈ H \ fwdHull W t := ⟨hz.1,fun h => hz.2 (fwdHull_mono.1 ht.2 h)⟩
    have hy' : y ∈ H \ fwdHull U (s t) := ⟨hy.1,fun h => hy.2 (fwdHull_mono.1 (hsI ht).2 h)⟩
    have hp' : ArgOf (p t) (deriv (fwdMap U (s t)) y*d₀) := by
      rw [Ito.deriv_fwdMap_eq_exp hU (hsI ht).1 hy']
      exact argOf_mul (argOf_exp _) ha₀
    have hq' : ArgOf (q t) (deriv (fwdMap U (s t)) y*d₀) := by
      rw [hderiv t ht,Ito.deriv_fwdMap_eq_exp hW ht.1 hz']
      exact argOf_mul (harg t ht) (argOf_exp _)
    have he := N4_5.sub_mem_TT (argOf_sub_mem_TT hp') (argOf_sub_mem_TT hq')
    convert he using 1
    ring
  intro t ht
  have h0 : 0 ∈ Icc 0 T := ⟨le_rfl,hT⟩
  have hconstant := (convex_Icc (0:ℝ) T).isPreconnected.constant_of_mapsTo N4_5.isDiscrete_TT
    (hp.sub hq) hd ht h0
  have hzero : p 0-q 0 = 0 := by
    simp [p,q,hs0,hA0,Coupling.MartMeans2.logDerivFwd_zero]
  change p t-q t = p 0-q 0 at hconstant
  rw [hzero] at hconstant
  exact sub_eq_zero.1 hconstant

end IGBlueprint.Lib.N4_1
