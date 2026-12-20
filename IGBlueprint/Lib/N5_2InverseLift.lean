import IGBlueprint.Geometry
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex

namespace IGBlueprint.Lib.N5_2
open IGBlueprint

/-- A conformal inverse has the negative of the original real lift at
its actual inverse point, with no ambiguity by a multiple of two pi. -/
theorem inverse_lift {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V)
    {f g : ℂ → ℂ} {a : ℂ → ℝ} (hf : DifferentiableOn ℂ f U)
    (hL : Lift U f a) (hgf : LeftInvOn g f U) (hfg : RightInvOn g f V)
    (hgm : MapsTo g V U) : DifferentiableOn ℂ g V ∧ Lift V g (fun z=> -a (g z)) := by
  have hd (z : ℂ) (hz : z∈V) : HasDerivAt g (deriv f (g z))⁻¹ z := by
    have hx := hgm hz
    have hfa := hf.analyticAt (hU.mem_nhds hx)
    have he : ∀ᶠ x in 𝓝 (g z),g (f x)=x := Filter.mem_of_superset (hU.mem_nhds hx) (fun _ h=>hgf h)
    have h := hfa.hasStrictDerivAt.to_local_left_inverse (hL.2 _ hx).1 he
    rw [hfg hz] at h
    exact h.hasDerivAt
  have hgd : DifferentiableOn ℂ g V := fun z hz=>(hd z hz).differentiableAt.differentiableWithinAt
  refine ⟨hgd, (hL.1.comp hgd.continuousOn hgm).neg,fun z hz=>?_⟩
  rw [(hd z hz).deriv]
  obtain ⟨hne,he⟩ := hL.2 (g z) (hgm hz)
  refine ⟨inv_ne_zero hne,?_⟩
  have hcis : cis (-a (g z))=(cis (a (g z)))⁻¹ := by
    unfold cis
    rw [←Complex.exp_neg]
    congr 1
    push_cast
    ring
  rw [norm_inv,Complex.ofReal_inv,hcis]
  calc (deriv f (g z))⁻¹ = (((‖deriv f (g z)‖:ℝ):ℂ)*cis (a (g z)))⁻¹ := congrArg Inv.inv he
    _ = _ := by rw [mul_inv_rev,mul_comm]

end IGBlueprint.Lib.N5_2
