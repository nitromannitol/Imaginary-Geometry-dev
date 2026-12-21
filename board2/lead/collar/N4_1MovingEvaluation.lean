import IGBlueprint.Lib.N4_1SegmentFamily
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Recover the time derivative of a moving holomorphic chart at a
fixed coordinate from the time derivative along a Loewner trajectory.
Continuity of the first spatial derivative suffices, including at a
trajectory that stays fixed for part of the time interval. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
namespace IGBlueprint.Lib.N4_1

theorem hasDerivAt_fixed_of_moving {J : Set ℝ} {O : Set ℂ} (hJ : IsOpen J)
    (hO : IsOpen O) (hconv : Convex ℝ O) {f : ℝ → ℂ → ℂ} {p G : ℝ → ℂ}
    (hf : ∀ t ∈ J, DifferentiableOn ℂ (f t) O)
    (hdf : ContinuousOn (fun q : ℝ × ℂ => deriv (f q.1) q.2) (J ×ˢ O))
    (hp : ContinuousOn p J) (hpO : MapsTo p J O) {t : ℝ} (ht : t ∈ J)
    {v u : ℂ} (hv : HasDerivAt p v t) (hu : HasDerivAt G u t)
    (heq : EqOn G (fun s => f s (p s)) J) :
    HasDerivAt (fun s => f s (p t)) (u - deriv (f t) (p t) * v) t := by
  let D := fun s => dslope (f s) (p t) (p s)
  have hD : ContinuousOn D J := by
    apply continuousOn_iff_continuous_domRestrict.2
    let g : J → ℂ → ℂ := fun s => f s.1
    have h₁ : ContinuousOn (fun q : J × ℂ => deriv (g q.1) q.2) (univ ×ˢ O) :=
      hdf.comp (continuous_subtype_val.comp continuous_fst |>.prodMk continuous_snd).continuousOn
        (fun q hq => ⟨q.1.2,hq.2⟩)
    exact continuous_dslope_family hO hconv continuous_const
      (continuousOn_iff_continuous_domRestrict.1 hp) (fun _ => hpO ht) (fun s => hpO s.2)
      (fun s => hf s.1 s.2) h₁
  have hlimD : Tendsto D (𝓝[≠] t) (𝓝 (deriv (f t) (p t))) := by
    have hc : Tendsto D (𝓝[≠] t) (𝓝 (D t)) := (hD.continuousAt (hJ.mem_nhds ht)).tendsto.mono_left nhdsWithin_le_nhds
    change Tendsto D (𝓝[≠] t) (𝓝 (dslope (f t) (p t) (p t))) at hc
    rwa [dslope_same] at hc
  have hlim := hu.tendsto_slope.sub (hlimD.mul hv.tendsto_slope)
  apply hasDerivAt_iff_tendsto_slope.2
  refine hlim.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hJ.mem_nhds ht)] with s hs
  have h := eq_add_mul_dslope (f s) (p t) (p s)
  change slope G t s - D s * slope p t s = slope (fun r => f r (p t)) t s
  rw [slope_def_module,slope_def_module,slope_def_module,heq hs,heq ht]
  simp only [D,Complex.real_smul]
  rw [h]
  ring

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.hasDerivAt_fixed_of_moving
