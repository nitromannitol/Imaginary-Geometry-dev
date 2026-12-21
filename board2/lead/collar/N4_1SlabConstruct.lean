import IGBlueprint.Lib.N4_1Slab
import IGBlueprint.Lib.N4_1ChartFlowIntegral

/-! Construct the compact transformed Loewner system directly from a
reflected local chart. The image force paths are determined by the
chart and its strictly increasing capacity clock. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Complex Function
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

def chartImageForces {ι : Type} (T : ℝ≥0) (s : ℝ → ℝ) (f : ℝ → ℂ → ℂ)
    (v : ℝ → ι → ℝ) (u : ℝ) (i : ι) : ℝ :=
  let t := invFunOn s (Icc 0 (T : ℝ)) u
  (f t (v t i)).re

theorem chartImageForces_read {ι : Type} {T : ℝ≥0} {s : ℝ → ℝ} (hs : StrictMonoOn s (Icc 0 (T : ℝ)))
    (f : ℝ → ℂ → ℂ) (v : ℝ → ι → ℝ) {t : ℝ} (ht : t ∈ Icc 0 (T : ℝ)) (i : ι) :
    chartImageForces T s f v (s t) i = (f t (v t i)).re := by
  unfold chartImageForces
  rw [hs.injOn.leftInvOn_invFunOn ht]

def sharedSlab_of_pde {ι : Type} {T : ℝ≥0} {O : Set ℂ} {l r : ℝ} {s : ℝ → ℝ}
    {f : ℝ → ℂ → ℂ} {w W : ℝ → ℝ} {v : ℝ → ι → ℝ}
    (hO : IsOpen O) (hconv : Convex ℝ O) (hint : ∀ x ∈ Icc l r, (x : ℂ) ∈ O)
    (hw : MapsTo w (Icc 0 (T : ℝ)) (Icc l r))
    (hv : ∀ i, MapsTo (fun t => v t i) (Icc 0 (T : ℝ)) (Icc l r))
    (hs : ContinuousOn s (Icc 0 (T : ℝ))) (hs0 : s 0 = 0)
    (hsm : StrictMonoOn s (Icc 0 (T : ℝ)))
    (hsd : ∀ t ∈ Ioo 0 (T : ℝ), HasDerivAt s ((deriv (f t) (w t)).re^2) t)
    (hwc : ContinuousOn w (Icc 0 (T : ℝ)))
    (hf : ∀ t ∈ Icc 0 (T : ℝ), DifferentiableOn ℂ (f t) O)
    (hfi : ∀ t ∈ Icc 0 (T : ℝ), InjOn (f t) O)
    (hfc : ContinuousOn (fun p : ℝ × ℂ => f p.1 p.2) (Icc 0 (T : ℝ) ×ˢ O))
    (hfd : ContinuousOn (fun p : ℝ × ℂ => deriv (f p.1) p.2) (Icc 0 (T : ℝ) ×ˢ O))
    (hfdd : ContinuousOn (fun p : ℝ × ℂ => deriv (deriv (f p.1)) p.2) (Icc 0 (T : ℝ) ×ˢ O))
    (hreal : ∀ t ∈ Icc 0 (T : ℝ), (deriv (f t) (w t)).im = 0)
    (hpos : ∀ t ∈ Icc 0 (T : ℝ), 0 < (deriv (f t) (w t)).re)
    (hm : ∀ t ∈ Icc 0 (T : ℝ), f t (w t) = (W (s t) : ℂ))
    (hmarks : ∀ t ∈ Icc 0 (T : ℝ), ∀ i, (f t (v t i)).im = 0)
    (hac : ∀ i, AbsolutelyContinuousOnInterval (fun t => v t i) 0 T)
    (hode : ∀ i, ∀ᵐ t : ℝ, t ∈ Ioo 0 (T : ℝ) →
      w t ≠ v t i ∧ HasDerivAt (fun u => v u i) (2/(v t i-w t)) t)
    (hpde : ∀ t ∈ Ioo 0 (T : ℝ), ∀ z ∈ O, z.im ≠ 0 →
      HasDerivAt (fun u => f u z)
        (2 * deriv (f t) (w t)^2 / (f t z-f t (w t)) - 2*deriv (f t) z/(z-w t)) t) :
    SharedSlab ι T where
  O := O
  left := l
  right := r
  s := s
  a := fun t => (deriv (f t) (w t)).re
  f := f
  w := w
  W := W
  v := v
  V := chartImageForces T s f v
  opened := hO
  convex := hconv
  interior := hint
  driver := hw
  forces := hv
  clock := hs
  start := hs0
  speed := hsd
  cont := hwc
  hol := hf
  inj := hfi
  first := hfd
  second := hfdd
  slope := fun t ht => Complex.ext (by simp) (by simpa using hreal t ht)
  positive := hpos
  mapped := hm
  marks := fun t ht i => by
    rw [chartImageForces_read hsm f v ht i]
    exact Complex.ext (by simp) (by simpa using hmarks t ht i)
  ac := hac
  ode := hode
  flow := chart_flow_of_pde hwc (fun t ht => hint _ (hw ht)) hfi hfc hfd hpde

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.chartImageForces_read
#print axioms IGBlueprint.Lib.N4_1.sharedSlab_of_pde
