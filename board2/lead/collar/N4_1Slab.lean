import IGBlueprint.Lib.N4_1TransportClosed
import IGBlueprint.Lib.N4_1ItoImage

/-! A compact reflected part of the two Loewner evolutions. Time is
original capacity. The real interval contains the driver and all shared
forces, including those which have already collided. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

structure SharedSlab (ι : Type) (T : ℝ≥0) where
  O : Set ℂ
  left : ℝ
  right : ℝ
  s : ℝ → ℝ
  a : ℝ → ℝ
  f : ℝ → ℂ → ℂ
  w : ℝ → ℝ
  W : ℝ → ℝ
  v : ℝ → ι → ℝ
  V : ℝ → ι → ℝ
  opened : IsOpen O
  convex : Convex ℝ O
  interior : ∀ x ∈ Icc left right, (x : ℂ) ∈ O
  driver : MapsTo w (Icc 0 (T : ℝ)) (Icc left right)
  forces : ∀ i, MapsTo (fun t => v t i) (Icc 0 (T : ℝ)) (Icc left right)
  clock : ContinuousOn s (Icc 0 (T : ℝ))
  start : s 0 = 0
  speed : ∀ t ∈ Ioo 0 (T : ℝ), HasDerivAt s (a t ^ 2) t
  cont : ContinuousOn w (Icc 0 (T : ℝ))
  hol : ∀ t ∈ Icc 0 (T : ℝ), DifferentiableOn ℂ (f t) O
  inj : ∀ t ∈ Icc 0 (T : ℝ), InjOn (f t) O
  first : ContinuousOn (fun p : ℝ × ℂ => deriv (f p.1) p.2) (Icc 0 (T : ℝ) ×ˢ O)
  second : ContinuousOn (fun p : ℝ × ℂ => deriv (deriv (f p.1)) p.2) (Icc 0 (T : ℝ) ×ˢ O)
  slope : ∀ t ∈ Icc 0 (T : ℝ), deriv (f t) (w t) = a t
  positive : ∀ t ∈ Icc 0 (T : ℝ), 0 < a t
  mapped : ∀ t ∈ Icc 0 (T : ℝ), f t (w t) = W (s t)
  marks : ∀ t ∈ Icc 0 (T : ℝ), ∀ i, f t (v t i) = V (s t) i
  ac : ∀ i, AbsolutelyContinuousOnInterval (fun t => v t i) 0 T
  ode : ∀ i, ∀ᵐ t : ℝ, t ∈ Ioo 0 (T : ℝ) →
    w t ≠ v t i ∧ HasDerivAt (fun u => v u i) (2/(v t i-w t)) t
  flow : ∀ t ∈ Icc 0 (T : ℝ), ∀ z ∈ O, z.im ≠ 0 → f t z = f 0 z + ∫ u in (0 : ℝ)..t,
    2 * deriv (f u) (w u) ^ 2 / (f u z - f u (w u)) - 2 * deriv (f u) z / (z - w u)

namespace SharedSlab
variable {ι : Type} {T : ℝ≥0} (p : SharedSlab ι T)

theorem driver_mem (t : ℝ) (ht : t ∈ Icc 0 (T : ℝ)) : (p.w t : ℂ) ∈ p.O :=
  p.interior _ (p.driver ht)

theorem velocity :
    ContinuousOn (fun x : ℝ × ℂ => chartVelocity (p.f x.1) (p.w x.1) x.2)
      (Icc 0 (T : ℝ) ×ˢ p.O) := by
  refine velocity_on_slab p.opened p.convex p.cont p.driver_mem p.hol p.inj ?_ p.first p.second
  intro t ht
  rw [p.slope t ht]
  exact Complex.ofReal_ne_zero.mpr (p.positive t ht).ne'

theorem image_force (i : ι) :
    IntervalIntegrable (fun u => 2/(p.V u i - p.W u)) volume 0 (p.s T) ∧
      (∀ u ∈ Icc 0 (p.s T), p.V u i = p.V 0 i + ∫ y in (0 : ℝ)..u, 2/(p.V y i - p.W y)) ∧
      ∀ᵐ u : ℝ, u ∈ Icc 0 (p.s T) → p.W u ≠ p.V u i :=
  force_on_chart (V := fun u => p.V u i) T.coe_nonneg p.opened p.convex p.clock p.start p.speed
    p.cont p.driver_mem p.interior (p.forces i) p.hol p.inj p.first p.second p.slope p.positive
    p.mapped (fun t ht => p.marks t ht i) (p.ac i) (p.ode i) p.flow

end SharedSlab
end IGBlueprint.Lib.N4_1
