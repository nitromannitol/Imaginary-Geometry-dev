import IGBlueprint.Lib.ChartGirs
import IGBlueprint.Lib.N4_1ItoImage
import IGBlueprint.Lib.N4_1ItoNormalize
import IGBlueprint.Lib.N4_1ItoPathLive
import IGBlueprint.Lib.N4_1ItoRepresent
import IGBlueprint.Lib.N4_1TransportClosed
section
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
end
end
section
/-! The compensated target drift on the old clock. The pointwise
fractions need not extend continuously across the collision set. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal
namespace IGBlueprint.Lib.N4_1.SharedSlab

variable {ι : Type} [Fintype ι] {T : ℝ≥0} (p : SharedSlab ι T)

def correction (q : ℝ) (b : ι → ℝ) (R : ℝ → ℝ) (u : ℝ) : ℝ :=
  chartDrift q b (p.f u) (p.w u) (fun i => p.v u i) (R u)

def drift (q : ℝ) (b : ι → ℝ) (R : ℝ → ℝ) (u : ℝ) : ℝ :=
  ((∑ i, b i / (p.w u - p.v u i)) + R u) / Real.sqrt q - p.correction q b R u

def compensator (q : ℝ) (b : ι → ℝ) (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..p.s t, (∑ i, b i / (p.W u - p.V u i)) / Real.sqrt q

def sliceSpeed (q : ℝ) (u v : ℝ) : ℝ :=
  (chartVelocity (p.f u) (p.w u) (p.w v)).re / Real.sqrt q

def curvature (q : ℝ) (u : ℝ) : ℝ :=
  Real.sqrt q * (deriv (deriv (p.f u)) (p.w u)).re / 2

theorem image_compensator {q : ℝ} (hq : 0 < q) (b : ι → ℝ) (R : ℝ → ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 (T : ℝ)) :
    p.compensator q b t = ∫ u in (0 : ℝ)..t,
      p.sliceSpeed q u u + p.a u * p.drift q b R u + p.curvature q u := by
  symm
  refine integral_comp_image hq b p.f p.w p.W p.v p.V R p.a p.s p.clock p.start p.speed
    (fun u hu => p.slope u (Ioo_subset_Icc_self hu))
    (fun u hu => p.positive u (Ioo_subset_Icc_self hu))
    (fun u hu => p.mapped u (Ioo_subset_Icc_self hu))
    (fun u hu => p.marks u (Ioo_subset_Icc_self hu)) ?_ ?_ ?_ ht
  · filter_upwards [ae_all_iff.mpr p.ode] with u hu h i using (hu i h).1
  · intro u hu i h
    have h' := Ioo_subset_Icc_self hu
    exact fun e => h (Complex.ofReal_injective
      (p.inj u h' (p.driver_mem u h') (p.interior _ (p.forces i h')) e))
  · intro u hu
    have h' := Ioo_subset_Icc_self hu
    obtain ⟨r,hr,hb⟩ := isOpen_iff.mp p.opened _ (p.driver_mem u h')
    exact ⟨r,hr,(p.hol u h').mono hb⟩

omit [Fintype ι] in
private theorem slice_velocity_continuous {v : ℝ} (hv : v ∈ Icc 0 (T : ℝ)) :
    ContinuousOn (fun u => chartVelocity (p.f u) (p.w u) (p.w v)) (Icc 0 (T : ℝ)) := by
  let F : ℝ → ℝ × ℂ := fun u => (u,(p.w v : ℂ))
  have hF : Continuous F := continuous_id.prodMk continuous_const
  have hm : MapsTo F (Icc 0 (T : ℝ)) (Icc 0 (T : ℝ) ×ˢ p.O) :=
    fun u hu => ⟨hu,p.driver_mem v hv⟩
  let g : ℝ × ℂ → ℂ := fun z => chartVelocity (p.f z.1) (p.w z.1) z.2
  have hg : ContinuousOn g (Icc 0 (T : ℝ) ×ˢ p.O) := p.velocity
  have h : ContinuousOn (g ∘ F) (Icc 0 (T : ℝ)) := hg.comp hF.continuousOn hm
  have he : g ∘ F = fun u : ℝ => chartVelocity (p.f u) (p.w u) (p.w v) := by
    funext u
    rfl
  rw [← he]
  exact h

omit [Fintype ι] in
theorem slice_increment (q y : ℝ) {v t : ℝ} (hv : v ∈ Icc 0 (T : ℝ))
    (ht : t ∈ Icc 0 (T : ℝ)) :
    ((p.f t (p.w v)).re - y) / Real.sqrt q - ((p.f 0 (p.w v)).re - y) / Real.sqrt q =
      ∫ u in (0 : ℝ)..t, p.sliceSpeed q u v := by
  let F : ℝ → ℂ := fun u => p.f u (p.w v)
  let V : ℝ → ℂ := fun u => chartVelocity (p.f u) (p.w u) (p.w v)
  have hf : ContinuousOn F (Icc 0 (T : ℝ)) ∧
      ∀ t ∈ Ioo 0 (T : ℝ), HasDerivAt F (V t) t :=
    chart_flow_reflection p.opened T.coe_nonneg p.driver_mem p.hol p.inj
      p.velocity p.flow _ (p.driver_mem v hv)
  have hV : ContinuousOn V (Icc 0 (T : ℝ)) := p.slice_velocity_continuous hv
  change ((F t).re-y) / Real.sqrt q - ((F 0).re-y) / Real.sqrt q =
    ∫ u in (0 : ℝ)..t, (V u).re / Real.sqrt q
  exact scaled_slice_increments (f := F) (V := V) hf.1 hV hf.2 y (Real.sqrt q) ht

end IGBlueprint.Lib.N4_1.SharedSlab
end
end
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.slice_increment
