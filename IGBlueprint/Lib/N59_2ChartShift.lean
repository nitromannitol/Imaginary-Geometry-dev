import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N25_2Pin

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
namespace IGBlueprint.Lib.N59_2

/-- Changing a derivative argument by a constant adds the corresponding
constant to the literally pulled-back field. -/
theorem coordField_argument_shift {U V : Window} {f : ℂ→ℂ} {a : ℂ→ℝ} {σ : ℝ}
    (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V))
    (hm : MapsTo f (points V) (points U)) (ha : ContinuousOn a (points V))
    (h : Fld U) (c : ℝ) :
    coordField V f (fun z => a z+c) σ h = shift (coordField V f a σ h) (-σ*c) := by
  obtain ⟨P,hPs,hPe,hPi,hPj⟩ := N4_6FieldCompose.pullAdd_rule hd hi hm
    (continuousOn_const.mul ha : ContinuousOn (fun z => -σ*a z) (points V))
  obtain ⟨Q,hQs,hQe,hQi,hQj⟩ := N4_6FieldCompose.pullAdd_rule hd hi hm
    (continuousOn_const.mul (ha.add continuousOn_const) :
      ContinuousOn (fun z => -σ*(a z+c)) (points V))
  have hPQ (φ : Test V) : P φ=Q φ := by
    ext y
    by_cases hy : y∈f '' points V
    · obtain ⟨z,hz,rfl⟩ := hy
      have hn := QuantumZipper.CA.deriv_ne_zero_of_injOn V.isOpen hd hi hz
      exact mul_right_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.2 hn))
        ((hPj φ z hz).trans (hQj φ z hz).symm)
    · rw [image_eq_zero_of_notMem_tsupport (fun ht => hy (hPs φ ht)),
        image_eq_zero_of_notMem_tsupport (fun ht => hy (hQs φ ht))]
  ext φ
  rw [N25_2Pin.shift_apply]
  unfold coordField
  have hQ := hQe h φ
  have hP := hPe h φ
  change pullAdd V f (fun z => -σ*(a z+c)) h φ = _ at hQ
  change pullAdd V f (fun z => -σ*a z) h φ = _ at hP
  rw [hQ,hP,←hPQ]
  change h (P φ)+(∫ z,-σ*(a z+c)*φ z) =
    h (P φ)+(∫ z,-σ*a z*φ z)+(-σ*c)*mass φ
  have hInt : Integrable (fun z : ℂ => -σ*a z*φ z) := N4_6FieldCompose.integrable_mul_test
    (continuousOn_const.mul ha : ContinuousOn (fun z => -σ*a z) (points V)) φ
  have hcInt : Integrable (fun z : ℂ => φ z) := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have he : (fun z => -σ*(a z+c)*φ z) = fun z => -σ*a z*φ z+(-σ*c)*φ z := by
    funext z
    ring
  rw [he,integral_add hInt (hcInt.const_mul (-σ*c)),integral_const_mul]
  unfold mass
  ring

end IGBlueprint.Lib.N59_2
