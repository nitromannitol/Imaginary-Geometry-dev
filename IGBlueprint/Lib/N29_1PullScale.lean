import IGBlueprint.Lib.PlaneFieldChart
import IGBlueprint.Lib.N4_6FieldCompose

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N29_1
open IGBlueprint

/-- Chart transport is determined by the restrictions of the chart and its
continuous correction to the source window. -/
theorem pullAdd_eqOn {U V : Window} {f f' : ℂ → ℂ} {g g' : ℂ → ℝ}
    (hf : EqOn f f' (points V)) (hg : EqOn g g' (points V)) (H : Fld U) :
    pullAdd V f g H = pullAdd V f' g' H := by
  have hderiv (z : ℂ) (hz : z ∈ points V) : deriv f z = deriv f' z :=
    (eventuallyEq_of_mem (V.isOpen.mem_nhds hz) fun w hw => hf hw).deriv_eq
  have him : f '' points V = f' '' points V := hf.image_eq
  have hI (φ : Test V) : (∫ z, g z * φ z) = ∫ z, g' z * φ z := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    change g z * φ z = g' z * φ z
    by_cases hz : z ∈ points V
    · rw [hg hz]
    · simp [φ.zero_on_compl hz]
  unfold pullAdd
  congr 1
  funext K
  apply propext
  unfold PullAdd
  simp only [him,hI]
  constructor
  · intro h φ
    obtain ⟨ψ,hs,hj,hk⟩ := h φ
    exact ⟨ψ,hs,fun z hz => by rw [← hf hz,← hderiv z hz]; exact hj z hz,hk⟩
  · intro h φ
    obtain ⟨ψ,hs,hj,hk⟩ := h φ
    exact ⟨ψ,hs,fun z hz => by rw [hf hz,hderiv z hz]; exact hj z hz,hk⟩

/-- Pulling back the field by a dilation and then by the inversely dilated chart
gives the original chart pullback, with the constant insertions cancelling. -/
theorem pullAdd_scale_comp {V : Window} {f f' : ℂ → ℂ} {a : ℂ} (ha : a ≠ 0)
    (hf : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V))
    (hff : EqOn f' (fun z => a⁻¹*f z) (points V))
    {g g' : ℂ → ℝ} (hg : ContinuousOn g (points V)) (c : ℝ)
    (hgg : EqOn g' (fun z => g z-c) (points V)) (H : PlaneField) :
    pullAdd V f' g' (pullAdd ⊤ (fun z => a*z) (fun _ => c) H) = pullAdd V f g H := by
  have hf' : DifferentiableOn ℂ f' (points V) := (hf.const_mul a⁻¹).congr hff
  have hi' : InjOn f' (points V) := by
    intro u hu v hv he
    rw [hff hu,hff hv] at he
    exact hi hu hv (mul_left_cancel₀ (inv_ne_zero ha) he)
  have hg' : ContinuousOn g' (points V) := (hg.sub continuousOn_const).congr hgg
  have hD : DifferentiableOn ℂ (fun z : ℂ => a*z) (points (⊤ : Window)) :=
    (differentiable_id.const_mul a).differentiableOn
  have hDi : InjOn (fun z : ℂ => a*z) (points (⊤ : Window)) := fun _ _ _ _ h => mul_left_cancel₀ ha h
  rw [N4_6FieldCompose.pullAdd_comp hD hDi (fun _ _ => mem_univ _) continuousOn_const
    hf' hi' (fun _ _ => mem_univ _) hg']
  apply pullAdd_eqOn _ _ H
  · intro z hz
    change a*f' z = f z
    rw [hff hz,← mul_assoc,mul_inv_cancel₀ ha,one_mul]
  · intro z hz
    change c+g' z = g z
    rw [hgg hz]
    ring

end IGBlueprint.Lib.N29_1
