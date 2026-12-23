import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N27_5PlainSample
import IGBlueprint.Lib.N25_2FieldBasics

/-!
# Step 1a of 79.1, `StartStep`: rules for `pullAdd`

`pull_congr`: only the values on the window count. `pull_shift`: a constant is added before or after.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1PosSta

open IGBlueprint

variable {U V : Window} {f g : ℂ → ℂ} {a b : ℂ → ℝ}

theorem pull_congr (hf : EqOn f g (points V)) (ha : EqOn a b (points V)) (h : Fld U) : pullAdd V f a h = pullAdd V g b h := by
  have key : ∀ {f g : ℂ → ℂ} {a b : ℂ → ℝ}, EqOn f g (points V) → EqOn a b (points V) → ∀ k : Fld V, PullAdd f a h k → PullAdd g b h k := by
    intro f g a b hf ha k hk φ
    obtain ⟨ψ, h1, h2, h3⟩ := hk φ
    refine ⟨ψ, by rwa [← hf.image_eq], fun z hz => ?_, ?_⟩
    · have hd : deriv g z = deriv f z := (hf.symm.eventuallyEq_of_mem (V.isOpen.mem_nhds hz)).deriv_eq
      rw [← hf hz, hd]; exact h2 z hz
    · rw [h3]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      by_cases hz : z ∈ points V
      · show a z * φ z = b z * φ z
        rw [ha hz]
      · have h0 : φ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h)
        show a z * φ z = b z * φ z
        rw [h0, mul_zero, mul_zero]
  unfold pullAdd
  exact congrArg _ (funext fun k => propext ⟨key hf ha k, key hf.symm ha.symm k⟩)

theorem pull_same (c : ℝ) (k : Fld V) : pullAdd V (fun z => z) (fun _ => c) k = shift k c := by
  obtain ⟨P, h1, h2, -, h4⟩ := N4_6FieldCompose.pullAdd_rule (U := V) (V := V) (f := fun z => z) (b := fun _ => c) differentiableOn_id
    (injOn_id _) (mapsTo_id _) continuousOn_const
  ext φ
  have e : P φ = φ := by
    ext z
    by_cases hz : z ∈ points V
    · have := h4 φ z hz
      rwa [show deriv (fun z : ℂ => z) z = 1 from deriv_id z, norm_one, one_pow, mul_one] at this
    · rw [image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h),
        image_eq_zero_of_notMem_tsupport fun h => hz ((P φ).tsupport_subset h)]
  rw [h2, e]
  show _ = k φ + regular V (fun _ => c) φ
  rw [N25_2.regular_apply (continuousOn_const.locallyIntegrableOn V.isOpen.measurableSet)]

theorem pull_shift (hf : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V)) (hm : MapsTo f (points V) (points U))
    (ha : ContinuousOn a (points V)) (c : ℝ) (h : Fld U) : shift (pullAdd V f a h) c = pullAdd V f (fun z => a z + c) h := by
  rw [← pull_same]
  exact N4_6FieldCompose.pullAdd_comp (g := fun z => z) hf hi hm ha differentiableOn_id (injOn_id _) (mapsTo_id _) continuousOn_const h

end IGBlueprint.Lib.N79_1PosSta
