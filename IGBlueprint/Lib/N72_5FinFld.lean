import IGBlueprint.Lib.N14_1LocalField
import IGBlueprint.Lib.N27_3FinRead
import IGBlueprint.Lib.N25_2FieldBasics

/-!
# Node 72.5, the walks: calculus of the transported fields

`pa_rule`: one transport of tests for all summands. `link`: if two fields agree in the coordinates `f₁`, `f₂` and the second one is a third field read
in the coordinate `f₃`, then the opposite of the first one is the opposite of the third one, with the sum of the summands.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N72_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N4_6FieldCompose (pullAdd_rule pullAdd_comp integrable_mul_test)

variable {U V W M : Window} {f f₁ f₂ f₃ q : ℂ → ℂ}

theorem pa_rule (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V)) (hm : MapsTo f (points V) (points U)) :
    ∃ P : Test V → Test U, ∀ b, ContinuousOn b (points V) → ∀ (h : Fld U) (φ : Test V), pullAdd V f b h φ = h (P φ) + ∫ z, b z * φ z := by
  obtain ⟨P, p1, p2, -, p4⟩ := pullAdd_rule hd hi hm (b := fun _ => (0 : ℝ)) continuousOn_const
  refine ⟨P, fun b hb h φ => ?_⟩
  obtain ⟨P', q1, q2, -, q4⟩ := pullAdd_rule hd hi hm hb
  have he : P' φ = P φ := by
    ext y
    by_cases hy : y ∈ f '' points V
    · obtain ⟨z, hz, rfl⟩ := hy
      have hne : deriv f z ≠ 0 := QuantumZipper.CA.deriv_ne_zero_of_injOn V.isOpen hd hi hz
      exact mul_right_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.2 hne)) ((q4 φ z hz).trans (p4 φ z hz).symm)
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hy (q1 φ h)), image_eq_zero_of_notMem_tsupport (fun h => hy (p1 φ h))]
  rw [q2, he]

theorem pa_neg (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V)) (hm : MapsTo f (points V) (points U)) {b b' : ℂ → ℝ}
    (hb : ContinuousOn b (points V)) (hb' : ContinuousOn b' (points V)) {h : Fld U} {k : Fld W} {f' : ℂ → ℂ}
    (hd' : DifferentiableOn ℂ f' (points V)) (hi' : InjOn f' (points V)) (hm' : MapsTo f' (points V) (points W)) {c c' : ℂ → ℝ}
    (hc : ContinuousOn c (points V)) (hc' : ContinuousOn c' (points V))
    (he : pullAdd V f b h = pullAdd V f' c k) (hs : ∀ z ∈ points V, b z + b' z = c z + c' z) :
    pullAdd V f b' (-h) = pullAdd V f' c' (-k) := by
  obtain ⟨P, hP⟩ := pa_rule hd hi hm
  obtain ⟨P', hP'⟩ := pa_rule hd' hi' hm'
  refine N25_2.fld_ext fun φ => ?_
  have h1 : pullAdd V f b h φ = pullAdd V f' c k φ := by rw [he]
  rw [hP b hb, hP' c hc] at h1
  rw [hP b' hb', hP' c' hc']
  have h2 : (∫ z, b z * φ z) + ∫ z, b' z * φ z = (∫ z, c z * φ z) + ∫ z, c' z * φ z := by
    rw [← integral_add (integrable_mul_test hb φ) (integrable_mul_test hb' φ), ← integral_add (integrable_mul_test hc φ) (integrable_mul_test hc' φ)]
    congr 1
    funext z
    by_cases hz : z ∈ points V
    · linear_combination (φ z) * hs z hz
    · rw [image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h)]; ring
  have h3 : (-h) (P φ) = -(h (P φ)) := rfl
  have h4 : (-k) (P' φ) = -(k (P' φ)) := rfl
  rw [h3, h4]
  linarith

theorem pa_reg (hV : V ≤ U) {m : ℂ → ℝ} (hm : ContinuousOn m (points V)) (h : Fld U) :
    restrictField V h + regular V m = pullAdd V (fun z => z) m h := by
  obtain ⟨P, hP⟩ := pa_rule (f := fun z : ℂ => z) (U := U) (V := V) differentiableOn_id (injOn_id _) hV
  refine N25_2.fld_ext fun φ => ?_
  rw [← N27_3Fin.pullAdd_self hV, hP m hm]
  show pullAdd V (fun z => z) (fun _ => 0) h φ + regular V m φ = _
  rw [hP _ continuousOn_const, N25_2.regular_apply (hm.locallyIntegrableOn V.isOpen.measurableSet)]
  simp

/-- **Two transports of one field.** `f` is read on `M`, `f'` on `M`; both are followed by `q`. -/
theorem pa_pull (hq : DifferentiableOn ℂ q (points V)) (hqi : InjOn q (points V)) (hqm : MapsTo q (points V) (points M)) {U' : Window}
    {f f' : ℂ → ℂ} (hd : DifferentiableOn ℂ f (points M)) (hi : InjOn f (points M)) (hm : MapsTo f (points M) (points U)) {b c : ℂ → ℝ}
    (hb : ContinuousOn b (points M)) (hd' : DifferentiableOn ℂ f' (points M)) (hi' : InjOn f' (points M)) (hm' : MapsTo f' (points M) (points U'))
    (hc : ContinuousOn c (points M)) {h : Fld U} {k : Fld U'} (he : pullAdd M f b h = pullAdd M f' c k) :
    pullAdd V (f ∘ q) (b ∘ q) h = pullAdd V (f' ∘ q) (c ∘ q) k := by
  have h1 := pullAdd_comp hd hi hm hb hq hqi hqm (b := fun _ => (0 : ℝ)) continuousOn_const h
  have h2 := pullAdd_comp hd' hi' hm' hc hq hqi hqm (b := fun _ => (0 : ℝ)) continuousOn_const k
  rw [he, h2] at h1
  simp only [add_zero] at h1
  exact h1.symm

end IGBlueprint.Lib.N72_5Fin
