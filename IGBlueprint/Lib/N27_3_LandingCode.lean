import IGBlueprint.Arrivals
import IGBlueprint.Lib.N4_6FieldCode
import IGBlueprint.Lib.N25_2FieldMeas

/-! A measurable code of the observed field on the record and the residual. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3
open IGBlueprint IGBlueprint.Lib.N4_6FieldCode

theorem landing_code {X : Type} [MeasurableSpace X] {U W : Window}
    {f g : X → ℂ → ℂ} {a : X → ℂ → ℝ} {M : X → Fld U} (k : ℝ)
    (hf : Measurable fun p : X × ℂ => f p.1 p.2)
    (hg : ∀ z, Measurable fun r => g r z)
    (ha : Measurable fun p : X × ℂ => a p.1 p.2)
    (hm : Measurable M) :
    ∃ J : X × Fld U → Fld W, Measurable J ∧
      ∀ r, DifferentiableOn ℂ (f r) (points W) → InjOn (f r) (points W) →
        MapsTo (f r) (points W) (points U) → Lift (points W) (f r) (a r) →
        (∀ z ∈ points W, g r (f r z) = z) →
        ∀ d, J (r,d) = coordField W (f r) (a r) (chi k) (d + M r) := by
  set D : X → Set ℂ := fun r => {z | g r z ∈ points W ∧ f r (g r z) = z} with hDdef
  have hD : ∀ z, MeasurableSet {r | z ∈ D r} := fun z =>
    ((hg z) W.isOpen.measurableSet).inter
      (measurableSet_eq_fun (hf.comp (measurable_id.prodMk (hg z))) measurable_const)
  obtain ⟨E, hE, hEeq⟩ := exists_pullAdd_version (U := U) (V := W) (F := f) (G := g) (D := D)
    (b := fun r z => -chi k * a r z) hD hg (ha.const_mul (-chi k))
  have hadd : Measurable fun p : X × Fld U => p.2 + M p.1 :=
    N25_2.measurable_fld_iff.2 fun φ => by
      have h : (fun p : X × Fld U => (p.2 + M p.1) φ) = fun p => p.2 φ + M p.1 φ := rfl
      rw [h]
      exact ((LQGMetric.measurable_distOn_apply φ).comp measurable_snd).add
        ((LQGMetric.measurable_distOn_apply φ).comp (hm.comp measurable_fst))
  refine ⟨fun p => E (p.1, p.2 + M p.1), hE.comp (measurable_fst.prodMk hadd), ?_⟩
  intro r hd hi hmap hl hinv d
  have hDr : D r = f r '' points W := by
    ext z
    constructor
    · intro hz
      exact ⟨g r z, hz.1, hz.2⟩
    · rintro ⟨u, hu, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [hinv u hu]; exact hu
      · rw [hinv u hu]
  unfold coordField
  exact hEeq r hd hi hmap (continuousOn_const.mul hl.1) hinv hDr (d + M r)

end IGBlueprint.Lib.N27_3
