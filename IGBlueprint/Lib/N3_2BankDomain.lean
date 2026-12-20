import IGBlueprint.Lib.N3_2BankInverse
import IGBlueprint.Lib.N6_6Branch
import IGBlueprint.Lib.N5_3ChartAt
import InteractingSLE.Spec.Sec7.Lemma71JRule

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Classical
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N3_2
open IGBlueprint InteractingSLE
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- The measurable inverse of an actual compact bank chart reads the
physical open pocket exactly, and agrees with its conformal coordinate. -/
theorem bankInverseValue_actual {c : Curve} {p : Pocket} (hp : p.ofChord c) {f : BankMap}
    (hf : EqOn (fillChart f) p.chart (closure half)) (z : ℂ) :
    (bankInverseValue (f,z)∈IGBlueprint.H ↔ z∈p.dom) ∧
    (z∈p.dom → bankInverseValue (f,z)=value (InverseOn p.chart (closure half) (pt z))) := by
  have hfe (u : BankDomain) : f u=p.chart u.val := (fill_at f u.2).symm.trans (hf u.2)
  have hinj : Function.Injective f := by
    intro u v huv
    apply Subtype.ext
    exact hp.2.2.2.2.1.2 u.2 v.2 ((hfe u).symm.trans (huv.trans (hfe v)))
  have hback (hz : z∈p.dom) : ∃ u : BankDomain,u.val∈half ∧ f u=pt z := by
    have hmem : pt z∈onSphere p.dom := ⟨z,hz,rfl⟩
    rw [←N9_8.image_half hp] at hmem
    obtain ⟨u,hu,he⟩ := hmem
    let u' : BankDomain := ⟨u,subset_closure hu⟩
    exact ⟨u',hu,(hfe u').trans he⟩
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro h
    by_cases hm : pt z∈range f
    · obtain ⟨u,hu⟩ := hm
      rw [bankInverseValue_eq hinj u hu] at h
      have hne : u.val≠pole := by
        intro he
        rw [he] at h
        change 0<(0:ℂ).im at h
        simp at h
      have huH : u.val∈half := by
        rw [←N17_2Chart.pt_value hne]
        exact N6_6.pt_mem_half h
      have hdom : p.chart u.val∈onSphere p.dom := by rw [←N9_8.image_half hp]; exact mem_image_of_mem _ huH
      rw [←hfe u,hu] at hdom
      obtain ⟨v,hv,he⟩ := hdom
      exact (OnePoint.coe_injective he) ▸ hv
    · rw [bankInverseValue,if_neg hm] at h
      change 0<(0:ℂ).im at h
      simp at h
  · intro hz
    obtain ⟨u,hu,he⟩ := hback hz
    rw [bankInverseValue_eq hinj u he]
    apply N1_1.pt_mem_half_iff.1
    rw [N17_2Chart.pt_value (ne_of_mem_of_not_mem hu N17_2Comp.pole_not_mem_half)]
    exact hu
  · intro hz
    obtain ⟨u,hu,he⟩ := hback hz
    rw [bankInverseValue_eq hinj u he,←he,hfe u,N6_6Branch.inverse_at hp u.2]

/-- The chart-domain predicate is jointly Borel and the native
relative-capacity level rule can use the exact chart inverse. -/
theorem measurableSet_bankInterior : MeasurableSet {p : BankMap × ℂ  | bankInverseValue p∈IGBlueprint.H} :=
  measurable_bankInverseValue N1_1.isOpen_H.measurableSet

end IGBlueprint.Lib.N3_2
