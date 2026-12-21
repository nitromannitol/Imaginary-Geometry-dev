import IGBlueprint.Lib.N25_2Plane
import IGBlueprint.Lib.N27_5Sheet

/-! A pinned comparison of local fields modulo a positive period
lifts to absolute continuity of the actual absolute representative.
The reference law is quasi-invariant under each integer shift, so
saturating one null set requires only countably many null sets. This
keeps the original physical sheet, without randomizing the prescribed
angular mark or relying on conditional independence of the two rays. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical ENNReal

namespace IGBlueprint.Lib.N27_5AbsoluteRead
open N25_2 N25_2Pin LQGMetric

/-- Domination of the pinned marginal implies domination of the
actual representative whenever the reference law is equivalent to its
integer translates. No positivity or independence assumption on P. -/
theorem absolute_ac_of_pinned_ac {V : Window} (hV : (points V).Nonempty) {r : ℝ} (hr : 0<r)
    {P Q : Measure (Fld V)}
    (hQ : ∀ j : ℤ,Q.map (fun f=>shift f (j*r))≪Q)
    (hP : P.map (Gauge.turns r).pin≪Q.map (Gauge.turns r).pin) : P≪Q := by
  intro A hA
  let S := toMeasurable Q A
  have hS : MeasurableSet S := measurableSet_toMeasurable _ _
  have hS0 : Q S=0 := (measure_toMeasurable A).trans hA
  let E : Fld V→Prop := fun f=>∀ j : ℤ,shift f (j*r)∉S
  have hEm : MeasurableSet {f | E f} := by
    have he : {f | E f}=⋂ j : ℤ,(fun f : Fld V=>shift f (j*r)) ⁻¹' Sᶜ := by ext f;simp [E]
    rw [he]
    exact MeasurableSet.iInter fun j=>(measurable_shiftMap.comp (measurable_id.prodMk measurable_const)) hS.compl
  have hE (j : ℤ) : ∀ᵐ f∂Q,shift f (j*r)∉S :=
    ae_of_ae_map (measurable_shiftMap.comp (measurable_id.prodMk measurable_const)).aemeasurable
      ((hQ j).ae_le (measure_eq_zero_iff_ae_notMem.1 hS0))
  have hEall : ∀ᵐ f∂Q,E f := ae_all_iff.2 hE
  have hPin (f : Fld V) : E ((Gauge.turns r).pin f)↔E f := by
    rw [pin_turns hV hr]
    unfold canon E
    let n : ℤ := -⌊f (unitTest V)/r⌋
    change (∀ j : ℤ,shift (shift f (n*r)) (j*r)∉S)↔∀ j : ℤ,shift f (j*r)∉S
    constructor
    · intro h j
      have hh := h (j-n)
      rw [shift_fld_shift,show (n:ℝ)*r+((j-n:ℤ):ℝ)*r=(j:ℝ)*r by push_cast;ring] at hh
      exact hh
    · intro h j
      rw [shift_fld_shift,show (n:ℝ)*r+(j:ℝ)*r=((n+j:ℤ):ℝ)*r by push_cast;ring]
      exact h (n+j)
  have hm := measurable_pin_turns hV hr
  have hGood : ∀ᵐ f∂Q.map (Gauge.turns r).pin,E f :=
    (ae_map_iff hm.aemeasurable hEm).2 (hEall.mono fun f hf=>(hPin f).2 hf)
  have hGoodP := ae_of_ae_map hm.aemeasurable (hP.ae_le hGood)
  apply measure_eq_zero_iff_ae_notMem.2
  filter_upwards [hGoodP] with f hf ha
  have h := (hPin f).1 hf 0
  rw [Int.cast_zero,zero_mul,shift_zero] at h
  exact h (subset_toMeasurable Q A ha)

/-- The standard proper Dirichlet reference, restricted to a compactly
contained observation, dominates all absolute representatives whose
quotient observations have a dominated law. -/
theorem absolute_reference_ac {V W : Window} (hV : (points V).Nonempty)
    (hW : ZBAdmissible W) (hWne : (points W).Nonempty) (hVc : IsCompact (closure (points V)))
    (hVW : closure (points V)⊆points W) {r : ℝ} (hr : 0<r) {P : Measure (Fld V)}
    (hP : P.map (Gauge.turns r).pin≪((gffLaw W 0).map (restrictDist V)).map (Gauge.turns r).pin) :
    P≪(gffLaw W 0).map (restrictDist V) := by
  apply absolute_ac_of_pinned_ac hV hr _ hP
  intro j
  exact (ref_shift_equiv hW hWne hVc hVW ((j:ℝ)*r)).1

end IGBlueprint.Lib.N27_5AbsoluteRead

#print axioms IGBlueprint.Lib.N27_5AbsoluteRead.absolute_ac_of_pinned_ac
#print axioms IGBlueprint.Lib.N27_5AbsoluteRead.absolute_reference_ac
