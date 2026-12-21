import IGBlueprint.Lib.N22_1SigmaPathLaw

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory

namespace IGBlueprint.Lib.N28_2

/-- Two countable stopped-code laws with the same single-level
marginals are equal whenever earlier stops are recovered from each
later stop by the same measurable clipping maps. -/
theorem projective_code_law {Y : Type*} [MeasurableSpace Y]
    {P Q : Measure (ℕ→Y)} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (clip : ℕ→ℕ→Y→Y) (hclip : ∀ i j,Measurable (clip i j))
    (hP : ∀ i j,i≤j→∀ᵐ x∂P,x i=clip i j (x j))
    (hQ : ∀ i j,i≤j→∀ᵐ x∂Q,x i=clip i j (x j))
    (hLaw : ∀ j,P.map (fun x=>x j)=Q.map (fun x=>x j)) : P=Q := by
  apply N22_1.sigmaFinite_path_measure_eq 0
  intro I
  let j := I.sup id
  let T : Y→(I→Y) := fun y i=>clip i j y
  have hTm : Measurable T := measurable_pi_iff.2 fun i=>hclip i j
  have hEval : Measurable (fun x : ℕ→Y=>x j) := measurable_pi_apply j
  have hPe : I.restrict=ᵐ[P] T∘(fun x=>x j) := by
    have h := ae_all_iff.2 fun i : I=>hP i j (Finset.le_sup (f:=id) i.2)
    exact h.mono fun x hx=>funext hx
  have hQe : I.restrict=ᵐ[Q] T∘(fun x=>x j) := by
    have h := ae_all_iff.2 fun i : I=>hQ i j (Finset.le_sup (f:=id) i.2)
    exact h.mono fun x hx=>funext hx
  rw [Measure.map_congr hPe,Measure.map_congr hQe,←Measure.map_map hTm hEval,
    ←Measure.map_map hTm hEval,hLaw j]

end IGBlueprint.Lib.N28_2
