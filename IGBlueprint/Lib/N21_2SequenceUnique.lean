import Mathlib.MeasureTheory.Constructions.Projective

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Classical
namespace IGBlueprint.Lib.N21_2

variable {X : ℕ→Type} [∀ n,MeasurableSpace (X n)]

/-- If a later coordinate determines every earlier one, the marginal
law of each coordinate determines the law of the full sequence. -/
theorem compatible_sequence_unique {P Q : Measure (∀ n,X n)} [IsFiniteMeasure P]
    [IsFiniteMeasure Q] (r : ∀ n m,X m→X n)
    (hm : ∀ n m,n ≤ m → Measurable (r n m))
    (hP : ∀ᵐ x∂P,∀ n m,n ≤ m → r n m (x m)=x n)
    (hQ : ∀ᵐ x∂Q,∀ n m,n ≤ m → r n m (x m)=x n)
    (h : ∀ n,P.map (fun x=>x n)=Q.map (fun x=>x n)) : P=Q := by
  let μ (J : Finset ℕ) := P.map J.restrict
  haveI (J : Finset ℕ) : IsFiniteMeasure (μ J) := inferInstance
  apply IsProjectiveLimit.unique (P:=μ) (fun _=>rfl)
  intro J
  let m := J.sup id
  let G (x : X m) (i : J) := r i.val m x
  have hG : Measurable G := Measurable.of_eval fun i=>hm i.val m (Finset.le_sup (f:=id) i.2)
  have heP : J.restrict=ᵐ[P] G ∘ (fun x=>x m) := by
    filter_upwards [hP] with x hx
    funext i
    exact (hx i.val m (Finset.le_sup (f:=id) i.2)).symm
  have heQ : J.restrict=ᵐ[Q] G ∘ (fun x=>x m) := by
    filter_upwards [hQ] with x hx
    funext i
    exact (hx i.val m (Finset.le_sup (f:=id) i.2)).symm
  change Q.map J.restrict=P.map J.restrict
  rw [Measure.map_congr heQ,Measure.map_congr heP,← Measure.map_map hG (measurable_pi_apply m),
    ← Measure.map_map hG (measurable_pi_apply m),h m]

end IGBlueprint.Lib.N21_2
