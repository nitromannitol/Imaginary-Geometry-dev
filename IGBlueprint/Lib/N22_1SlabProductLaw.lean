import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N22_1

/-- Exact finite slab laws determine the full sigma-finite product
intensity. This is the passage from normalized center restrictions
to the absolute completed Brownian path law. -/
theorem product_law_of_center_slabs {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {P : Measure Ω} {C : Ω→ℝ} {Z : Ω→Y}
    (hC : Measurable C) (hZ : Measurable Z)
    (W : Measure Y) [IsProbabilityMeasure W]
    (h : ∀ n : ℕ,(P.restrict (C ⁻¹' Icc (-(n:ℝ)) n)).map (fun x=>(C x,Z x))=
      (volume.restrict (Icc (-(n:ℝ)) n)).prod W) :
    P.map (fun x=>(C x,Z x))=volume.prod W := by
  let A (n : ℕ) := Icc (-(n:ℝ)) n
  let B (n : ℕ) := A n×ˢ(univ:Set Y)
  have hBU : ⋃ n,B n=univ := by
    ext x
    simp only [mem_iUnion,mem_prod,mem_Icc,mem_univ,and_true,iff_true,A,B]
    obtain ⟨n,hn⟩ := exists_nat_gt |x.1|
    exact ⟨n,by linarith [neg_abs_le x.1],by linarith [le_abs_self x.1]⟩
  apply Measure.ext_of_iUnion_eq_univ hBU
  intro n
  have hB : MeasurableSet (B n) := measurableSet_Icc.prod MeasurableSet.univ
  rw [Measure.restrict_map (hC.prodMk hZ) hB,←Measure.prod_restrict,Measure.restrict_univ]
  have he : (fun x=>(C x,Z x)) ⁻¹' B n=C ⁻¹' A n := by
    ext x
    simp [B]
  rw [he]
  exact h n

end IGBlueprint.Lib.N22_1
