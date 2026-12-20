import IGBlueprint.Lib.N22_1SlabProductLaw

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N22_1

/-- Independence of the same future law on every finite center slab
gives its product with the entire sigma-finite initial record law. -/
theorem joint_product_of_normalized_slabs {Ω A H : Type}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace H]
    {P : Measure Ω} [SigmaFinite P] {X : Ω→A} {Z : Ω→H}
    (hX : Measurable X) (hZ : Measurable Z)
    {c : A→ℝ} (hc : Measurable c) (hvol : P.map (c∘X)=volume)
    (W : Measure H) [IsProbabilityMeasure W]
    (h : ∀ n : ℕ,
      let S := (c∘X) ⁻¹' Icc (-(n+1:ℝ)) (n+1)
      let Q := (P S)⁻¹ • P.restrict S
      Q.map (fun x=>(X x,Z x))=(Q.map X).prod W) :
    P.map (fun x=>(X x,Z x))=(P.map X).prod W := by
  let A₀ (n : ℕ) := c ⁻¹' Icc (-(n+1:ℝ)) (n+1)
  let B (n : ℕ) := A₀ n×ˢ(univ:Set H)
  have hBU : ⋃ n,B n=univ := by
    ext x
    simp only [mem_iUnion,mem_prod,mem_univ,and_true,iff_true,A₀,B,mem_preimage,mem_Icc]
    obtain ⟨n,hn⟩ := exists_nat_gt |c x.1|
    exact ⟨n,by linarith [neg_abs_le (c x.1)],by linarith [le_abs_self (c x.1)]⟩
  apply Measure.ext_of_iUnion_eq_univ hBU
  intro n
  let S := X ⁻¹' A₀ n
  have hA₀ : MeasurableSet (A₀ n) := hc measurableSet_Icc
  have hB : MeasurableSet (B n) := hA₀.prod MeasurableSet.univ
  have hmass : P S=ENNReal.ofReal ((n+1:ℝ)-(-(n+1:ℝ))) := by
    change P ((c∘X) ⁻¹' Icc (-(n+1:ℝ)) (n+1))=_
    rw [←Measure.map_apply (hc.comp hX) measurableSet_Icc,hvol,Real.volume_Icc]
  have hpos : P S≠0 := by rw [hmass]; exact ENNReal.ofReal_ne_zero_iff.2 (by linarith [(Nat.cast_nonneg n : (0:ℝ)≤n)])
  have hfin : P S≠∞ := hmass.trans_ne ENNReal.ofReal_ne_top
  have he : (fun x=>(X x,Z x)) ⁻¹' B n=S := by ext x; simp [B,S]
  have hNorm := congrArg (fun m : Measure (A×H)=>P S • m) (h n)
  change P S • (((P S)⁻¹ • P.restrict S).map (fun x=>(X x,Z x)))=
      P S • ((((P S)⁻¹ • P.restrict S).map X).prod W) at hNorm
  rw [Measure.map_smul _ (hX.prodMk hZ).aemeasurable,Measure.map_smul _ hX.aemeasurable,
    Measure.prod_smul_left,smul_smul,smul_smul,ENNReal.mul_inv_cancel hpos hfin,one_smul,one_smul] at hNorm
  rw [Measure.restrict_map (hX.prodMk hZ) hB,←Measure.prod_restrict,Measure.restrict_univ,he,
    Measure.restrict_map hX hA₀]
  exact hNorm

end IGBlueprint.Lib.N22_1
