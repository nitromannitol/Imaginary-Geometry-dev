import IGBlueprint.Lib.N5_3FinSide

/-! Exchange of the two curves, and the identification of the triple. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace IGBlueprint.Lib.N5_3Fin
open IGBlueprint N6_6Region IGBlueprint.Lib.N4_5J IGBlueprint.Lib.N4_5K IGBlueprint.Lib.N4_5ZR

variable {σ : Side} {c y : Curve} {k e b : ℝ} {w₁ w₂ w : Word}

theorem measurable_shift (e : ℝ) : Measurable fun u : HField => shift u e := N25_2.measurable_add_fld _

theorem shift_shift (u : HField) (a b : ℝ) : shift (shift u a) b = shift u (a + b) :=
  N25_2.fld_ext fun φ => by simp only [N25_2Pin.shift_apply]; ring

theorem shift_back (u : HField) (e : ℝ) : shift (shift u e) (-e) = u := by
  rw [shift_shift, add_neg_cancel, N25_2Pin.shift_zero]

/-- The kernel read with the curves exchanged, for the shifted field. -/
def flipKernel (N : Kernel (Curve × Curve) HField) (e : ℝ) : Kernel (Curve × Curve) HField :=
  (N.comap Prod.swap measurable_swap).map fun u => shift u e

theorem flipKernel_apply (N : Kernel (Curve × Curve) HField) (e : ℝ) (x : Curve × Curve) :
    flipKernel N e x = (N x.swap).map fun u => shift u e := by
  rw [flipKernel, Kernel.map_apply _ (measurable_shift e), Kernel.comap_apply]

instance (N : Kernel (Curve × Curve) HField) [IsMarkovKernel N] (e : ℝ) :
    IsMarkovKernel (flipKernel N e) := Kernel.IsMarkovKernel.map _ (measurable_shift e)

theorem off2_swap (x : Curve × Curve) : off2 x.swap = off2 x := by
  apply SetLike.coe_injective
  show H \ (x.2.finiteTrace ∪ x.1.finiteTrace) = H \ (x.1.finiteTrace ∪ x.2.finiteTrace)
  rw [union_comm]

theorem gCF_shift (U : TopologicalSpace.Opens ℂ) {m : ℂ → ℝ} {e : ℝ} {Φ : HTest}
    (hm : Integrable fun z => m z * Φ z) :
    gCF U (fun z => m z + e) Φ = gCF U m Φ * Complex.exp (Complex.I * ((e * ∫ z, Φ z : ℝ) : ℂ)) := by
  have hi : Integrable (Φ : ℂ → ℝ) := Φ.continuous.integrable_of_hasCompactSupport Φ.hasCompactSupport
  have h : ∫ z, (m z + e) * Φ z = (∫ z, m z * Φ z) + e * ∫ z, Φ z := by
    rw [← integral_const_mul, ← integral_add hm (hi.const_mul e)]
    exact integral_congr_ae (Eventually.of_forall fun z => by show (m z + e) * Φ z = _; ring)
  unfold gCF
  rw [← Complex.exp_add, h]
  congr 1
  push_cast
  ring

theorem char_shift (ν : Measure HField) (e : ℝ) (Φ : HTest) :
    ∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂ν.map (fun u => shift u e) =
      (∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂ν) *
        Complex.exp (Complex.I * ((e * ∫ z, Φ z : ℝ) : ℂ)) := by
  rw [integral_map (measurable_shift e).aemeasurable (measurable_cexp Φ).aestronglyMeasurable,
    ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  show Complex.exp (Complex.I * (shift u e Φ : ℂ)) = _
  show _ = Complex.exp (Complex.I * (u Φ : ℂ)) * _
  rw [N25_2Pin.shift_apply, ← Complex.exp_add]
  congr 1
  unfold mass
  push_cast
  ring

/-- The flipped kernel does for the flipped mean what the kernel does for the mean. -/
theorem flip_kernelizes {N : Kernel (Curve × Curve) HField} {g : (Curve × Curve) × ℂ → ℝ} {d : ℝ}
    {S : Set HField} (h : Kernelizes N g d S) (hS : MeasurableSet S) :
    Kernelizes (flipKernel N e) (fun p => g (p.1.swap, p.2) + e) d
      ((fun u : HField => shift u (-e)) ⁻¹' S) := by
  intro x hx hl ν hν hνS hχ
  have hl' : LocallyIntegrableOn (fun z => g (x.swap, z)) (off2 x.swap) := by
    rw [off2_swap]
    have h1 := hl.sub ((continuousOn_const (c := e)).locallyIntegrableOn (μ := volume)
      (off2 x).isOpen.measurableSet)
    refine h1.congr (Eventually.of_forall fun z => ?_)
    show g (x.swap, z) + e - e = _
    ring
  have hP : IsProbabilityMeasure (ν.map fun u => shift u (-e)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_shift (-e)).aemeasurable).2 hν
  have hN := h x.swap ⟨hx.2, hx.1⟩ hl' (ν.map fun u => shift u (-e)) hP
    ((ae_map_iff (measurable_shift (-e)).aemeasurable hS).2 hνS) (fun s j hs => by
      rw [off2_swap] at hs ⊢
      have hi := integrable_mean_test (by rwa [off2_swap] at hl') (ψt s j) ((tsupport_ψt s j).trans hs)
      rw [char_shift, hχ s j hs, gCF_shift _ hi, mul_assoc, ← Complex.exp_add]
      conv_rhs => rw [← mul_one (gCF _ _ _), ← Complex.exp_zero]
      congr 2
      push_cast
      ring)
  rw [flipKernel_apply, hN, Measure.map_map (measurable_shift e) (measurable_shift (-e))]
  have e1 : (fun u : HField => shift u e) ∘ (fun u => shift u (-e)) = id := funext fun u => by
    have := shift_back u (-e)
    rwa [neg_neg] at this
  rw [e1, Measure.map_id]

/-- Exchange of the curves in the triple. -/
theorem triple_flip {J : Measure (Curve × Curve)} [IsProbabilityMeasure J]
    (N : Kernel (Curve × Curve) HField) [IsMarkovKernel N] (e : ℝ) :
    (J ⊗ₘ N).map (fun x => (x.1.swap, shift x.2 e)) = J.map Prod.swap ⊗ₘ flipKernel N e := by
  have hm : Measurable fun x : (Curve × Curve) × HField => (x.1.swap, shift x.2 e) :=
    (measurable_swap.comp measurable_fst).prodMk ((measurable_shift e).comp measurable_snd)
  have : IsProbabilityMeasure (J.map Prod.swap) :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  ext A hA
  rw [Measure.map_apply hm hA, Measure.compProd_apply (hm hA), Measure.compProd_apply hA,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hA) measurable_swap]
  refine lintegral_congr fun x => ?_
  rw [flipKernel_apply, Prod.swap_swap,
    Measure.map_apply (measurable_shift e) (measurable_prodMk_left hA)]
  rfl

/-- **A triple is determined by the field**, when both curves are read from it. -/
theorem triple_unique (hk : 0 < k) (hw₁ : w₁.ordered) (hw₂ : w₂.ordered)
    {A B : Type} [MeasurableSpace A] [MeasurableSpace B] {P : Measure A} {Q : Measure B}
    {c y : A → Curve} {u : A → HField} {c' y' : B → Curve} {u' : B → HField}
    (h1 : PathOf k w₁ P u c) (h2 : PathOf k w₂ P (fun a => shift (u a) e) y)
    (h1' : PathOf k w₁ Q u' c') (h2' : PathOf k w₂ Q (fun a => shift (u' a) e) y') :
    P.map (fun a => ((c a, y a), u a)) = Q.map (fun a => ((c' a, y' a), u' a)) := by
  obtain ⟨m1, g1⟩ := N15_6.fieldGraph_graphPath hk hw₁
  obtain ⟨m2, g2⟩ := N15_6.fieldGraph_graphPath hk hw₂
  let Θ : HField → (Curve × Curve) × HField := fun v =>
    ((graphPath k w₁ v, graphPath k w₂ (shift v e)), v)
  have hΘ : Measurable Θ := (m1.prodMk (m2.comp (measurable_shift e))).prodMk measurable_id
  have key : ∀ {C : Type} [MeasurableSpace C] {R : Measure C} {f z : C → Curve} {v : C → HField},
      PathOf k w₁ R v f → PathOf k w₂ R (fun a => shift (v a) e) z →
      R.map (fun a => ((f a, z a), v a)) = (w₁.field k).map Θ := by
    intro C _ R f z v a1 a2
    have hv : AEMeasurable v R := measurable_snd.comp_aemeasurable a1.1
    have hv' : R.map v = w₁.field k := by
      rw [← N37_3.paired_snd hk hw₁, ← a1.2,
        AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable a1.1]
      rfl
    rw [← hv', AEMeasurable.map_map_of_aemeasurable hΘ.aemeasurable hv]
    refine Measure.map_congr ?_
    rw [← a1.2] at g1
    rw [← a2.2] at g2
    filter_upwards [ae_of_ae_map a1.1 g1, ae_of_ae_map a2.1 g2] with a b1 b2
    exact Prod.ext (Prod.ext b1.symm b2.symm) rfl
  exact (key h1 h2).trans (key h1' h2').symm

/-- A joint law that is a kernel composition gives the conditional statement. -/
theorem conditional_of_kernel {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] {P : Measure Ω} [IsProbabilityMeasure P] {F : Ω → X} {G : Ω → Y}
    (hF : AEMeasurable F P) (hG : AEMeasurable G P) {K : Kernel X Y} [IsMarkovKernel K]
    (h : P.map (fun ω => (F ω, G ω)) = P.map F ⊗ₘ K) {R : X → Measure Y → Prop}
    (hR : ∀ᵐ x ∂P.map F, R x (K x)) : Conditional P F G R := by
  have hP : IsProbabilityMeasure (P.map F) := (Measure.isProbabilityMeasure_map_iff hF).2 inferInstance
  refine ⟨K, ⟨hF, hG, K.measurable.aemeasurable, Eventually.of_forall fun _ => inferInstance,
    fun A B hA hB => ?_⟩, hR⟩
  have e1 : P {ω | F ω ∈ A ∧ G ω ∈ B} = P.map (fun ω => (F ω, G ω)) (A ×ˢ B) := by
    rw [Measure.map_apply_of_aemeasurable (hF.prodMk hG) (hA.prod hB)]
    rfl
  rw [e1, h, Measure.compProd_apply_prod hA hB, Measure.restrict_map_of_aemeasurable hF hA,
    lintegral_map' (K.measurable_coe hB).aemeasurable hF.restrict]

end IGBlueprint.Lib.N5_3Fin
