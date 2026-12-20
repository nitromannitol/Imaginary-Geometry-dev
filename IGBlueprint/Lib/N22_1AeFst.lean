import IGBlueprint.Lib.N21_2GivenCondDistrib

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace IGBlueprint.Lib.N22_1

/-- Any almost-sure assertion about the first coordinate descends to the
first marginal when the second coordinate has a standard Borel kernel. -/
theorem ae_fst_pred {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y] {P : Measure (X×Y)} [IsProbabilityMeasure P]
    {A : X→Prop} (h : ∀ᵐ x∂P,A x.1) : ∀ᵐ x∂P.map Prod.fst,A x := by
  let κ := condDistrib (Prod.snd : X×Y→Y) Prod.fst P
  have hP : P=P.map Prod.fst ⊗ₘ κ := by
    have h : P.map Prod.fst ⊗ₘ κ=P.map (fun x=>(x.1,x.2)) :=
      compProd_map_condDistrib measurable_fst.aemeasurable measurable_snd.aemeasurable
    rw [show (fun x : X×Y=>(x.1,x.2))=id from rfl,Measure.map_id] at h
    exact h.symm
  let E := toMeasurable P {z : X×Y | ¬A z.1}
  have hE : MeasurableSet E := measurableSet_toMeasurable _ _
  have hzero : P E=0 := by
    change P (toMeasurable P {z : X×Y | ¬A z.1})=0
    rw [measure_toMeasurable]
    exact ae_iff.1 h
  have hzero' : ∀ᵐ x∂P.map Prod.fst,κ x (Prod.mk x ⁻¹' E)=0 := by
    have hh : ∀ᵐ z∂P.map Prod.fst ⊗ₘ κ,z∈Eᶜ := by
      rw [←hP,ae_iff]
      simpa using hzero
    filter_upwards [(Measure.ae_compProd_iff hE.compl).1 hh] with x hx
    simp only [ae_iff,mem_compl_iff,not_not] at hx
    exact hx
  filter_upwards [hzero'] with x hx
  by_contra hn
  have hFull : Prod.mk x ⁻¹' E=univ := by
    ext y
    exact iff_true_intro (subset_toMeasurable P _ hn)
  rw [hFull,measure_univ] at hx
  exact one_ne_zero hx

end IGBlueprint.Lib.N22_1
