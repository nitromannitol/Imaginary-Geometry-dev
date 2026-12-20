import IGBlueprint.Lib.N22_1GaussianReader

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib

/-- Adding the evaluation of a test already observed in the collar
changes the conditional mean by its observed value and leaves the
variance unchanged, including at sigma-finite intensity. -/
theorem given_gaussian_add_observed {Ω H : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    {P : Measure Ω} {A : Ω→H} (hA : Measurable A) [SigmaFinite (P.map A)]
    {Y : Ω→ℝ} (hY : Measurable Y) {r f : H→ℝ}
    (hr : Measurable r) (hf : Measurable f) {v : ℝ≥0}
    (h : Given P A Y (fun z=>gaussianReal (r z) v)) :
    Given P A (fun x=>Y x+f (A x)) (fun z=>gaussianReal (r z+f z) v) := by
  let K₀ : Kernel H ℝ := Kernel.const H (gaussianReal 0 v)
  let K := (Kernel.id ×ₖ K₀).map (fun z : H×ℝ=>r z.1+z.2)
  let L := (Kernel.id ×ₖ K₀).map (fun z : H×ℝ=>r z.1+f z.1+z.2)
  have hKm : Measurable (fun z : H×ℝ=>r z.1+z.2) :=
    (hr.comp measurable_fst).add measurable_snd
  have hLm : Measurable (fun z : H×ℝ=>r z.1+f z.1+z.2) :=
    ((hr.add hf).comp measurable_fst).add measurable_snd
  letI : IsMarkovKernel K := Kernel.IsMarkovKernel.map _ hKm
  letI : IsMarkovKernel L := Kernel.IsMarkovKernel.map _ hLm
  have hK (z : H) : K z=gaussianReal (r z) v := by
    rw [show K=(Kernel.id ×ₖ K₀).map _ from rfl,Kernel.map_apply _ hKm,
      Kernel.prod_apply,Kernel.id_apply,Kernel.const_apply,Measure.dirac_prod,
      Measure.map_map hKm measurable_prodMk_left]
    change (gaussianReal 0 v).map (fun y=>r z+y)=_
    rw [gaussianReal_map_const_add,zero_add]
  have hL (z : H) : L z=gaussianReal (r z+f z) v := by
    rw [show L=(Kernel.id ×ₖ K₀).map _ from rfl,Kernel.map_apply _ hLm,
      Kernel.prod_apply,Kernel.id_apply,Kernel.const_apply,Measure.dirac_prod,
      Measure.map_map hLm measurable_prodMk_left]
    change (gaussianReal 0 v).map (fun y=>r z+f z+y)=_
    rw [gaussianReal_map_const_add,zero_add]
  have h' : Given P A Y K := N20_0.given_kernel_congr h (ae_of_all _ fun z=>(hK z).symm)
  have hEq (z : H) : (K z).map (fun y=>y+f z)=L z := by
    rw [hK,hL]
    simp_rw [add_comm _ (f z)]
    rw [gaussianReal_map_const_add,add_comm]
  have hg := given_recode_sigmaFinite hA hY h' measurable_id
    (measurable_snd.add (hf.comp measurable_fst)) L (ae_of_all _ hEq)
  exact N20_0.given_kernel_congr hg (ae_of_all _ hL)

end IGBlueprint.Lib.N22_1
