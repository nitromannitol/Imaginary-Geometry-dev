import IGBlueprint.Lib.N21_1DiskMeasureLimit

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N21_2
open IGBlueprint.Lib.N21_1Pair

/-- Convergence in measure passes through a measurable realization
also when the observed variables have only completed versions. -/
theorem tendstoInMeasure_map_iff_ae {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {P : Measure Ω} {X : Ω→Y} (hX : Measurable X) {f : ℕ→Y→ℝ} {g : Y→ℝ}
    (hf : ∀ n,AEMeasurable (f n) (P.map X)) (hg : AEMeasurable g (P.map X)) :
    TendstoInMeasure (P.map X) f atTop g ↔
      TendstoInMeasure P (fun n=>f n ∘ X) atTop (g ∘ X) := by
  let fm (n : ℕ) := (hf n).mk (f n)
  let gm := hg.mk g
  have hf' (n : ℕ) : f n=ᵐ[P.map X] fm n := (hf n).ae_eq_mk
  have hg' : g=ᵐ[P.map X] gm := hg.ae_eq_mk
  have hf'' (n : ℕ) : f n ∘ X=ᵐ[P] fm n ∘ X := ae_of_ae_map hX.aemeasurable (hf' n)
  have hg'' : g ∘ X=ᵐ[P] gm ∘ X := ae_of_ae_map hX.aemeasurable hg'
  have h := disk_tendstoInMeasure_map_iff (P:=P) hX (fun n=>(hf n).measurable_mk) hg.measurable_mk
  exact ⟨fun H=>(h.1 (H.congr hf' hg')).congr (fun n=>(hf'' n).symm) hg''.symm,
    fun H=>(h.2 (H.congr hf'' hg'')).congr (fun n=>(hf' n).symm) hg'.symm⟩

end IGBlueprint.Lib.N21_2
