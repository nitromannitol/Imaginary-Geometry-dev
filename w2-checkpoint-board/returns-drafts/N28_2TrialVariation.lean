import IGBlueprint.Lib.N25_2Far
import IGBlueprint.Lib.N25_2Mix
import IGBlueprint.Lib.N22_1MeasureCore

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N28_2
open IGBlueprint LQGMetric InteractingSLE.GFF QuantumZipper.CameronMartin

/-- Shrinking bank corrections of vanishing Dirichlet energy do
not destroy the positive probability of any measurable reference
trial, including trials sampled by independent auxiliary coins. -/
theorem shrinking_trial_variation {W : Window} (hw : ZBAdmissible W)
    (hne : (points W).Nonempty) {Ω T Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace T] [MeasurableSpace Y] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω→Fld W} (hh : IsZeroBoundaryGFF W h P)
    (ν : Measure T) [IsProbabilityMeasure ν] (F : Fld W × T→Y) (hF : Measurable F)
    (f : ℕ→MarkovZB.zsSub (W:Set ℂ))
    (hEnergy : Tendsto (fun n=>QuantumZipper.dirichletEnergyOn (W:Set ℂ) (f n).1) atTop (𝓝 0))
    (E : Set Y) (hE : MeasurableSet E)
    (hPos : 0<(((P.map h).prod ν).map F E).toReal) :
    ∀ᶠ n in atTop, (((P.map h).prod ν).map F E).toReal/2 ≤
      ((((P.map h).map (·+regular W (f n).1)).prod ν).map F E).toReal := by
  let μ := P.map h
  let μn (n : ℕ) := μ.map (·+regular W (f n).1)
  let Q := (μ.prod ν).map F
  let Qn (n : ℕ) := ((μn n).prod ν).map F
  haveI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hh.measurable.aemeasurable
  haveI (n : ℕ) : IsProbabilityMeasure (μn n) := Measure.isProbabilityMeasure_map (N25_2.measurable_add_fld _).aemeasurable
  haveI : IsProbabilityMeasure Q := Measure.isProbabilityMeasure_map hF.aemeasurable
  haveI (n : ℕ) : IsProbabilityMeasure (Qn n) := Measure.isProbabilityMeasure_map hF.aemeasurable
  have hTV (n : ℕ) : tv (Qn n) Q≤Real.sqrt (Real.exp (QuantumZipper.dirichletEnergyOn (W:Set ℂ) (f n).1)-1) := by
    apply N25_2.tv_prod_slice hF hF
    intro t
    exact (N25_2.tv_map_le (hF.comp measurable_prodMk_right)).trans (N25_2.tv_shift_zb hw hne hh (f n))
  have hLim : Tendsto (fun n=>Real.sqrt (Real.exp (QuantumZipper.dirichletEnergyOn (W:Set ℂ) (f n).1)-1)) atTop (𝓝 0) := by
    convert (Real.continuous_sqrt.continuousAt.tendsto.comp ((Real.continuous_exp.continuousAt.tendsto.comp hEnergy).sub_const 1)) using 1
    simp
  filter_upwards [hLim.eventually (eventually_lt_nhds (half_pos hPos))] with n hn
  have hh' := (N25_2.le_tv (μ:=Qn n) (ν:=Q) hE).trans (hTV n)
  have hl := (abs_le.1 hh').1
  change (Q E).toReal/2≤(Qn n E).toReal
  linarith

end IGBlueprint.Lib.N28_2
