import IGBlueprint.Lib.N27_4_ShiftLaw
import IGBlueprint.Lib.N27_4_PairClock
import IGBlueprint.Lib.N4_6PullCongr
import IGBlueprint.Lib.N29_2ChartPullback

/-! The field read in a corridor and the free field there have the same null sets (Node 27.4, card 127). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem fixed_comparison {g : GatePair} {k c : ℝ} (hk : flowing k)
    (hg : g.steps.valid) {C : Corridor} {U : Window} (hu : U ≤ hWin)
    {m : ℂ → ℝ} (hm : Harmonic (points U) m)
    (hf : C.fits U) (hb : C.matched k (g.steps.word k 0 0) (fun z => m z + c))
    {Q : Measure HField} (hq : Q.map (restrictField U) = gffLaw U m)
    {T : HField → Fld C.obs}
    (ht : ∀ᵐ h ∂Q, T h = coordField C.obs C.f C.a (chi k) (shift h c)) :
    AEMeasurable T Q ∧ Equivalent (Q.map T) (g.steps.law.map (restrictField C.obs)) := by
  obtain ⟨g1, -, -, -, -, -, g7, -, -, -, g11, g12, g13, g14, -⟩ := id hf
  have hD : Measurable fun h : Fld U => coordField C.obs C.f C.a (chi k) h :=
    (N29_2.measurable_pullAdd_chartFamily (Ω := Unit) (U := U) (V := C.obs) (fun _ => C.f)
      (fun _ z => -(chi k) * C.a z) (fun _ => g11.mono g7) (fun _ => g12.mono g7)
      (fun _ z hz => g13 (g7 hz)) (fun _ _ => measurable_const)
      (fun _ => continuousOn_const.mul (g14.1.mono g7)) (fun _ _ => measurable_const)).comp
      (measurable_id.prodMk (measurable_const (a := ())))
  have hr : Measurable (restrictField (U := hWin) U) := N25_2.measurable_restrictField hu
  have hsh : Measurable fun h : Fld U => shift h c := N25_2.measurable_add_fld _
  have ht' : T =ᵐ[Q] fun h => coordField C.obs C.f C.a (chi k) (shift (restrictField U h) c) :=
    ht.mono fun h hh => hh.trans (coordField_restrict hu (g11.mono g7) (g12.mono g7)
      (fun z hz => g13 (g7 hz)) (g14.1.mono g7) (chi k) c h).symm
  have hT : Measurable fun h : HField =>
      coordField C.obs C.f C.a (chi k) (shift (restrictField U h) c) := hD.comp (hsh.comp hr)
  have e1 : Q.map (fun h : HField =>
      coordField C.obs C.f C.a (chi k) (shift (restrictField U h) c)) =
      ((Q.map (restrictField U)).map (fun h => shift h c)).map
        (coordField C.obs C.f C.a (chi k)) := by
    have a1 := Measure.map_map (μ := Q) hsh hr
    have a2 := Measure.map_map (μ := Q) hD (hsh.comp hr)
    exact a2.symm.trans (congrArg (Measure.map (coordField C.obs C.f C.a (chi k))) a1.symm)
  refine ⟨hT.aemeasurable.congr ht'.symm, ?_⟩
  rw [Measure.map_congr ht', e1, hq, shifted_gff g1 hm c]
  exact corridor_field_equiv hk hg hf (hm.add (InnerProductSpace.harmonicOnNhd_const c)) hb

end IGBlueprint.Lib.N27_4
