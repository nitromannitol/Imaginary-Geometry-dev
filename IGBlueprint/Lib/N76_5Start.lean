import IGBlueprint.S76QuantumData
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.Lib.N24_5G
import IGBlueprint.Lib.N27_5BankMatch
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N1_1RestartJoin
import IGBlueprint.Lib.N38_6FinAsm
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Lib.SphereTopology

/-! The cone seam starts at `0` almost surely. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped unitInterval

namespace IGBlueprint.Lib.N76_5Tail

open IGBlueprint IGBlueprint.Lib.CurveBorel

attribute [-instance] curveTopology

/-- An almost sure property of a law pushed by a measurable map. -/
theorem ae_map_of {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {f : α → β}
    {p : β → Prop} (hf : Measurable f) (hp : MeasurableSet {y | p y}) (h : ∀ᵐ x ∂μ, p (f x)) :
    ∀ᵐ y ∂μ.map f, p y :=
  (ae_map_iff hf.aemeasurable hp).2 h

theorem pathM_finish {e : PlaneRay} (he : e ∈ N24_5.RegSet) : (N24_5.pathM e).finish = pole := by
  rw [← N24_5.path_eq_pathM he, N24_5.path_eq_ofFun,
    N27_5.finish_ofFun' (N24_5.continuous_pathF he).continuousOn]
  unfold N24_5.pathF
  simp only [show ¬ ((1 : ℝ) ≤ 0) by norm_num, lt_irrefl, ↓reduceIte]

/-- A sample of the seam of the cone runs from `0`. -/
theorem zipper_start {γ W : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) (hW : 0 < W) :
    ∀ᵐ A ∂zipperOrientedLaw γ W, A.start = pt 0 := by
  haveI : BorelSpace Sph := ⟨rfl⟩
  have hq : 0 < γ ^ 2 ∧ γ ^ 2 < 4 :=
    ⟨pow_pos hγ.1 2, by nlinarith [hγ.1, hγ.2]⟩
  have hρ : -2 < W - 2 := by linarith
  have hfin : ∀ᵐ A ∂wpTrace (γ ^ 2) (W - 2) 0, A.finish = pole := by
    rw [N73_1Fin.wpTrace_eq hq hρ]
    refine ae_map_of N24_5.measurable_pathM
      (N1_1.measurable_finish (measurableSet_singleton _)) ?_
    filter_upwards [N38_6Fin.wp_reg 0 hq.1 hρ] with e he
    exact pathM_finish (N24_5.mem_regSet he.1 he.2.1)
  have hst : MeasurableSet {A : Curve | A.start = pt 0} :=
    N1_1.measurable_start (measurableSet_singleton _)
  have h1 : ∀ c : Curve, c.rev.start = c.finish := fun c => by
    show (Curve.ofFun fun s => c.run (1 + (0 - 1) * s)).start = c.run 1
    rw [N4_3Rep.start_ofFun (f := fun s => c.run (1 + (0 - 1) * s))
      ((N17_2Window.continuous_run c).comp (by fun_prop)).continuousOn]
    norm_num
  unfold zipperOrientedLaw thinInwardLaw
  refine ae_map_of N17_2Rev.continuous_rev.measurable hst ?_
  simp only [h1]
  refine ae_map_of (p := fun B : Curve => B.finish = pt 0)
    (N17_2Chart.continuous_mapCurve SphereTopology.continuous_invert).measurable
    (N1_1.measurable_finish (measurableSet_singleton _)) ?_
  filter_upwards [hfin] with A hA
  rw [show A.map invert = Curve.ofFun (invert ∘ A.run) from rfl,
    N27_5.finish_ofFun' (SphereTopology.continuous_invert.comp (N17_2Window.continuous_run A)).continuousOn]
  change invert A.finish = pt 0
  rw [hA]
  rfl

end IGBlueprint.Lib.N76_5Tail
