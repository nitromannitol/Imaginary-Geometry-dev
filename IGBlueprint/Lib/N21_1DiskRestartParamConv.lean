import IGBlueprint.Lib.N21_1DiskRestartKernelRead
import IGBlueprint.Lib.N21_1RestartGivenLimit

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.RMk (Rec)
open IGBlueprint.Lib.N2_2Ito

/-- Conditional convergence when the parameter is read from a cut word. -/
theorem diskRestart_paramConv {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {q b : ℝ} {N : ℕ} {H : Ω → Rec} {R : Ω → Radial}
    (hG : Given P H R (fun r => radial q (b/Real.sqrt q) r.2.2))
    (hWord : ∀ᵐ x ∂P.map H,x.2.2.ordered ∧ x.2.2.data.length=N)
    {f : ℕ → ParamWord N×Radial → ℝ} {g : ParamWord N×Radial → ℝ}
    (hf : ∀ n,Measurable (f n)) (hg : Measurable g)
    (h : ∀ u : ParamWord N,(paramWord N u).ordered →
        TendstoInMeasure (radial q (b/Real.sqrt q) (paramWord N u)) (fun n r => f n (u,r)) atTop (fun r => g (u,r))) :
    TendstoInMeasure P (fun n ω => f n (readParamWord N (H ω).2.2,R ω)) atTop
      (fun ω => g (readParamWord N (H ω).2.2,R ω)) := by
  let U (x : Rec) := readParamWord N x.2.2
  have hU : Measurable U := (measurable_readParamWord N).comp measurable_snd.snd
  let A (p : Rec×Radial) := (U p.1,p.2)
  have hA : Measurable A := (hU.comp measurable_fst).prodMk measurable_snd
  have hFiber : ∀ᵐ x ∂P.map H,TendstoInMeasure (radial q (b/Real.sqrt q) x.2.2)
      (fun n r => f n (A (x,r))) atTop (fun r => g (A (x,r))) := by
    filter_upwards [hWord] with x hx
    have he : paramWord N (U x)=x.2.2 := paramWord_read N hx.2
    have hLaw : radial q (b/Real.sqrt q) (paramWord N (U x))=radial q (b/Real.sqrt q) x.2.2 := congrArg (radial q (b/Real.sqrt q)) he
    exact hLaw ▸ h (U x) (he.symm ▸ hx.1)
  exact given_tendstoInMeasure (P := P) (H := H) (R := R) (K := fun r => radial q (b/Real.sqrt q) r.2.2)
    hG (f := fun n => f n ∘ A) (g := g ∘ A) (fun n => (hf n).comp hA) (hg.comp hA) hFiber

/-- The validity certificate of the relative radial path is available
on the whole live restricted measure. -/
theorem ae_restart_validity {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {q b : ℝ} (hq : 0<q) {N : ℕ} {H : Ω → Rec} {R : Ω → Radial}
    (hG : Given P H R (fun r => radial q (b/Real.sqrt q) r.2.2))
    (hWord : ∀ᵐ x ∂P.map H,x.2.2.ordered ∧ x.2.2.data.length=N) :
    ∀ᵐ ω ∂P,radialValidityEvent N (R ω) := by
  apply IGBlueprint.Lib.N1_1.ae_of_given hG (E := {p : Rec×Radial | radialValidityEvent N p.2})
    ((measurableSet_setOfPred.2 (measurable_radialValidityEvent N)).preimage measurable_snd)
  filter_upwards [hWord] with x hx
  simpa only [mem_setOf_eq,hx.2] using (ae_radialValidityEvent (μ := b/Real.sqrt q) hq hx.1)

end IGBlueprint.Lib.N21_1Pair
