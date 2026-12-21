import IGBlueprint.Lib.N21_1DiskRestartKernelRead
import IGBlueprint.Lib.N21_1RestartGivenLimit

set_option autoImplicit false
set_option maxHeartbeats 300000
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.RMk (Rec)
open IGBlueprint.Lib.N2_2Ito

/-- The jointly Borel terminal integral reads retain their convergence
in probability when the word is the observed random cut word. -/
theorem diskRestart_paramConv {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {q b : ℝ} {N : ℕ} {H : Ω → Rec} {R : Ω → Radial}
    (hG : Given P H R (fun r => radial q (b/Real.sqrt q) r.2.2))
    (hWord : ∀ᵐ x ∂P.map H,x.2.2.ordered ∧ x.2.2.data.length=N)
    {φ : DiskTest} {J : ParamWord N×Radial → ℝ} (hJm : Measurable J)
    (hJ : ∀ u : ParamWord N,(paramWord N u).ordered →
        TendstoInMeasure (radial q (b/Real.sqrt q) (paramWord N u))
          (fun n r => diskPredRead (paramWord N u) q b Radial.life φ n (encodeRadial r)) atTop (fun r => J (u,r))) :
    TendstoInMeasure P (fun n ω => diskPredRead (paramWord N (readParamWord N (H ω).2.2)) q b Radial.life φ n (encodeRadial (R ω))) atTop
      (fun ω => J (readParamWord N (H ω).2.2,R ω)) := by
  trace "start"
  let u (x : Rec) := readParamWord N x.2.2
  trace "u"
  have hu : Measurable u := (measurable_readParamWord N).comp measurable_snd.snd
  trace "hu"
  let f (p : Rec×Radial) := ((u p.1,encodeRadial p.2),p.2.life)
  trace "f"
  have hf : Measurable f := ((hu.comp measurable_fst).prodMk (measurable_encodeRadial.comp measurable_snd)).prodMk
    (IGBlueprint.Lib.OneUnique.measurable_life.comp measurable_snd)
  trace "hf"
  have hg : Measurable (fun p : Rec×Radial => J (u p.1,p.2)) := hJm.comp ((hu.comp measurable_fst).prodMk measurable_snd)
  trace "hg"
  let read (n : ℕ) (p : Rec×Radial) := diskPredReadAt (paramWord N (u p.1)) q b φ n (encodeRadial p.2,p.2.life)
  let result (p : Rec×Radial) := J (u p.1,p.2)
  trace "read"
  have hRead (n : ℕ) : Measurable (read n) := (measurable_paramDiskPredReadAt (N := N) q b φ n).comp hf
  trace "hRead"
  have hFib : ∀ᵐ x ∂P.map H,TendstoInMeasure (radial q (b/Real.sqrt q) x.2.2) (fun n y => read n (x,y)) atTop (fun y => result (x,y)) := by
    trace "fib start"
    filter_upwards [hWord] with x hx
    trace "fiber"
    have he : paramWord N (u x)=x.2.2 := paramWord_read N hx.2
    trace "he"
    have hLaw : radial q (b/Real.sqrt q) (paramWord N (u x))=radial q (b/Real.sqrt q) x.2.2 := congrArg (radial q (b/Real.sqrt q)) he
    trace "hLaw"
    have hOrd : (paramWord N (u x)).ordered := he.symm ▸ hx.1
    trace "hOrd"
    have hC := hJ (u x) hOrd
    trace "hC"
    change TendstoInMeasure (radial q (b/Real.sqrt q) x.2.2) (fun n r => diskPredRead (paramWord N (u x)) q b Radial.life φ n (encodeRadial r)) atTop (fun r => J (u x,r))
    trace "change"
    rwa [← hLaw]
  trace "hFib"
  exact given_tendstoInMeasure (P := P) (H := H) (R := R) (K := fun r => radial q (b/Real.sqrt q) r.2.2)
    hG (f := read) (g := result) hRead hg hFib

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
