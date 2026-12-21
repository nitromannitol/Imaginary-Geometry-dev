import IGBlueprint.Lib.N42_1ActiveGeometry
import IGBlueprint.Lib.N42_1AnnounceEvent

/-! Specialize the deterministic closed geometry at the actual finite
announcing stop, on the common almost-sure regularity event. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory LQGMetric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1ActiveClosedLaw
open InteractingSLE InteractingSLE.Exist InteractingSLE.Exist.StagedLaw
open InteractingSLE.Restart InteractingSLE.Theorem14 InteractingSLE.Theorem14.GW2KM2
open N42_1LaunchClosedLaw N42_1Announced N42_1RegularDriver N42_1RecordField

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {q : ℝ} {w : Word}
    {X : Ω→Stage} {B : ℝ≥0→Ω→ℝ} {E : Ω→(ℝ≥0→ℝ)×ℝ≥0∞}
    {T : Ω→ℝ≥0∞} {R : Ω→Event} {s : ℕ→Ω→ℝ≥0}

/-- All the exact closed geometric, field and word identifications
survive on the same finite-duration record of the original process. -/
theorem ae_closed_geometry (hw : w.ready)
    (hreg : ∀ᵐ ω∂P,N2_3.Regular w (X ω))
    (hEq : ∀ᵐ ω∂P,(E ω).1=(X ω).W) (hEl : ∀ ω,(E ω).2=(X ω).life)
    (hpath : ∀ᵐ ω∂P,IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR (X ω).W
      (fun i=>(X ω).toDrive.left w i) (fun i=>(X ω).toDrive.right w i) (fun t=>B t ω) (X ω).life)
    (hgood : ∀ᵐ ω∂P,∀ t : ℝ≥0∞,min t (E ω).2≠⊤→
      IsGoodStopPath q w.xL w.xR w.ρL w.ρR t (E ω)
      (fun i=>(X ω).toDrive.left w i) (fun i=>(X ω).toDrive.right w i) (fun t=>B t ω))
    (hread : ∀ᵐ ω∂P,stage (R ω)=(if min (T ω) (X ω).life=⊤ then X ω else RootData.stopped (X ω) (min (T ω) (X ω).life).toNNReal))
    (hτζ : ∀ n,∀ᵐ ω∂P,(stopSeqR T s n ω:ℝ≥0∞)<(X ω).life)
    (hlim : ∀ᵐ ω∂P,Tendsto (fun n=>(stopSeqR T s n ω:ℝ≥0∞)) atTop (𝓝 (min (T ω) (X ω).life)))
    {xL xR ρL ρR : ℕ→ℝ} (hxL : ∀ i : Fin w.left.length,xL i=w.xL i)
    (hxR : ∀ i : Fin w.right.length,xR i=w.xR i)
    (hρL : ∀ i : Fin w.left.length,ρL i=w.ρL i)
    (hρR : ∀ i : Fin w.right.length,ρR i=w.ρR i) (h : Ω→HField) :
    ∀ᵐ ω∂P,min (T ω) (X ω).life≠⊤→
      (wordRead w (R ω)).ordered ∧
      recField q (recOf (T ω) (E ω)) (h ω)=(X ω).active q (h ω) (min (T ω) (X ω).life).toNNReal ∧
      EqOn ((wordRead w (R ω)).mean q)
        (forceWord q w.left.length w.right.length
          (fun i=>markPosL (rdrv (recOf (T ω) (E ω))) (rtime (recOf (T ω) (E ω))) (xL i))
          (fun j=>markPos (rdrv (recOf (T ω) (E ω))) (rtime (recOf (T ω) (E ω))) (xR j)) ρL ρR 0).mean H := by
  filter_upwards [hreg,hEq,hpath,hgood,hread,ae_all_iff.2 hτζ,hlim] with ω hg he hp hgood hread hlt hl hfin
  have he' : E ω=((X ω).W,(X ω).life) := Prod.ext he (hEl ω)
  have hGood := hgood (T ω) (by rw [hEl];exact hfin)
  rw [he'] at hGood
  have hsl : Tendsto (fun n=>stopSeqR T s n ω) atTop (𝓝 (min (T ω) (X ω).life).toNNReal) := by
    simpa only [ENNReal.toNNReal_coe,Function.comp_apply] using (ENNReal.tendsto_toNNReal hfin).comp hl
  have hes : stage (R ω)=RootData.stopped (X ω) (min (T ω) (X ω).life).toNNReal := by rw [hread,if_neg hfin]
  rw [he']
  exact (closed_geometry hw hg hp hGood hes hlt hsl hxL hxR hρL hρR (h ω)).2

end IGBlueprint.Lib.N42_1ActiveClosedLaw

#print axioms IGBlueprint.Lib.N42_1ActiveClosedLaw.ae_closed_geometry
