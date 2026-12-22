import IGBlueprint.Lib.N27_1CodeJoint
import IGBlueprint.Lib.N27_1CoverFiber

/-! Node 27.1 (board draft, igc-c2): **the cover cap chain with the first selection index.**

`CodeJoint.ae_cap_chain_joint` holds for any measurable selection `ι` of the cover event. The first
index `CoverFiber.firstIdx (cv.sel Gc ρ)` is one (`measurable_firstIdx`, `mem_firstIdx`), and it is
the index `DatumFiber.step_eq` reads off agreeing stop data. The map-back code spec is exported,
since `step_eq` needs it. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

namespace CapChainFirst

open CapChainBare

/-- **The cover cap chain with the first selection index.** -/
theorem ae_cap_chain_first (h22 : H22) {k : ℝ} (hk : 0 < k) (hIT : InteriorTests k)
    {U V : Window} {m : ℂ → ℝ} (hU : properData U m) (hV : exitWindow V U) {p : Seed}
    (hp : p.good) (hpk : p.q = k) (hrep : ExitPassive.CandidateRep p m V U)
    (hV0 : 0 ∈ points V) (hb : Bornology.IsBounded (points V))
    {N : Nest} (hN : N.valid) {cv : CapSelect.Cover} (hc : cv.Valid N V U)
    (hG : ∀ i, cv.G i ⊆ CoverWords.wordSet (cv.T i) ∩ farSet N (cv.T i))
    {Gc : Curve × ℂ → Sph} (hGcm : Measurable Gc) (hGc : FieldRead.PrefixChartRead Gc)
    {σ0 : PlaneRay → ℝ} (hσ0 : RadStop.ChainStop ((exitJoint p m V U).map Prod.fst) σ0)
    (h0 : ∀ᵐ a ∂(exitJoint p m V U).map Prod.fst, σ0 a ≤ a.exitTime V) :
    let ι := CoverFiber.firstIdx (cv.sel Gc p.ρ)
    ∃ Gb : Fld N.middle.inside → Curve, Measurable Gb ∧
    ∃ Fi : (i : ℕ) → (ℝ × PlaneRay) × Curve →
        C(pt '' {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ 3 * (cv.T i).R}, Sph),
      (∀ i, Measurable (Fi i)) ∧
      (∀ i (θ : ℝ × PlaneRay) (e : PlaneRay), e.generated → ∀ (s : ℝ) (c : Curve),
        c.trace = pt '' e.trace s → c.run 0 = pt 0 →
        ∀ w : pt '' {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ 3 * (cv.T i).R},
          Fi i (θ, c) w = e.inv s (pt ((CapOpening.opening p.ρ (cv.T i) θ).f (value (w : Sph))))) ∧
      ∀ (n : ℕ) (c0 : Curve × Fld N.middle.inside), ∀ᵐ y ∂exitJoint p m V U,
        stopData (RadCap.capSeq σ0 (cv.event Gc p.ρ)
          (fun x => CapOpening.opening p.ρ (cv.T (ι x)) x) N n) y ∈ cv.event Gc p.ρ →
        CapStepState.chainState y.1 (fun j => RadCap.capSeq σ0 (cv.event Gc p.ρ)
            (fun x => CapOpening.opening p.ρ (cv.T (ι x)) x) N j y.1) (n + 1) =
          capStepDecoder (U := U)
            (CapRead.capChart Gc (CapOpening.opening p.ρ (cv.T (ι (stopData (RadCap.capSeq σ0
              (cv.event Gc p.ρ) (fun x => CapOpening.opening p.ρ (cv.T (ι x)) x) N n) y)))
              (stopData (RadCap.capSeq σ0 (cv.event Gc p.ρ)
                (fun x => CapOpening.opening p.ρ (cv.T (ι x)) x) N n) y)))
            (CapRead.capTerm Gc (CapOpening.opening p.ρ (cv.T (ι (stopData (RadCap.capSeq σ0
              (cv.event Gc p.ρ) (fun x => CapOpening.opening p.ρ (cv.T (ι x)) x) N n) y)))
              (stopData (RadCap.capSeq σ0 (cv.event Gc p.ρ)
                (fun x => CapOpening.opening p.ρ (cv.T (ι x)) x) N n) y)) N p)
            Gb
            (fun c => Fi (ι (stopData (RadCap.capSeq σ0 (cv.event Gc p.ρ)
                (fun x => CapOpening.opening p.ρ (cv.T (ι x)) x) N n) y))
              (stopData (RadCap.capSeq σ0 (cv.event Gc p.ρ)
                (fun x => CapOpening.opening p.ρ (cv.T (ι x)) x) N n) y, c))
            (y.2, CapStepState.chainState y.1 (fun j => RadCap.capSeq σ0 (cv.event Gc p.ρ)
              (fun x => CapOpening.opening p.ρ (cv.T (ι x)) x) N j y.1) n) :=
  CodeJoint.ae_cap_chain_joint h22 hk hIT hU hV hp hpk hrep hV0 hb hN hc hG hGcm hGc
    (CoverFiber.measurable_firstIdx fun i => CapSelect.measurableSet_sel hc hGcm p.ρ i)
    (fun _ hx => CoverFiber.mem_firstIdx hx) hσ0 h0

end CapChainFirst

end IGBlueprint.Lib.N27_1
