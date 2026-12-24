import IGBlueprint.Lib.N80_5FinJnEru5
import IGBlueprint.Lib.N80_5FinGrfTxt

/-! # Node 80.5: uniqueness for the path without banks (1 of 5): the words

`AbsoluteExtLaw` of `N80_5FinJnEru1` (other group) with `True` in the place of `hasBanks`; `TransferE`, `UniqueE` are its
`TransferExt`, `UniqueExt`. -/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory

open scoped ENNReal NNReal Real Classical

namespace IGBlueprint.Lib.N22_1.Ext.E

open LQGMetric InteractingSLE.GFF

open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 N25_2

open IGBlueprint.Root80_5 IGBlueprint.Lib.N80_5FinGrf

/-- `Ext.AbsoluteExtLaw` without the banks. -/
def AbsoluteExtLaw (W : Set ℂ) (p : Seed) (V : Window) (J : Measure (PlaneRay×PlaneField)) : Prop :=
  SigmaFinite J ∧
  (∀ᵐ x∂J,x.1.stoppedAt V ∧ x.1.admissibleTo (x.1.exitTime V) ∧
    (p.ρ=0→x.1.passiveTo (x.1.exitTime V))) ∧
  ∀ τ : PlaneRay→ℝ,RecordStop (J.map Prod.fst) PlaneRay.absolute τ →
    (∀ᵐ x∂J,τ x.1≤x.1.exitTime V) →
    let R := markedObservation τ
    SigmaFinite (J.map R) ∧
    ∃ K : Kernel MarkedHistory PlaneField,∃ _ : IsMarkovKernel K,
    ∃ M : MarkedHistory→PlaneField,Measurable M ∧ Given J R Prod.snd K ∧
      (∀ φ : PlaneTest,tsupport φ⊆W→∀ᵐ x∂J,(K (R x)).map (fun g=>g φ)=gaussianReal (M (R x) φ)
        (greenCov (x.1.outside (τ x.1)) φ φ).toNNReal) ∧
      ∀ᵐ x∂J,True ∧ Represents (M (R x)) W (x.1.mean p (τ x.1))

/-- PIECE `TransferE`: `TransferExt` from `ExteriorPrescriptionE` to the law without banks. -/
def TransferE : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω→PlaneField},
    IsNormalizedWPGFF h P → ∀ {p : Seed} {U V : Window} {m : ℂ→ℝ}, properData U m → exitWindow V U →
    ∀ {K : Set ℂ}, IsCompact K → closure (points V) ⊆ K → K ⊆ points U → IsPreconnected Kᶜ →
    ∀ G : ExitSeamSetup U U K, ∃ d : Fld G.Y→ℝ≥0∞, Measurable d ∧
      ∀ J : Measure (ExitPair U), ExteriorPrescriptionE p m V J →
        ∃ S : Measure (PlaneRay×PlaneField), AbsoluteExtLaw (cthickening (4*G.r) K)ᶜ p V S ∧
          S.map Prod.snd=(P.prod volume).map (model 1 h) ∧
          (S.map (fun z=>(z.1,restrictDist G.Y z.2))).withDensity (d∘Prod.snd)=
            J.map (fun z=>(z.1,restrictDist G.Y z.2))

/-- `UniqueExt` for the laws without banks. -/
def UniqueExt : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω→PlaneField},
    IsWholePlaneGFF h P → ∀ {p : Seed}, p.good → ∀ {U V : Window}, exitWindow V U →
    ∀ (W : Set ℂ), (∃ R : ℝ, {z : ℂ | R<‖z‖}⊆W) →
    ∀ J J' : Measure (PlaneRay×PlaneField), AbsoluteExtLaw W p V J → AbsoluteExtLaw W p V J' →
    J.map Prod.snd=(P.prod volume).map (model 1 h) →
    J'.map Prod.snd=(P.prod volume).map (model 1 h) →
    ∀ Y : Window, points Y⊆W → (0:ℂ)∉points Y →
      J.map (fun z=>(z.1,restrictDist Y z.2))=J'.map (fun z=>(z.1,restrictDist Y z.2))

end IGBlueprint.Lib.N22_1.Ext.E

end
