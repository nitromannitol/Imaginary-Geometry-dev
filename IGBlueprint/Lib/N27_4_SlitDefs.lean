import IGBlueprint.S25Bank
import IGBlueprint.Lib.N27_4_CutData
import IGBlueprint.Lib.N27_4RefData
import IGBlueprint.Lib.N27_4_LabelData
import IGBlueprint.Lib.N27_4SingleTipLimit
import IGBlueprint.Lib.N27_4TwoSlitConstruct

/-! What one slit and its field record: definitions of the reference supply (Node 27.4, cards 112 to 116, 123, 156). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

def slitValue (k : ℝ) (w : Word) (a : Stage) (t : ℝ≥0) (z : ℂ) : ℝ :=
  let K := InteractingSLE.fillH (a.track t)
  (a.reword w t).mean k (ConformalImage.mapOut K z - (a.W t : ℂ)) -
    chi k * (Restart.canonDerivLog K z).im

def slitForward (a : Stage) (s : ℝ≥0) (z : ℂ) : ℂ :=
  ConformalImage.mapOut (fillH (a.track s)) z - (a.W s : ℂ)

def SlitRead (k : ℝ) (w : Word) (t : ℝ≥0) (a : Stage) (M : HField) (c : ℝ) : Prop :=
  EqOn (hvalue M) (fun z => slitValue k w a t z + c)
    (QuantumZipper.H \ InteractingSLE.fillH (a.track t)) ∧
  (a.η t ∈ QuantumZipper.H → ∃ r > 0, ∀ u ∈ Ioo (-r) r, u ≠ 0 →
    (a.reword w t).heights k u = if u < 0 then -lam k else lam k)

structure SlitData (k : ℝ) (w : Word) (t : ℝ≥0) (c : ℝ)
    (m : ℂ → ℝ) (P : Measure HField) (S : HField → Stage)
    (A : HField → Window) (M : HField → HField) : Prop where
  stage : Measurable S
  window : Measurable A
  mean : Measurable M
  sub : ∀ h, A h ≤ hWin
  split : LocalMean (Background.proper hWin m) P id A M
  sample : ∀ᵐ h ∂P, InnerStage (S h) ∧ points (A h) = QuantumZipper.H \ (S h).track t ∧
    SlitRead k w t (S h) (M h) c

def ExposedRead (a : Stage) (s : ℝ≥0) (M J : HField) : Prop :=
  ∃ r > 0, oddAcross r (fun z => hvalue J (a.unzip s z) - hvalue M (a.unzip s z))

def cutTransition (a : Stage) (s : ℝ≥0) (f : ℂ → ℂ) (x : ℝ) (z : ℂ) : ℂ :=
  ConformalImage.mapOut (fillH (a.track s)) (f (z + (x : ℂ))) - (a.W s : ℂ)

end IGBlueprint.Lib.N27_4
