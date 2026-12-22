import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N17_2Ends

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

def local8 (s : Side) (u : Wall) (C : Curve) (t : ℝ) : ℝ :=
  if ∀ᶠ r in 𝓝 t, C.run r ∈ s.physicalRay then u.val |(value (C.run t)).re| else 0

def Slot8 {m : ℕ} (b : Fin m → ℝ) (i : Fin (m+1)) (t : ℝ) : Prop :=
  (∀ j, j.val < i.val → b j < t) ∧ (∀ j, i.val ≤ j.val → t < b j)

def Cuts8 (s : Side) (u : Wall) (C : Curve) {m : ℕ}
    (L : Fin (m+1) → ℝ) (Z : Fin m → Sph) : Prop :=
  C.Simple ∧ ∃ b : Fin m → ℝ, StrictMono b ∧ (∀ j, b j ∈ Ioo (0 : ℝ) 1) ∧
    (∀ j, C.run (b j) = Z j) ∧
    ∀ t ∈ Ioo (0 : ℝ) 1, ∀ i, Slot8 b i t → local8 s u C t = L i

def Sync8 (s : Side) (u : Wall) (v : ℕ → Wall) (C : Curve) (D : ℕ → Curve) : Prop :=
  (C = Curve.const (pt 0) ∧ ∀ n, D n = Curve.const (pt 0)) ∨
  ∃ (m : ℕ) (L : Fin (m+1) → ℝ) (Z : Fin m → Sph) (W : ℕ → Fin m → Sph),
    Cuts8 s u C L Z ∧ (∀ n, Cuts8 s (v n) (D n) L (W n)) ∧
    ∀ j, Tendsto (fun n => W n j) atTop (𝓝 (Z j))

def Piece8 (s : Side) (u : Wall) (A B : Curve) (x : ℝ) : Prop :=
  B.Simple ∧ A.finish = B.start ∧ A.trace ∩ B.trace = {A.finish} ∧
    ∀ t ∈ Ioo (0 : ℝ) 1, local8 s u B t = x

theorem LocalChange (s : Side) (u : Wall) {A B : Curve} {t r : ℝ} {f g : ℝ → ℝ}
    (hf : Tendsto f (𝓝 t) (𝓝 r)) (hg : Tendsto g (𝓝 r) (𝓝 t))
    (he : A.run t = B.run r)
    (ha : ∀ᶠ z in 𝓝 t, A.run z = B.run (f z))
    (hb : ∀ᶠ z in 𝓝 r, B.run z = A.run (g z)) :
    local8 s u A t = local8 s u B r := by
  have hiff : (∀ᶠ z in 𝓝 t, A.run z ∈ s.physicalRay) ↔ ∀ᶠ z in 𝓝 r, B.run z ∈ s.physicalRay := by
    constructor
    · intro h
      filter_upwards [hg.eventually h, hb] with z h1 h2
      rw [h2]; exact h1
    · intro h
      filter_upwards [hf.eventually h, ha] with z h1 h2
      rw [h2]; exact h1
  unfold local8
  rw [he]
  by_cases h : ∀ᶠ z in 𝓝 t, A.run z ∈ s.physicalRay
  · rw [if_pos h, if_pos (hiff.1 h)]
  · rw [if_neg h, if_neg (mt hiff.2 h)]

end IGBlueprint.Lib.N8_1StageAlign
