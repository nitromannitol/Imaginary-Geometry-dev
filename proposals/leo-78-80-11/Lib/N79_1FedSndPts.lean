import IGBlueprint.Lib.N79_1FedSnd
import IGBlueprint.Lib.N79_1FedWgtHld

/-!
# Node 79.1: the parts of `follows_edge` for either line

The texts of `N79_1FedPts`, `N79_1FedRepPts`, `N79_1FedRepPrt`, `N79_1FedWgtHld`, `N79_1FedSrpPts` and `N79_1FedRepDsk` with the side `s : Bool`.
What changes with `s`: the word `refWordAt p I s`, the start (`RefLineAt`), the angle `pathAngle p s` of the lines of the edge and of the rays, and the condition at a contact:
the data plus `pathAngle p s * χ` are between the critical heights.
For `s = false` each text is the old one (`…_false`). The assembly `followsEdgeAt_of` is in `N79_1FedSndAsm`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1FedSnd

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1F
open IGBlueprint.Lib.N79_1Fed (Fresh hgtA)
open IGBlueprint.Lib.N79_1PosSta (jumps)
open IGBlueprint.Lib.N79_1RulCal (Hold)

/-- `EdgeAt` for the line `s`. -/
def EdgeAtS (s : Bool) (p : PairParameters) (I : AnnularCut) (h : Fld I.window) (A : Curve) (t r : ℝ) : Prop :=
  ∃ (c ε : ℚ) (y a b : ℝ), 0 < ε ∧ 2*(ε : ℝ) < min π I.modulus ∧ (ε : ℝ) < r ∧ |y-c| < ε ∧
    ((t = 0 ∧ a = 0 ∧ y = if s then I.force else I.driver) ∨ (0 < a ∧ a < t ∧ ∃ x : ℚ, y = x)) ∧
    ((I.edgeSteps p c ε).word p.q (-y) (AnnularCut.pathAngle p s)).ready ∧ t < b ∧ b < 1 ∧
    (A.part a b).subarc (I.edgeLine p s c ε y h)

/-- `OkT` for the line `s`: the data of a line of the edge from a rational height. -/
structure OkAt (s : Bool) (p : PairParameters) (I : AnnularCut) (r₁ : ℝ) (c ε x : ℚ) : Prop where
  pos : 0 < ε
  small : 2 * (ε : ℝ) < min π I.modulus
  lt : (ε : ℝ) < r₁
  near : |(x : ℝ) - c| < ε
  ready : ((I.edgeSteps p c ε).word p.q (-(x : ℝ)) (AnnularCut.pathAngle p s)).ready

/-- The data at the height `y` are between the critical heights of the line `s`. -/
def Between (s : Bool) (p : PairParameters) (I : AnnularCut) (y : ℝ) : Prop :=
  |I.leftHeight p y + π * chi p.q / 2 + AnnularCut.pathAngle p s * chi p.q| < lam p.q

/-- `InRefs` for the line `s`. -/
def InRefsAt (s : Bool) (T : (p : PairParameters) → (I : AnnularCut) → ℝ → Fld I.window → Curve → Prop) : Prop :=
  ∀ (p : PairParameters) (I : AnnularCut), p.good → I.marked → I.separated → TipRead I → ∀ x ∈ Ioo 0 I.modulus,
    ∀ L : CircleWord → Measure DiskPair, IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L →
      ∀ᵐ y ∂L (refWordAt p I s), ∀ A : Curve, RefLineAt I x y.1 s A → ∀ h : Fld I.window,
        restrictField (collar I (mid I x)) h = toCollar p I (mid I x) y.2 → T p I x h A

/-- **Part `ZeroStep`: the start.** -/
def ZeroAt (s : Bool) : Prop := ∀ r : ℝ, 0 < r → InRefsAt s fun p I _ h A => A.run 0 ∈ I.base → EdgeAtS s p I h A 0 r

/-- **Part `FreshStep`: the fresh contacts.** -/
def FreshAt (s : Bool) : Prop := ∀ r : ℝ, 0 < r → InRefsAt s fun p I _ h A => ∀ t ∈ Ioo (0:ℝ) 1, A.run t ∈ I.base → Fresh A t → EdgeAtS s p I h A t r

/-- **Part `TurnStep`: the absolute heights along the path.** -/
def TurnAt (s : Bool) : Prop := InRefsAt s fun p I x h A => ∀ t ∈ Ioo (0:ℝ) 1,
  (∀ t' ∈ Ico (0:ℝ) t, A.run t' ∈ I.base → EdgeAtS s p I h A t' (mid I x)) →
    ∀ u ∈ Ioo (0:ℝ) t, A.run u ∈ I.strip → Hold p I s A h u 0

/-- **Part `MissStep`: no jump is visited, and no interval of times is spent on the edge.** -/
def MissAt (s : Bool) : Prop := InRefsAt s fun _ I _ _ A => (∀ t ∈ Ioo (0:ℝ) 1, A.run t ∈ I.base → hgtA A t ∉ jumps I) ∧
  ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∃ s ∈ Ioo u v, A.run s ∈ I.strip

/-- **Part `WeightHold`: the data at a contact, from the arc before it.** -/
def WeightAt (s : Bool) : Prop := InRefsAt s fun p I x h A => ∀ c ε : ℚ, 0 < ε → 2 * (ε : ℝ) < min π I.modulus → (ε : ℝ) < mid I x →
  ∀ a t : ℝ, 0 < a → a < t → t < 1 → A.run t ∈ I.base → (∀ u ∈ Ico a t, A.run u ∈ I.strip) → (∀ u ∈ Icc a t, A.run u ∈ N79_1Fed.disc c ε) →
    (∀ u ∈ Ico a t, Hold p I s A h u 0) → hgtA A t ∉ jumps I → Between s p I (hgtA A t)

/-- **Part `HitStep`: the line from a near height joins the path before a contact.** -/
def HitAt (s : Bool) : Prop := InRefsAt s fun p I x h A => ∀ c ε : ℚ, 0 < ε → 2 * (ε : ℝ) < min π I.modulus → (ε : ℝ) < mid I x →
  ∀ a t : ℝ, 0 < a → a < t → t < 1 → A.run t ∈ I.base → (∀ u ∈ Ico a t, A.run u ∈ I.strip) → (∀ u ∈ Icc a t, A.run u ∈ N79_1Fed.disc c ε) →
    (∀ u ∈ Ico a t, Hold p I s A h u 0) → hgtA A t ∉ jumps I → Between s p I (hgtA A t) →
      ∃ (y : ℚ) (a' b' : ℝ), OkAt s p I (mid I x) c ε y ∧ a < a' ∧ a' < b' ∧ b' < t ∧ (A.part a' b').subarc (I.edgeLine p s c ε y h)

/-- `Stays` for the line `s`. -/
def StaysAt (s : Bool) (K : (p : PairParameters) → (I : AnnularCut) → ℝ → Fld I.window → Curve → ℝ → Prop) : Prop :=
  InRefsAt s fun p I x h A => ∀ c ε y : ℚ, OkAt s p I (mid I x) c ε y →
    ∀ a t : ℝ, 0 < a → a < t → t < 1 → K p I x h A t → A.run t ∈ N79_1Fed.disc c ε → (A.part a t).subarc (I.edgeLine p s c ε y h) →
      ∃ b, t < b ∧ b < 1 ∧ (A.part a b).subarc (I.edgeLine p s c ε y h)

/-- **Part `StayInStep`: the stay in the open strip.** -/
def StayInAt (s : Bool) : Prop := StaysAt s fun _ I _ _ A t => A.run t ∈ I.strip

/-- **Part `StayFreshStep`: the stay at a fresh contact.** -/
def StayFreshAt (s : Bool) : Prop := StaysAt s fun _ I _ _ A t => A.run t ∈ I.base ∧ Fresh A t

/-- **Part `StayRepeatHold`: the stay at a repeated contact before which all contacts are good.** -/
def StayRepeatAt (s : Bool) : Prop := StaysAt s fun p I x h A t => A.run t ∈ I.base ∧ ¬ Fresh A t ∧
  ∀ t' ∈ Ico (0:ℝ) t, A.run t' ∈ I.base → EdgeAtS s p I h A t' (mid I x)

/-! ### The followed line in a disk -/

/-- The word of the line `s` with the tip `w` and the mark `v`. -/
def diskWord (p : PairParameters) (w v : ℝ) (s : Bool) : CircleWord :=
  if s then forceWord w v p.right p.left else CircleWord.reciprocal w v p.ρ

/-- `GaLines79.diskRay` with the angle of the line `s`, added as in `AnnularCut.localRay`. -/
def diskRayAt (s : Bool) (p : PairParameters) (σ β : ℝ) (V O U : Window) (z : ℂ) (φ : DiskField) : Curve :=
  (Classical.epsilon (AnnularCut.RayVersion p V O U z)
    (moveField (around O z) z (AnnularCut.pathAngle p s * chi p.q) (diskAngular σ β O φ))).map (translate z)

/-- `GaLines79.DiskFollowed` for the rays of the angle `pathAngle p s`. -/
def DiskFollowedAt (s : Bool) (p : PairParameters) (σ : ℝ) (Ω : Set ℂ) (Z : ℕ → ℂ) (r : Radial) (φ : DiskField) : Prop :=
  ∀ t : ℝ≥0, 0 < t → radialTip r.W t ∈ Ω → ∀ N ∈ 𝓝 (radialTip r.W t), ∀ e : ℝ, 0 < e →
    ∃ (n : ℕ) (c : ℂ) (δ η ε β : ℚ) (a b : ℝ), ratPoint c ∧ δ < η ∧ η < ε ∧ Metric.ball c ε ⊆ N ∩ Ω ∧
      Z n ∈ Metric.ball c δ ∧ 0 < a ∧ a < t ∧ (t : ℝ) < b ∧ t - e < a ∧ b < t + e ∧
      |(β : ℝ) - (IGBlueprint.Lib.N23_1.radialCoverTip r.W a.toNNReal).re| < e ∧
      (∀ ζ ∈ Metric.ball c ε, 0 < (ζ * Complex.exp (-((β : ℝ) : ℂ) * Complex.I)).re) ∧
      (Curve.ofFun fun u => pt (radialTip r.W (a + (b - a) * u).toNNReal)).subarc
        (diskRayAt s p σ β (win (Metric.ball c δ)) (win (Metric.ball c η)) (win (Metric.ball c ε)) (Z n) φ)

/-- **Part `DiskFollowStep`** (for `s = false` the text of `GaLines79.disk_followed`). -/
def DiskFollowAt (s : Bool) : Prop :=
  ∀ (p : PairParameters), p.good → ∀ L : CircleWord → Measure DiskPair, IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L →
    ∀ w v : ℝ, (diskWord p w v s).ordered → ∀ Ω : Set ℂ, IsOpen Ω → Ω ⊆ D \ {0} → ∀ Z : ℕ → ℂ, Ω ⊆ closure (range Z ∩ Ω) →
      ∀ᵐ y ∂L (diskWord p w v s), DiskFollowedAt s p ((diskWord p w v s).strength p.q) Ω Z y.1 y.2

end IGBlueprint.Lib.N79_1FedSnd
