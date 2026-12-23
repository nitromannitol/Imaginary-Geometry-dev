import IGBlueprint.S65OriginalData
import IGBlueprint.Lib.N59_1FinInr
import IGBlueprint.Lib.N65_3FinDefs
import IGBlueprint.Lib.N64_3FinDefs

/-!
# Node 65.4: the statement, and the steps

The statement (`S65Original`, `S65OriginalData`) differs from ours; theirs counts. The bank is `d.joined s` (the physical colour `s`), and
the exit is from the open window. What reads the radial path of a `Fusion` is taken from 65.2, 65.3 (Lib).

The proof. `X` is the bank of colour `s` in the outward half-plane. `Rides`: near a time at which `X` is in the open half-plane it runs along a
ray of a dense list. `RealAt`: near a time at which `X` is a real point it is a piece of a walk which restarts there (`Spot`, with the charts of
59.1). Its angle is `s.θ` up to whole turns, and the turns are tied to the side on which it goes on. Take two fields `g`, `h` which agree in
`H ∩ U` and a last time up to which the two banks agree. Both descriptions are local, so the banks go on together: contradiction (`TwinStep`,
deterministic). No buffer is needed since the window is open.

The steps: `EndStep`, `TwinStep` (deterministic), `StemStep`, `RideStep`, `RealStep`, `RayStep`, `MeasStep` (almost sure, one field).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N65_4Fin

open IGBlueprint IGBlueprint.Lib
export IGBlueprint.Fusion (parentArm actualParentBanks)
export IGBlueprint (parentExitCode)
export IGBlueprint (radialTarget)
export IGBlueprint.Lib.N47_2Fin (Open35_3)
export IGBlueprint.Fusion (before)
export IGBlueprint (radialComparisons)
export IGBlueprint.Fusion (old rPlus rMinus)
export IGBlueprint.Fusion (oldBanks)
export IGBlueprint.Fusion (intrinsic rootedArm inclusion genuineSheets oldNativeSheets parentWitness)
export IGBlueprint.Fusion (matchTime foot)
export IGBlueprint.Lib.N65_2Fin (upp)
export IGBlueprint.Fusion (beforeFoot lap)
export IGBlueprint.Lib.N65_3Fin (tl oppBank joint Open64_5 Rooted)
export IGBlueprint.Fusion (ahead newPart)
export IGBlueprint.Fusion (originalField)
export IGBlueprint.Fusion (back retained joined changed)
export IGBlueprint.Fusion (oldWords glue originalSteps originalPassages)

/-! ### The statement -/

section Rep

/-- **65.4**. -/
def Statement : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ) (_hK : narrow K) (_hw : w.branching K) (_hu : u ∈ H),
    (∃ G : Set HField, (∀ᵐ g ∂w.field K, g ∈ G) ∧
      (∀ g ∈ G, actualParentBanks (fusedAt K w g u)) ∧
      ∀ (U : Window) (s : Side), pt (-u⁻¹) ∈ onSphere U →
        let V := win (H ∩ points U)
        ∀ g ∈ G, ∀ h ∈ G,
          restrictField V (centeredOut (dual K) g) =
            restrictField V (centeredOut (dual K) h) →
          parentExitCode K w u s U g = parentExitCode K w u s U h) ∧
    ∀ (U : Window) s, pt (-u⁻¹) ∈ onSphere U →
      Recovers (w.field K) (fun g => restrictField (win (H ∩ points U)) (centeredOut (dual K) g))
        (parentExitCode K w u s U)

end Rep

/-! ### Local descriptions of a bank -/

section Local

open IGBlueprint.Lib.N59_1Fin (Tip Cut Restart Near LandsAt LineAt AccAt Meet Ahead)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)
open IGBlueprint.Lib.N43_2Fin (Xr Lv)
open IGBlueprint.Lib.N28_4Fin (Germ)
open IGBlueprint.Lib.N28_2Fin (Co neg)

/-- Near the time `t` the curve `X` runs along a listed ray of the colour `s` in the outward field. -/
def Rides (K : ℝ) (w : Word) (z : ℕ → ℂ) (s : Side) (g : HField) (X : Curve) (t : ℝ) : Prop :=
  ∃ i, ∃ τ ∈ Lv (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g),
    Germ (fun x => value (X.run x)) (Xr (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g)) t τ

/-- The angle of the colour `s` with `m` whole turns, for a walk which goes on to the side `σ`. -/
def turnAngle (s σ : Side) (m : ℕ) : ℝ := s.θ + σ.sign * (2 * π * m)

/-- The charts at a landing which ends an excursion (`Track.land` of 59.1). -/
def Landed (k : ℝ) (g : HField) (r : ℝ) (σ : Side) (S A : Curve) (t y : ℝ) : Prop :=
  ∀ a ∈ Ico (0 : ℝ) t, (A.part a t).openTrace ⊆ half → ∃ f θ', Tip r σ (N59_1Fin.seen S A t) y f θ' ∧
    ∀ t₀ < t, ∃ u ∈ Ioo a t, t₀ < u ∧ ∃ h η Φ ϕ Z Y, Cut k g r σ S A a t u f θ' h η Φ ϕ Z Y

/-- **What is used about a walk `A` at a time `t` at which it is the real point `y`** (`Track` of 59.1 at one time). `S` is the slit with the
real end `r`, `φ` the angle, `b` the data and `g` the field with the angle. -/
structure Spot (C : Set Sample) (k φ : ℝ) (b : Steps) (g : HField) (r : ℝ) (S A : Curve) (σ : Side) (t y : ℝ) : Prop where
  simple : A.Simple
  sub : A.trace ⊆ closure half
  time : t ∈ Ioo (0 : ℝ) 1
  real : A.run t = realPt y
  off : realPt y ∉ S.trace
  side : 0 < σ.sign * (y - r)
  arr : LandsAt A t ∨ LineAt A r t y ∨ AccAt A t
  land : LandsAt A t → Landed k g r σ S A t y
  acc : AccAt A t → ∃ a < t, ∀ u ∈ Ioo a t, LandsAt A u → ∀ x : ℝ, A.run u = realPt x → 0 < σ.sign * (x - r) ∧ Landed k g r σ S A u x
  go : (Near b k φ σ y (fun v => v ≤ -2) ∧ ∃ y' : ℝ, 0 < σ.sign * (y' - y) ∧ ∀ x : ℝ, 0 < σ.sign * (x - y) →
      0 ≤ σ.sign * (y' - x) → ∃ q ∈ Ioc t 1, A.part t q = linePiece y x) ∨
    (Near b k φ σ y (fun v => -2 < v) ∧ ∃ q ∈ Ioc t 1,
      (LandsAt A t ∨ LineAt A r t y → Restart C k b g r S A σ t y q) ∧
      (AccAt A t → y ∉ b.changes ∧ ∃ a < t, ∀ u ∈ Ioo a t, LandsAt A u → ∀ x : ℝ, A.run u = realPt x → Restart C k b g r S A σ u x q))

/-- Near the time `t`, at which it is the real point `y`, the curve `X` is a piece of a walk. A walk with turns does not arrive along the line. -/
def RealAt (C : Set Sample) (K : ℝ) (b : Steps) (s : Side) (g : HField) (X : Curve) (t y : ℝ) : Prop :=
  ∃ (m : ℕ) (σ : Side) (r : ℝ) (S A : Curve) (t' : ℝ), Meet X A t t' ∧ Ahead X A t t' ∧
    Spot C (dual K) (turnAngle s σ m) b (shift (centeredOut (dual K) g) (turnAngle s σ m * chi (dual K))) r S A σ t' y ∧
    (m ≠ 0 → ¬ LineAt A r t' y)

/-- What is used about one bank. -/
structure ArmGood (C : Set Sample) (K : ℝ) (w : Word) (u : ℂ) (b : Steps) (z : ℕ → ℂ) (s : Side) (g : HField) (X : Curve) : Prop where
  start : X.start = pt (-u⁻¹)
  finish : X.finish = pole
  sub : X.trace ⊆ closure half
  stem : X.through (frontier half) = (outwardArrival K w u (s.θ + π) g).stem
  ride : ∀ t ∈ Ioo (0 : ℝ) 1, X.run t ∈ half → Rides K w z s g X t
  real : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ y : ℝ, X.run t = realPt y → RealAt C K b s g X t y

/-- What is used about the rays of the list: they are read from the field, they land, a common incoming arc goes on, and each of them is followed
by rays which start nearby. -/
structure RayGood (K : ℝ) (w : Word) (z : ℕ → ℂ) (g : HField) : Prop where
  good : ∀ i, ∀ s : Side, N64_3Fin.Good (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g)
  keep : ∀ i j, ∀ s : Side, ∀ τ ∈ Lv (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g),
    ∀ τ' ∈ Lv (dual K) s.θ (w.outerSteps K) (z j) (centeredOut (dual K) g),
      Xr (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g) τ = Xr (dual K) s.θ (w.outerSteps K) (z j) (centeredOut (dual K) g) τ' →
      Co (neg (Xr (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g)))
        (neg (Xr (dual K) s.θ (w.outerSteps K) (z j) (centeredOut (dual K) g))) (-τ) (-τ') →
      Co (Xr (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g)) (Xr (dual K) s.θ (w.outerSteps K) (z j) (centeredOut (dual K) g)) τ τ'
  short : ∀ i, ∀ s : Side, ∀ τ ∈ Lv (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g),
    ∀ O ∈ 𝓝 (Xr (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g) τ),
      ∃ j, z j ∈ O ∧ ∃ τ' ∈ Lv (dual K) s.θ (w.outerSteps K) (z j) (centeredOut (dual K) g),
        (∀ r ≤ τ', Xr (dual K) s.θ (w.outerSteps K) (z j) (centeredOut (dual K) g) r ∈ O) ∧
        Germ (Xr (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g)) (Xr (dual K) s.θ (w.outerSteps K) (z j) (centeredOut (dual K) g)) τ τ'

end Local

/-! ### The steps -/

section Steps

open IGBlueprint.Lib.N62_8Fin (Sample Carrier)

/-- The outward field in the part of the window `U` in the half-plane. -/
abbrev outIn (K : ℝ) (U : Window) (g : HField) : Fld (win (H ∩ points U)) := restrictField (win (H ∩ points U)) (centeredOut (dual K) g)

/-- **The two ends of the banks** (deterministic). -/
def EndStep : Prop := ∀ d : Fusion, d.u ∈ H → glue d → Rooted d → ∀ s, (parentArm d s).start = pt (-d.u⁻¹) ∧ (parentArm d s).finish = pole ∧
  (parentArm d s).trace ⊆ closure half

/-- **The bank before its first real point is the ordinary ray.** -/
def StemStep : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H → ∀ᵐ g ∂w.field K, ∀ s : Side,
  (parentArm (fusedAt K w g u) s).through (frontier half) = (outwardArrival K w u (s.θ + π) g).stem

/-- **At interior points the bank runs along rays.** -/
def RideStep : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H → ∀ z : ℕ → ℂ, denseList hWin z →
  ∀ᵐ g ∂w.field K, ∀ s : Side, ∀ t ∈ Ioo (0 : ℝ) 1, (parentArm (fusedAt K w g u) s).run t ∈ half →
    Rides K w z s g (parentArm (fusedAt K w g u) s) t

/-- **At real points the bank is a piece of a walk.** The data do not depend on the target. -/
def RealStep : Prop := ∀ (K : ℝ), narrow K → ∀ C : Set Sample, Carrier (dual K) C → ∀ w : Word, w.branching K → ∃ b : Steps, ∀ u ∈ H,
  ∀ᵐ g ∂w.field K, ∀ s : Side, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ y : ℝ, (parentArm (fusedAt K w g u) s).run t = realPt y →
    RealAt C K b s g (parentArm (fusedAt K w g u) s) t y

/-- **The rays of a dense list.** -/
def RayStep : Prop := ∀ (K : ℝ) (w : Word), narrow K → w.branching K → ∀ z : ℕ → ℂ, denseList hWin z → ∀ᵐ g ∂w.field K, RayGood K w z g

/-- **Two banks in fields which agree in a window** (deterministic). -/
def TwinStep : Prop := ∀ K : ℝ, narrow K → ∃ C : Set Sample, Carrier (dual K) C ∧ ∀ (w : Word) (u : ℂ) (b : Steps) (z : ℕ → ℂ) (s : Side)
  (g h : HField) (X Y : Curve), u ∈ H → denseList hWin z → -u⁻¹ ∈ range z → RayGood K w z g → RayGood K w z h →
    ArmGood C K w u b z s g X → ArmGood C K w u b z s h Y → ∀ U : Window, -u⁻¹ ∈ points U → outIn K U g = outIn K U h →
      X.through (onSphere U)ᶜ = Y.through (onSphere U)ᶜ

/-- **The banks are measurable.** -/
def MeasStep : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H → ∀ s : Side,
  AEMeasurable (fun g => parentArm (fusedAt K w g u) s) (w.field K)

end Steps

end IGBlueprint.Lib.N65_4Fin
