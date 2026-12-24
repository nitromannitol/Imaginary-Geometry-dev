import IGBlueprint.Lib.N79_1FedPtdPts
import IGBlueprint.Lib.N79_1FedTafEvt
import IGBlueprint.Lib.N79_1FedChaRef

/-!
# `LateDoor` of node 79.1: the parts

The past up to the time `s` is fixed. A door `d` at the wall is read in the cover of the domain after the time `s`: the point `Θ ζ` is the image of `f ζ`, where `f` is
conformal in the whole disc of radius `2ε` and real on the real line (`After`).

* `DoorChart` (complex analysis): there is such an `f`. `DoorMarks` (the path alone): the flat side meets no mark. `DoorTurn` (algebra): the field in the door is the
  field after the time `s`, read by `f`, up to whole turns `n`. The branch of the argument of a door is arbitrary; this is the reason for `n`.
* `DoorLaw` (Gaussian fields): the field read by `f` is absolutely continuous to the field with one constant. `DoorRun` (`ContactStep`): after a contact the path runs in the door along a line.
* `StayRule` (chordal): a line of angle 0 which runs along a line of angle `2πn` up to the edge goes on along it. For `n ≠ 0` the two lines have no common arc.
* `LateMeas`, `WallCode` (measurability).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1FedPtd

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedPsd
open IGBlueprint.AnnularCut (halfDisc)
open IGBlueprint.Lib.N79_1Edge (rot)
open IGBlueprint.Lib.N79_1Fed.Taf (vals)
open IGBlueprint.Lib.N24_2Fin (pc pd cod)
open IGBlueprint.Lib.N23_1 (radialCoverTip radialCoverInv)

attribute [local instance] N22_1Fin.fldStd

/-! ### Charts of a half disc into the cover -/

/-- `f` is a chart of the disc of radius `2ε` about `-c`, real on the real line, one to one modulo `2π` in the half disc; `a` is the argument of `f'` with the value 0 on the real line. -/
structure Into (c ε : ℝ) (f : ℂ → ℂ) (a : ℂ → ℝ) : Prop where
  good : N79_1Fed.Cha.Good f (-c) (2 * ε)
  one : InjOn (fun ζ => Complex.exp (Complex.I * f ζ)) (points (halfDisc c (2 * ε)))
  cont : ContinuousOn a (ball ((-c : ℝ) : ℂ) (2 * ε))
  arg : ∀ z ∈ ball ((-c : ℝ) : ℂ) (2 * ε), ArgOf (a z) (deriv f z)
  zero : ∀ t : ℝ, |t - -c| < 2 * ε → a t = 0

/-- The disk field, read in the half disc by `f`, with the turning of `f`. -/
def discRead (q st c ε : ℝ) (f : ℂ → ℂ) (a : ℂ → ℝ) : DiskField → Fld (halfDisc c ε) :=
  pullAdd (halfDisc c ε) (fun ζ => Complex.exp (Complex.I * f ζ)) (fun ζ => st * (f ζ).re - chi q * ((f ζ).re + π / 2 + a ζ))

/-- The flat side is off the turns of the driver `w` and of the force point `v`. -/
def OffMarks (c ε w v : ℝ) (f : ℂ → ℂ) : Prop :=
  ∀ t : ℝ, |t + c| < 2 * ε → ∀ j : ℤ, f t ≠ ((w + j * (2 * π) : ℝ) : ℂ) ∧ f t ≠ ((v + j * (2 * π) : ℝ) : ℂ)

/-- `f` reads the door `d` in the cover of the domain after the time `s`. -/
structure After (I : AnnularCut) (r : Radial) (s : ℝ≥0) (d : Door) (f : ℂ → ℂ) (a : ℂ → ℝ) : Prop where
  into : Into d.c d.ε f a
  eq : ∀ ζ ∈ points (halfDisc d.c (2 * (d.ε : ℝ))), -Complex.I * d.Θ ζ ∈ I.openStrip ∧ stubMap I (-Complex.I * d.Θ ζ) = r.inv s (Complex.exp (Complex.I * f ζ)) ∧
    refArg I (-Complex.I * d.Θ ζ) = (radialCoverInv r.W s (f ζ)).re

/-- The constants of the field on the edge, in the coordinate of the cover. -/
def Vals (q ρ : ℝ) : Set ℝ := {v | ∃ (i : Fin 4) (j : ℤ), v = vals q ρ i + j * (lam q * (2 + ρ))}

/-- The same constants, up to whole turns. -/
def TurnVals (q ρ : ℝ) : Set ℝ := {v | ∃ v' ∈ Vals q ρ, ∃ n : ℤ, v = v' - n * (2 * π * chi q)}

/-- Almost sure properties of the field with the constant `v` hold for the field `G`. -/
def Below {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (v c ε : ℝ) (G : Ω → Fld (halfDisc c ε)) : Prop :=
  ∀ Q : Fld (halfDisc c ε) → Prop, (∀ᵐ h ∂(N79_1FedPsd.flat v).law, Q (restrictField (halfDisc c ε) h)) → ∀ᵐ ω ∂P, Q (G ω)

/-! ### The deterministic parts -/

/-- **Part (complex analysis): the chart after the past.** One point of the door is in the domain after the time `s`; then the whole open door is. -/
def DoorChart : Prop := ∀ (p : PairParameters) (I : AnnularCut), p.good → I.marked → I.separated → TipRead I → ∀ x ∈ Ioo 0 I.modulus,
  ∀ r : Radial, Rn p I r → ∀ (A : Curve) (τ : ℝ≥0) (Pt : ℝ≥0 → ℂ), Rp I x r A τ Pt → ∀ s ≤ τ, ∀ (c ε : ℝ), 2 * ε < min π I.modulus → ε < mid I x →
    ∀ (k : ℤ) (o ρ : ℝ), |o + c| + ρ < ε → ∀ d : Door, d.On (N79_1FedPsd.pastWall I x r s k o ρ) o ρ → Free I x r s d →
      (∃ ζ ∈ points (halfDisc d.c (2 * (d.ε : ℝ))), stubMap I (-Complex.I * d.Θ ζ) ∈ r.inv s '' points dWin) → ∃ f a, After I r s d f a

/-- **Part (the path alone): no mark on the flat side.** Next to a mark on one side there are only points of the edge or of another turn. -/
def DoorMarks : Prop := ∀ (p : PairParameters) (I : AnnularCut), p.good → I.marked → I.separated → TipRead I → ∀ x ∈ Ioo 0 I.modulus,
  ∀ L : CircleWord → Measure DiskPair, IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L → ∀ᵐ y ∂L (refWord p I), ∀ (s : ℚ≥0) (A : Curve) (τ : ℝ≥0) (Pt : ℝ≥0 → ℂ),
    Rp I x y.1 A τ Pt → (s : ℝ≥0) ≤ τ → ∀ (k : ℤ) (o ρ : ℝ) (d : Door) (f : ℂ → ℂ) (a : ℂ → ℝ), d.On (N79_1FedPsd.pastWall I x y.1 s k o ρ) o ρ → After I y.1 s d f a →
      OffMarks d.c d.ε (y.1.W s) (y.1.V 0 s) f

/-- **Part (algebra): the field in the door**, up to whole turns. -/
def DoorTurn : Prop := ∀ (p : PairParameters) (I : AnnularCut), p.good → I.marked → I.separated → TipRead I →
  ∀ r : Radial, Rn p I r → ∀ (s : ℝ≥0) (c ε : ℝ), 2 * ε < min π I.modulus → ∀ (K : Set ℂ) (o ρ : ℝ), |o + c| + ρ < ε → ∀ (d : Door) (f : ℂ → ℂ) (a : ℂ → ℝ),
    d.On K o ρ → After I r s d f a → ∃ n : ℤ, ∀ φ : DiskField, shift (d.read (chi p.q) (readHalf p I c ε φ)) (n * (2 * π * chi p.q)) =
      discRead p.q ((refWord p I).strength p.q) d.c d.ε f a (r.rechart ((refWord p I).strength p.q) (chi p.q) 0 s φ)

/-! ### The laws -/

/-- **Part (Gaussian fields): the law of the disk field in the whole door.** -/
def DoorLaw : Prop := ∀ p : PairParameters, p.good → ∀ L : CircleWord → Measure DiskPair, DiskKernels p.q 0 (refC p) L →
  ∀ w v : ℝ, (CircleWord.reciprocal w v p.ρ).legal → v + 2 * π - w ∈ Icc 0 (2 * π) → ∀ (c ε : ℝ) (f : ℂ → ℂ) (a : ℂ → ℝ), Into c ε f a → OffMarks c ε w v f →
    ∃ val ∈ Vals p.q p.ρ, Below (L (CircleWord.reciprocal w v p.ρ)) val c ε
      fun x => discRead p.q ((CircleWord.reciprocal w v p.ρ).strength p.q) c ε f a x.2

/-- The path with the tips `T` runs in the door, near the time `v₀`, along a line of the field `G` with the constant `val`. -/
def RunsAt (q val : ℝ) (c ε : ℚ) (f : ℂ → ℂ) (G : Fld (halfDisc c ε)) (T : ℝ≥0 → ℂ) (v₀ : ℝ≥0) : Prop :=
  ∃ c' ε' y : ℚ, 0 < ε' ∧ |(c' : ℝ) - c| + ε' ≤ ε ∧ |(y : ℝ) - c'| < ε' ∧ ((N79_1FedPsd.flat val).word q (-(y : ℝ)) 0).ready ∧ ∃ (t₁ t₂ : ℝ) (D : ℝ → ℂ), 0 ≤ t₁ ∧ t₁ < v₀ ∧
    v₀ < t₂ ∧ ContinuousOn D (Icc t₁ t₂) ∧ (∀ u ∈ Icc t₁ t₂, 0 ≤ (D u).im ∧ ‖D u + (c' : ℝ)‖ < ε' ∧ T u.toNNReal = f (D u)) ∧
      (Curve.ofFun fun u => pt (D (t₁ + (t₂ - t₁) * u))).subarc (flatLine q val c' ε' y (restrictField (halfDisc c' ε') G))

/-- **Part (the path at the edge): shortly after the start the path runs at each contact with the flat side along a line.** From `ContactStep` in the cap at the tip. -/
def DoorRun (κ : ℝ) : Prop := ∀ p : PairParameters, p.good → ∀ L : CircleWord → Measure DiskPair, DiskKernels p.q 0 (refC p) L →
  ∀ w v : ℝ, (CircleWord.reciprocal w v p.ρ).legal → v + 2 * π - w ∈ Icc 0 (2 * π) → ∀ (c ε : ℚ) (f : ℂ → ℂ) (a : ℂ → ℝ), Into c ε f a → OffMarks c ε w v f →
    ∀ val : ℝ, Below (L (CircleWord.reciprocal w v p.ρ)) val c ε (fun x => discRead p.q ((CircleWord.reciprocal w v p.ρ).strength p.q) c ε f a x.2) →
      ∀ b : ℚ≥0, (2 * b : ℝ) ≤ κ^2 → ∀ᵐ x ∂L (CircleWord.reciprocal w v p.ρ), Short κ 0 b x.1 → ∀ v₀ : ℝ≥0, 0 < v₀ → v₀ ≤ (b : ℝ≥0) → ∀ ξ : ℝ, |ξ + c| < ε →
        radialCoverTip x.1.W v₀ = f ξ →
          RunsAt p.q val c ε f (discRead p.q ((CircleWord.reciprocal w v p.ρ).strength p.q) c ε f a x.2) (radialCoverTip x.1.W) v₀

/-- **Part (chordal): two lines of one field with a constant.** `L'` has the angle 0 and `L` the angle of `n` turns. If `L'` runs along `L` up to a time, it goes on along `L`. -/
def StayRule : Prop := ∀ q : ℝ, flowing q → ∀ (v : ℝ) (n : ℤ) (c ε y c' ε' y' : ℚ), 0 < ε → 0 < ε' → |(c' : ℝ) - c| + ε' ≤ ε → |(y : ℝ) - c| < ε → |(y' : ℝ) - c'| < ε' →
  ((N79_1FedPsd.flat (v - n * (2 * π * chi q))).word q (-(y : ℝ)) 0).ready → ((N79_1FedPsd.flat v).word q (-(y' : ℝ)) 0).ready →
    ∀ᵐ h ∂(N79_1FedPsd.flat v).law,
      let g := restrictField (halfDisc c ε) h
      let L := flatLine q (v - n * (2 * π * chi q)) c ε y (shift g (-(n * (2 * π * chi q))))
      let L' := flatLine q v c' ε' y' (restrictField (halfDisc c' ε') g)
      ∀ σ₁ σ₂ : ℝ, 0 ≤ σ₁ → σ₁ < σ₂ → σ₂ < 1 → (∀ σ ∈ Icc σ₁ σ₂, L'.run σ ∈ L.trace) → ∃ σ₃, σ₂ < σ₃ ∧ σ₃ ≤ 1 ∧ ∀ σ ∈ Icc σ₂ σ₃, L'.run σ ∈ L.trace

/-! ### Measurability -/

/-- `LateGood`, and the constant is one of countably many. -/
def LatePlus (p : PairParameters) (I : AnnularCut) (x : ℝ) (V : (c ε : ℚ) → Fld (halfDisc c ε) → ℝ) (c ε : ℚ) (κ : ℝ) (s b : ℚ≥0) (k : ℤ) (o ρ : ℝ) (d : Door)
    (z : Cod) : Prop :=
  d.On (N79_1FedPsd.pastWall I x (pd z).1 s k o ρ) o ρ → Free I x (pd z).1 s d → Short κ s b (pd z).1 → ∀ A : Curve, RefLine I x (pd z).1 A → ∀ t ∈ Ioo (0:ℝ) 1,
    A.run t ∉ Past I x (pd z).1 s → A.run t ∈ Past I x (pd z).1 ((s : ℝ≥0) + (b : ℝ≥0)) → d.At rot A t →
      let g := d.read (chi p.q) (readHalf p I c ε (pd z).2)
      V d.c d.ε g ∈ TurnVals p.q p.ρ ∧ ∀ y : ℚ, d.Fine p.q (V d.c d.ε g) y →
        (∃ u, 0 ≤ u ∧ u < t ∧ ∀ v ∈ Icc u t, A.run v ∈ rot '' d.trail p.q (V d.c d.ε g) y g) →
          ∃ w, t < w ∧ w < 1 ∧ ∀ v ∈ Icc t w, A.run v ∈ rot '' d.trail p.q (V d.c d.ε g) y g

/-- **Part (measurability): `LatePlus` is an event for each single door.** -/
def LateMeas : Prop := ∀ (p : PairParameters) (I : AnnularCut), p.good → I.marked → I.separated → TipRead I → ∀ x ∈ Ioo 0 I.modulus,
  ∀ L : CircleWord → Measure DiskPair, IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L → ∀ V, Reader V → ∀ c ε : ℚ, 0 < ε →
    2 * (ε : ℝ) < min π I.modulus → (ε : ℝ) < mid I x → ∀ (κ : ℝ) (s b : ℚ≥0) (k : ℤ) (o ρ : ℚ), 0 < ρ → |(o : ℝ) + c| + ρ < ε →
      ∃ S : Door → Set Cod, (∀ (d : Door) (μ : Measure Cod) [IsFiniteMeasure μ], NullMeasurableSet (S d) μ) ∧
        ∀ᵐ z ∂(L (refWord p I)).map pc, ∀ d : Door, z ∈ S d ↔ LatePlus p I x V c ε κ s b k o ρ d z

/-- **Part (measurability): the wall is read from the past.** -/
def WallCode : Prop := ∀ (p : PairParameters) (I : AnnularCut), p.good → I.marked → I.separated → TipRead I → ∀ x ∈ Ioo 0 I.modulus,
  ∀ L : CircleWord → Measure DiskPair, IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L → ∀ (s : ℚ≥0) (k : ℤ) (o ρ : ℝ),
    ∃ g : N21_1Pair.RadialCode → ℕ → ℝ, Measurable g ∧ ∀ᵐ y ∂L (refWord p I), code (N79_1FedPsd.pastWall I x y.1 s k o ρ) = g (cod (s : ℝ≥0) y.1)

end IGBlueprint.Lib.N79_1FedPtd
