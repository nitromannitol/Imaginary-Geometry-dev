import IGBlueprint.Lib.N79_1StyPts
import IGBlueprint.Lib.N79_1FedSnfBas
import IGBlueprint.Lib.N79_1FedPtcTxt

/-!
# Second line of node 79.1: `LateDoorAt true` in seven pieces, the texts

The word of the second line has three marks. After the time `s` it is `cutW p (W s) (V 0 s) (V 1 s) (V 2 s)`, with `V 2 ≤ W ≤ V 0 ≤ V 1 ≤ V 2 + 2π`.

* The wall is an older piece of the path, lowered by `k` turns. So the flat side of the door is in the arc `(V 2 + 2πk, V 0 + 2πk)` and off `W + 2πk`: `OnPast k`. It is then off all marks.
  On the edge arcs the field has other values, so `N79_1FedPtd.OffMarks` is not enough here.
* `readAt true` is the disk field in the half disc plus `pathAngle p true * χ`. So in the door the field after the past is `readT`, which is `discRead` plus the same constant. With this constant
  the values are those of the first line, `Vals p.q p.ρ`.

Pieces: `DoorChartT`, `DoorMarksT`, `DoorTurnT`, `DoorLawT`, `DoorRunT κ`, `LateMeasT`, `WallCodeT`. The assembly is `N79_1PdvAsm.lateDoorAt_of_parts`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Pdv

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedPsd IGBlueprint.Lib.N79_1FedPtd IGBlueprint.Lib.N79_1FedPtc
open IGBlueprint.Lib.N79_1FedSnd IGBlueprint.Lib.N79_1FedSnf IGBlueprint.Lib.N79_1Sty
open IGBlueprint.AnnularCut (halfDisc pathAngle)
open IGBlueprint.Lib.N79_1Edge (rot injective_rot)
open IGBlueprint.Lib.N79_1FedCon (disc_le)
open IGBlueprint.Lib.N24_2Fin (pc pd pd_pc cod Rm Rm_eq Gp)
open IGBlueprint.Lib.N23_1 (radialCoverTip radialCoverInv)
open IGBlueprint.Lib.N23_1Fin (AllGen)

attribute [local instance] N22_1Fin.fldStd

/-- The word of the second line with the driver `w` and the marks `v₀`, `v₁`, `v₂`. -/
def cutW (p : PairParameters) (w v₀ v₁ v₂ : ℝ) : CircleWord := ⟨w, [(v₀, p.right, 0), (v₁, 2, 0), (v₂, p.left, 1)]⟩

/-- The winding constant of the word. -/
def stT (p : PairParameters) : ℝ := chi p.q + (2 + p.ρ) / (2 * Real.sqrt p.q)

/-- The flat side is on the past, lowered by `k` turns, and off the driver. -/
def OnPast (k : ℤ) (c ε w v₀ v₂ : ℝ) (f : ℂ → ℂ) : Prop :=
  ∀ t : ℝ, |t + c| < 2 * ε → (f t).re ∈ Ioo (v₂ + k * (2 * π)) (v₀ + k * (2 * π)) ∧ (f t).re ≠ w + k * (2 * π)

/-- The disk field, read in the half disc by `f`, plus the angle of the second line. -/
def readT (p : PairParameters) (c ε : ℝ) (f : ℂ → ℂ) (a : ℂ → ℝ) (φ : DiskField) : Fld (halfDisc c ε) :=
  shift (discRead p.q (stT p) c ε f a φ) (pathAngle p true * chi p.q)

/-! ### The deterministic pieces -/

/-- **Piece 1: the chart after the past.** `DoorChart` for any good driver. -/
def DoorChartT : Prop := ∀ (I : AnnularCut), I.marked → TipRead I → ∀ (x : ℝ) (r : Radial), AllGen r.W → ∀ (A : Curve) (τ : ℝ≥0) (Pt : ℝ≥0 → ℂ), Rp I x r A τ Pt →
  ∀ s ≤ τ, ∀ (c ε : ℝ), 2 * ε < min π I.modulus → ∀ (k : ℤ) (o ρ : ℝ), |o + c| + ρ < ε → ∀ d : Door, d.On (N79_1FedPsd.pastWall I x r s k o ρ) o ρ → Free I x r s d →
    (∃ ζ ∈ points (halfDisc d.c (2 * (d.ε : ℝ))), stubMap I (-Complex.I * d.Θ ζ) ∈ r.inv s '' points dWin) → ∃ f a, After I r s d f a

/-- **Piece 2: the flat side is on the past, and off the driver.** The number of turns is that of the wall. -/
def DoorMarksT : Prop := ∀ (p : PairParameters) (I : AnnularCut), p.good → I.marked → I.separated → TipRead I → ∀ x ∈ Ioo 0 I.modulus,
  ∀ L : CircleWord → Measure DiskPair, IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L → ∀ᵐ y ∂L (foreWord p I), ∀ (s : ℚ≥0) (A : Curve) (τ : ℝ≥0) (Pt : ℝ≥0 → ℂ),
    Rp I x y.1 A τ Pt → (s : ℝ≥0) ≤ τ → ∀ (k : ℤ) (o ρ : ℝ) (d : Door) (f : ℂ → ℂ) (a : ℂ → ℝ), d.On (N79_1FedPsd.pastWall I x y.1 s k o ρ) o ρ → After I y.1 s d f a →
      OnPast k d.c d.ε (y.1.W s) (y.1.V 0 s) (y.1.V 2 s) f

/-- **Piece 3: the field in the door**, up to whole turns. -/
def DoorTurnT : Prop := ∀ (p : PairParameters) (I : AnnularCut), p.good → I.marked → I.separated → TipRead I →
  ∀ r : Radial, AllGen r.W → ∀ (s : ℝ≥0) (c ε : ℚ), 2 * (ε : ℝ) < min π I.modulus → ∀ (K : Set ℂ) (o ρ : ℝ), |o + c| + ρ < ε → ∀ (d : Door) (f : ℂ → ℂ) (a : ℂ → ℝ),
    d.On K o ρ → After I r s d f a → ∃ n : ℤ, ∀ φ : DiskField, shift (d.read (chi p.q) (readAt true p I c ε φ)) (n * (2 * π * chi p.q)) =
      readT p d.c d.ε f a (r.rechart (stT p) (chi p.q) 0 s φ)

/-! ### The laws -/

/-- **Piece 4: the law of the field in the whole door.** -/
def DoorLawT : Prop := ∀ p : PairParameters, p.good → ∀ L : CircleWord → Measure DiskPair, DiskKernels p.q 0 (refC p) L →
  ∀ w v₀ v₁ v₂ : ℝ, (cutW p w v₀ v₁ v₂).legal → ∀ (k : ℤ) (c ε : ℝ) (f : ℂ → ℂ) (a : ℂ → ℝ), Into c ε f a → OnPast k c ε w v₀ v₂ f →
    ∃ val ∈ Vals p.q p.ρ, Below (L (cutW p w v₀ v₁ v₂)) val c ε fun x => readT p c ε f a x.2

/-- **Piece 5: shortly after the start the path runs at each contact with the flat side along a line**, whose root is between the tip and the contact. -/
def DoorRunT (κ : ℝ) : Prop := ∀ p : PairParameters, p.good → ∀ L : CircleWord → Measure DiskPair, DiskKernels p.q 0 (refC p) L →
  ∀ w v₀ v₁ v₂ : ℝ, (cutW p w v₀ v₁ v₂).legal → ∀ (k : ℤ) (c ε : ℚ) (f : ℂ → ℂ) (a : ℂ → ℝ), Into c ε f a → OnPast k c ε w v₀ v₂ f →
    ∀ val : ℝ, Below (L (cutW p w v₀ v₁ v₂)) val c ε (fun x => readT p c ε f a x.2) →
      ∀ b : ℚ≥0, (2 * b : ℝ) ≤ κ^2 → ∀ᵐ x ∂L (cutW p w v₀ v₁ v₂), Short κ 0 b x.1 → ∀ u₀ : ℝ≥0, 0 < u₀ → u₀ ≤ (b : ℝ≥0) → ∀ ξ : ℝ, |ξ + c| < ε →
        radialCoverTip x.1.W u₀ = f ξ → RunsAtS p.q val c ε f (readT p c ε f a x.2) (radialCoverTip x.1.W) u₀ w ξ

/-! ### Measurability -/

/-- `LatePlusS` for the second line. -/
def LatePlusT (p : PairParameters) (I : AnnularCut) (x : ℝ) (V : (c ε : ℚ) → Fld (halfDisc c ε) → ℝ) (c ε : ℚ) (κ : ℝ) (s b : ℚ≥0) (k : ℤ) (o ρ : ℝ) (d : Door)
    (z : Cod) : Prop :=
  d.On (N79_1FedPsd.pastWall I x (pd z).1 s k o ρ) o ρ → Free I x (pd z).1 s d → Short κ s b (pd z).1 → ∀ A : Curve, RefLineAt I x (pd z).1 true A → ∀ t ∈ Ioo (0:ℝ) 1,
    A.run t ∉ Past I x (pd z).1 s → A.run t ∈ Past I x (pd z).1 ((s : ℝ≥0) + (b : ℝ≥0)) → d.At rot A t →
      let g := d.read (chi p.q) (readAt true p I c ε (pd z).2)
      V d.c d.ε g ∈ TurnVals p.q p.ρ ∧ ∀ y : ℚ, d.Fine p.q (V d.c d.ε g) y → d.Side rot A t k y →
        (∃ u, 0 ≤ u ∧ u < t ∧ ∀ v ∈ Icc u t, A.run v ∈ rot '' d.trail p.q (V d.c d.ε g) y g) →
          ∃ w, t < w ∧ w < 1 ∧ ∀ v ∈ Icc t w, A.run v ∈ rot '' d.trail p.q (V d.c d.ε g) y g

/-- **Piece 6: `LatePlusT` is an event for each single door.** -/
def LateMeasT : Prop := ∀ (p : PairParameters) (I : AnnularCut), p.good → I.marked → I.separated → TipRead I → ∀ x ∈ Ioo 0 I.modulus,
  ∀ L : CircleWord → Measure DiskPair, IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L → ∀ V, Reader V → ∀ c ε : ℚ, 0 < ε →
    2 * (ε : ℝ) < min π I.modulus → (ε : ℝ) < mid I x → ∀ (κ : ℝ) (s b : ℚ≥0) (k : ℤ) (o ρ : ℚ), 0 < ρ → |(o : ℝ) + c| + ρ < ε →
      ∃ S : Door → Set Cod, (∀ (d : Door) (μ : Measure Cod) [IsFiniteMeasure μ], NullMeasurableSet (S d) μ) ∧
        ∀ᵐ z ∂(L (foreWord p I)).map pc, ∀ d : Door, z ∈ S d ↔ LatePlusT p I x V c ε κ s b k o ρ d z

/-- **Piece 7: the wall is read from the past.** -/
def WallCodeT : Prop := ∀ (p : PairParameters) (I : AnnularCut), p.good → I.marked → I.separated → TipRead I → ∀ x ∈ Ioo 0 I.modulus,
  ∀ L : CircleWord → Measure DiskPair, IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L → ∀ (s : ℚ≥0) (k : ℤ) (o ρ : ℝ),
    ∃ g : N21_1Pair.RadialCode → ℕ → ℝ, Measurable g ∧ ∀ᵐ y ∂L (foreWord p I), code (N79_1FedPsd.pastWall I x y.1 s k o ρ) = g (cod (s : ℝ≥0) y.1)

/-! ### The word -/

variable {p : PairParameters} {w v₀ v₁ v₂ : ℝ}

theorem right_left (p : PairParameters) : p.right + 2 + p.left = p.ρ := by unfold PairParameters.ρ; ring

theorem cutW_strength (p : PairParameters) (w v₀ v₁ v₂ : ℝ) : (cutW p w v₀ v₁ v₂).strength p.q = stT p := by
  have h : (cutW p w v₀ v₁ v₂).total = p.right + 2 + p.left := (Fin.sum_univ_three (fun i : Fin 3 => (cutW p w v₀ v₁ v₂).ρ i)).trans rfl
  unfold CircleWord.strength stT
  rw [h, right_left p]

/-- The order of the marks. -/
theorem cutW_order (h : (cutW p w v₀ v₁ v₂).ordered) : v₂ ≤ w ∧ w ≤ v₀ ∧ v₀ ≤ v₁ ∧ v₁ ≤ v₂ + 2 * π := by
  have g0 : (cutW p w v₀ v₁ v₂).gap (0 : Fin 3) = v₀ - w := by
    change v₀ + 2 * π * (((0 : ℤ)) : ℝ) - w = _; push_cast; ring
  have g1 : (cutW p w v₀ v₁ v₂).gap (1 : Fin 3) = v₁ - w := by
    change v₁ + 2 * π * (((0 : ℤ)) : ℝ) - w = _; push_cast; ring
  have g2 : (cutW p w v₀ v₁ v₂).gap (2 : Fin 3) = v₂ + 2 * π - w := by
    change v₂ + 2 * π * (((1 : ℤ)) : ℝ) - w = _; push_cast; ring
  have a := h.1 (show (0 : Fin 3) ≤ (1 : Fin 3) by decide)
  have b := h.1 (show (1 : Fin 3) ≤ (2 : Fin 3) by decide)
  have c := (h.2 (0 : Fin 3)).1
  have e := (h.2 (2 : Fin 3)).2
  rw [g0, g1] at a; rw [g1, g2] at b; rw [g0] at c; rw [g2] at e
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end IGBlueprint.Lib.N79_1Pdv
