import IGBlueprint.S50ProperData
import IGBlueprint.Lib.N57_2FinDefs
import IGBlueprint.Lib.N62_7FinCov
import IGBlueprint.Lib.N23_1FinFlow

/-!
# Node 49.5: the statement, and the steps

`Statement` is the text of 49.5. The only input is 35.3. `mv u v` compares the covers at the targets `u` and `v`: `coverOut v ∘ mv u v = coverOut u`. The steps.
* `PathStep`: the radial paths to `u` and to the labels, their agreement up to the split, and `u` is missed.
* `CutStep`: the lifts of the paths to the late labels have cuts in a common window near the end.
* `GeoStep` (deterministic): the lifts of the arms are a band of the lift, and near each disk it is the band of the late labels (`Link`).
* `UniqStep` (deterministic): a band of the lift is unique.
* `LimStep`: a limit of random curves is measurable.
* `ProdStep`: the conditional product goes to the limit.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_5Fin

open IGBlueprint IGBlueprint.Lib
export IGBlueprint (readsArms markedMerge sameReturnTails)
export IGBlueprint (radialTarget interiorTarget interiorGraph)
export IGBlueprint (targetBranch)
export IGBlueprint.Lib.N36_2Fin (Open35_3)
export IGBlueprint.Lib.N56_9Fin (radialPath fullLift properShape geometricBanks liftedGeometry)
export IGBlueprint.RoundCell (tracesGap)
export IGBlueprint (coverGraphs properProduct earlyBanks)
export IGBlueprint.Lib.N47_2Fin (Whole)
export IGBlueprint (jointGraph)
open IGBlueprint.Lib.N62_7Fin (up)
open IGBlueprint.Lib.N59_2Fin (ex wc)

/-! ### The statement -/

section Rep

/-- **49.5**. -/
def Statement : Prop := ∀ (K : ℝ) (w : Word) (z : SeedList) (u : ℂ)
    (_hK : narrow K) (_hw : w = .bare ∨ w = criticalPair K)
    (_hz : inHalf z) (_hu : u ∈ H)
    (A : HField → BankPair) (_hBanks : ∀ i, earlyBanks K w (z i))
    (_hTail : (u ∈ range z ∧ readsArms K w u A) ∨ sameReturnTails K w z u A),
    earlyBanks K w u ∧ readsArms K w u A

end Rep

/-! ### One field -/

section One

/-- What `earlyBanks` says for one field. -/
structure Lab (K : ℝ) (w : Word) (v : ℂ) (g : HField) : Prop where
  shape : properShape K w v g (geometricBanks K w v g)
  ord : (geometricBanks K w v g).ordered (fullLift K w v g)
  back : ∀ C ∈ (geometricBanks K w v g).disks, ∀ s, BackwardsOn (fullLift K w v g) ((geometricBanks K w v g).across C s)
  stem : ∀ s : Side, ((geometricBanks K w v g s).map (coverOut v)).through (frontier half) = (outwardArrival K w v (s.θ + π) g).stem

/-- The radial paths to `u` and to the labels `v n`. -/
structure Paths (K : ℝ) (w : Word) (u : ℂ) (v : ℕ → ℂ) (g : HField) : Prop where
  whole : Whole (radialTarget K w u g)
  gen : N23_1Fin.AllGen (radialTarget K w u g).W
  start : (radialTarget K w u g).W 0 = 2 * u.arg
  wholes : ∀ n, Whole (radialTarget K w (v n) g)
  gens : ∀ n, N23_1Fin.AllGen (radialTarget K w (v n) g).W
  starts : ∀ n, (radialTarget K w (v n) g).W 0 = 2 * (v n).arg
  split : ∀ n, agreeToSplit half (pt u) (pt (v n)) (interiorTarget K w u g) (interiorTarget K w (v n) g)
  miss : ∀ n, pt u ∉ (interiorTarget K w (v n) g).trace

/-- The logarithmic coordinate of a point of the cover. -/
def lg (x : Sph) : ℂ := Complex.I * wc x

/-- The quotient of the Möbius coordinates at `v` and at `u`, as a function of the coordinate `E` at `u`. -/
def rat (u v E : ℂ) : ℂ :=
  ((-v⁻¹ - star (-u⁻¹)) + (-u⁻¹ - -v⁻¹) / E) / ((-u⁻¹ - star (-v⁻¹)) - (star (-u⁻¹) - star (-v⁻¹)) * E)

/-- **The comparison of two covers**, from the target `u` to the target `v`. -/
def mv (u v : ℂ) (x : Sph) : Sph := if x = pt 0 then pt 0 else up (lg x + Complex.log (rat u v (ex x)))

/-- The distance from the target, in the coordinate of the disc. -/
def siz (x : Sph) : ℝ := if x = pt 0 then 0 else ‖ex x‖

/-- **A cut in a window**: at the time `t` the curve is at a point of size at least `δ`, then it stays in the part of size at most `η`, and
the part before `t` and the part behind it are disjoint. -/
def Win (δ η : ℝ) (X : Curve) : Prop := ∃ t ∈ Ioo (0 : ℝ) 1, Disjoint (X.run '' Ico 0 t) (X.run '' Ioc t 1) ∧
  (∀ s ∈ Icc t 1, siz (X.run s) ≤ η) ∧ δ ≤ siz (X.run t)

/-- The part of the cover which projects off a ball of size `η` about the target. -/
def Reg (η : ℝ) : Region := {x ∈ closure half | x ≠ pt 0 ∧ η ≤ ‖ex x‖}

/-- The two targets are so close that `mv u v` is a small change on `Reg η`. -/
def Near (u v : ℂ) (η : ℝ) : Prop := 0 < η ∧ η ≤ 1 ∧ ‖(-u⁻¹) - (-v⁻¹)‖ ≤ η * (-u⁻¹).im / 8

/-- The argument of a divided difference. -/
def ddArg (F : SphereMap) (x y : Sph) : ℝ := ((value (F y) - value (F x)) / (value y - value x)).arg

/-- `C` is a disk of the band `Z` of `X` which `mv u v` carries to a disk of the band `Z'` of `X'`, with the arcs, the chord and the lifted secants. -/
structure Link (u v : ℂ) (Z : BankPair) (X : Curve) (Z' : BankPair) (X' : Curve) (C : Chamber) : Prop where
  far : ∃ η : ℝ, Near u v η ∧ closure C.U ⊆ Reg η
  disk : C.image (mv u v) ∈ Z'.disks
  arcs : ∀ s, (Z.across C s).map (mv u v) = Z'.across (C.image (mv u v)) s
  chord : (C.piece X).map (mv u v) = (C.image (mv u v)).piece X'
  secs : ∀ s a', startingSecants (Z' s) a' → ∃ a, startingSecants (Z s) a ∧
    ∀ t ∈ Ico (0 : ℝ) 1, ∀ r ∈ Ioo t 1, (Z s).run t ∈ (Z.across C s).openTrace → (Z s).run r ∈ (Z.across C s).openTrace →
      ∃ t' ∈ Ico (0 : ℝ) 1, ∃ r' ∈ Ioo t' 1, (Z' s).run t' = mv u v ((Z s).run t) ∧ (Z' s).run r' = mv u v ((Z s).run r) ∧
        a' t' r' = a t r + ddArg (mv u v) ((Z s).run t) ((Z s).run r)

end One

/-! ### The steps -/

section Steps

/-- **The radial paths.** -/
def PathStep : Prop := Open35_3 → ∀ K w, narrow K → w.branching K → ∀ u ∈ H, ∀ v : ℕ → ℂ, (∀ n, v n ∈ H ∧ v n ≠ u) →
  ∀ᵐ g ∂w.field K, Paths K w u v g

/-- **Cuts near the target**, for infinitely many labels in one window. The law of the branch behind the full fusion does not depend on
the target, and the labels near `u` have the full fusion of `u`. -/
def CutStep : Prop := Open35_3 → ∀ K w, narrow K → w.branching K → ∀ z : ℕ → ℂ, inHalf z → (∀ i, earlyBanks K w (z i)) →
  ∀ u ∈ H, ∀ v : ℕ → ℂ, (∀ n, v n ∈ H ∧ v n ≠ u) → Tendsto v atTop (𝓝 u) →
    ∀ᵐ g ∂w.field K, ∀ η > 0, ∃ δ > 0, ∃ᶠ n in atTop, Win δ η (fullLift K w (v n) g)

/-- **The limit band** (deterministic). -/
def GeoStep : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ) (v : ℕ → ℂ) (g : HField) (A : BankPair), u ∈ H → (∀ n, v n ∈ H ∧ v n ≠ u) →
  Tendsto v atTop (𝓝 u) → (∀ n, Lab K w (v n) g) → Paths K w u v g →
  (∀ η > 0, ∃ δ > 0, ∃ᶠ n in atTop, Win δ η (fullLift K w (v n) g)) →
  (∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ s, markedMerge K w u (v n) g (A s) s (pt '' Metric.ball u (ε n))) →
  ∃ Z : BankPair, (∀ s, (Z s).map (coverOut u) = A s) ∧ properShape K w u g Z ∧ Z.ordered (fullLift K w u g) ∧
    (∀ C ∈ Z.disks, ∀ s, BackwardsOn (fullLift K w u g) (Z.across C s)) ∧
    (∀ s, Tendsto (fun n => (geometricBanks K w (v n) g s).fd (Z s)) atTop (𝓝 0)) ∧
    Tendsto (fun n => (fullLift K w (v n) g).fd (fullLift K w u g)) atTop (𝓝 0) ∧
    ∀ C ∈ Z.disks, ∀ᶠ n in atTop, Link u (v n) Z (fullLift K w u g) (geometricBanks K w (v n) g) (fullLift K w (v n) g) C

/-- **A band is unique** (deterministic). -/
def UniqStep : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ) (g : HField) (Z Z' : BankPair), properShape K w u g Z → properShape K w u g Z' → Z = Z'

/-- **Limits are measurable.** -/
def LimStep : Prop := ∀ (P : Measure HField) (c : ℕ → HField → Curve) (a : HField → Curve), (∀ n, AEMeasurable (c n) P) →
  (∀ᵐ g ∂P, Tendsto (fun n => (c n g).fd (a g)) atTop (𝓝 0)) → AEMeasurable a P

/-- **The conditional product in the limit.** -/
def ProdStep : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ) (v : ℕ → ℂ), narrow K → w.branching K → u ∈ H → (∀ n, v n ∈ H ∧ v n ≠ u) →
  Tendsto v atTop (𝓝 u) → (∀ n, liftedGeometry K w (v n) ∧ properProduct K w (v n)) →
  AEMeasurable (geometricBanks K w u) (w.field K) → AEMeasurable (fullLift K w u) (w.field K) →
  (∀ᵐ g ∂w.field K, properShape K w u g (geometricBanks K w u g) ∧
    (∀ s, Tendsto (fun n => (geometricBanks K w (v n) g s).fd (geometricBanks K w u g s)) atTop (𝓝 0)) ∧
    ∀ C ∈ (geometricBanks K w u g).disks, ∀ᶠ n in atTop,
      Link u (v n) (geometricBanks K w u g) (fullLift K w u g) (geometricBanks K w (v n) g) (fullLift K w (v n) g) C) →
  properProduct K w u

end Steps

end IGBlueprint.Lib.N49_5Fin
