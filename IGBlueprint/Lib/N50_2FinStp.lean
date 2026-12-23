import IGBlueprint.Lib.N50_2FinDefs
import IGBlueprint.Lib.N48_2FinCut

/-!
# Node 50.2: the steps

The sample space of the steps is the space of plane fields with the law `plaw (sd k)`, `k = dual K`. `lst z L R h` is the plane list with the
labels `z` and the rays `L i`, `R i`; `Cln K z L R Φ` says that almost surely `Φ` holds for each clean host of this list. `Fra d F C`: the chart
`F` and the chamber `C` lift the common disk of the host `d` to the cover at its target.

* Deterministic: `CovStep` (the common disk lifts, and its lift is a Jordan disk), `FldStep` (the field), `BackStep`.
* For almost every sample: `SiteStep`, `ResStep` (the restart of the lower chord), `PathStep` (the first chord), `BandStep` (the two banks and
  the later whole cells), `StemStep`, `LawStep` (the conditional product).
* From the samples to targets: `TypStep`, `ExStep`, `MeasStep`, `TailStep`, `LastStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N36_2Fin (Two)
export IGBlueprint.Lib.N34_5Fin (Open34_2 Open34_3)

/-- 48.4. -/
def Dev48_4 : Prop := ∀ (K : ℝ) (u : ℂ), narrow K → ordinaryCells K u

/-- The inputs, each. -/
structure Inp : Prop where
  h342 : Open34_2
  h343 : Open34_3
  h344 : Open34_4
  h353 : Open35_3
  h362 : Repaired36_2
  h481 : Dev48_1
  h483 : Dev48_3
  h484 : Dev48_4

/-! ### The samples -/

/-- The plane list with the labels `z` and the rays `L i`, `R i`. -/
def lst (z : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (h : PlaneField) : PlaneList := ⟨z, h, fun i s => s.select (R i h) (L i h)⟩

/-- The host of two labels. -/
abbrev hst (K : ℝ) (z : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (h : PlaneField) (i j : ℕ) : Host := ⟨K, lst z L R h, i, j⟩

/-- The rays from a dense list of labels. -/
structure Rays (K : ℝ) (z : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) : Prop where
  dense : DenseRange z
  two : ∀ i, Two (dual K) (z i) (L i) (R i)

/-- Almost surely, each clean host of the list has the property `Φ`. -/
def Cln (K : ℝ) (z : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (Φ : Host → Prop) : Prop :=
  ∀ᵐ h ∂plaw (sd (dual K)), ∀ i j, (hst K z L R h i j).clean → Φ (hst K z L R h i j)

/-- `Φ` holds for each clean host of each list, almost surely. -/
def Every (Φ : Host → Prop) : Prop := ∀ K z L R, narrow K → Rays K z L R → Cln K z L R Φ

/-! ### One host -/

/-- The two labels are in the disk of the other one. -/
structure Site (d : Host) : Prop where
  q_mem : d.q ∈ H
  q_eq : d.inC (pt d.q) = pt d.u
  z_mem : d.z - d.u ∈ d.V.physical
  u_mem : d.u - d.z ∈ d.C.physical
  walls : d.V.atWalls d.k (d.b.walls d.j) .left
  scaled : d.V.scaled
  cpt : IsCompact (closure (points d.V.dom))
  cptC : IsCompact (closure (points d.C.dom))
  inj : InjOn d.V.project H
  bdd : N48_2Fin.Cut (cut d)

/-- **The lift of the common disk to the cover.** -/
structure Fra (d : Host) (F : SphereMap) (C : Chamber) : Prop where
  comp : IsComp (half ∩ (d.inC ∘ coverIn d.q) ⁻¹' d.D) C.U
  bij : BijOn (d.inC ∘ coverIn d.q) C.U d.D
  eq : EqOn (d.inC ∘ coverIn d.q ∘ F) (inD d) (closure half)
  enter : C.enter = pole
  strip : StripChart F C.U C.enter C.leave

/-- The lift of the radial path to the target of the host. -/
abbrev pth (d : Host) : Curve := fullLift d.K .bare d.q d.g

/-- **The first chord.** -/
structure Chd (d : Host) (F : SphereMap) (C : Chamber) : Prop where
  first : C.first (pth d) = 0
  pos : 0 < C.last (pth d)
  last : C.last (pth d) < 1
  piece : C.piece (pth d) = (closing d).map F

/-- `wholeTarget` for a host. -/
def Cell (d : Host) (T : Chamber) : Prop :=
  ∃ l : Lens, l.atWalls d.k (d.b.walls d.j) .left ∧ l.scaled ∧
    l.orderedBlock d.u (d.c.outward d.u .left) ∧
    let h := l.lowerField d.k d.u (d.b.actual d.k d.j)
    l.lowerBlock d.u d.c = pairedFill d.K h ∧
    ∃ f : SphereMap, StripChart f T.U T.enter T.leave ∧
      EqOn (d.inC ∘ coverIn d.q ∘ f) (l.chartAt d.u ∘ exchange) (closure half) ∧
      BijOn (d.inC ∘ coverIn d.q) T.U (onSphere (l.window d.u)) ∧
      T.piece (pth d) = (jointGraph ((d.K,criticalPair d.K),h)).map f

/-- **The two banks**, with the disks behind the common disk. -/
structure Bnd (d : Host) (C : Chamber) (Z : BankPair) : Prop where
  shape : properShape d.K .bare d.q d.g Z
  leave : C.leave ∈ Z.contacts
  disks : ∀ T ∈ Z.disks, (T.U ⊆ C.U ∧ T.last (pth d) ≤ C.last (pth d)) ∨
    (Disjoint T.U C.U ∧ C.last (pth d) ≤ T.first (pth d) ∧ Cell d T)

/-- The banks begin with the rays from the target. -/
def Stems (K : ℝ) (u : ℂ) (g : HField) : Prop := ∀ s : Side,
  ((geometricBanks K .bare u g s).map (coverOut u)).through (frontier half) = (outwardArrival K .bare u (s.θ + π) g).stem

/-! ### Deterministic steps -/

/-- **The common disk lifts to the cover, and the lift is a Jordan disk.** -/
def CovStep : Prop := ∀ d : Host, narrow d.K → d.clean → Site d → resolved d → ∃ F C, Fra d F C

/-- **The field of the common disk** is read from the field of the upper disk, for one choice of the argument. -/
def FldStep : Prop := ∀ d F C, narrow d.K → d.clean → Site d → resolved d → Fra d F C →
  ∃ a : ℂ → ℝ, Lift H (localCoord (coverIn d.q ∘ F)) a ∧ coordField hWin (localCoord (coverIn d.q ∘ F)) a (chi d.K) d.g = field d

/-- **The path runs backwards on both sides of each disk.** -/
def BackStep : Prop := ∀ (X : Curve) (Z : BankPair), Z.ordered X → ∀ C ∈ Z.disks, ∀ s, BackwardsOn X (Z.across C s)

/-! ### Steps for almost every sample -/

/-- **The two disks.** -/
def SiteStep : Prop := Inp → Every Site

/-- **The chord of the lower disk restarts when it swallows the first label.** -/
def ResStep : Prop := Inp → Every resolved

/-- **The path to the target begins with the chord of the common disk.** -/
def PathStep : Prop := Inp → Every fun d => ∀ F C, Fra d F C → Chd d F C

/-- **The two banks of the path.** -/
def BandStep : Prop := Inp → Every fun d => ∀ F C, Fra d F C → Chd d F C → ∃ Z, Bnd d C Z

/-- **The banks begin with the rays from the target.** -/
def StemStep : Prop := Inp → Every fun d => ∀ Z, properShape d.K .bare d.q d.g Z → Stems d.K d.q d.g

/-- **The chords of the disks are independent, given the banks.** -/
def LawStep : Prop := Inp → (Every fun d => liftedGeometry d.K .bare d.q) → Every fun d => properProduct d.K .bare d.q

/-! ### From the samples to targets -/

/-- **The target of a clean host and its field are independent**: an almost sure property holds for almost every field with the same target. -/
def TypStep : Prop := Inp → ∀ (K : ℝ) (Φ : ℂ → HField → Prop), narrow K → (∀ z L R, Rays K z L R → Cln K z L R fun d => Φ d.q d.g) →
  ∀ z L R, Rays K z L R → Cln K z L R fun d => ∀ᵐ g ∂Word.bare.field K, Φ d.q g

/-- **The targets of clean hosts are dense.** -/
def ExStep : Prop := Inp → ∀ (K : ℝ) (Φ : ℂ → Prop), narrow K → (∀ z L R, Rays K z L R → Cln K z L R fun d => Φ d.q) →
  ∃ z, inHalf z ∧ ∀ i, Φ (z i)

/-- **The banks are measurable**, since they are unique. -/
def MeasStep : Prop := Open35_3 → ∀ K u, narrow K → u ∈ H → (∀ᵐ g ∂Word.bare.field K, ∃ Z, properShape K .bare u g Z) → liftedGeometry K .bare u

/-- **The arms from a new target** join the arms from labels close to it. -/
def TailStep : Prop := Inp → ∀ K z u, narrow K → inHalf z → u ∈ H → u ∉ range z → (∀ i, earlyBanks K .bare (z i)) →
  ∃ A, sameReturnTails K .bare z u A

/-- **The host of each target.** -/
def LastStep : Prop := Inp → ∀ K, narrow K → (∀ u ∈ H, earlyBanks K .bare u) → sampledHosts K → ∀ u ∈ H,
  ∀ᵐ g ∂Word.bare.field K, ∃ B : IntersectionHost, actual B K u g

/-- The steps. -/
structure All : Prop where
  cov : CovStep
  fld : FldStep
  back : BackStep
  site : SiteStep
  res : ResStep
  path : PathStep
  band : BandStep
  stem : StemStep
  law : LawStep
  typ : TypStep
  ex : ExStep
  meas : MeasStep
  tail : TailStep
  last : LastStep

end IGBlueprint.Lib.N50_2Fin
