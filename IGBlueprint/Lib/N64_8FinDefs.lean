import IGBlueprint.S64DiskData
import IGBlueprint.Lib.N64_6FinDefs
import IGBlueprint.Lib.N57_2FinKap

/-!
# Node 64.8: the statement, and the steps

The proof. Let `r` be the radial path to `u`, `X` its lift, `Z` the joined band, `P = coverIn u`.
* `RoughStep` (random): no piece of the radial path lies on a simple arc (15.1 at the restarts of the path).
* `BandStep` (deterministic): `Z` is an ordered band of `X`, from 64.6 for the old and the intrinsic bands.
* `GrowStep` (deterministic): every disk of an ordered band is traversed as stated. `Frame` lists what is used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N64_8Fin

open IGBlueprint IGBlueprint.Lib
export IGBlueprint.Fusion (rootedPast)
export IGBlueprint.Lib.N36_2Fin (Open35_3)
export IGBlueprint.Fusion (X joined betweenJoins changed)
export IGBlueprint.Fusion (J)

/-! ### The statement -/

section Rep

/-- `Transit`. -/
structure Tra where
  d : Fusion
  C : Chamber
  F : SphereMap

namespace Tra

def valid (j : Tra) :=
  j.C ∈ (joined j.d).disks ∧ StripChart j.F j.C.U j.C.enter j.C.leave

def X (j : Tra) := N64_6Fin.X j.d

def a (j : Tra) := j.C.first j.X

def b (j : Tra) := j.C.last j.X

def time (j : Tra) (r : ℝ≥0) := j.a + (j.b-j.a)*((r:ℝ)/(1+r))

def P (j : Tra) := coverIn j.d.u

def image (j : Tra) := j.P '' j.C.U

def V (j : Tra) (t : ℝ) :=
  activeRegion j.C.U j.C.leave (j.X.part j.a t).trace

def D (j : Tra) (t : ℝ) :=
  activeRegion half (pt j.d.u) (j.P '' (j.X.part 0 t).trace)

def survives (j : Tra) :=
  let I := Ico j.a j.b
  (∀ t ∈ I, j.P '' j.V t = j.D t ∩ j.image) ∧
    j.P '' (⋂ t ∈ I, j.V t) = (⋂ t ∈ I, j.D t) ∩ j.image

def raw (j : Tra) : HalfPath :=
  let G := InverseOn j.F (closure half)
  ⟨fun r => value (G (j.X.run (j.time r)))⟩

def atGlobal (j : Tra) (r s : ℝ≥0) :=
  (j.X.part 0 (j.time r)).map (coverDisk j.d.u) = (Fusion.r j.d).arc s

def radialTime (j : Tra) (r : ℝ≥0) := Classical.epsilon (j.atGlobal r)

def cap (j : Tra) := j.raw.cap

def fromH (j : Tra) (r : ℝ≥0) := j.F ∘ j.raw.f r

def fromD (j : Tra) (r : ℝ≥0) :=
  diskToHalf j.d.u ∘ atInfinity ((Fusion.r j.d).inv (j.radialTime r))

def inclusion (j : Tra) (r : ℝ≥0) (G : SphereMap) :=
  ContinuousOn G (closure half) ∧ MapsTo G (closure half) (closure disc) ∧
    MapsTo G half disc ∧ DifferentiableOn ℂ (localCoord G) H ∧
    EqOn (j.fromD r ∘ G) (j.P ∘ j.fromH r) (closure half)

def inc (j : Tra) (r : ℝ≥0) := Classical.epsilon (j.inclusion r)

def accessible (j : Tra) (r : ℝ≥0) (w : ℝ) :=
  let G := j.inc r
  let a := j.fromH r
  j.inclusion r G ∧ InjOn (fun x => (a x,G x)) (closure half) ∧
  ChordChart a (j.V (j.time r)) (a (pt 0)) j.C.leave ∧
    {x ∈ closure half | a x = j.C.leave} = {pole} ∧
    a (realPt w) = j.X.run (j.time r) ∧
    G (realPt w) = cpt ((Fusion.r j.d).W (j.radialTime r)) ∧
    ∃ A : Curve, A.start = realPt w ∧ A.finish = pole ∧ A.trace ⊆ closure half ∧
      A.map a = j.X.part (j.time r) j.b

def growth (j : Tra) :=
  j.a < j.b ∧ j.C.covered j.X ∧ j.survives ∧
  j.raw.valid ∧ StrictMono j.cap ∧ Continuous j.cap ∧ Function.Surjective j.cap ∧
  StrictMono j.radialTime ∧ Continuous j.radialTime ∧
  (∀ r, ∃! s, j.atGlobal r s) ∧
  ∃ W, Continuous W ∧ j.raw.driven W ∧ ∀ r,
    j.raw.hydro r (j.cap r) (j.raw.f r) ∧ j.accessible r (W r)

end Tra

/-- **64.8**. -/
def Statement : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ) (_hK : narrow K) (_hw : w.branching K) (_hu : u ∈ H),
    ∀ᵐ g ∂w.field K,
      let d := fusedAt K w g u
      (∀ s, BackwardsOn (N64_6Fin.X d) (joined d s)) ∧
      betweenJoins d (J d) ∧ (joined d).ordered (N64_6Fin.X d) ∧
      ∀ C F, let j := Tra.mk d C F
             j.valid → j.growth

/-- **64.7**. -/
def Open64_7 : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ) (_hK : narrow K) (_hw : w.branching K) (_hu : u ∈ H),
    ∀ᵐ g ∂w.field K, rootedPast (fusedAt K w g u)

end Rep

/-! ### The steps -/

/-- The radial path has no piece on a simple arc. -/
def Rough (r : Radial) : Prop := ∀ p q : ℝ≥0, p < q → ∀ c : Curve, c.Simple → ¬ (fun s => pt (r.tip s)) '' Icc p q ⊆ c.trace

/-- **No piece on a simple arc.** -/
def RoughStep : Prop := Open35_3 → ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H →
  ∀ᵐ g ∂w.field K, Rough (N33_1Rep.radialTarget K w u g)

/-- What is used of the radial path `r`, of its lift `X` and of the band `Z`. -/
structure Frame (u : ℂ) (r : Radial) (X : Curve) (Z : BankPair) : Prop where
  hu : u ∈ H
  whole : N47_2Fin.Whole r
  gen : N23_1Fin.AllGen r.W
  start : r.W 0 = 2 * u.arg
  rough : Rough r
  lift : X = N57_2Fin.liftC r
  band : Z.ordered X
  fill : Z.closed = coverFill X.trace
  inH : Z.closed ⊆ closure half
  inj : InjOn (coverIn u) Z.occupied
  off : Disjoint (coverIn u '' Z.occupied) (coverIn u '' Z.rim)

/-- **The band.** -/
def BandStep : Prop := ∀ d : Fusion, N64_6Fin.Base d → (joined d).ordered (N64_6Fin.X d)

/-- **The traversal of the disks of an ordered band.** -/
def GrowStep : Prop := ∀ (d : Fusion) (C : Chamber) (F : SphereMap), Frame d.u (Fusion.r d) (N64_6Fin.X d) (joined d) →
  (Tra.mk d C F).valid → (Tra.mk d C F).growth

/-! ### The assembly -/

/-- **64.8 from the steps.** -/
theorem statement_of_steps (h1 : RoughStep) (h2 : BandStep) (h3 : GrowStep) (h35 : Open35_3)
    (hB : ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H → ∀ᵐ g ∂w.field K, N64_6Fin.Base (fusedAt K w g u))
    (hW : ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H → ∀ᵐ g ∂w.field K, let r := N33_1Rep.radialTarget K w u g
      N47_2Fin.Whole r ∧ N23_1Fin.AllGen r.W ∧ r.W 0 = 2 * u.arg)
    (hX : ∀ d : Fusion, N47_2Fin.Whole (Fusion.r d) → N23_1Fin.AllGen (Fusion.r d).W → (Fusion.r d).W 0 = 2 * d.u.arg → N64_6Fin.X d = N57_2Fin.liftC (Fusion.r d))
    (h646 : N64_6Fin.Statement) (h647 : Open64_7) : Statement := by
  intro K w u hK hw hu
  filter_upwards [h1 h35 K w u hK hw hu, hB K w u hK hw hu, hW K w u hK hw hu, h646 K w u hK hw hu, h647 K w u hK hw hu]
    with g g1 g2 g3 g4 g5 d
  have hb := h2 d g2
  obtain ⟨-, -, -, -, -, -, j1, j2, -⟩ := g4
  refine ⟨j2, Classical.epsilon_spec j1.exists, hb, fun C F => h3 d C F ?_⟩
  exact { hu := hu, whole := g3.1, gen := g3.2.1, start := g3.2.2, rough := g1, lift := hX d g3.1 g3.2.1 g3.2.2, band := hb,
          fill := g2.glue.2.2.2.2.2.2.2.1.2.2.1, inH := g2.glue.2.2.2.2.2.2.2.2.1, inj := g5.2.2.2.1, off := g5.2.2.2.2.1 }

end IGBlueprint.Lib.N64_8Fin
