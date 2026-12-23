import IGBlueprint.S71SummaryData
import IGBlueprint.S57RootedData
import IGBlueprint.S66CarriedData
import IGBlueprint.S47RadialData
import IGBlueprint.S21Radial

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- Original disk word, with the balancing jump at the old closing.
Zero-weight original marks are retained. -/
structure ConeProfile where
  K : ℝ
  r : ℝ
  b : ℝ
  word : Word
  closing : ℝ

namespace ConeProfile

def c (p : ConeProfile) := p.r / lam p.K - 2
def a₀ (p : ConeProfile) := period (dual p.K)/2
def C (p : ConeProfile) := 3*period (dual p.K)/4 + p.c*lam p.K/2

def circular (p : ConeProfile) : CircleWord :=
  ⟨0, p.word.right.map (fun z => (z.1,z.2,0)) ++
    [(p.closing,p.c-p.word.total .left-p.word.total .right,0)] ++
    p.word.left.reverse.map (fun z => (fullTurn+z.1,z.2,0))⟩

def good (p : ConeProfile) :=
  4 < p.K ∧ 0 < p.closing ∧ p.closing < fullTurn ∧ p.word.ordered ∧
  (∀ s, ∀ x ∈ p.word.sites s, -fullTurn < x ∧ x < fullTurn ∧
    (if s = .right then x < p.closing else p.closing < fullTurn+x)) ∧
  p.circular.ordered ∧
  ∀ s t, 0 ≤ t → p.word.cum s t ∈ Ioo (-2) (p.c+2)

def law (p : ConeProfile) := diskK p.K (-p.b) p.C p.circular

/-- Keep the original scalar word for 72.10. The geometric process
also follows the two passive sides at the opening. -/
def markedWord (p : ConeProfile) : CircleWord :=
  ⟨0, [(0,0,0)] ++ p.circular.data ++ [(fullTurn,0,0)]⟩

def markedLaw (p : ConeProfile) := diskK p.K (-p.b) p.C p.markedWord

def fusionTime (p : ConeProfile) (X : Radial) :=
  sInf {s : ℝ≥0∞ | ∃ t : ℝ≥0, s = t ∧ X.allFused p.markedWord t}

def signed (p : ConeProfile) (x : DiskPair) :=
  p.circular.absolute p.K (-p.b) x.2

def clockwiseSum (p : ConeProfile) (y : ℝ) :=
  if y < p.closing then p.word.cum .right y else p.c-p.word.cum .left (fullTurn-y)

/-- The marks of the disk word, as angles in one turn from the opening. The old closing is
one of them, also when its weight is zero. -/
def circleMark (p : ConeProfile) (a : ℝ) :=
  a = p.closing ∨ a ∈ p.word.sites .right ∨ a-fullTurn ∈ p.word.sites .left

/-- Partial sum from the opening to the angle `a`, in the direction of the side `s`. -/
def sideSum (p : ConeProfile) (s : Side) (a : ℝ) :=
  s.select (p.c-p.clockwiseSum a) (p.clockwiseSum a)

end ConeProfile

/-- A marked prefix comparison made in a common chart with a
buffer. The field agreement includes the real lift and all marks. -/
structure ConeComparison (p : ConeProfile) (x : DiskPair) (t : ℝ≥0) where
  chord : Curve
  banks : BankPair
  chart : SphereMap
  field : HField
  word : Word
  overlap : Window
  θ : ℂ → ℝ

def ConeComparison.valid {p : ConeProfile} {x : DiskPair} {t : ℝ≥0}
    (B : ConeComparison p x t) :=
  let A := x.1.arc t
  let F := InverseOn B.chart (closure half)
  (∃ O : Region, IsOpen O ∧ A.trace ⊆ O ∧ pt 0 ∉ O ∧
    onSphere B.overlap = O ∩ disc ∧ points B.overlap ⊆ points dWin ∧
    let V := closure half ∩ B.chart ⁻¹' (O ∩ closure disc)
    BijOn B.chart V (O ∩ closure disc) ∧ ContinuousOn B.chart V ∧
    ContinuousOn F (O ∩ closure disc) ∧ MapsTo F (onSphere B.overlap) half) ∧
    B.chord.trace ⊆ closure half ∧
    DifferentiableOn ℂ (localCoord F) (points B.overlap) ∧
    InjOn (localCoord F) (points B.overlap) ∧
    Lift (points B.overlap) (localCoord F) B.θ ∧
    B.chord.map B.chart = A ∧ B.banks.ordered B.chord ∧ B.word.legal ∧
    B.chord = (jointGraph ((p.K,B.word),B.field)).through {B.chord.finish} ∧
    ∃ ω : ℂ → ℝ, ContinuousOn ω (points B.overlap) ∧
      (∀ z ∈ points B.overlap, ArgOf (ω z) z) ∧
      Tendsto ω (𝓝[points B.overlap] 1) (𝓝 0) ∧
      coordField B.overlap (localCoord F) B.θ (chi p.K) B.field =
        restrictField B.overlap x.2 +
          regular B.overlap (fun z => p.circular.strength p.K * ω z - p.b * Real.log ‖z‖)

/-- Tests on the chordal fields, fixed before the sample. -/
abbrev ChordTests := Word → Set HField

/-- Each legal chordal field passes its test almost surely. -/
def FullChord (K : ℝ) (T : ChordTests) := ∀ w : Word, w.legal → ∀ᵐ g ∂w.field K, g ∈ T w

namespace ConeComparison

/-- The chart is the conformal chart of the disk from the opening to a surviving unmarked pole,
with the derivative lift of the opening. The chordal word is the disk word read in this chart,
with every mark and every partial sum. -/
def Framed {p : ConeProfile} {x : DiskPair} {t : ℝ≥0} (B : ConeComparison p x t) :=
  ∃ e ∈ Ioo (0 : ℝ) fullTurn,
    ChordChart B.chart disc (pt 1) (cpt e) ∧ ¬p.circleMark e ∧
    cis e ∈ closure (x.1.dom t) \ x.1.trace t ∧
    Tendsto B.θ (𝓝[points B.overlap] 1) (𝓝 (3*π/2)) ∧
    ∀ s : Side, ∀ y ∈ s.ray, ∀ a ∈ Ioo (0 : ℝ) fullTurn, B.chart (realPt y) = cpt a →
      (y ∈ B.word.sites s ↔ p.circleMark a) ∧
      (¬p.circleMark a → B.word.cum s |y| = p.sideSum s a)

/-- The conclusions of 47.2 for the compared chord, read in the compared field. The disk chart
at `Complex.I` is only the frame in which 47.2 is written. The regular pieces of the banks are
ordinary passages of the field, and the disks of the set `S` carry their own graphs. -/
def Described {p : ConeProfile} {x : DiskPair} {t : ℝ≥0} (B : ConeComparison p x t)
    (z : ℕ → ℂ) (S : Set Chamber) :=
  let X := B.chord.map (roundIn Complex.I)
  let Z := B.banks.projected (roundIn Complex.I)
  Z.bandLaw p.K X ∧ originalPieces p.K B.word Complex.I z B.field X ∧
    ∀ C ∈ Z.disks ∩ S, ∃ d : RoundCell,
      d.valid p.K B.word Complex.I Z C ∧ d.drawn p.K Complex.I C X B.field

/-- The disks away from the current tip. -/
def offTip {p : ConeProfile} {x : DiskPair} {t : ℝ≥0} (B : ConeComparison p x t) : Set Chamber :=
  {C | (B.chord.map (roundIn Complex.I)).finish ∉ closure C.U}

/-- A comparison which carries all that 72.2 says about it. The compared field passes the tests,
and the fields agree on the whole planar fill of the path. -/
def Compared {p : ConeProfile} {x : DiskPair} {t : ℝ≥0} (B : ConeComparison p x t)
    (T : ChordTests) (z : ℕ → ℂ) (S : Set Chamber) :=
  B.valid ∧ B.Framed ∧ B.field ∈ T B.word ∧
    planarFill (x.1.arc t).trace ∩ disc ⊆ onSphere B.overlap ∧ B.Described z S

end ConeComparison

/-- The path before its full fusion: all disks are described at a dense set of times, and the
disks away from the tip at every fresh cut. -/
def ConeProfile.Before (p : ConeProfile) (T : ChordTests) (z : ℕ → ℂ) (x : DiskPair) :=
  x.1.life = ⊤ ∧ x.1.valid ∧ Tendsto x.1.tip atTop (𝓝 0) ∧
    (p.c < avoid p.K → p.fusionTime x.1 < ⊤) ∧
    (avoid p.K ≤ p.c → ∀ t, ¬x.1.allFused p.markedWord t) ∧
    (∀ s t : ℝ≥0, s < t → (t : ℝ≥0∞) < p.fusionTime x.1 →
      ∃ v ∈ Ioo s t, ∃ B : ConeComparison p x v, B.Compared T z univ) ∧
    ∀ t : ℝ≥0, (t : ℝ≥0∞) < p.fusionTime x.1 →
      x.1.untouched p.markedWord t ∧
        (x.1.freshBall t → x.1.stableAt t ∧
          ∃ B : ConeComparison p x t, B.Compared T z B.offTip)

def ConeProfile.lift (_p : ConeProfile) (x : DiskPair) :=
  coverTrace Complex.I (x.1.path.map (dilation (-1)))

def ConeProfile.occupied (p : ConeProfile) (Z : BankPair) (X : Curve) :=
  let F := coverDisk Complex.I
  Z.encloses X ∧ ContinuousOn F Z.closed ∧ InjOn F Z.occupied ∧
    (∀ C ∈ Z.disks, IsComp (disc \ F '' Z.rim) (F '' C.U)) ∧
    (∀ z ∈ Z.contacts, z ≠ X.start → z ≠ X.finish →
      X.times z = {X.firstTime {z}}) ∧
    (∀ s, (Z s).interiorStart) ∧
    (p.K < 8 → ∀ t ∈ Ioo (0 : ℝ) 1, ((Z .left).run '' Ioo 0 t ∩ Z.contacts).Nonempty)

def ConeProfile.shape (p : ConeProfile) (x : DiskPair) (Z : BankPair) :=
  let A := p.lift x
  A.liftsFrom Complex.I (x.1.path.map (dilation (-1))) ∧
    A.finish = pt 0 ∧ p.occupied Z A

def ConeProfile.banks (p : ConeProfile) (x : DiskPair) :=
  Classical.epsilon (p.shape x)

def coneProjection : SphereMap := dilation (-1) ∘ coverDisk Complex.I

def ConeProfile.coverHeight (p : ConeProfile) (x : ℝ) :=
  let y := fullTurn*coverLap x
  let j : ℤ := ⌊y/fullTurn⌋
  let s := p.clockwiseSum (y-fullTurn*j)
  let k := dual p.K
  (-lam k) - s*lam p.K - j*p.r - chi k*(π/2-2*(x : ℂ).arg)

def ConeProfile.passageField (p : ConeProfile) (x : DiskPair)
    (f : SphereMap) (a : ℂ → ℝ) :=
  pullAdd hWin (localCoord (coneProjection ∘ f)) (fun y =>
    let z := localCoord f y
    let L := coverTurn z
    period (dual p.K)/2 - chi (dual p.K)*(π/2-2*z.arg+L.im+a y) -
      p.circular.strength p.K*L.im + p.b*L.re) (-x.2)

def ConeProfile.realMark (p : ConeProfile) (y : ℝ) :=
  y = 0 ∨ ∃ j : ℤ, ∃ a : ℝ,
    (a = 0 ∨ a = p.closing ∨ a ∈ p.word.sites .right ∨ a-fullTurn ∈ p.word.sites .left) ∧
    coverLap y = j+a/fullTurn

/-- Tests on the fields of the walks. They are fixed before the sample. -/
abbrev WalkTests := Steps → BoundaryPlan → Set HField

/-- Every single walk passes its test almost surely in its own field. -/
def WalkTests.Full (k : ℝ) (T : WalkTests) :=
  ∀ b u, b.valid → u.valid → b.permits k u → ∀ᵐ h ∂b.law, h ∈ T b u

namespace ConeProfile

/-- The continuous argument of the secants of a simple curve in the closed half-plane. It is principal
from a start at `0`, and also toward an end at infinity. -/
def SecantLift (B : Curve) (α : ℝ → ℝ → ℝ) :=
  liftedSecants (Ico 0 1) (fun t => value (B.run t)) α ∧
    (B.start = pt 0 → ∀ t ∈ Ioo (0 : ℝ) 1, α 0 t ∈ Icc 0 π) ∧
    (B.finish = pole → ∀ s ∈ Ico (0 : ℝ) 1, ∀ᶠ t in 𝓝[<] (1 : ℝ), α s t ∈ Ioo (-(π/2)) (3*π/2))

/-- The chart argument `a` is the turn between the secants of `R` and those of `B = f(R)`. One point
is enough; without this clause `a` is only known up to full turns, and so is the angle. -/
def Calibrated (f : SphereMap) (a : ℂ → ℝ) (B R : Curve) (I J : Set ℝ) :=
  ∃ α β, SecantLift B α ∧ SecantLift R β ∧ ∃ t ∈ I, ∃ v ∈ J, f (R.run v) = B.run t ∧
    ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Ioo (t-δ) (t+δ), ∀ s' ∈ Ioo s (t+δ),
      ∀ o ∈ Ioo (v-δ) (v+δ), ∀ o' ∈ Ioo o (v+δ), f (R.run o) = B.run s → f (R.run o') = B.run s' →
        ∀ z ∈ H, ‖z-value (R.run v)‖ < δ → |α s s'-β o o'-a z| < ε

/-- The piece of `B` between the parameters `l` and `r` is a piece of a walk of real angle `θ`. The walk
runs in a full field `G` of its own word, which passes the tests and is the given field on a window `V`;
the piece stays in `V`, or on the real line where `V` is adjacent to it. The original real heights are
compared on the exposed shore, at their absolute lifted arguments. -/
def Passes (p : ConeProfile) (T : WalkTests) (x : DiskPair) (θ : ℝ) (B : Curve) (l r : ℝ) :=
  ∃ (U : Region) (f : SphereMap) (a : ℂ → ℝ) (b : Steps) (u : BoundaryPlan)
    (O : Region) (V : Window) (G : HField),
    ChordChart f U (f (pt 0)) (f pole) ∧ U ⊆ half ∧ InjOn coneProjection U ∧
    Lift H (localCoord f) a ∧ b.valid ∧ u.valid ∧ b.permits (dual p.K) u ∧
    (∀ y ∉ b.changes, ∀ t : ℝ, f (realPt y) = realPt t → ¬p.realMark t →
      Tendsto a (𝓝[H] (y : ℂ)) (𝓝 (a y)) ∧ b.value y = p.coverHeight t-chi (dual p.K)*a y) ∧
    (∀ y t : ℝ, f (realPt y) = realPt t → p.realMark t → y ∈ b.changes) ∧
    IsOpen O ∧ onSphere V = O ∩ half ∧ G ∈ T b u ∧
    restrictField V G = restrictField V (p.passageField x f a) ∧
    ∃ n < u.length, (∀ i ∈ u.drop n, i.θ = θ-π) ∧
      let R := (Outward.result (dual p.K) b u G).state.past
      let C := (Outward.result (dual p.K) b (u.take n) G).state.past
      ∃ c ∈ unitInterval, ∃ q ∈ Icc c 1, ∃ w ∈ Icc q 1, R.part 0 c = C ∧
        (R.part q w).trace ⊆ O ∧ (R.part q w).map f = B.part l r ∧
        Calibrated f a B R (Ioo l r) (Ioo q w)

/-- The bank of side `s` passes its own point at `t`. -/
def Visit (p : ConeProfile) (T : WalkTests) (x : DiskPair) (s : Side) (B : Curve) (t : ℝ) :=
  ∃ l ∈ Ioo (0 : ℝ) t, ∃ r ∈ Ioo t 1, p.Passes T x (s.θ+π) B l r

/-- A simple curve from the source to the opening which follows the walk of its angle at every one
of its points, contacts with the real line included. -/
def Graph (p : ConeProfile) (T : WalkTests) (x : DiskPair) (s : Side) (B : Curve) :=
  B.start = pt 0 ∧ B.finish = pole ∧ B.Simple ∧ ∀ t ∈ Ioo (0 : ℝ) 1, p.Visit T x s B t

/-- The bank in the disk, up to its first exit from `U`. -/
def exitCode (p : ConeProfile) (U : Window) (s : Side) (x : DiskPair) :=
  ((p.banks x s).map coneProjection).through (onSphere U)ᶜ

end ConeProfile

def ConeProfile.sourceSeed (p : ConeProfile) : Seed :=
  ⟨dual p.K,p.r/lam (dual p.K)-2,-p.b⟩

namespace ConeProfile

/-- Mean of the regular part of `H`, which is minus the stored disk field. -/
def sourceMean (p : ConeProfile) (z : ℂ) := -p.circular.harmonic p.K p.C z

/-- A measurable version of the ray of angle `θ` from the singular point, in the disk itself,
with the absolute heights and the actual singularity `sourceSeed`. -/
def SourceVersion (p : ConeProfile) (θ : ℝ) (F : DiskField → Ray) :=
  Measurable F ∧
    RaySample (.proper dWin p.sourceMean) p.sourceSeed (gffLaw dWin p.sourceMean) 0 θ id F

def sourceRay (p : ConeProfile) (θ : ℝ) := Classical.epsilon (p.SourceVersion θ)

/-- The source ray with its absolute logarithm. Sheet zero is the sheet of the opening. -/
def sourceLine (p : ConeProfile) (θ : ℝ) (x : DiskPair) :=
  Passage.logLine (around dWin 0) (p.sourceRay θ (-x.2)) p.sourceSeed θ 0

/-- The logarithm of the covering half-plane, in the compact chart of the packed lines. -/
def packedLog (v : Sph) : Sph :=
  if v = pt 0 then pt (-1) else packed (coverTurn (value v))

/-- Both sides start as the actual source rays of heights `P/4` (right side) and `3P/4`
(left side), on the sheet of the opening. -/
def Germs (p : ConeProfile) (x : DiskPair) (Z : BankPair) :=
  ∀ s : Side, let L := p.sourceLine (s.θ+π) x
    ∃ t ∈ Ioo (0 : ℝ) 1, ∃ T ∈ L.I, ((Z s).part 0 t).map packedLog = L.packedTo T

end ConeProfile

/-- A comparison which carries everything of the pair `Z` from the parameter `b` on: both sides,
the disks of `Z` which are left there, and the entrance of a disk which ends at the source. -/
def ConeComparison.Carries {p : ConeProfile} {x : DiskPair} {t : ℝ≥0} (B : ConeComparison p x t)
    (Z : BankPair) (b : ℝ) :=
  (∀ s, (((Z s).part b 1).map coneProjection).subarc ((B.banks s).map B.chart)) ∧
  ∀ C ∈ Z.disks,
    (C.leave ∈ ((Z .left).part b 1).trace →
      ∃ E ∈ B.banks.disks, B.chord.finish ∉ closure E.U ∧
        E.image B.chart = C.image coneProjection) ∧
    (C.leave = pt 0 → C.enter ∈ ((Z .left).part b 1).trace →
      ∃ E ∈ B.banks.disks, E.leave = B.chord.finish ∧ B.chart E.enter = coneProjection C.enter)

/-- At every late fresh cut, and with all disks of the comparison at a dense set of late times. -/
def ConeProfile.Late (p : ConeProfile) (T : ChordTests) (z : ℕ → ℂ) (x : DiskPair) (Z : BankPair) :=
  closure (⋃ t : ℝ≥0, (x.1.arc t).trace) = x.1.path.trace ∧
    ∀ b ∈ Ioo (0 : ℝ) 1, ∃ t : ℝ≥0,
      (∀ v ≥ t, x.1.freshBall v →
        ∃ B : ConeComparison p x v, B.Compared T z B.offTip ∧ B.Carries Z b) ∧
      ∀ v ≥ t, ∀ w > v, ∃ u ∈ Ioo v w,
        ∃ B : ConeComparison p x u, B.Compared T z univ ∧ B.Carries Z b

def ConeProfile.cellField (p : ConeProfile) (d : RoundCell) (x : DiskPair) :=
  let F := coneProjection ∘ d.f ∘ exchange
  pullAdd hWin (localCoord F) (fun y =>
    let z := localCoord (d.f ∘ exchange) y
    let L := coverTurn z;
    -chi p.K*(d.arg (localCoord exchange y) + L.im + π/2 - 2*z.arg - 2*y.arg) +
      p.circular.strength p.K*L.im - p.b*L.re) x.2

def ConeProfile.cellGenuine (d : RoundCell) :=
  interior {y : ℝ | coneProjection (d.f (realPt y)) ∈ frontier disc}

def ConeProfile.componentLaw (p : ConeProfile) (Z : BankPair) (J : Measure DiskPair) :=
  ∃ d : Chamber → RoundCell,
    let field := fun C x => p.cellField (d C) x
    (∀ C ∈ Z.disks, Z.fits C (d C).f ∧ (d C).grounded Z ∧
      (∀ y ∈ ConeProfile.cellGenuine (d C), ∀ t : ℝ,
        (d C).f (realPt y) = realPt t → ¬p.realMark t →
          (d C).b.value y = p.coverHeight t-chi (dual p.K)*(d C).arg y) ∧
      (ConeProfile.cellGenuine (d C) = ∅ → criticalDisk p.K (d C)) ∧
      HasLawOn J (fun x =>
        ((C.piece (p.lift x)).map (exchange ∘ InverseOn (d C).f (closure half)),field C x))
        (paired p.K ((d C).b.innerWord p.K)) ∧
      ∀ᵐ x ∂J, C.piece (p.lift x) =
        (graphPath p.K ((d C).b.innerWord p.K) (field C x)).map ((d C).f ∘ exchange)) ∧
    iIndepFun (fun C : Z.disks => fun x =>
      ((C.val.piece (p.lift x)).map (exchange ∘ InverseOn (d C.val).f (closure half)),
        field C.val x)) J

def ConeProfile.Completed (p : ConeProfile) (T : WalkTests) (x : DiskPair) :=
  let Z := p.banks x
  p.shape x Z ∧ p.Germs x Z ∧ (∀ s, p.Graph T x s (Z s)) ∧
    (p.r = p.a₀ → ∃ t ∈ Ioo (0 : ℝ) 1, ∃ v ∈ Ioo (0 : ℝ) 1,
      ((Z .left).part 0 t).map coneProjection = ((Z .right).part 0 v).map coneProjection) ∧
    ∀ s, BackwardsOn (p.lift x) (Z s)

end IGBlueprint
