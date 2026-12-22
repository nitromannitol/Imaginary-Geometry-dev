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

def ConeProfile.before (p : ConeProfile) (x : DiskPair) :=
  x.1.life = ⊤ ∧ x.1.valid ∧ Tendsto x.1.tip atTop (𝓝 0) ∧
    (p.c < avoid p.K → p.fusionTime x.1 < ⊤) ∧
    (avoid p.K ≤ p.c → ∀ t, ¬x.1.allFused p.markedWord t) ∧
    ∀ t : ℝ≥0, (t : ℝ≥0∞) < p.fusionTime x.1 →
      x.1.untouched p.markedWord t ∧
        (x.1.freshBall t → x.1.stableAt t ∧
          ∃ B : ConeComparison p x t, B.valid)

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

def ConeProfile.clockwiseSum (p : ConeProfile) (y : ℝ) :=
  if y < p.closing then p.word.cum .right y else p.c-p.word.cum .left (fullTurn-y)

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

/-- A compact passage in the full cover uses a finite word in
its own chart. The original real heights are compared on
the exposed shore, at their absolute lifted arguments. -/
def ConeProfile.anglePassage (p : ConeProfile) (x : DiskPair)
    (θ : ℝ) (A : Curve) :=
  ∃ (U : Region) (f : SphereMap) (a : ℂ → ℝ) (b : Steps) (u : BoundaryPlan),
    ChordChart f U (f (pt 0)) (f pole) ∧ U ⊆ half ∧ A.trace ⊆ closure U ∧
    InjOn coneProjection U ∧ Lift H (localCoord f) a ∧
    b.valid ∧ u.valid ∧ b.permits (dual p.K) u ∧
    (∀ y ∉ b.changes, ∀ t : ℝ, f (realPt y) = realPt t →
      ¬p.realMark t → Tendsto a (𝓝[H] (y : ℂ)) (𝓝 (a y)) ∧ b.value y = p.coverHeight t-chi (dual p.K)*a y) ∧
    (∀ y t : ℝ, f (realPt y) = realPt t → p.realMark t → y ∈ b.changes) ∧
    let h := p.passageField x f a
    let k := dual p.K
    ∃ n : ℕ, n < u.length ∧ (∀ i ∈ u.drop n, i.θ = θ-π) ∧
      let B := (Outward.result k b u h).state.past
      let C := (Outward.result k b (u.take n) h).state.past
      ∃ r ∈ unitInterval, B.part 0 r = C ∧ A.subarc ((B.part r 1).map f)

def ConeProfile.bankPassage (p : ConeProfile) (x : DiskPair)
    (s : Side) (A : Curve) :=
  p.anglePassage x (s.θ + π) A

def ConeProfile.sourceSeed (p : ConeProfile) : Seed :=
  ⟨dual p.K,p.r/lam (dual p.K)-2,-p.b⟩

def ConeProfile.sourceGerms (p : ConeProfile) (x : DiskPair) :=
  let Z := p.banks x
  let P := p.sourceSeed
  ∃ (h : PlaneField) (f : SphereMap) (T : Window) (a : ℂ → ℝ),
    0 ∈ points T ∧ points T ⊆ points dWin ∧
    f (pt 0) = pt 0 ∧ MapsTo f (onSphere T) (range pt) ∧
    DifferentiableOn ℂ (localCoord f) (points T) ∧
    InjOn (localCoord f) (points T) ∧ Lift (points T) (localCoord f) a ∧
    restrictField T (-p.signed x) =
      coordField T (localCoord f) a (chi P.q) (P.total h) ∧
    ∀ s, let θ := s.θ + π
        let B := (sheets P θ (originRay P θ h).sequence 0).packedLine.map expPacked
        ∃ (t v : ℝ), t ∈ Ioo 0 1 ∧ v ∈ Ioo 0 1 ∧
          coneProjection '' ((Z s).part 0 t).trace ⊆ onSphere T ∧
          ((Z s).part 0 t).map (f ∘ coneProjection) = B.part 0 v

def ConeProfile.bankVisit (p : ConeProfile) (x : DiskPair) (s : Side)
    (B : Curve) (t : ℝ) :=
  ∃ l ∈ Ioo (0 : ℝ) t, ∃ r ∈ Ioo t 1, p.bankPassage x s (B.part l r)

def ConeProfile.bankGraph (p : ConeProfile) (x : DiskPair) (s : Side) (B : Curve) :=
  B.start = pt 0 ∧ B.finish = pole ∧ B.Simple ∧
    ∀ t ∈ Ioo (0 : ℝ) 1, p.bankVisit x s B t

def ConeProfile.lateComparisons (p : ConeProfile) (x : DiskPair) :=
  closure (⋃ t : ℝ≥0, (x.1.arc t).trace) = x.1.path.trace ∧
    ∀ s : Side, ∀ b ∈ Ioo (0 : ℝ) 1, ∃ t : ℝ≥0,
      ∀ v ≥ t, x.1.freshBall v → ∃ B : ConeComparison p x v, B.valid ∧
        (((p.banks x s).part b 1).map coneProjection).subarc ((B.banks s).map B.chart)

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

def ConeProfile.completed (p : ConeProfile) (x : DiskPair) :=
  let Z := p.banks x
  let X := p.lift x
  p.shape x Z ∧ p.sourceGerms x ∧
    (∀ s, p.bankGraph x s (Z s)) ∧
    (p.r = p.a₀ → ∃ t ∈ Ioo (0 : ℝ) 1, ∃ v ∈ Ioo (0 : ℝ) 1,
      ((Z .left).part 0 t).map coneProjection =
      ((Z .right).part 0 v).map coneProjection) ∧
    ∀ s, BackwardsOn X (Z s)

end IGBlueprint
