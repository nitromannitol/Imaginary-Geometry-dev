import IGBlueprint.Lib.N27_1HalfData
import IGBlueprint.Lib.N27_1_WallLevels
import IGBlueprint.Lib.N27_1_InverseRoute
import IGBlueprint.Lib.N27_1_DirectInside
import IGBlueprint.Lib.N27_1_KeepFoot
import IGBlueprint.Lib.N27_1_DiscFiber
import IGBlueprint.Lib.N27_1_CircleStop
import IGBlueprint.Lib.N27_1_CrosscutWindow
import IGBlueprint.Lib.N27_1_ClockLog
import IGBlueprint.Lib.N27_1_FixBank
import IGBlueprint.Lib.N27_1_SampleGap
import IGBlueprint.S27ArrivalData
import IGBlueprint.S25Bank
import IGBlueprint.S24Data
import IGBlueprint.Lib.N27_1Route
import IGBlueprint.Lib.N27_1Law
import IGBlueprint.Lib.N27_1Data
import IGBlueprint.Lib.N27_1Fields
import IGBlueprint.Lib.N27_1CollarRef
import IGBlueprint.Lib.N27_1RefSucc
import IGBlueprint.Lib.N27_1_WallLevels
import IGBlueprint.Lib.N27_1_SelectLabels
import IGBlueprint.Lib.N27_1_SelectKernel
import IGBlueprint.Lib.N25_6ExitGroundedKernel
import IGBlueprint.Lib.N27_1LiveSecants

/-! # Interfaces of node 27.1

The definitions shared by items 7 to 15 (exit records, trial frames, exit codes) and the statements
I7 to I15 as propositions. Nothing is claimed to be proved here. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6

open N22_1 InteractingSLE.GFF
open RefLaw RefScale RefSucc
open InteractingSLE.Chart (pullField)

def oldObs {U : Window} (t : PlaneRay → ℝ) (x : ExitPair U) :=
  (t x.1, x.1.absolute (t x.1))

def remWin {U : Window} (t : PlaneRay → ℝ) (x : ExitPair U) :=
  win (points U \ x.1.trace (t x.1))

def shore (b : PlaneRay) (t : ℝ) (c : ℚ) (v : ℂ) :=
  if v ∈ IGBlueprint.H then
    localCoord (b.inv t) (Complex.exp (Complex.I * ((c:ℂ) + v))) else 0

def oldLine (b : PlaneRay) (t : ℝ) : Passage :=
  Passage.project ⟨Iic t, b.tipLog, logSecants (Iic t) b.tipLog, 0⟩ 0

def oldRead (a : Passage) (m F : ℂ → ℝ) (g : ℂ → ℂ)
    (p : ℝ → ℝ) (L : ℂ → ℂ → ℝ) (k r : ℝ) (e : Side) :=
  let D := halfDisk r
  let J := Ioo (-r) r
  ContinuousOn g (closure D) ∧ InjOn g (closure D) ∧
  PairLift (closure D) g L ∧ Lift D g F ∧
  (∀ z ∈ D, Tendsto (L z) (𝓝[≠] z) (𝓝 (F z))) ∧
  ContinuousOn p J ∧ (∀ x ∈ J, p x ∈ a.I ∧ g x = a.pos (p x)) ∧
  (∀ x ∈ J, ∀ y ∈ J, p x < p y ↔ 0 < e.sign * (x-y)) ∧
  (∀ x ∈ J, ∀ y ∈ J, p x < p y →
     a.arg (p x) (p y) = e.select 0 π + L x y) ∧
  ∀ x ∈ J, Tendsto (fun z => m (g z) - chi k * F z)
    (𝓝[D] (x:ℂ)) (𝓝 (e.sign * lam k))

open N25_2

def unpinned (S : Measure (PlaneRay × PlaneField)) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (h : Ω → PlaneField), IsNormalizedWPGFF h P ∧ S.map Prod.snd = (P.prod volume).map (model 1 h)

-- One statement instantiated under both exit laws. No conditioning on future survival.
def onExits (k : ℝ) (D : ∀ U : Window, (ℂ → ℝ) → Measure (ExitPair U) →
    (PlaneRay → ℝ) → Prop) : Prop :=
  (∀ (U V : Window) m J τ, properData U m → exitWindow V U →
    ExitPrescription (Seed.flow k 0 0) m V J → exitStop V J τ → D U m J τ) ∧
  (∀ (V : Window) S τ, exitWindow V ⊤ → AbsoluteExitLaw (Seed.flow k 0 0) V S →
    unpinned S → exitStop V S τ → D ⊤ (fun _ => 0) S τ)

def I7 (k : ℝ) : Prop := onExits k fun U _ J τ =>
  ∀ᵐ x ∂J, let b := x.1
           let T := τ b
           let a := oldLine b T
           ∀ s : ℝ, s < T → a.isolatedIn (Iic T) s → a.pos s ≠ 0 →
            ∀ e : Side, ∃ (q c r : ℚ) (g : ℂ → ℂ) (p : ℝ → ℝ)
                (L : ℂ → ℂ → ℝ) (F : ℂ → ℝ),
              s < (q:ℝ) ∧ (q:ℝ) < T ∧ 0 < r ∧ r < 1 ∧
              EqOn g (shore b q c) (halfDisk r) ∧
              MapsTo g (closure (halfDisk r)) (points U) ∧
              MapsTo g (halfDisk r) (points (remWin τ x)) ∧
              s ∈ p '' Ioo (-(r:ℝ)) r ∧ MapsTo p (Ioo (-(r:ℝ)) r) (Iio (q:ℝ)) ∧
              oldRead a (b.mean (Seed.flow k 0 0) q) F g p L k r e

def actualMean {U : Window} (k : ℝ) (m : ℂ → ℝ) (t : PlaneRay → ℝ)
    (x : ExitPair U) (M : Fld U) : Prop :=
  let p := Seed.flow k 0 0
  if U = ⊤ then Represents M (points (remWin t x)) (x.1.mean p (t x.1))
  else x.1.grounded p m (t x.1) M

-- I8 exports the simultaneous conclusion of 25.5 after restricting to early
-- probability patches. A single actual final mean serves all rational charts.
def I8 (k : ℝ) : Prop := onExits k fun U m J τ =>
  ∃ M : ExitPair U → Fld U, Recorded J (readSigma J (oldObs τ)) M ∧
    (∀ᵐ x ∂J, actualMean k m τ x (M x)) ∧
    ∀ q : ℚ, let t := fun b => min (q : ℝ) (τ b)
             ∃ M₁ : ExitPair U → Fld U, Recorded J (readSigma J (oldObs t)) M₁ ∧
               ∀ᵐ x ∂J, actualMean k m t x (M₁ x) ∧
                 ∀ c r : ℚ, 0 < r → r < 1 →
                   let f := shore x.1 (t x.1) c
                   bankChart (points (remWin t x)) r f →
                   closure (f '' halfDisk r) ⊆ points U →
                   IsCompact (closure (f '' halfDisk r)) →
                   MapsTo f (halfDisk r) (points (remWin τ x)) →
                   ∀ u ∈ Ioo (0 : ℝ) r, oddAcross u (hvalue (M x - M₁ x) ∘ f)

def I10 : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → PlaneField}, IsNormalizedWPGFF h P →
    ∀ {p : Seed}, p.good → ∀ {V O : Window}, exitWindow V O →
    IsCompact (closure (points O)) → ∀ {S : Measure (PlaneRay × PlaneField)},
    AbsoluteExitLaw p V S → S.map Prod.snd = (P.prod volume).map (model 1 h) →
    ∃ K : Kernel (Fld O) PlaneRay, IsMarkovKernel K ∧
      Given S Prod.snd Prod.fst (fun T => K (restrictField O T)) ∧
      ∀ (U : Window) (m : ℂ → ℝ), properData U m → insideCompactly O U →
        Given (exitJoint p m V U) Prod.snd Prod.fst (fun T => K (restrictField O T))

def anchored (D : Set ℂ) (g : ℂ → ℂ) (a : ℂ → ℝ) (L : ℂ → ℂ → ℝ) :=
  PairLift D g L ∧ Lift D g a ∧
    ∀ z ∈ D, Tendsto (L z) (𝓝[≠] z) (𝓝 (a z))

def physMean (k : ℝ) (e : Side) (c : InteriorChart) (z : ℂ) :=
  e.sign * lam k + chi k * c.a (c.f z)

-- Match a short open tail *before* exit. The clocks for the two marks
-- must be precisely the clocks that identify their positions.
def finalTurn (c : InteriorChart) (B : Window) (L : ℂ → ℂ → ℝ)
    (x y : PlaneRay) : Prop :=
  let t := x.exitTime B
  let u := y.exitTime (c.image B)
  let X := oldLine x t
  let Y := oldLine y u
  ∃ σ : ℝ ≃o ℝ, σ t = u ∧ (∀ v ≤ t, c.f (X.pos v) = Y.pos (σ v)) ∧
    ∃ r < t, ∀ v ∈ Ioo r t, ∀ w ∈ Ioo v t,
      X.arg v w = Y.arg (σ v) (σ w) + L (Y.pos (σ v)) (Y.pos (σ w))

def I11 (k : ℝ) : Prop :=
  ∀ (e : Side) (c : InteriorChart) (B : Window) L, c.good →
    properData c.U (physMean k e c) → exitWindow B c.U →
    anchored (points c.V) c.g c.a L →
    let p := Seed.flow k 0 0
    let m := physMean k e c
    let J := exitJoint p m B c.U
    let W := exitJoint p (c.imageMean k m) (c.image B) c.V
    ∃ P : Measure (ExitPair c.U × ExitPair c.V), Coupling P J W ∧
      (∀ᵐ x ∂P, x.2.2 = c.write k x.1.2 ∧
        x.2.1.exitPath (c.image B) = (x.1.1.exitPath B).map (atInfinity c.f) ∧
        finalTurn c B L x.1.1 x.2.1) ∧
      Recovers P (fun x => x.1.1) (fun x => x.2.1) ∧
      Recovers P (fun x => x.2.1) (fun x => x.1.1)


/- Recordwise interfaces. The extra integer is the countable partition
   of the plane fibre by the lift removed in Ray.history. Keep the
   physical representative on each piece, on both the ray and field. -/
abbrev Rc := (ℝ × Ray) × ℤ × ℝ × (ℕ → ℕ)
abbrev Input (b : Background) := Fld b.U × Ray

structure Exp (Ω : Type) [MeasurableSpace Ω] where
  b : Background
  P : Measure Ω
  z : ℕ → ℂ
  θ : ℝ
  h : Ω → Fld b.U
  γ : Ω → ℕ → Ray
  T : Ω → ℝ
  s : Ω → ℝ
  i : Ω → ℕ → ℕ
  e : Side

namespace Exp
variable {Ω : Type} [MeasurableSpace Ω] (d : Exp Ω)
def rc (x : Ω) : Rc :=
  let V := around d.b.U (d.z 0)
  let γ := d.γ x 0
  let j := if V = ⊤ then (γ 0).index (min (d.T x) (Ray.endTime V γ 0)) else 0
  ((d.T x, Ray.history V γ (d.T x)), j, d.s x, d.i x)

def raw (x : Ω) : Input d.b := (d.h x, d.γ x 0)

def valid (k : ℝ) : Prop :=
  let V := around d.b.U (d.z 0)
  let X := fun x => d.γ x 0
  OrdinaryFamily d.b k d.P d.z (fun _ => d.θ) d.h d.γ ∧
  Ray.individual V d.P X d.T ∧
  Recovers d.P (Ray.markedRecord V X d.T) (fun x => (d.s x,d.i x))

def eligible (k : ℝ) (x : Ω) : Prop :=
  let a := Passage.ray d.b.U (d.z 0) (d.γ x 0) k d.θ
  d.s x < d.T x ∧ a.isolatedIn (a.I ∩ Iic (d.T x)) (d.s x) ∧
  a.pos (d.s x) ≠ d.z 0 ∧ Function.Injective (d.z ∘ d.i x) ∧
  (∀ n, d.i x n ≠ 0) ∧ a.approaching (d.s x) d.e (d.z ∘ d.i x)

def realTrial (k : ℝ) (j : ℕ) (r : Rc) (n : ℕ) (v w : Ray) : Prop :=
  let a := Passage.ray d.b.U (d.z 0) v k d.θ
  let b := Passage.ray d.b.U (d.z (r.2.2.2 n)) w k d.θ
  a.trial b k d.e r.1.1 (ball (a.pos r.2.2.1) (1 / ((j : ℝ) + 1)))

structure Plan where
  K : Kernel (Fld d.b.U) (ℕ → Ray)
  jf : Ray → ℕ → ℕ
  R : Kernel Rc (Input d.b)
  E : Set Rc
  A : ℕ → Set (Ray × Ray)

def prepared (k : ℝ) (j : ℕ) (p : d.Plan) : Prop :=
  IsMarkovKernel p.K ∧ Given d.P d.h d.γ p.K ∧
  (∀ᵐ g ∂d.P.map d.h, iIndepFun (fun i (w : ℕ → Ray) => w i) (p.K g)) ∧
  (∀ n, Measurable fun r => p.jf r n) ∧ (∀ r n, p.jf r n ≠ 0) ∧
  (∀ r, Function.Injective (p.jf r)) ∧
  (∀ᵐ x ∂d.P, d.eligible k x → p.jf (d.γ x 0) = d.i x) ∧
  IsMarkovKernel p.R ∧ Given d.P d.rc d.raw p.R ∧
  MeasurableSet p.E ∧ (∀ᵐ x ∂d.P, d.rc x ∈ p.E ↔ d.eligible k x) ∧
  (∀ n, MeasurableSet (p.A n)) ∧
  (∀ᵐ x ∂d.P, d.eligible k x → ∀ n,
    ((d.γ x 0, d.γ x (d.i x n)) ∈ p.A n ↔
      d.realTrial k j (d.rc x) n (d.γ x 0) (d.γ x (d.i x n)))) ∧
  (∀ᵐ r ∂d.P.map d.rc, r ∈ p.E → ∀ᵐ x ∂p.R r,
    p.jf x.2 = r.2.2.2 ∧ ∀ n, ∀ᵐ w ∂p.K x.1,
      ((x.2,w (p.jf x.2 n)) ∈ p.A n ↔
        d.realTrial k j r n x.2 (w (p.jf x.2 n))))

def prob (p : d.Plan) (x : Input d.b) (n : ℕ) :=
  p.K x.1 {w | (x.2,w (p.jf x.2 n)) ∈ p.A n}

end Exp

def I13 (k : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (d : Exp Ω), d.valid k →
    ∀ j : ℕ, ∃ p : d.Plan, d.prepared k j p

def trialDisk : Set ℂ := halfDisk 3

structure Frame (b : Background) where
  ρ : ℝ
  F : ℂ → ℂ
  a : ℂ → ℝ
  L : ℂ → ℂ → ℝ
  xs : ℕ → ℝ
  ys : ℕ → ℝ
  pos : ∀ n, 0 < ys n
  col : Fld b.U → Fld hWin

namespace Frame
variable {b : Background} (c : Frame b)
def aff (n : ℕ) (w : ℂ) : ℂ := (c.xs n : ℂ) + c.ys n * w
def cap (n : ℕ) := c.F ∘ c.aff n
def mark (n : ℕ) (v w : ℂ) := c.L (c.aff n v) (c.aff n w)
def scaled (n : ℕ) (h : Fld b.U) :=
  pullField (isConformal_affChart (c.xs n) (c.pos n)) (c.col h)
end Frame

namespace Exp
variable {Ω : Type} [MeasurableSpace Ω] (d : Exp Ω)

def fits (k : ℝ) (p : d.Plan) (r : Rc) (c : Frame d.b) : Prop :=
  let D := halfDisk (2*c.ρ)
  let z := d.z ∘ r.2.2.2
  0 < c.ρ ∧ ContinuousOn c.F (closure D) ∧ InjOn c.F (closure D) ∧
  DifferentiableOn ℂ c.F D ∧ MapsTo c.F (closure D) (points d.b.U) ∧
  anchored D c.F c.a c.L ∧ PairLift (closure D) c.F c.L ∧
  Tendsto c.xs atTop (𝓝 0) ∧ Tendsto c.ys atTop (𝓝 0) ∧
  Measurable c.col ∧
  (∀ᵐ x ∂p.R r,
    restrictField (win D) (c.col x.1) =
      coordField (win D) c.F c.a (chi k) (shift x.1 (d.θ * (Seed.flow k 0 0).σ))) ∧
  (∀ᶠ n in atTop, MapsTo (c.aff n) (closure trialDisk) (closure D) ∧
    c.cap n Complex.I = z n) ∧
  ∀ᵐ x ∂p.R r, let a := Passage.ray d.b.U (d.z 0) x.2 k d.θ
               r.1.1 ∈ a.I ∧ c.F 0 = a.pos r.2.2.1 ∧
               ∀ᶠ n in atTop, Disjoint (c.cap n '' trialDisk) (a.earlier r.1.1) ∧
                 readyBank a r.1.1 d.e (c.cap n) (c.mark n)

def goodFrame (k : ℝ) (p : d.Plan) (r : Rc) (c : Frame d.b) : Prop :=
  d.fits k p r c ∧
  let hR := nearFld_le (halfDisk c.ρ)
  ((p.R r).map (c.col ∘ Prod.fst)).trim hR ≪
    (gffLaw hWin (fun _ => d.e.sign * lam k)).trim hR

end Exp

def I9 (k : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (d : Exp Ω), d.valid k →
    ∀ j p, d.prepared k j p →
      ∀ᵐ r ∂d.P.map d.rc, r ∈ p.E → ∃ c, d.goodFrame k p r c

-- The reference kernel sees exactly the window sigma algebra of refSucc.
def refConditional (k : ℝ) (e : Side) (W : HField → Measure Ray) : Prop :=
  (∀ h, IsProbabilityMeasure (W h)) ∧
  ∀ B, MeasurableSet B → Measurable[nearFld trialDisk] (fun h => W h B) ∧
    ∀ A, MeasurableSet[nearFld trialDisk] A →
      (∫⁻ h in A, W h B ∂gffLaw hWin (fun _ => e.sign * lam k)) =
        wallLaw k e {x | moveI x.2 ∈ A ∧ x.1 ∈ B}

abbrev Code := (ℕ → Curve) × ℝ

def rationalWindow (V : Window) :=
  ∃ S : Finset (ℚ × ℚ × ℚ), points V =
    ⋃ q ∈ S, ball ((q.1 : ℂ) + (q.2.1 : ℂ)*Complex.I) (q.2.2 : ℝ)

def nestAt (V : ℕ → Window) (z : ℂ) (U : Set ℂ) : Prop :=
  (∀ m, rationalWindow (V m) ∧ z ∈ points (V m) ∧ IsConnected (points (V m)) ∧
    insideCompactly (V m) (V (m+1))) ∧ (⋃ m, points (V m)) = U

def smallTail (z : ℂ) (S : Set ℂ) : Prop :=
  ∃ a b r : ℚ, let q := (a : ℂ) + (b : ℂ)*Complex.I
               0 < r ∧ 10*(r : ℝ) < dist q z ∧ S ⊆ ball q (r : ℝ)

-- pos and other are the physical and wall positions, in that order.
-- Only two distinct times in the short tail are used to read the mark.
def exitCode (U : Window) (z : ℂ) (γ : Ray) (k θ : ℝ) (V : ℕ → Window)
    (phys wall : ℂ → ℂ) (corr : ℂ → ℂ → ℝ) (i : ℕ) (out : Code) (short : Prop) : Prop :=
  let b := Passage.ray U z γ k θ
  ∃ t : ℕ → ℝ, StrictMono t ∧
    (∀ m, t m ∈ b.I ∧ phys (b.pos (t m)) ∉ points (V m) ∧
      (∀ v ∈ b.I, v < t m → phys (b.pos v) ∈ points (V m)) ∧
      out.1 m = (Ray.front U z γ (t m)).map (atInfinity wall)) ∧
    let D := b.pos '' (b.I ∩ Ici (t i) ∩ ⋃ m, Iic (t m))
    let v := wall (b.pos (t i))
    let w := wall (b.pos (t (i+1)))
    out.2 = b.arg (t i) (t (i+1)) - corr v w ∧
      (short ↔ smallTail (phys z) (phys '' D) ∧ smallTail Complex.I (wall '' D))

def commonCode (b : Background) (k θ : ℝ) (e : Side) (z : ℂ)
    (g : ℂ → ℂ) (L : ℂ → ℂ → ℝ) (P Q : Measure Ray) : Prop :=
  ∃ V : ℕ → Window, nestAt V z (g '' trialDisk) ∧
    ∃ (X Y : ℕ → Ray → Code) (E F : ℕ → Set Ray),
      (∀ i, Measurable (X i) ∧ Measurable (Y i) ∧ MeasurableSet (E i) ∧ MeasurableSet (F i)) ∧
      (∀ᵐ v ∂P, ∀ i, exitCode b.U z v k θ V id (fun z => Classical.epsilon fun w => w ∈ closure trialDisk ∧ g w = z) L i (X i v) (v ∈ E i)) ∧
      (∀ᵐ w ∂Q, ∀ i, exitCode hWin Complex.I w k 0 V g id (fun _ _ => 0) i (Y i w) (w ∈ F i)) ∧
      (∀ i, (P.restrict (E i)).map (X i) = (Q.restrict (F i)).map (Y i)) ∧
      (∀ᵐ w ∂Q, (∃ T, (w,T) ∈ wallSet k e (Ioo (-1) 1)) → ∀ᶠ i in atTop, w ∈ F i) ∧
      ∀ i, ∃ M : Measure (Ray × Ray), M.map Prod.fst = P.restrict (E i) ∧
        M.map Prod.snd = Q.restrict (F i) ∧
        ∀ᵐ v ∂M, X i v.1 = Y i v.2 ∧ ((∃ T, (v.2,T) ∈ wallSet k e (Ioo (-1) 1)) →
          markedSuccess (Passage.ray b.U z v.1 k θ) k e g L)

def I12 (k : ℝ) : Prop :=
  ∀ e, ∃ W, refConditional k e W ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (d : Exp Ω), d.valid k → d.e = e →
      ∀ j p, d.prepared k j p →
        ∀ᵐ r ∂d.P.map d.rc, r ∈ p.E → ∀ c, d.goodFrame k p r c →
          ∀ᶠ n in atTop, ∀ᵐ x ∂p.R r,
            let l := r.2.2.2 n
            commonCode d.b k d.θ e (d.z l) (c.cap n) (c.mark n)
              ((p.K x.1).map (fun v => v l)) (W (c.scaled n x.1))

def I14 (k : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (d : Exp Ω), d.valid k →
    ∀ j p, d.prepared k j p →
    ∀ S : Set WallSample, MeasurableSet S → S ⊆ wallSet k d.e (Ioo (-1) 1) →
      0 < wallLaw k d.e S →
      ∀ᵐ r ∂d.P.map d.rc, r ∈ p.E →
        ∃ c, d.goodFrame k p r c ∧
          ∀ᵐ x ∂p.R r, ∀ᶠ n in atTop,
            refSucc k d.e S trialDisk (c.scaled n x.1) ≤ d.prob p x n


-- 15, the remaining divergence calculation. Keep the output in the
-- original experiment. No joint measurability of (record, chart, field)
-- is needed to prove an assertion about the already measurable prob.
def I15 (k : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (d : Exp Ω), d.valid k →
    ∀ j p, d.prepared k j p →
    ∀ S : Set WallSample, MeasurableSet S → S ⊆ wallSet k d.e (Ioo (-1) 1) →
      0 < wallLaw k d.e S →
      (∀ᵐ r ∂d.P.map d.rc, r ∈ p.E →
        ∃ c, d.goodFrame k p r c ∧
          ∀ᵐ x ∂p.R r, ∀ᶠ n in atTop,
            refSucc k d.e S trialDisk (c.scaled n x.1) ≤ d.prob p x n) →
      ∀ᵐ x ∂d.P, d.eligible k x → ∑' n, d.prob p (d.raw x) n = ∞

/-- The two clocks and the two records of a typical coupled pair match. -/
def clockOf (c : InteriorChart) (B : Window) (x y : PlaneRay) (σ : ℝ ≃o ℝ) : Prop :=
  σ (x.exitTime B) = y.exitTime (c.image B) ∧
    ∀ v ≤ x.exitTime B, c.f ((oldLine x (x.exitTime B)).pos v) =
      (oldLine y (y.exitTime (c.image B))).pos (σ v)

/-- The difference between the two lifted secants and the chart lift. -/
def secantGap (c : InteriorChart) (B : Window) (L : ℂ → ℂ → ℝ) (x y : PlaneRay)
    (σ : ℝ ≃o ℝ) (v w : ℝ) : ℝ :=
  let X := oldLine x (x.exitTime B)
  let Y := oldLine y (y.exitTime (c.image B))
  X.arg v w - (Y.arg (σ v) (σ w) + L (Y.pos (σ v)) (Y.pos (σ w)))


end IGBlueprint.Lib.N27_1.Q025
