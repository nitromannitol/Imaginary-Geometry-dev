import IGBlueprint.S27ArrivalData
import IGBlueprint.S25InteriorData
import IGBlueprint.S22Data
import IGBlueprint.Lib.N27_1Route
import IGBlueprint.Lib.N27_1Law
import IGBlueprint.Lib.N27_1Data
import IGBlueprint.Lib.N27_1Fields
import IGBlueprint.Lib.N25_6MaxCutTests
import IGBlueprint.Lib.N25_6ExitGroundedKernel
import IGBlueprint.Lib.N22_1CutContinuity
import IGBlueprint.Lib.N4_1Stage
import IGBlueprint.Lib.N37_3Opening
import IGBlueprint.Lib.N27_1TipCut
import IGBlueprint.Lib.N27_1CorridorFit
import IGBlueprint.Lib.N25_6AbsoluteChartLift
import IGBlueprint.Lib.N27_1CollarRef
import IGBlueprint.Lib.N27_1_SelectLabels
import IGBlueprint.Lib.N27_1_SelectKernel
import IGBlueprint.Lib.N27_1_LabelRegular
import IGBlueprint.Lib.N22_1ReverseAbsoluteExit
import IGBlueprint.S25Bank
import IGBlueprint.S24Data
import IGBlueprint.Lib.N37_3MushParams
import IGBlueprint.Lib.N27_1_FirstClear
import IGBlueprint.Lib.N27_1_CircleStop
import IGBlueprint.Lib.N27_1_StageLog
import IGBlueprint.Lib.N27_1_WallStage
import IGBlueprint.Lib.N27_1_FullGround
import IGBlueprint.Lib.N27_1_RecordBanks
import IGBlueprint.Lib.N27_1_RecordTurns
import IGBlueprint.Lib.N27_1_WallLevels
import IGBlueprint.Lib.N27_1_WallReady
import IGBlueprint.Lib.N27_1_MatchedObs
import IGBlueprint.Lib.N27_1_CrosscutWindow
import IGBlueprint.Lib.N27_1_DirectInside
import IGBlueprint.Lib.N27_1_KeepFoot
import IGBlueprint.Lib.N27_1_ClockLog
import IGBlueprint.Lib.N27_1_InverseRoute
import IGBlueprint.Lib.N27_1_DiscFiber

/-! Definitions shared by the pieces of the first half of node 27.1, word for word from
tasks/27.1/RootCheck.lean. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6

/-! ### Definitions, copied from the probes -/

def bankWindow (b : PlaneRay) (s : ℝ) := cutResidual WallU (s, b)

def bankFlank (b : PlaneRay) (s k : ℝ) (f : ℂ → ℂ) (a : ℂ → ℝ) : Prop :=
  Lift IGBlueprint.H f a ∧
  (∃ M : ℝ, ∀ᶠ z in 𝓝[IGBlueprint.H] (0 : ℂ),
    |b.mean (Seed.flow k 0 0) s (f z) - chi k * a z| ≤ M) ∧
  ∀ᶠ t : ℝ in 𝓝 0, t ≠ 0 →
    Tendsto (fun z => b.mean (Seed.flow k 0 0) s (f z) - chi k * a z)
      (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 (if t < 0 then -lam k else lam k))

def placedBank (b : PlaneRay) (s k : ℝ) (e : Side) (n : ℤ) (y : ℝ)
    (f : ℂ → ℂ) (a : ℂ → ℝ) : Prop :=
  let V := bankWindow b s
  y ∈ e.ray ∧ DifferentiableOn ℂ f IGBlueprint.H ∧ InjOn f IGBlueprint.H ∧
  MapsTo f IGBlueprint.H (points V) ∧ bankFlank b s k f a ∧
  (∀ᶠ t : ℝ in 𝓝 y, Tendsto a (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 ((n : ℝ)*fullTurn))) ∧
  (∀ᶠ t : ℝ in 𝓝 0, ∃ w ∉ points V, Tendsto f (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 w)) ∧
  (∀ᶠ t : ℝ in 𝓝 y, ∃ w ∉ points V, Tendsto f (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 w)) ∧
  Tendsto f (𝓝[IGBlueprint.H] (0 : ℂ)) (𝓝 (b.η s)) ∧
  Tendsto f (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 (-Complex.I)) ∧
  shortRoute f y

def wallView (k : ℝ) (r : ℝ × PlaneRay) (obs : Window) (f : ℂ → ℂ) (a : ℂ → ℝ)
    (T : Fld WallU) :=
  coordField obs f a (chi k) (restrictField (cutResidual WallU r) T)

def wallWordA (k : ℝ) (e : Side) (y : ℝ) := Word.one e (y/2) (k-4)

def OneObservation (k δ : ℝ) (e : Side) (μ : Measure WallSample) (w : Word)
    (obs : Window) (u : WallSample → Fld obs) (J : Set ℝ) : Prop :=
  ∃ L : Measure (WallSample × HField), IsProbabilityMeasure L ∧
    L.map Prod.fst = μ ∧ Equivalent (L.map Prod.snd) (w.field k) ∧
    (∀ᵐ x ∂L, u x.1 = restrictField obs x.2) ∧
    ∀ᵐ x ∂L, landsIn obs J (graphPath k w x.2) →
      x.1 ∈ wallSet k e (Ioo (-δ) δ)

open TipCut
def H253 (c : PlaneRay) (s : ℝ) (q : ℂ) (d : ℝ) (U : Region) (F : SphereMap)
    (k T : ℝ) (e : Side) (y : ℝ) (S : Set ℂ) : Prop :=
  IsCompact (frontAt c s) ∧ frontAt c s ⊆ IGBlueprint.H ∧
  IsComp (half \ pt '' cutSet (frontAt c s) q d) U ∧ Extended F half U ∧
  flowing k ∧ c.geometricTo T ∧ Continuous c.η ∧ Continuous c.U ∧
  s < T ∧ c.X s ∈ Ioo 0 fullTurn ∧ y ∈ e.ray ∧
  F (realPt 0) = pt (above c s) ∧ F (realPt y) = pt 0 ∧
  soleFiber F half (pt (above c s)) ∧ soleFiber F half (pt 0) ∧
  q ≠ above c s ∧ 0 < q.im ∧ (seg q d 1).re ≠ 0 ∧
  (∀ t ∈ Ioc (0 : ℝ) 1, seg q d t ∉ frontAt c s) ∧
  (∀ t ∈ Ioc s T, pt (above c t) ∈ U) ∧
  IsConnected S ∧ S ⊆ ball 0 2 ∧ pt '' S ⊆ U ∧ above c s ∈ closure S ∧ (0 : ℂ) ∈ closure S

def LaunchData (b : PlaneRay) (s k : ℝ) (f : ℂ → ℂ) (a : ℂ → ℝ) : Prop :=
  MapsTo f IGBlueprint.H (b.exterior s) ∧ b.X s ∈ Ioo 0 fullTurn ∧
  reciprocalDisk (b.trace s) s (b.inv s) ∧
  ∃ (o : Opening) (r₁ : ℝ) (g Gd : ℂ → ℂ) (R : ℝ) (δ θ : ℂ → ℝ),
    let D := IGBlueprint.H ∪ Complex.ofReal '' Ioo (-R) R
    o.a = b.lifted (Seed.flow k 0 0).ρ s ∧ o.valid ∧ o.unforced ∧ 0 < r₁ ∧
    (∀ t ∈ Ioo (-r₁) r₁, t ≠ 0 → t ∉ o.word.marks ∧
      o.word.heights k t = if t < 0 then -lam k else lam k) ∧
    0 < R ∧ DifferentiableOn ℂ g IGBlueprint.H ∧ InjOn g IGBlueprint.H ∧
    MapsTo g IGBlueprint.H N21_3.puncDisc ∧ ContinuousOn g D ∧
    DifferentiableOn ℂ Gd (ball 0 R) ∧ EqOn Gd g (ball 0 R ∩ IGBlueprint.H) ∧
    (∀ z ∈ ball (0 : ℂ) R, z.im = 0 → ‖Gd z‖ = 1) ∧ Gd 0 = cis o.a.w ∧
    (∀ z ∈ D, f z = localCoord (b.inv s) (g z)) ∧
    ContinuousOn f D ∧ MapsTo f D (points WallU) ∧
    ContinuousOn δ IGBlueprint.H ∧ (∀ z ∈ IGBlueprint.H, ArgOf (δ z) (g z)) ∧
    Lift IGBlueprint.H g θ ∧ Tendsto δ (𝓝[IGBlueprint.H] (0 : ℂ)) (𝓝 o.a.w) ∧
    Tendsto θ (𝓝[IGBlueprint.H] (0 : ℂ)) (𝓝 (o.a.w + π/2)) ∧
    (∀ z ∈ IGBlueprint.H, a z = exteriorPhase b s (f z) - 2 * δ z + θ z) ∧
    EqOn g (b.jCoord s ∘ f) IGBlueprint.H ∧
    ∃ l : ℝ, 0 < l ∧ deriv Gd 0 = (l : ℂ) * Complex.I * Gd 0

abbrev Rec := ℝ × PlaneRay

def ReadyAt (i : ℕ) (s : ℚ) (k : ℝ) (e : Side) (r : Rec)
    (y : ℝ) (f : ℂ → ℂ) (a : ℂ → ℝ) : Prop :=
  let b := r.2
  r.1 = s ∧ (∀ t, b.η t ∈ points (exhauster WallU i)) ∧
  IsCompact (b.trace s) ∧ b.trace s ⊆ closedBall 0 (1/2) ∧
  ∃ (c : PlaneRay) (j : ℤ) (q : ℂ) (d : ℝ) (U : Region) (F : SphereMap) (S : Set ℂ),
    b = (c.absolute s).addIndex j ∧ H253 c s q d U F k (c.exitTime tipBall) e y S ∧
    f = (fun z => localCoord F z - Complex.I) ∧
    placedBank b s k e (e.select (-1) 1) y f a ∧ LaunchData b s k f a

def Ready (i : ℕ) (s : ℚ) (k : ℝ) (e : Side) (r : Rec) :=
  ∃ y f a, ReadyAt i s k e r y f a

def I1 (k : ℝ) : Prop :=
  ∀ (e : Side) (P : ℕ → ℚ → Rec → Prop),
    (∀ i (s : ℚ), ∀ᵐ r ∂(wallLaw k e).map (wallCut i s), P i s r) →
    ∃ i s r, Ready i s k e r ∧ P i s r

def receives (e : Side) (f : ℂ → ℂ) (a : ℂ → ℝ) (x' x : ℝ) : Prop :=
  x' ∈ e.ray ∧ f x' + Complex.I = (x : ℂ) ∧
  (∃ (ρ : ℝ) (F : ℂ → ℂ), 0 < ρ ∧ DifferentiableOn ℂ F (ball (x' : ℂ) ρ) ∧
    EqOn F f (ball (x' : ℂ) ρ ∩ closure IGBlueprint.H) ∧
    ∃ l : ℝ, 0 < l ∧ deriv F (x' : ℂ) = (l : ℂ)) ∧
  Tendsto a (𝓝[IGBlueprint.H] (x' : ℂ)) (𝓝 (e.sign * fullTurn))

-- Same text as Lib.N27_1.regularLog (N27_1_ClockLog, card 134): replace it by the import once that file is on main.
-- Order along the whole matched open interval. No assumption on its terminal index.
def orderedPrefixes (s : ℝ) (b : PlaneRay) (f : ℂ → ℂ) (γ : Ray)
    (c : Curve) (t x' : ℝ) : Prop :=
  let I := {v | Ray.live WallU γ v}
  let D := I ∩ Ioi s
  Ray.consistent (exhauster WallU) γ ∧
  (∀ n, (γ n).admissibleTo (Ray.endTime WallU γ n)) ∧ regularLog WallU γ ∧
  s ∈ I ∧ Ray.atClock WallU γ s = b ∧
  t ∈ Ioc (0 : ℝ) 1 ∧ c.start = pt 0 ∧ c.run t = realPt x' ∧
  InjOn c.run (Icc 0 t) ∧ MapsTo c.run (Ioo 0 t) half ∧
  ∃ τ : ℝ → ℝ, StrictMonoOn τ D ∧ BijOn τ D (Ioo 0 t) ∧
    ∀ v ∈ D, Ray.atPoint hWin Complex.I γ v = f (value (c.run (τ v))) + Complex.I

def I2 (k : ℝ) : Prop :=
  ∀ i s e r y f a, ReadyAt i s k e r y f a →
    ∀ γ c t x' x, orderedPrefixes s r.2 f γ c t x' → receives e f a x' x →
      (Passage.ray hWin Complex.I γ k 0).terminalIndex x (e.select 0 1)

def I3 (k : ℝ) : Prop :=
  ∀ i s e r y f a, ReadyAt i s k e r y f a →
    ∀ (d : ℝ), 0 < d → ∀ (M : Fld WallU) (m : ℂ → ℝ),
    let V := cutResidual WallU r
    let w := wallWordA k e y
    Greenian V → points V = points WallU \ r.2.trace r.1 →
    r.2.grounded (Seed.flow k 0 0) (fun _ => e.sign * lam k) r.1 M →
    Harmonic (points V) m → Represents M (points V) m →
    ∃ (obs : Window) (I J : Set ℝ),
      oneObs y f a I obs ∧ (Corridor.mk hWin obs 0 y f a).fits V ∧
      (Corridor.mk hWin obs 0 y f a).matched k w m ∧ w.ready ∧
      IsOpen J ∧ y ∈ J ∧ J ⊆ interior (Corridor.mk hWin obs 0 y f a).contacts ∧
      (∀ x' ∈ J, ∃ x ∈ Ioo (-min d 2) (min d 2), receives e f a x' x) ∧
      (∃ ρ : ℝ, 0 < ρ ∧ ball (0 : ℂ) ρ ∩ IGBlueprint.H ⊆ points obs ∧
        Disjoint (Ioo (-ρ) ρ) J) ∧
      (∃ h : ℂ → ℂ, ContinuousOn h (closedBall 0 1) ∧ InjOn h (closedBall 0 1) ∧
        h (-1) = 0 ∧ h 1 = (y : ℂ) ∧ h '' ball 0 1 = points obs ∧
        points obs = InteractingSLE.WangWu.jordanIn (h '' sphere 0 1)) ∧
      Positive (paired k w) {z | landsIn obs J z.1}

def I4 (k : ℝ) : Prop :=
  ∀ (e : Side) (d : ℝ), 0 < d → ∀ i (s : ℚ),
    ∃ Q : Kernel Rec WallSample, IsMarkovKernel Q ∧ Given (wallLaw k e) (wallCut i s) id Q ∧
      ∀ᵐ r ∂(wallLaw k e).map (wallCut i s), Ready i s k e r →
        ∃ y obs f a J, (wallWordA k e y).ordered ∧
          Positive (paired k (wallWordA k e y)) {z | landsIn obs J z.1} ∧
          OneObservation k d e (Q r) (wallWordA k e y) obs (fun x => wallView k r obs f a x.2) J

def I5 (k : ℝ) : Prop :=
  ∀ (e : Side) (d : ℝ), 0 < d → ∃ W : Set WallSample, MeasurableSet W ∧
    ∀ᵐ x ∂wallLaw k e, x ∈ W ↔ x ∈ wallSet k e (Ioo (-d) d)

def I6 (k : ℝ) : Prop :=
  ∀ e J, IsOpen J → 0 ∈ J → WallTrial k e J

/- I4. Quantify the slice before choosing the chart. -/
def typical (k : ℝ) (e : Side) (d : ℝ) (x : WallSample) : Prop :=
  let γ := x.1
  Ray.consistent (exhauster WallU) γ ∧
  (∀ n, γ n ∈ N20_0.planeCont ∧ (γ n).admissibleTo (Ray.endTime WallU γ n)) ∧
  regularLog WallU γ ∧
  ∀ z ∈ Ioo (-d) d, |z| < 2 →
    Ray.rangeAt hWin Complex.I γ ⊆ ball 0 2 →
    Ray.lands hWin Complex.I γ (realPt z) →
    (Passage.ray hWin Complex.I γ k 0).terminalIndex z (e.select 0 1) →
    x ∈ wallSet k e (Ioo (-d) d)

def supported (i : ℕ) (s : ℚ) (r : Rec) (γ : Ray) : Prop :=
  ∀ l, let j := i+l
       let V := exhauster WallU j
       (γ j).stoppedAt V ∧ (s : ℝ) < Ray.endTime WallU γ j ∧
         (γ j).absolute s = r.2

structure Slice (k : ℝ) (e : Side) (d : ℝ) (i : ℕ) (s : ℚ) (r : Rec)
    (μ : Measure WallSample) : Prop where
  ground : wallGround k e r (μ.map Prod.snd)
  good : ∀ᵐ x ∂μ, typical k e d x ∧ supported i s r x.1
  tests : ∀ l, cutTested (Seed.flow k 0 0) (exhauster WallU (i+l)) r
    (μ.map (maxLevelRead (i+l)))

structure Choice (k d : ℝ) (e : Side) (r : Rec) (y : ℝ) (f : ℂ → ℂ) (a : ℂ → ℝ)
    (m : ℂ → ℝ) (obs : Window) (I J : Set ℝ) : Prop where
  window : oneObs y f a I obs
  fit : (Corridor.mk hWin obs 0 y f a).fits (cutResidual WallU r)
  aligned : (Corridor.mk hWin obs 0 y f a).matched k (wallWordA k e y) m
  ready : (wallWordA k e y).ready
  target : IsOpen J ∧ y ∈ J ∧ J ⊆ interior (Corridor.mk hWin obs 0 y f a).contacts
  read : ∀ x' ∈ J, ∃ x ∈ Ioo (-min d 2) (min d 2), receives e f a x' x
  launch : ∃ ρ : ℝ, 0 < ρ ∧ ball (0 : ℂ) ρ ∩ IGBlueprint.H ⊆ points obs ∧ Disjoint (Ioo (-ρ) ρ) J
  disk : ∃ h : ℂ → ℂ, ContinuousOn h (closedBall 0 1) ∧ InjOn h (closedBall 0 1) ∧
    h (-1) = 0 ∧ h 1 = (y : ℂ) ∧ h '' ball 0 1 = points obs ∧
    points obs = InteractingSLE.WangWu.jordanIn (h '' sphere 0 1)
  mass : Positive (paired k (wallWordA k e y)) {z | landsIn obs J z.1}

structure Joint (k : ℝ) (e : Side) (r : Rec) (y : ℝ) (f : ℂ → ℂ) (a : ℂ → ℝ)
    (obs : Window) (μ : Measure WallSample) (L : Measure (WallSample × HField)) : Prop where
  prob : IsProbabilityMeasure L
  fst : L.map Prod.fst = μ
  snd : Equivalent (L.map Prod.snd) ((wallWordA k e y).field k)
  read : ∀ᵐ z ∂L, wallView k r obs f a z.1.2 = restrictField obs z.2

structure Cap where
  l : ℕ
  o : Opening
  N : Nest
  B : Launch

def Cap.ok (p : Cap) (k : ℝ) (e : Side) (i : ℕ) (s : ℚ) (r : Rec)
    (y : ℝ) (f : ℂ → ℂ) (a : ℂ → ℝ) (obs : Window) : Prop :=
  p.o.a = r.2.lifted (Seed.flow k 0 0).ρ s ∧ p.o.usable p.N ∧ p.o.unforced ∧
  p.B.valid p.N ∧ p.o.model.matchesOn p.N k p.B ∧ p.B.word = wallWordA k e y ∧
  MapsTo (localCoord (r.2.inv s) ∘ p.o.f) (closure (points p.N.outer.inside))
    (points (exhauster WallU (i+p.l))) ∧
  (∀ z ∈ closure (points p.N.inner.inside), localCoord (r.2.inv s) (p.o.f z) =
    f (value (p.B.embed (pt z)))) ∧
  ∀ x : ExitPair WallU, x.1.absolute s = r.2 → ∀ H : HField,
    wallView k r obs f a x.2 = restrictField obs H →
    (p.o.fromExit p.N (Seed.flow k 0 0) s x).2 = p.B.localField p.N k H

def Cap.reads (p : Cap) (k : ℝ) (i : ℕ) (s : ℚ) (x : WallSample) (c : Curve) :=
  (p.o.fromExit p.N (Seed.flow k 0 0) s (maxLevelRead (i+p.l) x)).1 = p.B.segment p.N c

def Cap.hit (p : Cap) (c : Curve) := c.firstTime (p.B.embed '' p.N.inner.edge.trace)

def Landing (obs : Window) (J : Set ℝ) (c : Curve) (t x' : ℝ) :=
  t ∈ Ioc (0 : ℝ) 1 ∧ x' ∈ J ∧ c.run t = realPt x' ∧ c.run '' Ioo 0 t ⊆ pt '' points obs

-- 4.06 retained Jordan disk, reflection, w1 observation_mapped_caps_window
-- 4.07 cofinality via exists_sheared_prefix and cap_cut_between
def chartCaps (p : Set Cap) (G : SphereMap) (ε : ℝ) : Prop :=
  ∀ q : ℚ × ℚ × ℕ × ℕ, N37_3Mu.GoodM (Ioo (-ε) ε) q.1 q.2.1 q.2.2.1 →
    ∃ b ∈ p, b.B.embed '' closure (onSphere b.N.inner.inside) =
      G '' closure (onSphere (N37_3Mu.pNest q).inner.inside) ∧
      b.B.embed '' b.N.inner.edge.trace = G '' (N37_3Mu.pNest q).inner.edge.trace

open QuantumZipper in
def flatMap (obs : Window) (J : Set ℝ) (G : SphereMap) (ε : ℝ) : Prop :=
  0 < ε ∧ G (pt 0) = pt 0 ∧ ContinuousOn G (closure half) ∧ InjOn G (closure half) ∧
  G '' closure half = pt '' closure (points obs) ∧
  SupercriticalConformalCovariance.IsConformalBijection (localCoord G) IGBlueprint.H (points obs) ∧
  ∀ u ∈ Ioo (-ε) ε, G (realPt u) ∉ realPt '' J

def Starts (k : ℝ) (i : ℕ) (s : ℚ) (r : Rec) (γ : Ray) (c : Curve) (t : ℝ) :=
  (∀ j, (γ j).admissibleTo (Ray.endTime WallU γ j)) ∧
  Ray.consistent (exhauster WallU) γ ∧ regularLog WallU γ ∧
  supported i s r γ ∧ c.start = pt 0 ∧ c.trace ⊆ closure half ∧
  InjOn c.run (Icc 0 t) ∧ MapsTo c.run (Ioo 0 t) half ∧
  (Seed.flow k 0 0).good

def PartialMatch (s : ℚ) (f : ℂ → ℂ) (γ : Ray) (c : Curve) (v u : ℝ) : Prop :=
  (s : ℝ) < v ∧ Ray.live WallU γ v ∧
  ∃ τ : ℝ → ℝ, StrictMonoOn τ (Ioc (s : ℝ) v) ∧ BijOn τ (Ioc (s : ℝ) v) (Ioc 0 u) ∧
    ∀ z ∈ Ioc (s : ℝ) v, Ray.atPoint hWin Complex.I γ z = f (value (c.run (τ z))) + Complex.I


end IGBlueprint.Lib.N27_1.Q025
