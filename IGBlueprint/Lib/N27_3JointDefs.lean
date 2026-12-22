import IGBlueprint.Lib.N27_3Defs
import IGBlueprint.S27ArrivalData
import IGBlueprint.Arrivals
import IGBlueprint.Capacity
import IGBlueprint.S25Germ
import IGBlueprint.S25Interior
import IGBlueprint.S04Local
import IGBlueprint.Lib.N27_1_WallReflect
import IGBlueprint.Lib.N27_4GateReady

/-! Definitions shared by the ten pieces of `indexedJoint` (27.3). -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

variable {k : ℝ}

def DiskList (V : Window) (L : Set Window) : Prop :=
  L.Countable ∧
  (∀ U ∈ L, IsCompact (closure (points U)) ∧ closure (points U) ⊆ points V ∧
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f D ∧ ContinuousOn f (closure D) ∧
      InjOn f (closure D) ∧ f '' D = points U) ∧
  ∀ K : Set ℂ, IsCompact K → IsConnected K → K ⊆ points V →
    ∃ U ∈ L, K ⊆ points U

abbrev CutCode := Fin 2 → ℚ × ℕ

abbrev Store (U : Window) := Reports 2 × Fld U

def cuts (U : Window) (z : Fin 2 → ℂ) (c : CutCode) (y : Fin 2 → Ray) :
    Schedule 2 2 :=
  fun i => ⟨i, .cut (min ((c i).1 : ℝ)
    (Ray.endTime (around U (z i)) (y i) (c i).2)), true⟩

variable {Ω : Type} [MeasurableSpace Ω]

def Saved (d : Background) (P : Measure Ω) [IsProbabilityMeasure P]
    (z : Fin 2 → ℂ) (h : Ω → Fld d.U) (γ : Ω → Fin 2 → Ray)
    (c : CutCode) (R : Ω → Store d.U) (M : Ω → Fld d.U) : Prop :=
  let A := fun x => Schedule.outside d.U z (γ x) (cuts d.U z c (γ x))
  let Z := fun x => Schedule.record d.U z (γ x) (cuts d.U z c (γ x)) .all
  let Y := fun x => h x - M x
  Measurable R ∧ R =ᵐ[P] (fun x => (Z x,d.gauge.pin (M x))) ∧
  SplitMean d P (readSigma P R) h A M ∧ AEMeasurable Y P ∧
  ∀ᵐ x ∂P, A x ≤ d.U → Greenian (A x) →
    ∀ (m₀ : Fld d.U) (m : ℂ → ℝ), Harmonic (points (A x)) m →
      Represents m₀ (points (A x)) m →
      (condDistrib Y R P (R x)).map (fun y => restrictField (A x) (y + m₀)) =
        gffLaw (A x) m

def ChartCodes : Prop :=
  ∀ {X : Type} [MeasurableSpace X] (U : X → Set ℂ) (a : ℂ),
    (∀ x, IsOpen (U x) ∧ IsConnected (U x) ∧ IsSimplyConnected (U x) ∧
      U x ≠ univ ∧ a ∈ U x) →
    (∀ K : Set ℂ, IsCompact K → MeasurableSet {x | K ⊆ U x}) →
    ∃ F G : X → ℂ → ℂ,
      Measurable (fun p : X × ℂ => F p.1 p.2) ∧
      Measurable (fun p : X × ℂ => G p.1 p.2) ∧
      ∀ x, DifferentiableOn ℂ (F x) D ∧ BijOn (F x) D (U x) ∧
        InvOn (G x) (F x) D (U x) ∧ F x 0 = a

def FlatTransition : Prop :=
  ∀ (b : PlaneRay) (s : ℝ) (f : ℂ → ℂ) (o : Opening),
    reciprocalDisk (b.trace s) s (b.inv s) →
    DifferentiableOn ℂ f H → InjOn f H → MapsTo f H (b.exterior s) →
    (∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ∃ q ∈ b.trace s, Tendsto f (𝓝[H] (t : ℂ)) (𝓝 q)) →
    Tendsto (b.jCoord s ∘ f) (𝓝[H] (0 : ℂ)) (𝓝 (cis o.a.w)) →
    0 < o.z.im →
    ∃ r > 0, ∃ q : ℂ → ℂ, DifferentiableOn ℂ q (H ∪ Metric.ball 0 r) ∧
      EqOn q (o.inv ∘ b.jCoord s ∘ f) H ∧ q 0 = 0 ∧ MapsTo q H H ∧
      InjOn q (H ∪ Complex.ofReal '' Ioo (-r) r) ∧
      StrictMonoOn (fun t : ℝ => (q t).re) (Ioo (-r) r) ∧
      ∀ t ∈ Ioo (-r) r, (q t).im = 0 ∧ ∃ d : ℝ, 0 < d ∧ deriv q t = (d : ℂ)

def baseLaunch : Launch := ⟨Word.bare,id,fun _ => 0⟩

def OwnTests (k : ℝ) : Prop :=
  ∀ N : Nest, N.valid →
    ∃ G : Fld N.middle.inside → Curve, Measurable G ∧
      (∀ B : Launch, B.valid N → baseLaunch.matchesOn N k B →
        ∀ᵐ p ∂paired k B.word, G (B.localField N k p.2) = B.segment N p.1) ∧
      ∀ {Ω' : Type} [MeasurableSpace Ω'] (d : Background) (P : Measure Ω')
        (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ) (h : Ω' → Fld d.U) (γ : Ω' → Fin 2 → Ray),
        OrdinaryFamily d k P z θ h γ → ∀ (i : Fin 2) (s : ℚ) (j : ℕ)
        (w : ℂ) (r x : ℝ) (T : Set (Curve × Fld N.middle.inside)),
        (∀ᵐ y ∂baseLaunch.experiment N k, y ∈ T) →
        ∀ᵐ ω ∂P,
          let U := around d.U (z i)
          let p := Seed.flow k 0 0
          let e := γ ω i j
          let o : Opening := ⟨e.lifted p.ρ s,w,r,x⟩
          let y := o.fromExit N p s (e,moveField U (z i) (θ i * p.σ) (h ω))
          (s : ℝ) < Ray.endTime U (γ ω i) j → o.usable N → o.unforced →
          baseLaunch.matchesOn N k o.model →
          MapsTo (localCoord (e.inv s) ∘ o.f)
            (closure (points N.outer.inside)) (points (exhauster U j)) →
          G y.2 = y.1 ∧ y ∈ T

def CollarTest : Prop :=
  ∀ {Ω' : Type} [MeasurableSpace Ω'] (P : Measure Ω') [IsProbabilityMeasure P]
    (r : ℝ), 0 < r → ∀ A B : Ω' → Fld (hCap r), Measurable A → Measurable B →
    ∀ g : Ω' → ℂ → ℝ,
      ∃ S : Set (Fld (hCap r)), MeasurableSet S ∧
        (∀ᵐ y ∂(gffLaw hWin (fun _ => 0)).map (restrictField (hCap r)), y ∈ S) ∧
        ∀ᵐ x ∂P, A x ∈ S → B x ∈ S → Harmonic (halfDisk r) (g x) →
          (∀ ψ : Test (hCap r), (A x - B x) ψ = ∫ z, g x z * ψ z) →
          oddAcross r (g x)

structure Panel (U : Window) where
  c : CutCode
  g : GatePair
  W : Window
  C : Store U → GateChart
  J : Store U × Fld U → Fld W
  S : Set (Store U × HField)
  cap : ∀ r, (C r).cap = W
  into : W ≤ hWin
  mapM : Measurable (fun p : Store U × ℂ => (C p.1).map p.2)
  argM : Measurable (fun p : Store U × ℂ => (C p.1).arg p.2)
  turnM : Measurable (fun p : Store U × ℂ × ℂ => (C p.1).turn p.2.1 p.2.2)
  readM : Measurable J
  testM : MeasurableSet S

def Track (k x θ : ℝ) (C : GateChart) (a : Passage) (u r : ℝ)
    (p : ℝ → ℂ) : Prop :=
  u < r ∧ ContinuousOn p (Icc u r) ∧ InjOn p (Icc u r) ∧ p u = (x : ℂ) ∧
  Icc u r ⊆ a.I ∧ MapsTo p (Ioc u r) (points C.cap) ∧
  (∀ i ∈ Ioc u r, C.map (p i) = a.pos i) ∧
  ∃ L : ℝ → ℝ → ℝ, liftedSecants (Icc u r) p L ∧
    (∀ i ∈ Ioc u r, L u i = (p i - p u).arg) ∧
    ∀ i ∈ Ioo u r, ∃ N ∈ 𝓝 i, ∀ v ∈ N, ∀ w ∈ N, v < w →
      a.offset + chi k * a.arg v w =
        -θ * chi k + chi k * (L v w + C.turn (p v) (p w))

def initialArc (p : ℝ → ℂ) (u r : ℝ) : Curve :=
  Curve.ofFun (fun v => pt (p (u + (r-u)*v)))

def ExteriorStart (p q : ℝ → ℂ) (u v T s t : ℝ) : Prop :=
  let K := p '' Icc u s ∪ q '' Icc v t
  ¬ Bornology.IsBounded (connectedComponentIn (H \ K) (p T))

def Usable {U V : Window} (k : ℝ) (P : Measure Ω) [IsProbabilityMeasure P]
    (R : Ω → Store U) (Y : Ω → Fld U) (w : Panel U) (x : Ω)
    (h : Fld V) (a b : Passage) (u r v n T s t : ℝ) (p q : ℝ → ℂ) : Prop :=
  let i := R x
  let C := w.C i
  let g := w.g
  g.valid k ∧ C.good V ∧
  (∀ H' : HField, restrictField w.W H' = w.J (i,Y x) →
    coordField C.cap C.map C.arg (chi k) h = restrictField C.cap H') ∧
  (condDistrib Y R P i).map (fun y => w.J (i,y)) ≪
    g.steps.law.map (restrictField w.W) ∧
  (∀ᵐ H' ∂g.steps.law, (i,H') ∈ w.S) ∧
  Track k g.x g.α C a u r p ∧ Track k g.y g.β C b v n q ∧
  ExteriorStart p q u v T s t ∧
  ∀ H' : HField, (i,H') ∈ w.S → restrictField w.W H' = w.J (i,Y x) →
    (initialArc p u r).Prefix (g.steps.line k g.x g.α H') ∧
    (initialArc q v n).Prefix (g.steps.line k g.y g.β H')

def RegularLine (x : ℝ) (c : Curve) : Prop :=
  c.Simple ∧ c.start = realPt x ∧ c.trace ⊆ closure half ∧
    ∀ t ∈ Ico (0 : ℝ) 1, c.run t ≠ pole

def Clock (p : ℝ → ℂ) (u r : ℝ) (A : Passage) (j : ℝ → ℝ) : Prop :=
  j u = 0 ∧ StrictMonoOn j (Icc u r) ∧ ContinuousOn j (Icc u r) ∧
    ∀ y ∈ Icc u r, A.pos (j y) = p y

end IGBlueprint.Lib.N27_3
