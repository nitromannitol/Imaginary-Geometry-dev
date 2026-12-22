import IGBlueprint.Lib.N11_1FinRow
import IGBlueprint.Lib.N11_1FinMeanB
import IGBlueprint.Lib.N11_1FinCur
import IGBlueprint.Lib.N11_1FinAffB
import IGBlueprint.Lib.N2_8

/-! # Node 11.1: the remaining statements

`N11_1FinAsm` proves the frozen statement from the seven propositions `Start`, `PhaseOne`, `Step`, `Finish`,
`CapDensity`, `Readout`, `Uniform`, `Unvisited`, `Matched` of this file. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N11_1FinDefs

open IGBlueprint IGBlueprint.Lib.N11_1FinCov IGBlueprint.Lib.N11_1FinRail IGBlueprint.Lib.N11_1FinGeo
open IGBlueprint.Lib.N11_1FinAff (Pos af)
open IGBlueprint.Lib.N11_1FinRec (Late tested)
open IGBlueprint.Lib.N11_1FinCur (cutE)
open IGBlueprint.Lib.N11_1FinKer (offCov)
open IGBlueprint.Lib.N4_1Parts (Traced)

/-! ### The observations in the gates -/

/-- The observed part of a gate, on the side of the cap. -/
def slab : Window := ⟨box (Ioo 1 3) 0 1, isOpen_box isOpen_Ioo 0 1⟩

/-- One field for each gate. -/
abbrev Row (n : ℕ) := Fin n → Fld slab

variable {n : ℕ}

/-- The lift of the argument of the derivative of the gate `i`, zero on its lower side. -/
def lf (P : Partition n) (i : Fin n) : ℂ → ℝ := Classical.epsilon (Lft (gp P i))

/-- The field in the coordinates of the gates. -/
def obs (k : ℝ) (P : Partition n) (h : HField) : Row n := fun i =>
  coordField slab (gp P i) (lf P i) (chi k) h

/-- The law of the observation before the curve. -/
def initial (k : ℝ) (P : Partition n) : Measure (Row n) := (P.d.w.field k).map (obs k P)

/-- The confined records together with the observation. -/
def joint (k : ℝ) (P : Partition n) (S : PrefixStop) : Measure (Curve × Row n) :=
  ((coupled k P.d.w).restrict {p | P.confined S p.1.path}).map
    fun p => (P.read S p.1.path, obs k P p.2)

/-- The transfer of a test through the gate `i`. -/
def pushT (P : Partition n) (i : Fin n) (φ : Test slab) : HTest :=
  Classical.epsilon fun ψ : HTest => tsupport ψ ⊆ gp P i '' points slab ∧
    ∀ z ∈ points slab, ψ (gp P i z) * ‖deriv (gp P i) z‖ ^ 2 = φ z

/-- A countable family of tests. -/
def qt (c : (ℕ × ℕ) →₀ ℚ) : Test slab := c.sum fun j r => (r : ℝ) • LQGMetric.distGen slab j

/-! ### Two launches of one half-plane -/

/-- Two words with maps `f` of the half-plane into itself, lifts `a` of the arguments of the derivatives,
boundary values `b` on a set `G` of genuine boundary points and a finite set `M` which separates the
components of `G`. -/
structure Twin where
  w : Bool → Word
  f : Bool → ℂ → ℂ
  a : Bool → ℂ → ℝ
  b : Bool → ℝ → ℝ
  G : Set ℝ
  M : Finset ℝ

namespace Twin

structure Ok (s : Twin) (k : ℝ) : Prop where
  ready : ∀ t, (s.w t).ready
  diff : ∀ t, DifferentiableOn ℂ (s.f t) IGBlueprint.H
  inj : ∀ t, InjOn (s.f t) IGBlueprint.H
  maps : ∀ t, MapsTo (s.f t) IGBlueprint.H IGBlueprint.H
  lift : ∀ t, Lift IGBlueprint.H (s.f t) (s.a t)
  op : IsOpen s.G
  zero : (0 : ℝ) ∈ s.G
  base : ∀ t, s.b t 0 = 0
  ext : ∀ t, ∀ x ∈ s.G, Tendsto (s.f t) (𝓝[IGBlueprint.H] (x : ℂ)) (𝓝 ((s.b t x : ℝ) : ℂ))
  mono : ∀ t, StrictMonoOn (s.b t) s.G
  arg : ∀ t, ∀ x ∈ s.G, Tendsto (s.a t) (𝓝[IGBlueprint.H] (x : ℂ)) (𝓝 0)
  heights : ∀ x ∈ s.G, ∀ᶠ y in 𝓝[≠] x,
    (s.w false).heights k (s.b false y) = (s.w true).heights k (s.b true y)
  off : ∀ m ∈ s.M, m ∉ s.G
  gaps : ∀ x ∈ s.G, ∀ y ∈ s.G, x < y → Icc x y ⊆ s.G ∨ ∃ m ∈ s.M, x < m ∧ m < y

/-- The field in the common coordinate. -/
def read (s : Twin) (k : ℝ) (t : Bool) (h : HField) : HField :=
  coordField hWin (s.f t) (s.a t) (chi k) h

/-- The half-plane with its genuine boundary points. -/
def dom (s : Twin) : Set ℂ := IGBlueprint.H ∪ Complex.ofReal '' s.G

/-- The launch with its boundary values. -/
def E (s : Twin) (t : Bool) (z : ℂ) : ℂ := if 0 < z.im then s.f t z else ((s.b t z.re : ℝ) : ℂ)

/-- Every part of the first curve which stays in the common domain is followed by the second. -/
def follows (s : Twin) (t : Bool) (a b : Stage) : Prop :=
  ∀ S : ℝ≥0, (S : ℝ≥0∞) < a.life → a.track S ⊆ s.E t '' s.dom →
    ∃ φ : ℝ≥0 → ℝ≥0, φ 0 = 0 ∧ StrictMonoOn φ (Icc 0 S) ∧ ContinuousOn φ (Icc 0 S) ∧
      (φ S : ℝ≥0∞) < b.life ∧
      ∀ u ≤ S, ∃ z ∈ s.dom, s.E t z = a.η u ∧ s.E (!t) z = b.η (φ u)

/-- A joint law of the two experiments with the same field in the common coordinate. The marginals need
only be absolutely continuous. -/
structure Joined (s : Twin) (k : ℝ) (J : Measure ((Stage × HField) × (Stage × HField))) : Prop where
  prob : IsProbabilityMeasure J
  left : J.map Prod.fst ≪ coupled k (s.w false)
  right : J.map Prod.snd ≪ coupled k (s.w true)
  same : ∀ᵐ p ∂J, s.read k false p.1.2 = s.read k true p.2.2

/-- The two curves agree in the common domain. -/
def Agree (s : Twin) (k : ℝ) : Prop :=
  ∀ J, s.Joined k J → ∀ᵐ p ∂J, s.follows false p.1.1 p.2.1 ∧ s.follows true p.2.1 p.1.1

end Twin

/-- The two launches of a comparison. The common coordinate is that of the cores after a change `m` of the
half-plane which puts a common target, or a point of the gate before both targets, at infinity. -/
structure Starts (C : Comparison n) (s : Twin) (m : SphereMap) : Prop where
  word : ∀ t, s.w t = (C.A t).d.w
  bij : BijOn m half half
  bij' : BijOn m (closure half) (closure half)
  cont : ContinuousOn m (closure half)
  zero : m (pt 0) = pt 0
  map : ∀ t, ∀ z ∈ IGBlueprint.H, pt (s.f t z) = (C.A t).core (m (pt z))
  wall : ∀ t, ∀ x ∈ s.G, realPt (s.b t x) = (C.A t).core (m (realPt x))
  gen : ∀ t, ∀ p ∈ closure half \ half, (C.A t).core (m p) ∉ (C.A t).wall →
    (∃ x ∈ s.G, p = realPt x) ∨ (p = pole ∧ ∀ t', (C.A t').core (m pole) = pole)

/-- (1) A comparison has its two launches. Deterministic. -/
def Start : Prop := ∀ (k δ B : ℝ) (n N : ℕ), ordinary k → 0 < δ → ∀ C : Comparison n, C.valid N B δ →
  ∃ s m, s.Ok k ∧ Starts C s m

/-- (2) Agreement when the genuine boundary points form an interval: 4.1 on an exhaustion by nests. -/
def PhaseOne : Prop := ∀ (k : ℝ) (s : Twin), ordinary k → s.Ok k → s.G.OrdConnected → s.Agree k

/-- (3) Agreement in general: restart at the first landing on another component. -/
def Step : Prop := PhaseOne → ∀ (k : ℝ) (s : Twin), ordinary k → s.Ok k → s.Agree k

/-- (4) Agreement of the curves gives the same records. -/
def Finish : Prop := ∀ (k δ B : ℝ) (n N : ℕ), ordinary k → 0 < δ → ∀ C : Comparison n, C.valid N B δ →
  ∀ s m, s.Ok k → Starts C s m → ∀ J, s.Joined k J →
    (∀ᵐ p ∂J, s.follows false p.1.1 p.2.1 ∧ s.follows true p.2.1 p.1.1) →
    ∀ᵐ p ∂J, ((C.A false).confined C.S p.1.1.path ↔ (C.A true).confined C.S p.2.1.path) ∧
      ((C.A false).confined C.S p.1.1.path →
        (C.A false).read C.S p.1.1.path = (C.A true).read C.S p.2.1.path)

/-- (5) The initial fields on the common side and in the gates differ by a density of the gates. -/
def CapDensity : Prop := ∀ (k δ B : ℝ) (n N : ℕ), ordinary k → 0 < δ → ∀ C : Comparison n,
  C.valid N B δ → ∀ s m, s.Ok k → Starts C s m → ∃ D : Row n → ℝ≥0∞, Pos D ∧
    ((C.A true).d.w.field k).map (fun h => (s.read k true h, obs k (C.A true) h)) =
      (((C.A false).d.w.field k).map fun h => (s.read k false h, obs k (C.A false) h)).withDensity
        fun p => D p.2

/-! ### The laws of the observation given a record -/

structure Fine (w : Word) (a : Stage) : Prop where
  traced : Traced w a
  reg : N11_1FinHit.Reg a
  simple : N2_8.SimpleStage a

/-- `Q` is the law of the observation after the record `e`: Gaussian, with the covariance of the zero
boundary field off the record and with means which are limits of the active means at late times. -/
structure Ended (k : ℝ) (P : Partition n) (e : Curve) (Q : Measure (Row n)) : Prop where
  prob : IsProbabilityMeasure Q
  half : e.trace ⊆ closure half
  off : Disjoint (e.map P.core).trace P.excluded
  run : ∃ (a : Stage) (T : ℝ≥0∞), Fine P.d.w a ∧ T ≤ a.life ∧ e.map P.core = cutE a T ∧
    (∀ (i : Fin n) (c : (ℕ × ℕ) →₀ ℚ), Integrable (fun y : Row n => y i (qt c)) Q ∧
      ∃ s, Late {gp P i rCenter} a T s ∧
        Tendsto (fun j => tested k P.d.w a (pushT P i (qt c)) (s j) -
          chi k * ∫ z, lf P i z * qt c z) atTop (𝓝 (∫ y, y i (qt c) ∂Q))) ∧
    ∀ c : Fin n → (ℕ × ℕ) →₀ ℚ, ∫ y, Complex.exp (Complex.I * ((∑ i, y i (qt (c i)) : ℝ) : ℂ)) ∂Q =
      charGaussian (∑ i, ∫ y, y i (qt (c i)) ∂Q)
        (⨅ j : ℕ, offCov a (min T (j : ℝ≥0∞)).toNNReal (∑ i, pushT P i (qt (c i))))

/-- (6) The conditional law of the observation given the record. -/
def Readout : Prop := ∀ (k δ B : ℝ) (n N : ℕ), ordinary k → 0 < δ → ∀ (P : Partition n) (S : PrefixStop),
  P.valid N B δ → S.Valid →
    NullMeasurableSet {c | P.confined S c} (chordal k P.d.w) ∧
    AEMeasurable (P.read S) ((chordal k P.d.w).restrict {c | P.confined S c}) ∧
    Ended k P (Curve.const (pt 0)) (initial k P) ∧
    ∃ Q : Kernel Curve (Row n), IsMarkovKernel Q ∧
      joint k P S = (P.records k S).compProd Q ∧ ∀ᵐ e ∂P.records k S, Ended k P e (Q e)

/-! ### Which gates see the record -/

/-- The common part of the physical domain with the gates. -/
def cm (P : Partition n) : Set ℂ :=
  fc P.d '' {z | pt z ∈ P.common} ∪ ⋃ i, gf P i '' box (Ioo (-(7 / 2)) (7 / 2)) 0 1

/-- The open neighborhood of the levels of the gates. -/
def zo (P : Partition n) (R : ℝ) : Set ℂ :=
  {z | ∃ i, |Real.log ‖z‖ - Real.log ‖gf P i rCenter‖| < R}

/-- The gates which are connected to the record within the levels. -/
def vis (P : Partition n) (R : ℝ) (c : Curve) : Set (Fin n) :=
  {i | ¬ Disjoint (pt '' connectedComponentIn (cm P ∩ zo P R) (gf P i rCenter)) c.trace}

/-- Independent: `Q` in the gates of `I`, `Z` in the other gates. -/
def mix (I : Set (Fin n)) (Q Z : Measure (Row n)) : Measure (Row n) :=
  (Q.prod Z).map fun p i => if i ∈ I then p.1 i else p.2 i

/-- The observation in the gates of `I` only. -/
def cutI (I : Set (Fin n)) (Q : Measure (Row n)) : Measure (Row n) :=
  Q.map fun y i => if i ∈ I then y i else 0

/-- The accesses on the rails of the gates have the same readings. -/
def SameRails (P P' : Partition n) : Prop :=
  ∀ i, ∀ z ∈ withRails \ rect, P.d.sameReading P'.d (P.gate i z) (P'.gate i z)

/-- (7) Uniform comparison. Deterministic. -/
def Uniform : Prop := ∀ (k δ B : ℝ) (n N : ℕ), ordinary k → 0 < δ → 0 < B → ∃ c : ℝ, 0 < c ∧
  ∀ P P' : Partition n, P.valid N B δ → P'.valid N B δ → (∀ i, EqOn (P.place i) (P'.place i) withRails) →
    SameRails P P' → ∀ e e' Q Q', Ended k P e Q → Ended k P' e' Q' → c ≤ af Q Q'

/-- (8) The gates which do not see the record are independent and unchanged up to `ε`. Deterministic. -/
def Unvisited : Prop := ∀ (k δ B : ℝ) (n N : ℕ), ordinary k → 0 < δ → 0 < B → ∀ ε : ℝ, 0 < ε →
  ∃ R : ℝ, 0 < R ∧ ∀ P : Partition n, P.valid N B δ → ∀ e Q Z, Ended k P e Q →
    Ended k P (Curve.const (pt 0)) Z →
      1 - ε ≤ af Q (mix (vis P R (P.physical e)) Q Z) ∧ 1 - ε ≤ af Z (mix (vis P R (P.physical e)) Z Z)

/-- (9) The gates which see the record have close laws in two comparisons which agree near the gates.
Deterministic. -/
def Matched : Prop := ∀ (k δ B : ℝ) (n N : ℕ), ordinary k → 0 < δ → 0 < B → ∀ ε R : ℝ, 0 < ε → 0 < R →
  ∃ R' : ℝ, 0 < R' ∧ ∀ P P' : Partition n, P.valid N B δ → P'.valid N B δ →
    (∀ i, EqOn (P.place i) (P'.place i) withRails) → P.d.agrees P'.d (P.nearby R') →
    ∀ e e' Q Q' Z Z', Ended k P e Q → Ended k P' e' Q' → Ended k P (Curve.const (pt 0)) Z →
      Ended k P' (Curve.const (pt 0)) Z' →
      OrderedMatch (P.nearby R') (P.physical e) (P'.physical e') →
      vis P R (P.physical e) = vis P' R (P'.physical e') ∧
      1 - ε ≤ af (cutI (vis P R (P.physical e)) Q) (cutI (vis P R (P.physical e)) Q') ∧
      1 - ε ≤ af (cutI (vis P R (P.physical e)) Z) (cutI (vis P R (P.physical e)) Z')

end IGBlueprint.Lib.N11_1FinDefs
