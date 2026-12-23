import IGBlueprint.Lib.N4_1Mean
import IGBlueprint.Lib.N4_1StopFacts
import IGBlueprint.Restart

/-! # Node 4.1, the last stretch: vocabulary of the split

The only thing missing for node 4.1 is `GraphShare` (`N4_1FlatL`). It is split into the seven
statements `ImageChain`, `AdaptedImage`, `ImageLaw`, `StopKernel`, `MeanDiff`, `GapBound`,
`FieldAC` below. `N4_1Parts.n4_1_of_parts` proves the frozen type of node 4.1 from them.

One stop is used on each side: the time `S` at which the path leaves the inner cap or dies. The
two stages of the launches `A` and `B` are run on the same sample, with the same history in the
common coordinate, and the two clocks are related by `s`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_1Parts

open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N4_1Cut

/-! ### Paths -/

/-- The Loewner map of a stage without the centring at the driver. -/
def flow (a : Stage) (t : ℝ≥0) (z : ℂ) : ℂ := a.toDrive.centered t z + a.W t

/-- The image at time `t` of the real interval `[l, r]` of the common coordinate, for real points
`l < 0 < r` which the hulls have not reached. It contains the driver. -/
def seen (A : Launch) (l r : ℝ) (a : Stage) (t : ℝ≥0) : Set ℝ :=
  Icc (flow a t (A.wall l)).re (flow a t (A.wall r)).re

/-- `S` is the first time the path is on the edge of the inner cap, or its lifetime if it dies
before. -/
structure StopAt (N : Nest) (A : Launch) (a : Stage) (S : ℝ≥0) : Prop where
  le_life : (S : ℝ≥0∞) ≤ a.life
  before : ∀ t < S, pt (a.η t) ∉ A.embed '' N.inner.edge.trace
  last : pt (a.η S) ∈ A.embed '' N.inner.edge.trace ∨ (S : ℝ≥0∞) = a.life

/-- The regularity of the transition maps `f t` near the time `t₀`, on one open convex set that
contains the images of `[l, r]` at all times near `t₀`: holomorphic, injective, real on the real
line, jointly continuous with two space derivatives, and the flow equation off the real line. The
upper points of the set are images of points of the outer cap off the hull. -/
def ChartNear (N : Nest) (A : Launch) (l r : ℝ) (a : Stage) (S : ℝ≥0) (f : ℝ≥0 → ℂ → ℂ) (t₀ : ℝ≥0) :
    Prop :=
  ∃ (O : Set ℂ) (δ : ℝ), IsOpen O ∧ Convex ℝ O ∧ 0 < δ ∧
    (∀ t ≤ S, |(t : ℝ) - t₀| < δ →
      (∀ x ∈ seen A l r a t, (x : ℂ) ∈ O) ∧ DifferentiableOn ℂ (f t) O ∧ InjOn (f t) O ∧
      (∀ x : ℝ, (x : ℂ) ∈ O → (f t x).im = 0) ∧
      ∀ y ∈ O, 0 < y.im → ∃ z ∈ points N.outer.inside,
        localCoord A.embed z ∉ a.toDrive.hull t ∧ flow a t (localCoord A.embed z) = y) ∧
    (∀ k ≤ 2, ContinuousOn (fun p : ℝ≥0 × ℂ => iteratedDeriv k (f p.1) p.2)
      ({t : ℝ≥0 | t ≤ S ∧ |(t : ℝ) - t₀| < δ} ×ˢ O)) ∧
    ∀ t₁ t₂ : ℝ≥0, t₁ ≤ t₂ → t₂ ≤ S → |(t₁ : ℝ) - t₀| < δ → |(t₂ : ℝ) - t₀| < δ →
      ∀ z ∈ O, z.im ≠ 0 → f t₂ z = f t₁ z + ∫ u in (t₁ : ℝ)..t₂,
        (2 * deriv (f u.toNNReal) (a.W u.toNNReal) ^ 2 /
            (f u.toNNReal z - f u.toNNReal (a.W u.toNNReal)) -
          2 * deriv (f u.toNNReal) z / (z - a.W u.toNNReal))

/-- **The stages `a` of `A` and `b` of `B` have the same history in the common coordinate** up to
the times `S` and `s S`, with the clock `s` and the transition maps `f t` between the Loewner
maps. The constant `K` bounds the maps on the images of `[l, r]`. -/
structure ImageChart (N : Nest) (A B : Launch) (l r K : ℝ) (a b : Stage) (S : ℝ≥0)
    (s : ℝ≥0 → ℝ≥0) (f : ℝ≥0 → ℂ → ℂ) : Prop where
  life : (S : ℝ≥0∞) ≤ a.life
  life' : (s S : ℝ≥0∞) ≤ b.life
  zero : s 0 = 0
  mono : StrictMonoOn s (Iic S)
  cont : ContinuousOn s (Iic S)
  /-- The traces are the images of one point of the closed inner cap. -/
  trace : ∀ t ≤ S, ∃ p ∈ closure (onSphere N.inner.inside),
    pt (a.η t) = A.embed p ∧ pt (b.η (s t)) = B.embed p
  hull : ∀ t ≤ S, ∀ z ∈ points N.outer.inside,
    localCoord A.embed z ∈ a.toDrive.hull t ↔ localCoord B.embed z ∈ b.toDrive.hull (s t)
  hull_sub : ∀ t ≤ S, a.toDrive.hull t ⊆ localCoord A.embed '' points N.middle.inside
  hull_sub' : ∀ t ≤ S, b.toDrive.hull (s t) ⊆ localCoord B.embed '' points N.middle.inside
  chart : ∀ t ≤ S, ∀ z ∈ points N.outer.inside, localCoord A.embed z ∉ a.toDrive.hull t →
    f t (flow a t (localCoord A.embed z)) = flow b (s t) (localCoord B.embed z)
  /-- The end points `l`, `r` are never reached, on either side, and correspond. -/
  ends : ∀ x : ℝ, (x = l ∨ x = r) → a.toDrive.exposed (A.wall x) S ∧
    b.toDrive.exposed (B.wall x) (s S) ∧
    ∀ t ≤ S, f t (flow a t (A.wall x)) = flow b (s t) (B.wall x)
  near : ∀ t₀ ≤ S, ChartNear N A l r a S f t₀
  driver : ∀ t ≤ S, f t (a.W t) = b.W (s t)
  clock : ∀ t ≤ S, (s t : ℝ) =
    ∫ u in (0 : ℝ)..t, (deriv (f u.toNNReal) (a.W u.toNNReal)).re ^ 2
  bound : ∀ t ≤ S, ∀ x ∈ seen A l r a t, K⁻¹ ≤ (deriv (f t) x).re ∧ (deriv (f t) x).re ≤ K ∧
    ‖iteratedDeriv 2 (f t) x‖ ≤ K ∧ ‖iteratedDeriv 3 (f t) x‖ ≤ K
  /-- The driver stays away from the ends of the image of `[l, r]`. -/
  gap : ∀ t ≤ S, K⁻¹ ≤ a.W t - (flow a t (A.wall l)).re ∧ K⁻¹ ≤ (flow a t (A.wall r)).re - a.W t
  size : (S : ℝ) ≤ K ∧ ∀ t ≤ S, ∀ x ∈ seen A l r a t, |x| ≤ K

/-! ### Samples -/

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- A continuous generated evolution of the word `w` on a filtered space. -/
structure Good (q : ℝ) (w : Word) (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (X : Ω → Stage)
    (B : ℝ≥0 → Ω → ℝ) : Prop where
  meas : Measurable X
  evol : Evolves q w P F (fun ω => (X ω).toDrive) B
  reg : ∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated

/-- The almost sure path properties of a good evolution. -/
structure Traced (w : Word) (a : Stage) : Prop where
  frozen : a.toDrive.frozen w
  generated : a.generated
  zero : a.W 0 = 0
  left : ∀ i, a.toDrive.left w i 0 = w.xL i
  right : ∀ i, a.toDrive.right w i 0 = w.xR i
  transports : a.toDrive.transports w

/-- A finite random time that is a stop of the completed right-continuous filtration. -/
def Stops (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (T : Ω → ℝ≥0) : Prop :=
  IsStoppingTime (InteractingSLE.usualAugmentation F P) fun ω => ((T ω : ℝ≥0) : ℝ≥0∞)

/-- `m` is the tested conditional mean at the stop `T`: the Brownian integral of the Poisson
kernel up to `T` is `∫ mean φ - m` (first clause of `FieldMartAt`). -/
def HasMean (q : ℝ) (w : Word) (P : Measure Ω) (X : Ω → Stage) (B : ℝ≥0 → Ω → ℝ) (T : Ω → ℝ≥0)
    (φ : HTest) (m : Ω → ℝ) : Prop :=
  TendstoInMeasure P (predictableSum (fun ω t => against (chordPoisson (X ω).toDrive t) φ) B
    (fun ω => ((T ω : ℝ≥0) : ℝ≥0∞))) atTop (fun ω => against (w.mean q) φ - m ω)

/-- The image stages of a sample of `A`, adapted to its filtration. -/
structure ImageFamily (N : Nest) (A B : Launch) (l r K : ℝ) (P : Measure Ω)
    (F : Filtration ℝ≥0 mΩ) (X : Ω → Stage) (σ : Ω → ℝ≥0) (Y : Ω → Stage) (s : Ω → ℝ≥0 → ℝ≥0)
    (f : Ω → ℝ≥0 → ℂ → ℂ) : Prop where
  stop : Stops P F σ
  at_stop : ∀ᵐ ω ∂P, StopAt N A (X ω) (σ ω)
  chart : ∀ᵐ ω ∂P, ImageChart N A B l r K (X ω) (Y ω) (σ ω) (s ω) (f ω)
  meas : Measurable Y
  image : ∀ᵐ ω ∂P, (Y ω).life = (s ω (σ ω) : ℝ≥0∞) ∧ Continuous (Y ω).W ∧ (Y ω).generated
  clock_meas : ∀ t : ℝ≥0, Measurable[InteractingSLE.usualAugmentation F P t]
    fun ω => s ω (min t (σ ω))
  driver_meas : ∀ t : ℝ≥0, Measurable[InteractingSLE.usualAugmentation F P t]
    fun ω => (Y ω).W (s ω (min t (σ ω)))
  first_meas : ∀ t : ℝ≥0, Measurable[InteractingSLE.usualAugmentation F P t]
    fun ω => (deriv (f ω (min t (σ ω))) ((X ω).W (min t (σ ω)))).re
  second_meas : ∀ t : ℝ≥0, Measurable[InteractingSLE.usualAugmentation F P t]
    fun ω => (iteratedDeriv 2 (f ω (min t (σ ω))) ((X ω).W (min t (σ ω)))).re

/-- A good evolution `Z` of `B` under an equivalent law `Q`, with the same history as `X` up to
the exit or death. -/
structure Matched (q : ℝ) (N : Nest) (A B : Launch) (l r K : ℝ) (P : Measure Ω)
    (F : Filtration ℝ≥0 mΩ) (X : Ω → Stage) (σ : Ω → ℝ≥0) (s : Ω → ℝ≥0 → ℝ≥0)
    (f : Ω → ℝ≥0 → ℂ → ℂ) (Q : Measure Ω) (G : Filtration ℝ≥0 mΩ) (Z : Ω → Stage)
    (β : ℝ≥0 → Ω → ℝ) : Prop where
  ac : Q ≪ P
  ac' : P ≪ Q
  good : Good q B.word Q G Z β
  at_stop : ∀ᵐ ω ∂Q, StopAt N B (Z ω) (s ω (σ ω))
  chart : ∀ᵐ ω ∂Q, ImageChart N A B l r K (X ω) (Z ω) (σ ω) (s ω) (f ω)
  /-- The clock carries the stops of one side before the end to those of the other side. -/
  stops : ∀ T T' : Ω → ℝ≥0, Measurable T → Measurable T' →
    (∀ᵐ ω ∂P, T ω ≤ σ ω ∧ T' ω = s ω (T ω)) → (Stops P F T ↔ Stops Q G T')

/-! ### Means -/

/-- The active mean of `A` at time `t`, read in the common coordinate. -/
def pulledMean (q : ℝ) (A : Launch) (a : Stage) (t : ℝ≥0) (z : ℂ) : ℝ :=
  InteractingSLE.couplingMean q a.toDrive.realDriver t ((a.reword A.word t).mean q)
    (localCoord A.embed z) - chi q * A.arg z

/-- The difference of the two active means at the times `t`, `u`, and `0` on the swallowed
points. -/
def meanGap (q : ℝ) (A B : Launch) (a b : Stage) (t u : ℝ≥0) (z : ℂ) : ℝ :=
  open scoped Classical in
  if localCoord A.embed z ∈ a.toDrive.hull t then 0
  else pulledMean q B b u z - pulledMean q A a t z

/-- The difference of the means vanishes linearly at the seen boundary, uniformly in time. -/
def GapLinear (q : ℝ) (N : Nest) (A B : Launch) (a b : Stage) (S : ℝ≥0) (s : ℝ≥0 → ℝ≥0) : Prop :=
  ∃ C : ℝ, ∀ t ≤ S, ∀ z ∈ points N.middle.inside, localCoord A.embed z ∉ a.toDrive.hull t →
    |meanGap q A B a b t (s t) z| ≤ C * (a.toDrive.centered t (localCoord A.embed z)).im

/-- The law of the field given a cut has the mean `M` and the Green covariance off the trace. -/
def GaussAt (Γ : Measure HField) (M : HField) (a : Stage) (S : ℝ≥0) : Prop :=
  IsProbabilityMeasure Γ ∧ ∀ φ : HTest, ∫ h : HField, cis (h φ) ∂Γ =
    charGaussian (M φ) (greenCov (H \ (H ∩ a.track S)) φ φ)

/-- The stage stopped at `S` (only the trace and the lifetime are kept). -/
def cutSt (a : Stage) (S : ℝ≥0) : Stage := stopSt (stopF a.η S) S

/-! ### The seven facts -/

/-- **Fact 1, deterministic: the image of a Loewner chain under the transition map.** The constant
does not depend on the stage. -/
def ImageChainWith (N : Nest) (A B : Launch) (l r K : ℝ) : Prop :=
  1 ≤ K ∧ ∀ (a : Stage) (S : ℝ≥0), Continuous a.W → a.W 0 = 0 → Continuous a.η → a.generated →
    (S : ℝ≥0∞) ≤ a.life →
    (∀ t ≤ S, pt (a.η t) ∈ A.embed '' closure (onSphere N.inner.inside)) →
    ∃ (b : Stage) (s : ℝ≥0 → ℝ≥0) (f : ℝ≥0 → ℂ → ℂ), b.life = (s S : ℝ≥0∞) ∧ Continuous b.W ∧
      b.W 0 = 0 ∧ Continuous b.η ∧ b.generated ∧ ImageChart N A B l r K a b S s f

/-- The real points `l`, `r` are in the outer flat, outside the middle cap. -/
def Outside (N : Nest) (l r : ℝ) : Prop :=
  l ∈ Ioo N.outer.l N.middle.l ∧ r ∈ Ioo N.middle.r N.outer.r

def ImageChain : Prop :=
  ∀ (N : Nest) (A B : Launch) (l r : ℝ), N.valid → A.valid N → B.valid N → Outside N l r →
    ∃ K, ImageChainWith N A B l r K

/-- **Fact 2: the image chain of an evolution is adapted.** -/
def AdaptedImage : Prop :=
  ∀ (q : ℝ) (N : Nest) (A B : Launch) (l r K : ℝ), 0 < q → N.valid → A.valid N → B.valid N →
    Outside N l r → ImageChainWith N A B l r K →
    ∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (X : Ω → Stage)
      (β : ℝ≥0 → Ω → ℝ), Good q A.word P F X β →
      ∃ (σ : Ω → ℝ≥0) (Y : Ω → Stage) (s : Ω → ℝ≥0 → ℝ≥0) (f : Ω → ℝ≥0 → ℂ → ℂ),
        ImageFamily N A B l r K P F X σ Y s f

/-- **Fact 3: the image driver is an evolution of the word of `B` under an equivalent law**
(Itô's formula, Girsanov's theorem, the change of clock, continuation after the exit). -/
def ImageLaw : Prop :=
  ∀ (q : ℝ) (N : Nest) (A B : Launch) (l r K : ℝ), 0 < q → N.valid → A.valid N → B.valid N →
    A.matchesOn N q B → Outside N l r →
    (∀ x ∈ Ioo N.outer.l N.outer.r, A.wall x ∈ A.word.marks → x ∈ Ioo l r) →
    ∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (X : Ω → Stage)
      (β : ℝ≥0 → Ω → ℝ) (σ : Ω → ℝ≥0) (Y : Ω → Stage) (s : Ω → ℝ≥0 → ℝ≥0)
      (f : Ω → ℝ≥0 → ℂ → ℂ), Good q A.word P F X β →
      ImageFamily N A B l r K P F X σ Y s f →
      ∃ (Q : Measure Ω) (G : Filtration ℝ≥0 mΩ) (Z : Ω → Stage) (γ : ℝ≥0 → Ω → ℝ),
        Matched q N A B l r K P F X σ s f Q G Z γ

/-- **Fact 4, one coupling: the law of the field given the path up to a stop**, which may be the
lifetime and may be a stop of a filtration larger than that of the driver. -/
def StopKernel : Prop :=
  ∀ (q : ℝ) (w : Word), 0 < q → w.ordered →
    ∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (X : Ω → Stage)
      (β : ℝ≥0 → Ω → ℝ) (σ : Ω → ℝ≥0), Good q w P F X β → Stops P F σ →
      (∀ᵐ ω ∂P, (σ ω : ℝ≥0∞) ≤ (X ω).life) →
      ∃ (R : Measure (Ω × HField)) (Γ : Ω → Measure HField) (M : Ω → HField),
        R.map Prod.fst = P ∧ R.map (fun p => (X p.1, p.2)) = coupled q w ∧
        (∀ᵐ ω ∂P, GaussAt (Γ ω) (M ω) (X ω) (σ ω)) ∧
        (∀ φ : HTest, HasMean q w P X β σ φ fun ω => M ω φ) ∧
        ∀ {Y : Type} [MeasurableSpace Y] (g : Stage → Y), Measurable g →
          ∀ E : Set (Y × HField), MeasurableSet E →
            (R {p | (g (cutSt (X p.1) (σ p.1)), p.2) ∈ E} = 0 ↔
              ∀ᵐ ω ∂P, Γ ω {h | (g (cutSt (X ω) (σ ω)), h) ∈ E} = 0)

/-- **Fact 5: the tested conditional means of the two couplings differ by the active gap.** The
swallowed points and the trace contribute nothing. -/
def MeanDiff : Prop :=
  ∀ (q : ℝ) (N : Nest) (A B : Launch) (l r K : ℝ), 0 < q → N.valid → A.valid N → B.valid N →
    Outside N l r →
    ∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (X : Ω → Stage)
      (β : ℝ≥0 → Ω → ℝ) (σ : Ω → ℝ≥0) (Y : Ω → Stage) (s : Ω → ℝ≥0 → ℝ≥0)
      (f : Ω → ℝ≥0 → ℂ → ℂ) (Q : Measure Ω) (G : Filtration ℝ≥0 mΩ) (Z : Ω → Stage)
      (γ : ℝ≥0 → Ω → ℝ), Good q A.word P F X β → ImageFamily N A B l r K P F X σ Y s f →
      Matched q N A B l r K P F X σ s f Q G Z γ →
      (∀ᵐ ω ∂Q, GapLinear q N A B (X ω) (Z ω) (σ ω) (s ω)) →
      ∀ M M' : Ω → HField, (∀ φ : HTest, HasMean q A.word P X β σ φ fun ω => M ω φ) →
        (∀ φ : HTest, HasMean q B.word Q Z γ (fun ω => s ω (σ ω)) φ fun ω => M' ω φ) →
        ∀ χ : Test N.middle.inside, ∀ᵐ ω ∂Q,
          B.localField N q (M' ω) χ - A.localField N q (M ω) χ =
            ∫ z, meanGap q A B (X ω) (Z ω) (σ ω) (s ω (σ ω)) z * χ z

/-- **Fact 6, deterministic: the gap of the active means is linear at the boundary.** -/
def GapBound : Prop :=
  ∀ (q : ℝ) (N : Nest) (A B : Launch) (l r K : ℝ), 0 < q → N.valid → A.valid N → B.valid N →
    A.matchesOn N q B → Outside N l r →
    (∀ x ∈ Ioo N.outer.l N.outer.r, A.wall x ∈ A.word.marks → x ∈ Ioo l r) →
    ∀ (a b : Stage) (S : ℝ≥0) (s : ℝ≥0 → ℝ≥0) (f : ℝ≥0 → ℂ → ℂ), Traced A.word a →
      Traced B.word b → ImageChart N A B l r K a b S s f → GapLinear q N A B a b S s

/-- **Fact 7, one cut: the two conditional field laws on the middle cap.** The means are compared
on the countable generating combinations of tests. -/
def FieldAC : Prop :=
  ∀ (q : ℝ) (N : Nest) (A B : Launch) (l r K : ℝ), 0 < q → N.valid → A.valid N → B.valid N →
    Outside N l r →
    ∀ (a b : Stage) (S : ℝ≥0) (s : ℝ≥0 → ℝ≥0) (f : ℝ≥0 → ℂ → ℂ), Traced A.word a →
      Traced B.word b → ImageChart N A B l r K a b S s f → GapLinear q N A B a b S s →
      ∀ (Γ Γ' : Measure HField) (M M' : HField), GaussAt Γ M a S → GaussAt Γ' M' b (s S) →
        (∀ c : LQGMetric.CoordJ, let χ := LQGMetric.comb N.middle.inside c
          B.localField N q M' χ - A.localField N q M χ =
            ∫ z, meanGap q A B a b S (s S) z * χ z) →
        Γ'.map (B.localField N q) ≪ Γ.map (A.localField N q)

end IGBlueprint.Lib.N4_1Parts
