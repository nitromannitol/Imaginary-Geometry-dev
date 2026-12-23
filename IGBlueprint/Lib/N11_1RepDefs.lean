import IGBlueprint.S11CompareData
import IGBlueprint.Lib.N11_1FinDefs
import IGBlueprint.Lib.N11_1FinDat
import IGBlueprint.Lib.N4_1DiffMean

/-! # Node 11.1 with bank means: the statements which remain

`Comparison.bankMeans` and `Comparison.bankMatch` are those of the statement. The five
statements `Start`, `PhaseOne`, `Step`, `Finish`, `CapDensity` of `N11_1FinDefs` are used unchanged. The
others are `Conv` (the mean of the field off a record), `Read` (the conditional law of the field), `Unif` and
`Near` (deterministic comparison of the laws in the gates). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_1Rep

export IGBlueprint.Comparison (bankMeans bankMatch)

open IGBlueprint
open IGBlueprint.Lib.N11_1FinAff (af)
open IGBlueprint.Lib.N11_1FinRec (Late)
open IGBlueprint.Lib.N11_1FinRail (Dat)
open IGBlueprint.Lib.N11_1FinCur (cutE)
open IGBlueprint.Lib.N11_1FinKer (offCov)
open IGBlueprint.Lib.N4_1Diff (activeMean)
open IGBlueprint.Lib.N11_1FinDefs (Row obs Fine Start)

variable {n : ℕ}

/-! ### The part of the bank match which is used -/

/-- The change of the half-plane coordinates. -/
def tr (P Q : Partition n) : ℂ → ℂ := localCoord (InverseOn Q.d.f half ∘ P.d.f)

/-- The window in the half-plane coordinate. -/
def wn (P : Partition n) (Z : Region) : Set ℂ := H ∩ (P.d.f ∘ pt) ⁻¹' interior Z

/-- The points of the half-plane off a curve. -/
def off (c : Curve) : Set ℂ := H \ pt ⁻¹' c.trace

/-- The means agree at the accesses in the window. -/
def Bank (k : ℝ) (Z : Region) (P Q : Partition n) (c e : Curve) (m m' : ℂ → ℝ) : Prop :=
  BijOn (tr P Q) (wn P Z \ pt ⁻¹' (c.map P.core).trace) (wn Q Z \ pt ⁻¹' (e.map Q.core).trace) ∧
  ∃ a : ℂ → ℝ, Lift (wn P Z) (tr P Q) a ∧
    let V := wn P Z \ pt ⁻¹' (c.map P.core).trace
    let b := fun z => m z - m' (tr P Q z) + chi k * a z
    Harmonic V b ∧
    ∀ u ∈ closure (pt '' V) \ pt '' V, P.d.f u ∈ interior Z →
      Tendsto b (comap pt (𝓝 u) ⊓ 𝓟 V) (𝓝 0)

theorem _root_.IGBlueprint.Comparison.bankMatch.bank {k : ℝ} {Z : Region} {P Q : Partition n} {c e : Curve} {m m' : ℂ → ℝ}
    (h : bankMatch k Z P Q c e m m') : Bank k Z P Q c e m m' := by
  obtain ⟨h1, a, h2, -, h3⟩ := h
  exact ⟨h1, a, h2, h3⟩

/-! ### The mean off a record -/

/-- The mean `m` on the component `O` off the curve `c`, read in a chart `Y` onto the half-plane. The lift `l` of
the argument of the derivative vanishes at the free points of the real line, and there `Y` can be reflected. -/
structure Side (k : ℝ) (w : Word) (c : Curve) (O : Set ℂ) (m : ℂ → ℝ) (Y : ℂ → ℂ) (b l : ℂ → ℝ)
    (Bad : Finset ℝ) (h : ℝ → ℝ) : Prop where
  diff : DifferentiableOn ℂ Y O
  bij : BijOn Y O H
  dat : ∀ B : ℝ, (∀ s r, 0 ≤ r → |w.cum s r| ≤ B) → Dat b (lam k * (1 + B)) Bad h
  lift : Lift O Y l
  eq : ∀ z ∈ O, m z = b (Y z) - chi k * l z
  free : ∀ x : ℝ, (x : ℂ) ∈ closure O → pt x ∉ c.trace →
    Tendsto l (𝓝[O] (x : ℂ)) (𝓝 0) ∧ ∃ r > 0, Metric.ball (x : ℂ) r ∩ H ⊆ O ∧ ∃ Yh : ℂ → ℂ,
      DifferentiableOn ℂ Yh (Metric.ball (x : ℂ) r) ∧ InjOn Yh (Metric.ball (x : ℂ) r) ∧
      EqOn Yh Y (Metric.ball (x : ℂ) r ∩ H) ∧ ∀ t : ℝ, (t : ℂ) ∈ Metric.ball (x : ℂ) r → (Yh t).im = 0

/-- `m` is the mean of the field off the path of `a` up to the time `T`: the limit of the active means at the
last times before the points are swallowed. Away from the path it has the boundary values of the word. -/
structure Mean (k : ℝ) (w : Word) (a : Stage) (T : ℝ≥0∞) (m : ℂ → ℝ) : Prop where
  harm : Harmonic (off (cutE a T)) m
  conv : ∀ K : Set ℂ, IsCompact K → IsPreconnected K → K.Nonempty → K ⊆ off (cutE a T) →
    ∀ s, Late K a T s → TendstoUniformlyOn (fun j => activeMean k w a (s j)) m atTop K
  calm : ∀ x : ℝ, pt x ∉ (cutE a T).trace →
    Tendsto (fun z => m z - w.mean k z) (𝓝[off (cutE a T)] (x : ℂ)) (𝓝 0)
  far : pole ∉ (cutE a T).trace →
    Tendsto (fun z => m z - w.mean k z) (cocompact ℂ ⊓ 𝓟 (off (cutE a T))) (𝓝 0)
  side : ∀ z₀ ∈ off (cutE a T), ∃ Y b l Bad h,
    Side k w (cutE a T) (connectedComponentIn (off (cutE a T)) z₀) m Y b l Bad h

/-- (6a) The mean off a record exists. Deterministic. -/
def Conv : Prop := ∀ (k : ℝ) (w : Word) (a : Stage) (T : ℝ≥0∞), ordinary k → w.ready → Fine w a →
  T ≤ a.life → ∃ m, Mean k w a T m

/-! ### The law of the field given a record -/

/-- `K` is the law of the field given the record `e`, as far as tests off the record see it: Gaussian, with
the mean `m` and the covariance of the zero boundary field off the record. -/
structure Law (k : ℝ) (P : Partition n) (e : Curve) (K : Measure HField) (m : ℂ → ℝ) : Prop where
  prob : IsProbabilityMeasure K
  half : e.trace ⊆ closure half
  off : Disjoint (e.map P.core).trace P.excluded
  run : ∃ (a : Stage) (T : ℝ≥0∞), Fine P.d.w a ∧ T ≤ a.life ∧ e.map P.core = cutE a T ∧
    Mean k P.d.w a T m ∧
    ∀ φ : HTest, tsupport φ ⊆ N11_1Rep.off (e.map P.core) →
      Integrable (fun h : HField => h φ) K ∧ ∫ h : HField, h φ ∂K = ∫ z, m z * φ z ∧
      ∫ h : HField, Complex.exp (Complex.I * ((h φ : ℝ) : ℂ)) ∂K =
        charGaussian (∫ z, m z * φ z) (⨅ j : ℕ, offCov a (min T (j : ℝ≥0∞)).toNNReal φ)

/-- The confined records together with the field. -/
def whole (k : ℝ) (P : Partition n) (S : PrefixStop) : Measure (Curve × HField) :=
  ((paired k P.d.w).restrict {x | P.confined S x.1}).map fun x => (P.read S x.1, x.2)

/-- (6) The conditional law of the field given the record. -/
def Read : Prop := Conv → ∀ (k δ B : ℝ) (n N : ℕ), ordinary k → 0 < δ →
  ∀ (P : Partition n) (S : PrefixStop), P.valid N B δ → S.Valid →
    NullMeasurableSet {c | P.confined S c} (chordal k P.d.w) ∧
    AEMeasurable (P.read S) ((chordal k P.d.w).restrict {c | P.confined S c}) ∧
    Law k P (Curve.const (pt 0)) (P.d.w.field k) (P.d.w.mean k) ∧
    ∃ K : Kernel Curve HField, IsMarkovKernel K ∧
      whole k P S = (P.records k S).compProd K ∧ ∀ᵐ e ∂P.records k S, ∃ m, Law k P e (K e) m

/-- (7) Uniform comparison of the two experiments. Deterministic. -/
def Unif : Prop := Start → ∀ (k δ B : ℝ) (n N : ℕ), ordinary k → 0 < δ → 0 < B → ∃ c : ℝ, 0 < c ∧
  ∀ C : Comparison n, C.valid N B δ → ∀ e e' K K' m m', Law k (C.A false) e K m →
    Law k (C.A true) e' K' m' → c ≤ af (K.map (obs k (C.A false))) (K'.map (obs k (C.A true)))

/-- (8) Matching banks near the gates give close laws in the gates. Deterministic. -/
def Near : Prop := ∀ (k δ B : ℝ) (n N : ℕ), ordinary k → 0 < δ → 0 < B → ∀ ε : ℝ, 0 < ε →
  ∃ R : ℝ, 0 < R ∧ ∀ P P' : Partition n, P.valid N B δ → P'.valid N B δ →
    (∀ i, EqOn (P.place i) (P'.place i) withRails) → P.d.agrees P'.d (P.nearby R) →
    ∀ e e' K K' m m', Law k P e K m → Law k P' e' K' m' → Bank k (P.nearby R) P P' e e' m m' →
      1 - ε ≤ af (K.map (obs k P)) (K'.map (obs k P'))

end IGBlueprint.Lib.N11_1Rep
