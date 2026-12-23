import IGBlueprint.Lib.N11_1RepDefs
import IGBlueprint.Lib.N11_1WidGDefs
import IGBlueprint.Lib.N11_1WidDat

/-! # Node 11.1 for wider gates with bank means: the statements which remain

`Comparison.bankMeans` and `Comparison.bankMatch` are copied from the statement, for the wider gates of this folder. The five
statements `Start`, `PhaseOne`, `Step`, `Finish`, `CapDensity` of `N11_1FinDefs` are used unchanged. The
others are `Conv` (the mean of the field off a record), `Read` (the conditional law of the field), `Unif` and
`Near` (deterministic comparison of the laws in the gates). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory
open ProbabilityTheory
open Set
open Filter
open Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.Wid.N11_1Rep

open IGBlueprint.Lib.N11_1Rep

variable [Tall]

open IGBlueprint
open IGBlueprint.Lib.N11_1FinAff (af)
open IGBlueprint.Lib.N11_1FinRec (Late)
open IGBlueprint.Lib.N11_1FinRail (Dat)
open IGBlueprint.Lib.N11_1FinCur (cutE)
open IGBlueprint.Lib.N11_1FinKer (offCov)
open IGBlueprint.Lib.N4_1Diff (activeMean)
open IGBlueprint.Lib.N11_1FinDefs (Fine)
open IGBlueprint.Lib.Wid.N11_1FinDefs (Row obs Start)

variable {n : ℕ}

/-! ### The copied definitions -/

def bankMeans (C : Comparison n) (k : ℝ) (ok : Set Curve)
    (m : Bool → Curve → ℂ → ℝ) : Prop :=
  ∀ t : Bool,
    let P := C.A t
    let R := (paired k P.d.w).restrict
      {x | P.confined C.S x.1 ∧ P.read C.S x.1 ∈ C.keep}
    ∃ K : Curve → Measure HField,
      Given R (fun x => P.read C.S x.1) Prod.snd K ∧
      ∀ c ∈ ok,
        let U := H \ pt ⁻¹' (c.map P.core).trace
        Harmonic U (m t c) ∧
        ∀ φ : Test hWin, tsupport φ ⊆ U →
          Integrable (fun h : HField => h φ) (K c) ∧
          (∫ h : HField, h φ ∂K c) = ∫ z, m t c z * φ z

/-- Compare at all accesses inside the observation window, including the
two banks of a slit. The outer edge of the window is a free cutoff. -/
def bankMatch (k : ℝ) (Z : Region) (P Q : Partition n) (c e : Curve)
    (m m' : ℂ → ℝ) : Prop :=
  let T := localCoord (InverseOn Q.d.f half ∘ P.d.f)
  let D := H ∩ (P.d.f ∘ pt) ⁻¹' interior Z
  let V := D \ pt ⁻¹' (c.map P.core).trace
  let W := (H ∩ (Q.d.f ∘ pt) ⁻¹' interior Z) \ pt ⁻¹' (e.map Q.core).trace
  BijOn T V W ∧
  ∃ a : ℂ → ℝ, Lift D T a ∧
    let same := fun (U : Set ℂ) (h h' : ℂ → ℝ) =>
      let b := fun z => h z - h' (T z) + chi k * a z
      Harmonic U b ∧
      ∀ u ∈ closure (pt '' U) \ pt '' U, P.d.f u ∈ interior Z →
        Tendsto b (comap pt (𝓝 u) ⊓ 𝓟 U) (𝓝 0)
    same D (P.d.w.mean k) (Q.d.w.mean k) ∧ same V m m'

/-! ### The part of the bank match which is used -/

/-- The change of the half-plane coordinates. -/
def tr (P Q : Partition n) : ℂ → ℂ := localCoord (InverseOn Q.d.f half ∘ P.d.f)

/-- The window in the half-plane coordinate. -/
def wn (P : Partition n) (Z : Region) : Set ℂ := H ∩ (P.d.f ∘ pt) ⁻¹' interior Z

/-- The means agree at the accesses in the window. -/
def Bank (k : ℝ) (Z : Region) (P Q : Partition n) (c e : Curve) (m m' : ℂ → ℝ) : Prop :=
  BijOn (tr P Q) (wn P Z \ pt ⁻¹' (c.map P.core).trace) (wn Q Z \ pt ⁻¹' (e.map Q.core).trace) ∧
  ∃ a : ℂ → ℝ, Lift (wn P Z) (tr P Q) a ∧
    let V := wn P Z \ pt ⁻¹' (c.map P.core).trace
    let b := fun z => m z - m' (tr P Q z) + chi k * a z
    Harmonic V b ∧
    ∀ u ∈ closure (pt '' V) \ pt '' V, P.d.f u ∈ interior Z →
      Tendsto b (comap pt (𝓝 u) ⊓ 𝓟 V) (𝓝 0)

theorem bankMatch.bank {k : ℝ} {Z : Region} {P Q : Partition n} {c e : Curve} {m m' : ℂ → ℝ}
    (h : bankMatch k Z P Q c e m m') : Bank k Z P Q c e m m' := by
  obtain ⟨h1, a, h2, -, h3⟩ := h
  exact ⟨h1, a, h2, h3⟩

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

end IGBlueprint.Lib.Wid.N11_1Rep
