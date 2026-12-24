import IGBlueprint.Lib.N11_4ScwDef

/-! # Node 11.4, the middle of a walk, `CapWish`: the parts which know the walk

* `GateStep`: the three gates, placed by the key, with uniform constants. The only part which uses the labels.
* `ReadStep`: the readings on their rails are a function of the point.
* `LawStep`: the strokes as records of the comparisons, and Borel.
* `RecStep`: with all gates shut the law of the stroke is a Borel function of the records.
The steps on one gate are in `N11_4ScwDef`; `N11_4ScwTop` is the assembly. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Scw
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Geo IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdm2
open IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdm
open Strand (Based)

variable {A : Scheme}

/-- The goal lies beyond the last gate only. -/
def farOf (j : Fin 3) : Bool := decide (j = 2)

/-- The gate `g` at the state `z`. -/
structure Fit (Φ : Strand A) (δ H : ℝ) (z : Pt) (j : Fin 3) (g : ℂ → Sph) : Prop where
  cuts : Cuts (farOf j) δ z.d g
  near : ∀ p ∈ long, |level (g p) - (gEnd Φ j).sign * Φ.h (gEnd Φ j)| ≤ H
  win : g '' long ⊆ wnd Φ (gEnd Φ j)
  rails : (∀ p ∈ long, p.im = 0 → g p ∈ bk₁ Φ j z) ∧ (∀ p ∈ long, p.im = 1 → g p ∈ bk₂ Φ j z) ∨
    (∀ p ∈ long, p.im = 1 → g p ∈ bk₁ Φ j z) ∧ ∀ p ∈ long, p.im = 0 → g p ∈ bk₂ Φ j z
  off : ∀ σ, StrokeOr Φ z σ → Disjoint σ.trace (g '' long)

/-- What the reference sees of the middle. -/
def recX (Φ : Strand A) (z : Pt) : Set Sph := (Φ.C.middle Φ.L Φ.D false z.x).trace
/-- The wall in the windows of the boxed ends: it is fixed with the strand. (The words of `N11_4Sqg.rayNear`, `N11_4Sqm.rayNear`.) -/
def wallNear (Φ : Strand A) : Set Sph :=
  {q | q ∈ closure Φ.s.physicalRay ∧ (Boxed Φ.i Φ.a Φ.u ∧ q ∈ wnd Φ Φ.a ∨ Boxed Φ.i Φ.b Φ.u ∧ q ∈ wnd Φ Φ.b)}
/-- What it sees of the flank: the wall, or the record of the first walk and the wall near the boxed ends. (A stroke may touch the wall there beyond the point
where the record of the first walk begins.) -/
def recW (Φ : Strand A) (z : Pt) : Set Sph := (if Φ.i then wal Φ z.y else (Φ.seen z.y).1.trace) ∪ wallNear Φ
/-- What it sees of the path: the crossing, and the path from there. -/
def recP (z : Pt) : Set Sph := z.u.1.trace ∪ z.m.trace

/-- The curves on which the point `q` lies are seen there. At a boxed end a point where the path touches the flank may be known from the path only. -/
structure Recs (Φ : Strand A) (z : Pt) (q : Sph) : Prop where
  x : q ∈ z.x.trace → q ∈ recX Φ z
  p : q ∈ z.P.trace → q ∈ recP z
  w : q ∈ wal Φ z.y → q ∈ recW Φ z ∨ (Boxed Φ.i Φ.a Φ.u ∧ q ∈ wnd Φ Φ.a ∧ q ∈ z.P.trace)

/-- The rails lie on the parts which the records see. -/
def OnRec (Φ : Strand A) (N₀ : ℕ) (B₀ : ℝ) (g : Fin 3 → Key × Key → ℂ → Sph) : Prop :=
  ∀ z, Rdy Φ N₀ B₀ z → z.μ ≠ .idle → ∀ j, Act j z → ∀ p ∈ long, p.im = 0 ∨ p.im = 1 → Recs Φ z (g j (key Φ z) p)

/-- **The three gates of one copy**, functions of the key. -/
structure Gates (Φ : Strand A) (N₀ : ℕ) (B₀ δ H : ℝ) (g : Fin 3 → Key × Key → ℂ → Sph) : Prop where
  meas : ∀ j, Measurable fun p : (Key × Key) × ℂ => g j p.1 p.2
  fit : ∀ z, Rdy Φ N₀ B₀ z → ∀ j, Act j z → Fit Φ δ H z j (g j (key Φ z))
  apart : ∀ z, Rdy Φ N₀ B₀ z → ∀ j j', Act j z → Act j' z → j ≠ j' → Apart z.d (g j (key Φ z)) (g j' (key Φ z))
  /-- after the first stroke the channel between the flank and the path is closed off -/
  sealed : ∀ z, Rdy Φ N₀ B₀ z → z.μ ≠ .fresh → Boxed Φ.i Φ.a Φ.u → Disjoint z.d.region (g 0 (key Φ z) '' long)
  /-- a path which has left the box and has come to the flank is not a point -/
  moved : ∀ z, Rdy Φ N₀ B₀ z → z.μ ≠ .fresh → Boxed Φ.i Φ.a Φ.u → z.m ≠ Curve.const z.u.1.finish
  /-- which rail lies on which bank depends on the copy and on `j` only (the front lies to the left of the gate) -/
  way : ∃ o : Fin 3 → Bool, ∀ z, Rdy Φ N₀ B₀ z → ∀ j, Act j z →
    (∀ p ∈ long, p.im = (if o j then 0 else 1) → g j (key Φ z) p ∈ bk₁ Φ j z) ∧ ∀ p ∈ long, p.im = (if o j then 1 else 0) → g j (key Φ z) p ∈ bk₂ Φ j z
  /-- the rails lie on the parts which the records see -/
  onRec : OnRec Φ N₀ B₀ g
  /-- the gates are functions of the records -/
  known : ∀ z z', Rdy Φ N₀ B₀ z → Rdy Φ N₀ B₀ z' → z.rf Φ = z'.rf Φ → ∀ j, Act j z → Act j z' → EqOn (g j (key Φ z)) (g j (key Φ z')) long

/-- **The gates are shut one after the other.** -/
structure Chain (Φ : Strand A) (N₀ : ℕ) (B₀ : ℝ) (N : ℕ) (B δ : ℝ) (g : Fin 3 → Key × Key → ℂ → Sph) (E : Fin 3 → Pt → Comparison 1) : Prop where
  valid : ∀ z, Rdy Φ N₀ B₀ z → ∀ j, Act j z → Comparison.validW (E j z) N B δ
  dom : ∀ z, Rdy Φ N₀ B₀ z → (if z.μ = .fresh then E 0 z else E 1 z).before.d = z.d
  next₀ : ∀ z, Rdy Φ N₀ B₀ z → z.μ = .fresh → (E 0 z).alt.d = (E 1 z).before.d
  next₁ : ∀ z, Rdy Φ N₀ B₀ z → (E 1 z).alt.d = (E 2 z).before.d
  shut : ∀ z, Rdy Φ N₀ B₀ z → ∀ j, Act j z → Shut (farOf j) δ (g j (key Φ z)) (E j z)
  canon : ∀ z, Rdy Φ N₀ B₀ z → ∀ j, Act j z → Canon (farOf j) (g j (key Φ z)) (E j z)

/-- The law of the strokes from `z` for the chord `d`. -/
def lawIn (Φ : Strand A) (d : ChordData) (z : Pt) : Measure Curve := ((d.law Φ.k).restrict {c | ∃ σ, Stroke Φ z σ ∧ σ.Prefix c}).map (pick Φ z)

/-- The comparison `E` with the stop `S` and the test `K`. -/
def withStop (E : Comparison 1) (S : PrefixStop) (K : Set Curve) : Comparison 1 := ⟨E.A, S, K⟩

/-- A statement on one copy, for all copies as in `CapWish`; the depth may depend on the constants. -/
def AllCopies (Adm : Profile → ℝ → Scheme → Prop) (i : Bool) (k : ℝ) (p : Profile) (P : ∀ {A : Scheme}, Strand A → ℕ → ℝ → ℕ → ℝ → ℝ → ℝ → Prop) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Adm p L A → ∀ J₀ J₁ : Junction, Based p L A (endA i) J₀ → Based p L A (endB i) J₁ → ∀ s : Side,
    ∀ (N₀ : ℕ) (B₀ : ℝ) (N : ℕ) (B δ H : ℝ), 0 < B → 0 < δ → ∃ Dm : ℝ, ∀ (C : Copy A) (D D₀ D₁ : ℝ),
      let Φ : Strand A := ⟨k, p, L, i, s, C, D, J₀, J₁, D₀, D₁⟩
      Φ.OK Dm → P Φ N₀ B₀ N B δ H

/-- **W1. The gates exist**, with constants for all copies. -/
def GateStep (Adm : Profile → ℝ → Scheme → Prop) (i : Bool) (k : ℝ) (p : Profile) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Adm p L A → ∀ J₀ J₁ : Junction, Based p L A (endA i) J₀ → Based p L A (endB i) J₁ → ∀ s : Side,
    ∀ (N₀ : ℕ) (B₀ : ℝ), ∃ δ H Dm : ℝ, 0 < δ ∧ ∀ (C : Copy A) (D D₀ D₁ : ℝ),
      let Φ : Strand A := ⟨k, p, L, i, s, C, D, J₀, J₁, D₀, D₁⟩
      Φ.OK Dm → ∃ g, Gates Φ N₀ B₀ δ H g

/-- The readings on the rails of the gates are the same for states with the same key. -/
def ReadAt (Φ : Strand A) (N₀ : ℕ) (B₀ : ℝ) (_N : ℕ) (_B δ H : ℝ) : Prop := ∀ g, Gates Φ N₀ B₀ δ H g →
  ∀ z z', Rdy Φ N₀ B₀ z → Rdy Φ N₀ B₀ z' → key Φ z = key Φ z' → ∀ j, Act j z → Act j z' → ∀ G G',
    LiftOf z.d (g j (key Φ z)) G → LiftOf z'.d (g j (key Φ z)) G' → ∀ q ∈ withRails \ rect, z.d.sameReading z'.d (G q) (G' q)

/-- **W2.** -/
def ReadStep (Adm : Profile → ℝ → Scheme → Prop) (i : Bool) (k : ℝ) (p : Profile) : Prop := AllCopies Adm i k p fun Φ => ReadAt Φ

/-- The strokes are records of the comparisons. -/
def LawAt (Φ : Strand A) (N₀ : ℕ) (B₀ : ℝ) (N : ℕ) (B δ H : ℝ) : Prop := ∀ g E, Gates Φ N₀ B₀ δ H g → Chain Φ N₀ B₀ N B δ g E →
  ∃ (S : Fin 3 → Pt → PrefixStop) (K : Fin 3 → Pt → Set Curve),
    (∀ z, Rdy Φ N₀ B₀ z → ∀ j, Act j z → (S j z).Valid ∧ MeasurableSet (K j z)) ∧
    (∀ z, Rdy Φ N₀ B₀ z → z.μ ≠ .idle → ∀ j, Act j z → ∀ t,
      ((withStop (E j z) (S j z) (K j z)).law Φ.k t).map (E j z).before.physical = lawIn Φ ((E j z).A t).d z) ∧
    ∀ (Z : Type) [MeasurableSpace Z] [StandardBorelSpace Z] (V : Set Z) (s : Z → Pt), Ana V → BorelPt V s →
      (∀ q ∈ V, Rdy Φ N₀ B₀ (s q) ∧ (s q).μ ≠ .idle) → ∀ j, (∀ q ∈ V, Act j (s q)) → Fam V (fun q => E j (s q)) →
      (∃ Lw : Bool → Kernel Z Curve, (∀ t, IsFiniteKernel (Lw t)) ∧ ∀ q ∈ V, ∀ t, (withStop (E j (s q)) (S j (s q)) (K j (s q))).law Φ.k t = Lw t q) ∧
      ∃ ph rd : Z × Curve → Curve, Measurable ph ∧ Measurable rd ∧ ∀ q ∈ V,
        (∀ e : Curve, e.trace ⊆ closure half → ph (q, e) = (E j (s q)).before.physical e) ∧
        ∀ᵐ e ∂(withStop (E j (s q)) (S j (s q)) (K j (s q))).law Φ.k false, rd (q, ph (q, e)) = e

/-- **W3.** -/
def LawStep (Adm : Profile → ℝ → Scheme → Prop) (i : Bool) (k : ℝ) (p : Profile) : Prop := AllCopies Adm i k p fun Φ => LawAt Φ

/-- With all gates shut the law of the stroke sees the records only. -/
def RecAt (Φ : Strand A) (N₀ : ℕ) (B₀ : ℝ) (N : ℕ) (B δ H : ℝ) : Prop := ∀ g E, Gates Φ N₀ B₀ δ H g → Chain Φ N₀ B₀ N B δ g E →
  ∃ Rf : Kernel (Ref × Curve) Curve, IsFiniteKernel Rf ∧ ∀ z, Rdy Φ N₀ B₀ z → z.μ ≠ .idle → lawIn Φ (E 2 z).alt.d z = Rf (z.rf Φ)

/-- **W4.** -/
def RecStep (Adm : Profile → ℝ → Scheme → Prop) (i : Bool) (k : ℝ) (p : Profile) : Prop := AllCopies Adm i k p fun Φ => RecAt Φ

end IGBlueprint.Lib.N11_4Scw
