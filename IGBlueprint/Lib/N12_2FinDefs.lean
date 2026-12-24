import IGBlueprint.S12Data
import IGBlueprint.S11FactorData
import IGBlueprint.Lib.CurveBorel

/-!
# Node 12.2: definitions and steps

The shared main and the frozen file have the same text of 12.2 (`Goal12_2`) and of 11.4 (`Fact11_4`).

`Sys k p`: the spacing `L`, the tests of 10.9, the schemes and the kernels of 11.4. `Copy A` is a choice of labels with their spatial
indices. For a strip chain `P` and a starting level `D`: `lev`: the cut of 10.10 at a vertex; `Sel C`: `C` is the copy which is read at
these cuts; `pick`: this copy; `obs C`: the central records of one update; `aLaw`: the law of the selected copy with its records;
`qLaw`: the comparison law, on all copies.

The comparison law uses the input on the *longer* label (`past`). So it is bounded by the law of the update on each copy (`DomStep`),
and no continuity of the kernels is needed.

The steps, each a `def … : Prop`.
* Measure theory only: `NullStep`, `SymStep` (entropy).
* The two laws: `DataStep`, `DomStep`, `CloseStep`, `SelStep`.
* Localization: `LocStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N12_2Fin

open IGBlueprint IGBlueprint.Lib

/-! ### The statements -/

/-- Node 12.2 in the text of the shared main. -/
def Goal12_2 : Prop := ∀ (k : ℝ), ordinary k → ∀ (p : Profile), p.valid → p.one = none →
  ∀ (ν : Measure Curve) (A : Measure Update), p.stepLaw k ν A → A.map Update.new = ν →
    A.map Update.swap = A ∧ Given A Update.draws Update.old (p.redraw k ∘ shields)

/-- Node 11.4 in the text of the shared main. -/
def Fact11_4 : Prop := ∀ (k : ℝ), ordinary k → ∀ (p : Profile), p.valid → p.one = none →
  ∃ (n : ℕ) (a : Fin n → ℝ), coversGates a ∧
    ∀ᶠ L : ℝ in atTop, ∀ T : End → BandTests,
      (∀ e, (T e).valid p e 40 L (fun i => a i * L)) →
      ∃ A : Scheme, (∀ e, (A e).valid p e L ∧ (A e).covers p e L (T e)) ∧ Factorization A p k L

/-! ### Copies -/

/-- The labels, the tests and the kernels, once and for all. -/
structure Sys (k : ℝ) (p : Profile) where
  L : ℝ
  T : End → BandTests
  A : Scheme
  M : ℝ
  D₀ : ℝ
  F : Copy A → ℝ → Factors
  hL : 1 ≤ L
  tests : ∃ (n : ℕ) (a : Fin n → ℝ), ∀ e, (T e).valid p e 40 L a
  works : ∀ e, (T e).works p k e L (1/4096)
  av : ∀ e, (A e).valid p e L
  ac : ∀ e, (A e).covers p e L (T e)
  hM : 1 ≤ M
  hD : 40*L < D₀
  split : ∀ C : Copy A, C.compatible → ∀ D : ℝ, D₀ ≤ D → p.clearEnds (D-40*L) →
    C.split p k L D M (F C D) ∧ C.compare p k L D M
  local' : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 40*L < R ∧ ∀ C : Copy A, C.compatible →
    ∀ D : ℝ, D₀ ≤ D → p.clearEnds (D-2*R) → C.locality p L D R ε (F C D)

instance {A : Scheme} : MeasurableSpace (Copy A) := ⊤

theorem finite_end : Finite End := Finite.of_injective (fun e : End => decide (e = .top)) fun a b h => by
  cases a <;> cases b <;> simp_all

instance {A : Scheme} : Countable (Copy A) := by
  have := finite_end
  refine Function.Injective.countable (f := fun C : Copy A => (C.i, C.h, C.j, C.x, C.y)) fun C C' h => ?_
  obtain ⟨i, l, j, x, y⟩ := C
  obtain ⟨i', l', j', x', y'⟩ := C'
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

/-- Exchange of the two middles. -/
def turn {A : Scheme} (C : Copy A) : Copy A := ⟨C.j, C.h, C.i, C.y, C.x⟩

/-- The spatial index of the first middle. -/
def idx {A : Scheme} (C : Copy A) : ℕ := C.x .bottom + C.x .top

/-- The first index with a property. -/
def IsFirst {n : ℕ} (P : Fin n → Prop) (i : Fin n) : Prop := P i ∧ ∀ j < i, ¬ P j

variable {k : ℝ} {p : Profile}

namespace Sys

variable (S : Sys k p)

/-- The central records of one update. -/
def obs (D : ℝ) (C : Copy S.A) (u : Update) : Update :=
  (C.middle S.L D false u.old, u.draws.record (C.wCut p S.L D), C.middle S.L D true u.new)

/-- The updates which fit a copy, with the shorter middle labels. -/
def fit (D : ℝ) (C : Copy S.A) : Set Update :=
  {u | u.old ∈ C.mTest S.L D false false ∧ u.draws ∈ C.wTest p S.L D ∧ u.new ∈ C.mTest S.L D true false}

/-- `C` is the copy read at the levels `a`, `b`: the first longer middle labels, and the first shield labels compatible with them. -/
def Sel (D : ℝ) (a b : End → ℕ) (u : Update) (C : Copy S.A) : Prop :=
  C.x = a ∧ C.y = b ∧ ∀ e,
    IsFirst (fun i => ((S.A e).mid i).fits e (D + a e * S.L) true u.old) (C.i e) ∧
    IsFirst (fun j => ((S.A e).mid j).fits e (D + b e * S.L) true u.new) (C.j e) ∧
    IsFirst (fun h => (S.A e).fits (C.i e) h (C.j e) (a e - min (a e) (b e)) (b e - min (a e) (b e)) ∧
      ∀ s, e.wallValue (p.wall s) ≠ 0 →
        ((S.A e).edge h s).fits e (max (D + a e * S.L) (D + b e * S.L)) false (walkArc u.draws s false)) (C.h e)

/-- The copy read at two levels; arbitrary if there is none. -/
def pickAt [Nonempty (Copy S.A)] (D : ℝ) (a b : End → ℕ) (u : Update) : Copy S.A :=
  Classical.epsilon (S.Sel D a b u)

/-! ### The laws -/

/-- The cut at a vertex. -/
def lev (k : ℝ) (p : Profile) (S : Sys k p) (D : ℝ) (full : Bool) (X : Chain) (j : ℤ) : End → ℕ :=
  fun e => ((S.T e).mask p k e S.L D full X).cut j

/-- The update of the row `0`. -/
def upd (k : ℝ) (p : Profile) (X : Chain) : Update := (X.old 0, (X 0).walks p k, X.old 1)

def pick [Nonempty (Copy S.A)] (D : ℝ) (X : Chain) : Copy S.A :=
  S.pickAt D (S.lev k p D true X 0) (S.lev k p D true X 1) (Sys.upd k p X)

/-- The selected copy with its records. -/
def aLaw [Nonempty (Copy S.A)] (P : Measure Chain) (D : ℝ) : Measure (Copy S.A × Update) :=
  P.map fun X => (S.pick D X, S.obs D (S.pick D X) (Sys.upd k p X))

/-- The longer label of the input, and a compatible shield label for the walks before it. -/
def past (D : ℝ) (C : Copy S.A) : Set Chain :=
  {X | X.old 0 ∈ C.mTest S.L D false true ∧ ∃ C' : Copy S.A, C'.compatible ∧ C'.j = C.i ∧ C'.y = C.x ∧
    (X (-1)).walks p k ∈ C'.wTest p S.L D}

/-- The records of the inputs. -/
def inp (P : Measure Chain) (D : ℝ) (C : Copy S.A) : Measure Curve :=
  (P.restrict (S.past D C)).map fun X => C.middle S.L D false (X.old 0)

/-- The reference law of the three records. -/
def ref (P : Measure Chain) (D : ℝ) (C : Copy S.A) : Measure Update :=
  joint (S.inp P D C) (S.F C D).reference

/-- The whole middle given its record, under the reference law of a middle. -/
def rho (D : ℝ) (C : Copy S.A) : Kernel Curve Curve :=
  if _h : IsFiniteMeasure ((p.Q k).restrict (C.mTest S.L D false false)) then
    condDistrib id (C.middle S.L D false) ((p.Q k).restrict (C.mTest S.L D false false)) else 0

/-- The mass of the ends given the three records. -/
def den (D : ℝ) (C : Copy S.A) (z : Update) : ℝ≥0∞ :=
  ∫⁻ x, (S.F C D).outer z.1 (C.missing S.L D false x) z.2 univ ∂S.rho D C z.1

/-- The comparison law on one copy. -/
def qOne (P : Measure Chain) (D : ℝ) (C : Copy S.A) : Measure Update :=
  (S.ref P D C).withDensity fun z => ENNReal.ofReal (Real.exp (-idx C)) * S.den D C z

/-- The comparison law on all compatible copies. -/
def qLaw (P : Measure Chain) (D : ℝ) : Measure (Copy S.A × Update) :=
  Measure.sum fun C : {C : Copy S.A // C.compatible} => (S.qOne P D C.1).map (Prod.mk C.1)

/-- Exchange of the two middles on copies with records. -/
def flip (z : Copy S.A × Update) : Copy S.A × Update := (turn z.1, z.2.swap)

/-- The label of the first vertex with the record of the first middle. -/
def vtx (z : Copy S.A × Update) : (((e : End) → Fin (S.A e).m) × (End → ℕ)) × Curve := ((z.1.i, z.1.x), z.2.1)

end Sys

/-! ### Entropy -/

/-- A probability law `α` and a finite law `q` which is a density in the first of two exchanged variables, against a symmetric measure. -/
structure Ent {Z E : Type} [MeasurableSpace Z] [MeasurableSpace E] (α q : Measure Z) (σ : Z → Z) (r : Z → E) (w : Z → ℕ)
    (C c : ℝ) : Prop where
  prob : IsProbabilityMeasure α
  mσ : Measurable σ
  inv : ∀ z, σ (σ z) = z
  mr : Measurable r
  mw : Measurable w
  mass : q univ ≤ ENNReal.ofReal C
  dom : α ≤ q.withDensity fun z => ENNReal.ofReal (C * Real.exp (w z))
  tail : ∀ n : ℕ, α {z | n ≤ w z} ≤ ENNReal.ofReal (C * Real.exp (-c * n))
  law : α.map r = α.map (r ∘ σ)
  sym : ∃ (Γ : Measure Z) (f : E → ℝ≥0∞), Γ.map σ = Γ ∧ Measurable f ∧ q = Γ.withDensity (f ∘ r)

/-- Sets which are small for `q` are small for the exchanged law. -/
def NullStep : Prop := ∀ C c : ℝ, 0 < C → 0 < c → ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
  ∀ (Z E : Type) [MeasurableSpace Z] [MeasurableSpace E] (α q : Measure Z) (σ : Z → Z) (r : Z → E) (w : Z → ℕ),
    Ent α q σ r w C c → ∀ B, MeasurableSet B → q B ≤ ENNReal.ofReal δ → α (σ ⁻¹' B) ≤ ENNReal.ofReal η

/-- If the density is almost a function whose law is almost symmetric, then `α` is almost symmetric. -/
def SymStep : Prop := ∀ C c : ℝ, 0 < C → 0 < c → ∀ η : ℝ, 0 < η → ∃ ε : ℝ, 0 < ε ∧
  ∀ (Z E : Type) [MeasurableSpace Z] [MeasurableSpace E] (α q : Measure Z) (σ : Z → Z) (r : Z → E) (w : Z → ℕ),
    Ent α q σ r w C c → ∀ u : Z → ℝ, Measurable u → (∀ z, 0 ≤ u z) →
      ∫⁻ z, ENNReal.ofReal |u z - (α.rnDeriv q z).toReal| ∂q ≤ ENNReal.ofReal ε →
      (∀ B, MeasurableSet B → |α.real (u ⁻¹' B) - α.real (σ ⁻¹' (u ⁻¹' B))| ≤ ε) →
      ∀ B, MeasurableSet B → α (σ ⁻¹' B) ≤ α B + ENNReal.ofReal η

/-! ### The laws of the records -/

/-- A chain whose row `0` has the law `A`. -/
def ChainOf (k : ℝ) (p : Profile) (A : Measure Update) (P : Measure Chain) : Prop :=
  StripChain p k P ∧ AEMeasurable (Sys.upd k p) P ∧ P.map (Sys.upd k p) = A

def ChainStep (k : ℝ) (p : Profile) : Prop := ∀ (ν : Measure Curve) (A : Measure Update),
  p.stepLaw k ν A → A.map Update.new = ν → ∃ P, ChainOf k p A P

/-- The two laws have the structure needed for the entropy, uniformly. -/
def DataStep (S : Sys k p) : Prop := ∀ _ : Nonempty (Copy S.A), ∀ (A : Measure Update) (P : Measure Chain), ChainOf k p A P →
  ∃ C c D₁ : ℝ, 0 < C ∧ 0 < c ∧ ∀ D, D₁ ≤ D →
    AEMeasurable (fun X => (S.pick D X, S.obs D (S.pick D X) (Sys.upd k p X))) P ∧ Ent (S.aLaw P D) (S.qLaw P D) S.flip S.vtx (fun z => idx z.1) C c

/-- The comparison law is bounded by the law of the update, copy by copy. -/
def DomStep (S : Sys k p) : Prop := ∀ (A : Measure Update) (P : Measure Chain), ChainOf k p A P →
  ∃ C D₁ : ℝ, 0 < C ∧ ∀ D, D₁ ≤ D → ∀ (G : Set Update) (t : ℝ≥0∞), MeasurableSet G →
    (∀ C : Copy S.A, C.compatible → A {u | u ∈ S.fit D C ∧ S.obs D C u ∈ G} ≤ t) →
    S.qLaw P D (Prod.snd ⁻¹' G) ≤ ENNReal.ofReal C * t

/-- The records are close to the whole paths. -/
def CloseStep (S : Sys k p) : Prop := ∀ ε : ℝ, 0 < ε → ∃ D₁ : ℝ, ∀ D, D₁ ≤ D → ∀ C : Copy S.A, C.compatible →
  ∀ u ∈ S.fit D C, dist (S.obs D C u) u ≤ ε

/-- Almost surely there is a copy, and it fits. -/
def SelStep (S : Sys k p) : Prop := ∀ (A : Measure Update) (P : Measure Chain), ChainOf k p A P →
  ∃ D₁ : ℝ, ∀ D, D₁ ≤ D → ∀ᵐ X ∂P, ∃ C : Copy S.A,
    S.Sel D (S.lev k p D true X 0) (S.lev k p D true X 1) (Sys.upd k p X) C ∧ C.compatible ∧ Sys.upd k p X ∈ S.fit D C ∧ X ∈ S.past D C

/-- **Localization.** Once the exchanged law is absolutely continuous, the density is almost a function whose law is almost symmetric. -/
def LocStep (S : Sys k p) : Prop := ∀ _ : Nonempty (Copy S.A), ∀ (A : Measure Update) (P : Measure Chain), ChainOf k p A P →
  A.map Update.swap ≪ A → ∀ ε : ℝ, 0 < ε → ∃ D₁ : ℝ, ∀ D, D₁ ≤ D →
    ∃ u : Copy S.A × Update → ℝ, Measurable u ∧ (∀ z, 0 ≤ u z) ∧
      ∫⁻ z, ENNReal.ofReal |u z - ((S.aLaw P D).rnDeriv (S.qLaw P D) z).toReal| ∂S.qLaw P D ≤ ENNReal.ofReal ε ∧
      ∀ B, MeasurableSet B → |(S.aLaw P D).real (u ⁻¹' B) - (S.aLaw P D).real (S.flip ⁻¹' (u ⁻¹' B))| ≤ ε

end IGBlueprint.Lib.N12_2Fin
