import IGBlueprint.Lib.N35_1Defs

/-!
Imaginary Geometry IV, Theorem 1.10 at kappa = 2 for a domain whose complement is compact:
the definitions of the proof, and the statements in which its parts meet. This file proves nothing.

The domain is `U`. A point `a` outside `U` is chosen and the domain is inverted about it, which gives
`Dt U a`, a domain containing 0; the growth from infinity of the plane is a growth from 0 there.
`View`, `Law` and `Pair` are those of the round exterior (`N35_1Defs`) with `U` in place of the
exterior of a disk.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.P6b

/-! ### The domain and its inversion -/

/-- The hypotheses on the domain and the mean, and the choice of a point outside the domain. -/
structure Dom (U : Window) (m : ℂ → ℝ) (a : ℂ) : Prop where
  mean : properMean U m
  outer : ∃ R : ℝ, ∀ v : ℂ, R < ‖v‖ → v ∈ points U
  parts : ∀ A, IsComp (onSphere U)ᶜ A → pole ∉ A → A.Nontrivial
  bounded : ∃ R C : ℝ, ∀ v : ℂ, R < ‖v‖ → v ∈ points U → |m v| ≤ C
  centre : a ∉ points U

/-- From the inverted picture back to the domain. -/
def back (a y : ℂ) : ℂ := a + y⁻¹

/-- From the domain to the inverted picture. -/
def push (a v : ℂ) : ℂ := (v - a)⁻¹

/-- The inverted domain, with the image 0 of infinity. -/
def dt (U : Window) (a : ℂ) : Set ℂ := {y | y = 0 ∨ back a y ∈ points U}

abbrev Dt (U : Window) (a : ℂ) : Window := win (dt U a)

/-- The inverted domain without 0. -/
abbrev punct (U : Window) (a : ℂ) : Window := win (dt U a \ {0})

/-- The mean in the inverted picture, filled in at 0 by its limit. -/
def mInv (a : ℂ) (m : ℂ → ℝ) (y : ℂ) : ℝ :=
  if y = 0 then limUnder (𝓝[≠] (0 : ℂ)) (fun u => m (back a u)) else m (back a y)

/-- The mean of the inverted and negated field, shifted by the constant `c`. -/
def nu (a : ℂ) (m : ℂ → ℝ) (c : ℝ) : ℂ → ℝ := fun y => c - mInv a m y

/-! ### Two samples -/

structure View (U : Window) (a : ℂ) (Ω : Type) where
  sample : TreeSample U Ω
  growth : Ω → Ray
  inv : Ω → Fld (Dt U a)

variable {Ω : Type} [MeasurableSpace Ω] {U : Window} {a : ℂ} {m : ℂ → ℝ} {θ : ℝ}
  {P : Measure Ω} {z w : ℕ → ℂ}

def Law (P : Measure Ω) (m : ℂ → ℝ) (θ : ℝ) (z w : ℕ → ℂ) (A : View U a Ω) : Prop :=
  A.sample.valid P m 2 θ z w ∧
  HasLawOn P (fun x => (A.growth x, A.inv x))
    (maximal (ordinaryInversion 2) (Dt U a) (nu a m (N35_1.shift351 θ))) ∧
  ∀ᵐ x ∂P, PullAdd (back a) (fun _ => N35_1.shift351 θ) (-(A.sample.field x))
    (restrictField (punct U a) (A.inv x))

structure Pair (P : Measure Ω) (m : ℂ → ℝ) (θ : ℝ) (z w : ℕ → ℂ)
    (A B : View U a Ω) : Prop where
  dom : Dom U m a
  labels : range w = dyadicSeeds U
  distinct : Function.Injective w
  l : Law P m θ z w A
  r : Law P m θ z w B
  indep : IndependentOver P A.sample.field A.sample.extra
  mates : P.map A.sample.extra = P.map B.sample.extra
  same : A.sample.observedAt z =ᵐ[P] B.sample.observedAt z
  extra : A.sample.additional w =ᵐ[P] B.sample.additional w

/-! ### What the lines and the growth say -/

/-- The points of a line. -/
def branch (Y : OpenPath) : Set ℂ := ⋃ n, (Y n).finiteTrace

/-- The line `Y i` stays, in the inverted picture, in one compact part of the domain. -/
def Esc (U : Window) (a : ℂ) (Y : ℕ → OpenPath) (i : ℕ) : Prop :=
  ∃ K : Set ℂ, IsCompact K ∧ K ⊆ dt U a ∧
    ∀ n, ∀ v ∈ (Y i n).finiteTrace, v ≠ a ∧ push a v ∈ K

/-- The growth `X` is at the label `w i` at time `t`. -/
def At (U : Window) (a : ℂ) (w : ℕ → ℂ) (X : Ray) (i : ℕ) (t : ℝ) : Prop :=
  Ray.live (Dt U a) X t ∧ Ray.atPoint (Dt U a) 0 X t = push a (w i)

/-- `X` visits the label `i` before the label `j`. -/
def First (U : Window) (a : ℂ) (w : ℕ → ℂ) (X : Ray) (i j : ℕ) : Prop :=
  ∃ s, At U a w X i s ∧ ∀ t ≤ s, ¬At U a w X j t

/-! ### The statements in which the parts meet -/

/-- S1. The inverted domain is a domain of the kind the growth needs. -/
def DomainStmt : Prop :=
  ∀ (U : Window) (a : ℂ) (m : ℂ → ℝ), Dom U m a →
    IsOpen (dt U a) ∧ (∀ c : ℝ, properData (Dt U a) (nu a m c)) ∧ thickBoundary (Dt U a)

/-- S2. The growth in the inverted domain is one path which leaves every compact part. -/
def GrowthStmt : Prop :=
  ∀ (U : Window) (a : ℂ) (m : ℂ → ℝ), Dom U m a →
    Exhausts (Dt U a) (exhauster (Dt U a)) ∧
    (∀ (c : ℝ) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Ray}
      {H : Ω → Fld (Dt U a)},
      HasLawOn P (fun x => (X x, H x)) (maximal (ordinaryInversion 2) (Dt U a) (nu a m c)) →
      ∀ᵐ x ∂P, Ray.consistent (exhauster (Dt U a)) (X x) ∧
        ∀ n, (X x n).admissibleTo ((X x n).exitTime (exhauster (Dt U a) n))) ∧
    ∀ X : Ray, Ray.consistent (exhauster (Dt U a)) X →
      (∀ n, (X n).admissibleTo ((X n).exitTime (exhauster (Dt U a) n))) →
      (∀ n k, n ≤ k → Ray.endTime (Dt U a) X n ≤ Ray.endTime (Dt U a) X k ∧
        ∀ s ≤ Ray.endTime (Dt U a) X n, (X n).η s = (X k).η s) ∧
      (∀ n s, s ≤ Ray.endTime (Dt U a) X n → Ray.atPoint (Dt U a) 0 X s = (X n).η s) ∧
      (∀ n, ∃ K : Set ℂ, IsCompact K ∧ K ⊆ dt U a ∧
        ∀ s ≤ Ray.endTime (Dt U a) X n, Ray.atPoint (Dt U a) 0 X s ∈ K) ∧
      (∀ K : Set ℂ, IsCompact K → K ⊆ dt U a → ∃ n u₀, u₀ < Ray.endTime (Dt U a) X n ∧
        ∀ u, u₀ < u → u ≤ Ray.endTime (Dt U a) X n → Ray.atPoint (Dt U a) 0 X u ∉ K)

/-- S3. The stops of a line of a domain are compact connected sets which increase. -/
def ExitsStmt : Prop :=
  ∀ (U : Window), U ≠ ⊤ → ∀ (z : ℂ) (γ : Ray),
    Exhausts (around U z) (exhauster (around U z)) →
    Ray.consistent (exhauster (around U z)) γ →
    (∀ n, (γ n).geometricTo (Ray.endTime (around U z) γ n)) →
    (∀ n, IsCompact (Ray.geometry U z γ n).finiteTrace ∧
      (Ray.geometry U z γ n).finiteTrace ⊆ points U ∧
      IsPreconnected (Ray.geometry U z γ n).finiteTrace ∧
      z ∈ (Ray.geometry U z γ n).finiteTrace) ∧
    Monotone fun n => (Ray.geometry U z γ n).finiteTrace

/-- S4. Two escaping lines agree near infinity. -/
def MergeStmt : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {U : Window} {a : ℂ} {m : ℂ → ℝ} {θ : ℝ} {P : Measure Ω}
    {z w : ℕ → ℂ} {A B : View U a Ω}, Pair P m θ z w A B →
    ∀ C : View U a Ω, Law P m θ z w C →
    ∀ᵐ x ∂P, ∀ i j, Esc U a (C.sample.additional w x) i → Esc U a (C.sample.additional w x) j →
      ∃ ρ : ℝ, ∀ v : ℂ, ρ < ‖v - a‖ →
        (v ∈ branch (C.sample.additional w x i) ↔ v ∈ branch (C.sample.additional w x j))

/-- S5. The order in which the growth visits two escaping labels is one function of the lines. -/
def OrderStmt : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {U : Window} {a : ℂ} {m : ℂ → ℝ} {θ : ℝ} {P : Measure Ω}
    {z w : ℕ → ℂ} {A B : View U a Ω}, Pair P m θ z w A B →
    ∃ φ : (ℕ → OpenPath) → ℕ → ℕ → Prop, ∀ C : View U a Ω, Law P m θ z w C →
      ∀ᵐ x ∂P, ∀ i j, i ≠ j → Esc U a (C.sample.additional w x) i →
        Esc U a (C.sample.additional w x) j →
        ((∃ t, At U a w (C.growth x) i t) ∨ (∃ t, At U a w (C.growth x) j t)) →
        (φ (C.sample.additional w x) i j ↔ First U a w (C.growth x) i j)

/-- S6. The line from a visited label escapes. -/
def StayStmt : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {U : Window} {a : ℂ} {m : ℂ → ℝ} {θ : ℝ} {P : Measure Ω}
    {z w : ℕ → ℂ} {A B : View U a Ω}, Pair P m θ z w A B →
    ∀ C : View U a Ω, Law P m θ z w C →
    ∀ᵐ x ∂P, ∀ i t, At U a w (C.growth x) i t → Esc U a (C.sample.additional w x) i

/-- S7. The growths of the two samples have the same code. -/
def SameStmt : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {U : Window} {a : ℂ} {m : ℂ → ℝ} {θ : ℝ} {P : Measure Ω}
    {z w : ℕ → ℂ} {A B : View U a Ω}, Pair P m θ z w A B →
    ∀ᵐ x ∂P, Ray.code (Dt U a) (A.growth x) = Ray.code (Dt U a) (B.growth x)

/-- S8. The marks of a line which does not escape agree in the two samples. -/
def ZeroStmt : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {U : Window} {a : ℂ} {m : ℂ → ℝ} {θ : ℝ} {P : Measure Ω}
    {z w : ℕ → ℂ} {A B : View U a Ω}, Pair P m θ z w A B →
    ∀ᵐ x ∂P, ∀ i, ¬Esc U a (A.sample.additional w x) i →
      (A.sample.bankIndex w x - B.sample.bankIndex w x) i = 0

/-- S9. The capacities of the exits of the growth diverge. -/
def DivStmt : Prop :=
  ∀ (U : Window) (a : ℂ) (m : ℂ → ℝ), Dom U m a →
    ∀ (c : ℝ) (J : Measure (MaxPair (Dt U a))),
      Maximal (ordinaryInversion 2) (Dt U a) (nu a m c) (exhauster (Dt U a)) J →
      ∀ᵐ y ∂J, divergent (Dt U a) (fun n => (y.1 n).exitPath (exhauster (Dt U a) n))

end IGBlueprint.Lib.P6b
