import IGBlueprint.Lib.N78_MvaTxt
import IGBlueprint.Lib.N78_MocDef
import IGBlueprint.Lib.N78_MctPts

/-!
# Node 78.1, `LinesValued'`: the steps

`Rec`: a local record with its harmonic part `g`, which is a density (so that `g` is THE conditional mean and not a junk value of `regular`).
`RaySides`, `ContSides`, `PathSides`, `MergeTies`: the clauses of `CutValued'`, sorted by the line they speak about.

Steps, each:
* `RaySidesStep`: one seed line alone (62.1, 62.5, 30.4);
* `ContSidesStep`: the seed line and its continuation (`N78_Moc.fibres` and `PathSidesStep` in the slit chart);
* `PathSidesStep`: the boundary line stopped at a FIXED closed set, alone (4.5, `flowMean`);
* `MergeTieStep`: the ties at the point where the boundary line merges with the seed line;
* `FollowStep`: the values pass from a local set to a larger one, in all charts.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mva

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Mco
open IGBlueprint.Lib.N78_Mct (SetRec)

/-- The open upper half plane at the real points of an interval. -/
def bar (s t : ℝ) : Set ℂ := (fun x : ℝ => (x : ℂ)) '' Ioo s t

/-- A local record `F` with the removed set `T`, thin and attached to the outside, and its harmonic part `g`, a density. -/
structure Rec {K : Type} [MeasurableSpace K] (P : Measure HField) (F : HField → K) (T : K → Set ℂ) (g : K → ℂ → ℝ) : Prop where
  meas : Measurable F
  sets : ∀ O : Set ℂ, IsOpen O → MeasurableSet {y | Disjoint (T y) O}
  opens : ∀ y, IsOpen (H \ T y)
  harm : ∀ᵐ h ∂P, Harmonic (H \ T (F h)) (g (F h))
  int : ∀ᵐ h ∂P, LocallyIntegrableOn (g (F h)) (points hWin)
  green : GreenGiven P (MeasurableSpace.comap F inferInstance) id (fun h => regular hWin (g (F h))) (fun h => H \ T (F h))
  thin : ∀ᵐ h ∂P, ThinIn (T (F h)) ∧ Attached (T (F h))

/-! ### The clauses -/

/-- The values at one seed line. -/
def RaySides (q θ : ℝ) (z : ℂ) (T : Set ℂ) (g : ℂ → ℝ) (γ : Ray) : Prop :=
  let L := Ray.limitPath hWin z γ
  SideValues q T g L θ ∧ SeedTie q T g L θ ∧ ∀ y, GapLands z γ y → LandTie q T g L θ y

/-- The values at the continuation. -/
def ContSides (q : ℝ) (z : ℂ) (T : Set ℂ) (g : ℂ → ℝ) (γ : Ray) (Cn : Curve) : Prop :=
  let L := Ray.limitPath hWin z γ
  SideValues q T g Cn 0 ∧ JoinTie q T g L Cn L.finish ∧
    ∀ y, GapLands z γ y → StartTie q T g Cn 0 ∧
      ∀ y' : ℝ, y' ≠ 0 → (y' ∉ uIcc 0 y → LandTie q T g Cn 0 y') ∧ JoinTie q T g Cn Cn (pt (y' : ℂ))

/-- The values at the boundary line, stopped or not. -/
def PathSides (q : ℝ) (T : Set ℂ) (g : ℂ → ℝ) (X : Curve) : Prop :=
  SideValues q T g X 0 ∧ StartTie q T g X 0 ∧ ∀ y : ℝ, y ≠ 0 → LandTie q T g X 0 y ∧ JoinTie q T g X X (pt (y : ℂ))

/-- The ties at the merge point of the boundary line `X`, stopped as `X'`, with the seed line `L`. -/
def MergeTies (q : ℝ) (T : Set ℂ) (g : ℂ → ℝ) (X X' L : Curve) : Prop :=
  ∀ t ∈ Ico (0 : ℝ) 1, L.run t = X'.finish → L.run t ≠ L.finish → L.run '' Icc t 1 ⊆ X.trace →
    CuspTie q T g X' L X'.finish ∧ CuspTie q T g L X' X'.finish ∧ JoinTie q T g X' L X'.finish

/-! ### The steps -/

/-- **Open.** One seed line alone. -/
def RaySidesStep : Prop :=
  ∀ (q : ℝ) (w : Word) (z : ℂ) (θ : ℝ), flowing q → w.legal → z ∈ H → ∀ g : Ray → ℂ → ℝ,
    Rec (w.field q) (seedLine q w z θ) (fun γ => (N62_2Fin.curveOf z γ).finiteTrace) g →
      ∀ᵐ h ∂w.field q, RaySides q θ z (N62_2Fin.curveOf z (seedLine q w z θ h)).finiteTrace (g (seedLine q w z θ h)) (seedLine q w z θ h)

/-- **Open.** The seed line and its continuation. -/
def ContSidesStep : Prop :=
  ∀ (q : ℝ) (w : Word) (z : ℂ), flowing q → w.legal → z ∈ H → ∀ Cn : HField → Curve, Measurable Cn →
    (∀ᵐ h ∂w.field q, Cn h = N78_Moc.contLine q w z h) → ∀ g : Ray × Curve → ℂ → ℝ,
    Rec (w.field q) (fun h => (seedLine q w z 0 h, Cn h)) (contSet z) g →
      ∀ᵐ h ∂w.field q, ContSides q z (contSet z (seedLine q w z 0 h, Cn h)) (g (seedLine q w z 0 h, Cn h)) (seedLine q w z 0 h) (Cn h)

/-- **Open.** The boundary line stopped at a fixed closed set. -/
def PathSidesStep : Prop :=
  ∀ (q : ℝ) (w : Word), flowing q → w.ready → ∀ C : Set Sph, IsClosed C → ∀ g : Curve → ℂ → ℝ,
    Rec (w.field q) (fun h => (graphPath q w h).through C) Curve.finiteTrace g →
      ∀ᵐ h ∂w.field q, PathSides q ((graphPath q w h).through C).finiteTrace (g ((graphPath q w h).through C)) ((graphPath q w h).through C)

/-- The boundary line stopped at a closed set read from another record, together with that record. -/
def CutSidesStep : Prop :=
  ∀ (q : ℝ) (w : Word), flowing q → w.ready → ∀ (K : Type) [MeasurableSpace K] (F : HField → K) (S : K → Set ℂ) (D : K → Set Sph),
    Measurable F → SetRec D → ∀ g : K × Curve → ℂ → ℝ,
    Rec (w.field q) (fun h => (F h, (graphPath q w h).through (D (F h)))) (fun k => S k.1 ∪ k.2.finiteTrace) g →
      ∀ᵐ h ∂w.field q, PathSides q (S (F h) ∪ ((graphPath q w h).through (D (F h))).finiteTrace)
        (g (F h, (graphPath q w h).through (D (F h)))) ((graphPath q w h).through (D (F h)))

/-- **Open.** The ties at the merge point. The record holds the seed line, anything else, and the boundary line stopped at a set which contains the
seed line. -/
def MergeTieStep : Prop :=
  ∀ (q : ℝ) (w : Word) (z : ℂ), flowing q → w.legal → z ∈ H → ∀ (K : Type) [MeasurableSpace K] (F : HField → K) (S : K → Set ℂ) (D : K → Set Sph),
    Measurable F → SetRec D →
    (∀ᵐ h ∂w.field q, (seedCurve q w z 0 h).trace ⊆ D (F h) ∧ (seedCurve q w z 0 h).finiteTrace ⊆ S (F h)) → ∀ g : K × Curve → ℂ → ℝ,
    Rec (w.field q) (fun h => (F h, (graphPath q w h).through (D (F h)))) (fun k => S k.1 ∪ k.2.finiteTrace) g →
      ∀ᵐ h ∂w.field q, MergeTies q (S (F h) ∪ ((graphPath q w h).through (D (F h))).finiteTrace)
        (g (F h, (graphPath q w h).through (D (F h)))) (graphPath q w h) ((graphPath q w h).through (D (F h))) (seedCurve q w z 0 h)

/-! ### From a set to a larger one -/

/-- The chart `φ`, `a` of the larger set, seen on `(s₁, t₁)` from the chart `ψ`, `b` of the smaller set `S`, by the real map `m`. -/
structure Moved (q : ℝ) (S : Set ℂ) (g g' : ℂ → ℝ) (φ : ℂ → ℂ) (a : ℂ → ℝ) (s₁ t₁ : ℝ) (ψ : ℂ → ℂ) (b : ℂ → ℝ) (m : ℝ → ℝ) : Prop where
  chart : IsChart S ψ b
  mono : StrictMonoOn m (Icc s₁ t₁)
  cont : ContinuousOn m (Icc s₁ t₁)
  bank : ContinuousOn ψ (H ∪ bar (m s₁) (m t₁))
  same : ∀ x ∈ Ioo s₁ t₁, ψ ((m x : ℝ) : ℂ) = φ (x : ℂ)
  arg : ∀ x ∈ Ioo s₁ t₁, ∀ v, Tendsto a (𝓝[H] (x : ℂ)) (𝓝 v) → Tendsto b (𝓝[H] ((m x : ℝ) : ℂ)) (𝓝 v)
  val : ∀ x ∈ Ioo s₁ t₁, ∀ v, Tendsto (fun u => g (ψ u) - chi q * b u) (𝓝[H] ((m x : ℝ) : ℂ)) (𝓝 v) →
    Tendsto (fun u => g' (φ u) - chi q * a u) (𝓝[H] (x : ℂ)) (𝓝 v)

/-- The values of `g'` at the banks of `S`, off the larger set `T`, are those of `g`. -/
def Follows (q : ℝ) (S T : Set ℂ) (g g' : ℂ → ℝ) : Prop :=
  ∀ φ a, IsChart T φ a → ∀ s t : ℝ, s < t → ContinuousOn φ (H ∪ bar s t) → (∀ x ∈ Ioo s t, φ (x : ℂ) ∈ S ∨ (φ (x : ℂ)).im = 0) →
    ∀ s₁ t₁ : ℝ, s < s₁ → s₁ < t₁ → t₁ < t → ∃ ψ b m, Moved q S g g' φ a s₁ t₁ ψ b m

/-- **Open.** The values pass from a local set to a larger one, on the event `E` on which the smaller record is read from the larger one. -/
def FollowStep : Prop :=
  ∀ (q : ℝ) (w : Word), flowing q → ∀ (K Y : Type) [MeasurableSpace K] [MeasurableSpace Y] (F : HField → K) (G : HField → Y) (T : K → Set ℂ)
    (S : Y → Set ℂ) (g' : K → ℂ → ℝ) (g : Y → ℂ → ℝ) (E : Set K) (f : K → Y), MeasurableSet E → Measurable f → Rec (w.field q) F T g' →
    Rec (w.field q) G S g → (∀ᵐ h ∂w.field q, F h ∈ E → G h = f (F h) ∧ S (G h) ⊆ T (F h)) →
      ∀ᵐ h ∂w.field q, F h ∈ E → Follows q (S (G h)) (T (F h)) (g (G h)) (g' (F h))

end IGBlueprint.Lib.N78_Mva
