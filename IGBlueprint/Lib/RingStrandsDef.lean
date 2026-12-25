import IGBlueprint.Lib.N31_1Fin

/-!
# Finitely many strands of one angle cross a ring

Flow lines of one angle in a domain, for every `0 < κ < 4`. A strand is a path which is locally a time segment of a
flow line. Strands which pairwise share no directed arc may touch; only finitely many of them cross a ring.

This file has the statement (`CrossRing`) and the statements of its pieces: `LocalJoin` and `DiscTransfer` are
about the field, `HelperFollows` and `CrossLe` are about paths in the plane only.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real

namespace IGBlueprint.Lib.RingStrands

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N31_1Fin
open IGBlueprint.Lib.N28_2Fin (Co Fol)

/-- The path `x` is in `V` before the time `T`, and not at the time `T`. -/
def ExitAt (x : ℝ → ℂ) (V : Set ℂ) (T : ℝ) : Prop := x T ∉ V ∧ ∀ r < T, x r ∈ V

/-- Both paths leave `V`, and up to their first exits, exits included, they are the same up to a change of time. -/
def SameTo (x y : ℝ → ℂ) (V : Set ℂ) : Prop :=
  ∃ T T', ExitAt x V T ∧ ExitAt y V T' ∧ ∃ e : Iic T ≃o Iic T', ∀ r : Iic T, y (e r) = x r

/-- Near every point which the path from `q` visits, just before the visit, the path from a dyadic point merges into it.
It stays near the point until it merges. -/
def LocAt (L : ℂ → ℝ → ℂ) (q : ℂ) : Prop :=
  ∀ c ε : ℝ, 0 < ε → ∃ l, ∃ p ∈ mesh l, ∃ s ∈ Icc (c - ε) c, ∃ t, Mat (L q) (L p) s t ∧
    ∀ r ≤ t, L p r ∈ closedBall (L q c) ε

/-- What is used of the lines of one plane field, for the seeds `S`: the dyadic lines have finite nets; two lines which
share a directed arc have the same tail; and dyadic lines merge near every point. -/
structure Lines (L : ℂ → ℝ → ℂ) (S : Set ℂ) : Prop where
  tame : Tame L
  hub : HubAt L
  ridge : ∀ q ∈ S, Ridge (L q) q
  arc : ∀ q ∈ S, ∀ p ∈ S, ∀ s t, Co (L q) (L p) s t → Mat (L q) (L p) s t
  loc : ∀ q ∈ S, LocAt L q

/-- A rational disc `ball o (4 * s)` with room in `U`. -/
def GoodDisc (U : Window) (o : ℂ) (s : ℝ) : Prop :=
  ratPoint o ∧ (∃ q : ℚ, s = q) ∧ 0 < s ∧ insideCompactly (ballWin o (6 * s)) U

/-- In one disc the paths `X i` are the lines of one plane field, up to the exit from the disc. -/
def DiscOK (z : ℕ → ℂ) (X : ℕ → ℝ → ℂ) (o : ℂ) (s : ℝ) : Prop :=
  ∃ L : ℂ → ℝ → ℂ, Lines L (range z) ∧
    ∀ i, z i ∈ ball o (4 * s) → SameTo (X i) (L (z i)) (ball o (4 * s))

/-- Near the time `t` the path `σ` is a time segment of some `X i`, in the same direction, before `X i` leaves a good
disc which contains its seed. -/
def Segm (U : Window) (z : ℕ → ℂ) (X : ℕ → ℝ → ℂ) (σ : ℝ → ℂ) (t : ℝ) : Prop :=
  ∃ a b, a < t ∧ t < b ∧ ∃ o s, GoodDisc U o s ∧ ∃ i, z i ∈ ball o (4 * s) ∧
    ∃ T, ExitAt (X i) (ball o (4 * s)) T ∧ ∃ τ, Fol σ (X i) a b τ ∧ ∀ r ∈ Icc a b, τ r < T

/-- A strand crosses the ring between the circles of radii `r₁`, `r₂` around `c`, and is locally a segment of the lines. -/
structure Strand (U : Window) (z : ℕ → ℂ) (X : ℕ → ℝ → ℂ) (c : ℂ) (r₁ r₂ : ℝ) (σ : ℝ → ℂ) : Prop where
  cont : ContinuousOn σ (Icc 0 1)
  ends : (dist (σ 0) c = r₁ ∧ dist (σ 1) c = r₂) ∨ (dist (σ 0) c = r₂ ∧ dist (σ 1) c = r₁)
  mid : ∀ t ∈ Ioo (0 : ℝ) 1, r₁ < dist (σ t) c ∧ dist (σ t) c < r₂
  segm : ∀ t ∈ Ioo (0 : ℝ) 1, Segm U z X σ t

/-- The two strands have a common directed arc. -/
def Share (σ σ' : ℝ → ℂ) : Prop := ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) 1, Co σ σ' s t

/-- The number of strands which cross the ring and pairwise share no directed arc is bounded. -/
def RingBound (U : Window) (z : ℕ → ℂ) (X : ℕ → ℝ → ℂ) (c : ℂ) (r₁ r₂ : ℝ) : Prop :=
  ∃ N : ℕ, ∀ (n : ℕ) (σ : Fin n → ℝ → ℂ), (∀ i, Strand U z X c r₁ r₂ (σ i)) →
    (∀ i j, i ≠ j → ¬ Share (σ i) (σ j)) → n ≤ N

/-- **The theorem.** -/
def CrossRing : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (k θ : ℝ) (P : Measure Ω) (b : Background) (z : ℕ → ℂ) (h : Ω → Fld b.U)
    (γ : Ω → ℕ → Ray), SameField b k P z (fun _ => θ) h γ → dyadicSeeds b.U ⊆ range z →
    ∀ᵐ x ∂P, ∀ (c : ℂ) (r₁ r₂ : ℝ), 0 ≤ r₁ → r₁ < r₂ → closedBall c r₂ ⊆ points b.U →
      RingBound b.U z (fun i => Ray.atPoint b.U (z i) (γ x i)) c r₁ r₂

/-- **Piece 1: localisation.** -/
def LocalJoin : Prop :=
  ∀ {k : ℝ}, flowing k → ∀ {F : WPField (sd k).r → PlaneRay}, PlaneVersion (sd k) F → ∀ (θ : ℝ) (q : ℂ),
    ∀ᵐ h ∂plaw (sd k), LocAt (fun w => ln F θ w h) q

/-- **Piece 2: in one disc the lines are those of a plane field.** All seeds of the disc, and the whole paths up to the
exit. `Q` is any set of plane fields of full measure. -/
def DiscTransfer : Prop :=
  ∀ {k : ℝ}, flowing k → PlaneGraph (sd k) → ∀ {F : WPField (sd k).r → PlaneRay}, PlaneVersion (sd k) F →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (b : Background) (θ : ℝ) (z : ℕ → ℂ) (h : Ω → Fld b.U)
      (γ : Ω → ℕ → Ray), SameField b k P z (fun _ => θ) h γ →
    ∀ (o : ℂ) (s : ℝ), 0 < s → insideCompactly (ballWin o (6 * s)) b.U →
    ∀ Q : Set PlaneField, (∀ᵐ g ∂plaw (sd k), g ∈ Q) →
      ∀ᵐ x ∂P, ∃ g ∈ Q, ∀ i, z i ∈ ball o (4 * s) →
        SameTo (Ray.atPoint b.U (z i) (γ x i)) (ln F θ (z i) g) (ball o (4 * s)) ∧
        ∃ T, ExitAt (Ray.atPoint b.U (z i) (γ x i)) (ball o (4 * s)) T ∧ Ray.live (around b.U (z i)) (γ x i) T

/-- **Piece 3: a dyadic line follows the path to the exit.** The path `σ` starts in the small disc at the time `t` and
leaves the large disc at the time `e`. Then a line from a dyadic seed of the small disc runs along the last part of `σ`
and leaves the large disc together with `σ`. -/
def HelperFollows : Prop :=
  ∀ (U : Window) (z : ℕ → ℂ) (X : ℕ → ℝ → ℂ), (∀ o s, GoodDisc U o s → DiscOK z X o s) →
    dyadicSeeds U ⊆ range z → ∀ o s, GoodDisc U o s → ∀ (σ : ℝ → ℂ) (t e : ℝ), t < e → ContinuousOn σ (Icc t e) →
    (∀ r ∈ Ico t e, Segm U z X σ r) → σ t ∈ ball o (2 * s) → (∀ r ∈ Ico t e, σ r ∈ ball o (4 * s)) →
    σ e ∉ ball o (4 * s) →
    ∃ i, z i ∈ dyadicSeeds U ∧ z i ∈ ball o (2 * s) ∧
      ∃ t₀ ∈ Ioo t e, ∃ τ, Fol σ (X i) t₀ e τ ∧ ExitAt (X i) (ball o (4 * s)) (τ e)

/-- **Piece 4: the count.** -/
def CrossLe : Prop :=
  ∀ (U : Window) (z : ℕ → ℂ) (X : ℕ → ℝ → ℂ), (∀ o s, GoodDisc U o s → DiscOK z X o s) →
    dyadicSeeds U ⊆ range z → ∀ (c : ℂ) (r₁ r₂ : ℝ), 0 ≤ r₁ → r₁ < r₂ → closedBall c r₂ ⊆ points U →
    RingBound U z X c r₁ r₂

end IGBlueprint.Lib.RingStrands
