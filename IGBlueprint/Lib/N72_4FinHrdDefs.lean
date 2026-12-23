import IGBlueprint.Lib.N72_4FinDefs

/-!
# Node 72.4: the split of `OrdStep` and `ProbeStep`

The field of the collision disk is read in turns, in the half-plane (`dfl`). `Rg` is the ordinary graph `recordGraph` over a field in a window. `Match`: near a
contact with the boundary the wall is the second line of a gate pair and the boundary is the first line, seen from its right side.

* `SeenStep`: at each contact with a positive gap the wall is seen in this way, for each typical set of gate pairs (28.2 and the plane picture).
* `GateEndStep`: the graphs at a contact of a gate pair which ends an excursion (5.3, restart at a rational time).
* `GateAeStep`: near an accumulation of contacts the probes from almost every start (5.2 and 5.3).
* `TrapStep`: in the disk the probe from a fixed point is caught near its start by probes from a set of starts which is not null.
* `PullStep` (deterministic): from `Rg` to `recordGraph`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit Rec)

/-- The half disc at the real point `x`. -/
def hb (x r : ℝ) : Window := win (H ∩ Metric.ball (x : ℂ) r)

/-- The half disc with its real points. -/
def hbc (x r : ℝ) : Set ℂ := {z | 0 ≤ z.im ∧ ‖z - x‖ < r}

/-- The field of the collision disk in turns, normalized for the wall of the side `s`; `w` is the driver. -/
def dfl (p : ConeProfile) (w : ℝ) (g : DiskField) (s : Side) (V : Window) : Fld V :=
  pullAdd V (fun z => Complex.exp (Complex.I * ((w : ℂ) + fullTurn * z)))
    (fun z => chi (dual p.K) * (s.θ + π) - chi (dual p.K) * (π/2 + ((w : ℂ) + fullTurn * z).re) -
      p.circular.strength p.K * ((w : ℂ) + fullTurn * z).re - p.b * ((w : ℂ) + fullTurn * z).im) (-g)

/-- **The ordinary graph over a field in a window.** -/
def Rg (k : ℝ) (T : TestFamily) {V : Window} (h : Fld V) (W : Word) (B : Curve) (J : Cap → SphereMap → Curve → ℝ → Prop) : Prop :=
  ∃ (U : Region) (f : SphereMap) (a : ℂ → ℝ) (N : Cap) (C : Curve) (G : HField),
    W.ready ∧ (W,C,G) ∈ T ∧ C = jointGraph ((k,W),G) ∧ ChordChart f U (f (pt 0)) (f pole) ∧ U ⊆ onSphere V ∧
    Lift H (localCoord f) a ∧ N.valid ∧ points N.inside ⊆ H ∧
    restrictField N.inside G = coordField N.inside (localCoord f) a (chi k) h ∧
    ∃ v ∈ Ioo (0 : ℝ) 1, B = (C.part 0 v).map f ∧ (C.part 0 v).trace ⊆ closure (onSphere N.inside) \ N.edge.trace ∧ J N f C v

/-- The graph ends at a point of the left side where the sum of the weights is `h`. -/
def Lands (W : Word) (h : ℝ) (x : Sph) : Cap → SphereMap → Curve → ℝ → Prop :=
  fun _ f C v => ∃ y < (0 : ℝ), y ∉ W.marks ∧ W.cum .left |y| = h ∧ C.run v = realPt y ∧ f (realPt y) = x

/-- The flat side of the cap is on the real line. -/
def Flat : Cap → SphereMap → Curve → ℝ → Prop := fun N f _ _ => MapsTo f (realPt '' N.flat) (range realPt)

/-- The two graphs at a contact which ends an excursion. -/
def EndRec (k h : ℝ) (T : TestFamily) {V : Window} (f : Fld V) (A : Curve) (t : ℝ) : Prop :=
  (∃ a ∈ Ioo (0 : ℝ) t, ∃ W : Word, Rg k T f W (A.part a t) (Lands W h (A.run t))) ∧
    ∃ b ∈ Ioo t 1, Rg k T f (.adjacent h 0) (A.part t b) fun _ _ _ _ => True

/-- **The curve `A` near its contact at the time `t` with the real point `x` is the second line of a gate pair**, and the real line is the first line, seen from its
right side by the chart `φ`. -/
structure Match (k : ℝ) (g : GatePair) (G : HField) (x r : ℝ) (f : Fld (hb x r)) (A : Curve) (t : ℝ) (φ : ℂ → ℂ) (α : ℂ → ℝ) (u v : ℝ)
    (ρ τ : ℝ → ℝ) : Prop where
  pos : 0 < r
  cont : ContinuousOn φ (hbc x r)
  inj : InjOn φ (hbc x r)
  diff : DifferentiableOn ℂ φ (points (hb x r))
  maps : MapsTo φ (hbc x r) H
  lift : Lift (points (hb x r)) φ α
  field : f = coordField (hb x r) φ α (chi k) (shift G (g.β * chi k))
  con : (u, v) ∈ (g.first k G).gateContacts (g.second k G)
  at_ : φ x = (g.first k G).pos u
  bank : ρ x = u ∧ ContinuousOn ρ (Ioo (x-r) (x+r)) ∧ StrictAntiOn ρ (Ioo (x-r) (x+r)) ∧
    ∀ y ∈ Ioo (x-r) (x+r), ρ y ∈ Ioo (0 : ℝ) 1 ∧ φ y = (g.first k G).pos (ρ y)
  time : t ∈ Ioo (0 : ℝ) 1 ∧ A.run t = realPt x ∧ τ t = v
  wall : ∃ η > 0, Icc (t-η) (t+η) ⊆ Ioo 0 1 ∧ ContinuousOn τ (Icc (t-η) (t+η)) ∧ StrictMonoOn τ (Icc (t-η) (t+η)) ∧
    ∀ q ∈ Icc (t-η) (t+η), τ q ∈ Ioo (0 : ℝ) 1 ∧ A.run q ∈ pt '' hbc x r ∧ φ (value (A.run q)) = (g.second k G).pos (τ q)

/-! ### The steps -/

/-- **The contact is seen by a gate pair.** -/
def SeenStep : Prop := ∀ p, Fit p → ∀ w, ∀ T : GatePair → Set HField, Typical (dual p.K) T → ∀ᵐ u ∂one p w, ∀ d, Fut p u d →
  ∀ s j t, 1 ≤ j → 0 < gap p s j → t ∈ d.trueVisits s j → ∀ ε > 0, ∃ g G r φ α m n ρ τ, r < ε ∧ g.ordered (dual p.K) .right ∧
    g.height (dual p.K) = gap p s j ∧ G ∈ T g ∧
    Match (dual p.K) g G (d.reading s t) r (dfl p (u.1.W 0) u.2 s _) (d.walls s) t φ α m n ρ τ

/-- **The ends of the excursions of a gate pair.** -/
def GateEndStep : Prop := ∀ k, flowing k → ∀ T, Full k T → ∃ T' : GatePair → Set HField, Typical k T' ∧
  ∀ g G x r (f : Fld (hb x r)) A t φ α m n ρ τ, g.ordered k .right → G ∈ T' g → Match k g G x r f A t φ α m n ρ τ → A.Simple →
    A.trace ⊆ closure half → (∃ a < t, 0 ≤ a ∧ (A.part a t).openTrace ⊆ half) → EndRec k (g.height k / lam k - 2) T f A t

/-- The probes near the time `t`, from almost every start. -/
def AeProbes (k h : ℝ) (T : TestFamily) {V : Window} (f : Fld V) (A : Curve) (t : ℝ) : Prop :=
  ∀ ε > 0, ∃ a b, t-ε < a ∧ a < b ∧ b < t ∧ A.run a ∈ range realPt ∧ A.run b ∈ range realPt ∧ (A.part a b).openTrace ⊆ half ∧
    (value (A.run b)).re < (value (A.run a)).re ∧
    (∃ r ∈ Ioo t 1, Rg k T f (.adjacent h 0) (A.part b r) fun _ _ _ _ => True) ∧
    ∀ᵐ y : ℝ, y ∈ Ioo (value (A.run b)).re (value (A.run a)).re → ∃ (B : Curve), ∃ v ∈ Ioo a b, ∃ r ∈ Ioo t 1,
      B.start = realPt y ∧ B.finish = A.run v ∧ B.trace ⊆ closure half ∧ Rg k T f (.adjacent h (-2-h)) (B.join (A.part v r)) Flat

/-- **The probes of a gate pair near an accumulation of contacts.** -/
def GateAeStep : Prop := ∀ k, flowing k → ∀ T, Full k T → ∃ T' : GatePair → Set HField, Typical k T' ∧
  ∀ g G x r (f : Fld (hb x r)) A t φ α m n ρ τ, g.ordered k .right → G ∈ T' g → Match k g G x r f A t φ α m n ρ τ → A.Simple →
    A.trace ⊆ closure half → t ∈ closure ({q | A.run q ∈ range realPt} ∩ Iio t) → AeProbes k (g.height k / lam k - 2) T f A t

/-- **The probe from a fixed point is caught near its start.** The new set of tests allows to compare graphs in all charts. -/
def TrapStep : Prop := ∀ p, Fit p → ∀ w s, ∀ h ∈ Ioo (-2 : ℝ) 0, ∀ T, Full (dual p.K) T → ∃ T₁, Full (dual p.K) T₁ ∧ ∀ z : ℝ, (∀ n : ℤ, z ≠ n) →
  ∀ᵐ u ∂one p w, ∀ x r r' : ℝ, 0 < r → r < r' → z ∈ Ioo (x-r) (x+r) → (∀ n : ℤ, (n : ℝ) ∉ Icc (x-r') (x+r')) → r' < 1/2 → ∀ N : Set ℝ, volume N = 0 →
    ∀ ε > 0, ∃ y ∉ N, |y-z| < ε ∧ ∀ D : Curve, D.start = realPt y →
      Rg (dual p.K) T₁ (dfl p (u.1.W 0) u.2 s (hb x r)) (.adjacent h (-2-h)) D Flat → D.trace ⊆ closure half →
      ¬ D.trace ⊆ pt '' Metric.closedBall (z : ℂ) ε →
      ∃ (B : Curve), ∃ v ∈ Ioo (0 : ℝ) 1, B.start = realPt z ∧ B.finish = D.run v ∧ B.trace ⊆ closure half ∧
        (D.part 0 v).trace ⊆ pt '' Metric.closedBall (z : ℂ) ε ∧
        Rg (dual p.K) T (dfl p (u.1.W 0) u.2 s (hb x r')) (.adjacent h (-2-h)) (B.join (D.part v 1)) fun _ _ _ _ => True

/-- **From a window to the disk.** -/
def PullStep : Prop := ∀ (d : ConeCollision) (p : ConeProfile) (T : TestFamily) (s : Side) (W : Word) (B : Curve) (V : Window)
  (J : SphereMap → Curve → ℝ → Prop), points V ⊆ H → InjOn raw (onSphere V) → Fit p →
  Rg (dual p.K) T (dfl p (d.restart.W 0) d.field s V) W B (fun _ => J) → recordGraph d p T s W B J

end IGBlueprint.Lib.N72_4Fin
