import IGBlueprint.Lib.N72_7FinAbvDefs
import IGBlueprint.Lib.N47_2FinWalUmt
import IGBlueprint.Lib.N40_1FinLaw

/-!
# Node 72.7, `AbvSide`: the parts

In the domain at the time `v` take the chord from the tip to the boundary point `y`. In the outward coordinate of this chord `y` is `0` and the tip is at infinity. `circ`
takes this coordinate to the circle of the domain, `kh` takes the coordinate of `Near` to it. The word of the chord is random, as the marks at `v` are.

* `AbsCut` (random): the path after `v` begins as such a chord, and the passage field is the field of the chord. What holds for each single word holds for this random word, if it
  is measurable (`Wide`).
* `AbsLoc` (one word, no cone): the chord has a left side, and near `0` this is the walk `wlk` in any field with the same restriction.
* `AbsBank` (cone, geometry): for `y` close to the collision point the left side of the chord runs along the left bank through the start of the lap.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T)
open IGBlueprint.Lib.N72_5Fin (passageField mE)
open IGBlueprint.Lib.N47_2Fin (jointGraph)
open IGBlueprint.Lib.N47_2Fin.Wal (Tri)

/-- From the coordinate of `Near` to the outward coordinate of the chord. `τ` is the cotangent of half the angle from `y` to the tip. -/
def kh (ρ τ : ℝ) : SphereMap := fun z =>
  let t := Complex.tan (ρ * mE z / 2)
  pt (t / (1 - τ * t))

/-- From the outward coordinate of the chord to the circle: `0` goes to `y`, infinity to the tip. -/
def circ (y τ : ℝ) : SphereMap := fun z =>
  if z = pole then pt (cis y * ((τ + Complex.I) / (τ - Complex.I)))
  else pt (cis y * ((1 + τ * value z + Complex.I * value z) / (1 + τ * value z - Complex.I * value z)))

/-- On the diameter of `Near` the outward data of the word have no mark but `0`, and the value `beta`; the tip is not on the closed arc. -/
def Clean (p : ConeProfile) (w : Word) (ρ τ : ℝ) : Prop :=
  (∀ s ∈ Icc (-1 : ℝ) 1, 0 < 1 - τ * Real.tan (ρ * s / 2)) ∧
    ∀ s ∈ Ioo (-(1 / 2) : ℝ) (1 / 2), s ≠ 0 → ∀ u : ℝ, kh ρ τ (realPt s) = realPt u →
      u ∉ (w.outerSteps p.K).changes ∧ (w.outerSteps p.K).value u = beta p

/-- The chord of the word `w` in the field `g`, from the tip to `y`, in the inward coordinate. It is `jointGraph`, not `graphPath`: only this is measurable in `w` and `g`
together, and the word at the time `v` is random. The sides of the chord are given by `Tri`. -/
def crd (K : ℝ) (w : Word) (g : HField) : Curve := jointGraph ((K, w), g)

/-- The passage field in the coordinate of `Near` is the outward field of the chord. -/
def Reads (k ρ τ : ℝ) (F : Fld cap) (g : HField) : Prop := ∃ b : ℂ → ℝ, Lift H (localCoord (kh ρ τ)) b ∧
  (∀ s ∈ Ioo (-(1 / 2) : ℝ) (1 / 2), Tendsto b (𝓝[H] (s : ℂ)) (𝓝 0)) ∧ F = coordField cap (localCoord (kh ρ τ)) b (chi k) (centeredOut k g)

/-- **Null-measurable for each random legal word**: the word has any law `μ`, and given the word the field has the law of the word. The walks are measurable in this sense only. -/
def Wide (K : ℝ) (Q : Set ((Word × ℝ) × HField)) : Prop := ∀ μ : Measure (Word × ℝ), IsFiniteMeasure μ → (∀ᵐ a ∂μ, a.1.legal) →
  NullMeasurableSet Q (μ ⊗ₘ N40_1Fin.fk K Prod.fst measurable_fst)

/-- All marks at the time `v` lie between the tip and the closed arc about `y`, which ends before the tip. -/
def Beyond (p : ConeProfile) (x : DiskPair) (v : ℝ≥0) (y ρ : ℝ) : Prop :=
  (∀ i : (markedWord p).Idx, x.1.W v < x.1.V i v ∧ x.1.V i v < y - ρ) ∧ y + ρ < x.1.W v + 2 * π

/-- The closed half disc of `Near`, in the domain at the time `v`. -/
def nbh (y ρ : ℝ) : Set ℂ := (fun z : Sph => Complex.exp (Complex.I * ((y : ℂ) + ρ * mE z))) '' closure half

/-- **The time `s` is allowed**: `y` is not cut off from `0` before `s` (at `s` it may be), and at `s` the point `0` is still joined to the arc beyond the half disc, by a way
which avoids the path and the half disc. So the path has not come to the half disc from the other side of `0`, where the field has another sheet. -/
def Alive (x : DiskPair) (v : ℝ≥0) (y ρ : ℝ) (s : ℝ≥0) : Prop := (∀ s' < s, cis y ∈ closure ((x.1.rest v).dom s')) ∧
  ∃ z ∈ Ioo (y + ρ) (x.1.W v + 2 * π), cis z ∈ closure (connectedComponentIn ((x.1.rest v).dom s \ nbh y ρ) 0) \ (x.1.rest v).trace s

/-- The path from `v` on, for the time `s`, is an initial part of the chord. -/
def Starts (K : ℝ) (x : DiskPair) (v : ℝ≥0) (y τ : ℝ) (s : ℝ≥0) (w : Word) (g : HField) : Prop :=
  circ y τ pole = cpt (x.1.W v) ∧ ∃ σ ∈ Icc (0 : ℝ) 1, (x.1.rest v).arc s = ((crd K w g).part 0 σ).map (circ y τ ∘ exchange)

/-- What is used of the walks for one word: the chord has a left side `L`, and near `0` it is `wlk` in each field of `A` with the same restriction. -/
def SideOk (p : ConeProfile) (ρ : ℝ) (A : Set HField) (w : Word) (τ : ℝ) (g : HField) (L : Curve) : Prop :=
  (∃ R, Tri L R (crd p.K w g)) ∧ ∀ G ∈ A, Reads (dual p.K) ρ τ (restrictField cap G) g → (wlk p G).Simple ∧ halfChord (wlk p G) ∧
    ∀ c ∈ Ioc (0 : ℝ) 1, (L.part 0 c).trace ⊆ kh ρ τ '' (pt '' Metric.ball 0 (1 / 8) ∩ closure half) →
      ∃ σ ∈ Ioc (0 : ℝ) 1, ((wlk p G).part 0 σ).trace ⊆ pt '' Metric.ball 0 (1 / 4) ∧ ((wlk p G).part 0 σ).map (kh ρ τ) = L.part 0 c

/-- **The cut.** `Q` holds almost surely for each legal word, so it holds for the word at the time `v`. -/
def AbsCut : Prop := ∀ p, Fit p → crit p.K < p.c → ∀ ρ : ℚ, 0 < ρ → ρ < 1 → ∀ Q : Set ((Word × ℝ) × HField), Wide p.K Q →
  (∀ (w : Word) (τ : ℝ), w.legal → Clean p w ρ τ → ∀ᵐ g ∂w.field p.K, ((w, τ), g) ∈ Q) → ∀ᵐ x ∂markedLaw p,
    ∀ (v : ℚ≥0) (y : ℚ) (f : SphereMap) (s : ℝ≥0), (v : ℝ≥0) < T p x.1 → Near p x v y ρ f → Beyond p x v y ρ → Alive x v y ρ s →
      ∃ (w : Word) (τ : ℝ) (g : HField), w.legal ∧ Clean p w ρ τ ∧ ((w, τ), g) ∈ Q ∧ Starts p.K x v y τ s w g ∧
        ∀ a, Lift H (localCoord f) a → boundaryValue (passageField p x f a) (Ioo (-(1 / 2)) (1 / 2)) (beta p) →
          Reads (dual p.K) ρ τ (restrictField cap (passageField p x f a)) g

/-- **The walks for one word.** -/
def AbsLoc : Prop := ∀ p, Fit p → crit p.K < p.c → ∀ ρ : ℚ, 0 < ρ → ρ < 1 → ∃ A : Set HField, (∀ᵐ G ∂(flat p).law, G ∈ A) ∧
  ∃ Q : Set ((Word × ℝ) × HField), Wide p.K Q ∧
    (∀ (w : Word) (τ : ℝ), w.legal → Clean p w ρ τ → ∀ᵐ g ∂w.field p.K, ((w, τ), g) ∈ Q) ∧
    ∀ (w : Word) (τ : ℝ) (g : HField), w.legal → Clean p w ρ τ → ((w, τ), g) ∈ Q → ∃ L, SideOk p ρ A w τ g L

/-- **The left side of the chord and the bank.** For a suitable `y` close to the collision point, each chord which begins as the path has a left side that reaches the start of
the lap in a small neighbourhood of `y`, and there it is the left bank. -/
def AbsBank : Prop := ∀ p, Fit p → crit p.K < p.c → ∀ S : WalkTests, Full (dual p.K) S → ∀ᵐ x ∂markedLaw p,
  x.1.fullFusion (markedWord p) (T p x.1) → shape p x (banks p x) → ∀ d : ConeCollision, Cur p S x d →
    ∀ t ∈ Ioo (0 : ℝ) 1, (banks p x .left).run t = d.lap.start →
      ∃ (v : ℚ≥0) (y ρ : ℚ) (f : SphereMap) (s : ℝ≥0), (v : ℝ≥0) < T p x.1 ∧ ρ < 1 ∧ Near p x v y ρ f ∧ Beyond p x v y ρ ∧ Lands p x v y ρ f d.lap.start ∧
        Alive x v y ρ s ∧ ∀ (w : Word) (τ : ℝ) (g : HField), w.legal → Clean p w ρ τ → Starts p.K x v y τ s w g → ∀ L R' : Curve, Tri L R' (crd p.K w g) →
          ∃ l ∈ Ioo (0 : ℝ) t, ∃ r ∈ Ioo t 1, ∃ c ∈ Ioc (0 : ℝ) 1,
            (L.part 0 c).trace ⊆ kh ρ τ '' (pt '' Metric.ball 0 (1 / 8) ∩ closure half) ∧
              ∀ R : Curve, R.Simple → halfChord R → ∀ σ ∈ Ioc (0 : ℝ) 1, (R.part 0 σ).trace ⊆ pt '' Metric.ball 0 (1 / 4) →
                (R.part 0 σ).map (kh ρ τ) = L.part 0 c → ∃ q ∈ Ico (0 : ℝ) σ, (R.part q σ).map f = (banks p x .left).part l r

end IGBlueprint.Lib.N72_7Fin
