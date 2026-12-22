import IGBlueprint.AnnularTrial
import IGBlueprint.Lib.N28_4FinFresh
import IGBlueprint.Lib.N28_4FinBase

/-!
# Node 39.2: the separate steps

At `κ = 2` two rays of the angles `θ + π ∓ b` start at one seed. All statements concern the pair of paths up to the
capacity time `T`.

* `Good z T Y`: the pocket of `0` in the complement of the fork `Y` is a Jordan disc around the closed unit disc, it stays off
  the seed and off both tips, and it lies on the right of path `1` and on the left of path `0` (`Walled`).
* `ReaderStep`: one Borel map reads the fork from the field in a window, for every seed, every window, every proper domain
  and the plane.
* `WallStep`: a ray of angle `θ` from outside does not enter a good pocket.
* `PocketStep`: in the plane a good pocket has positive probability.
* `PointStep`: the one-point estimate for one ray in the plane, with the exponent `3/4`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N39_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin

/-- The two angles, as in `AnnularTrial.angle`. -/
def ang (θ b : ℝ) (i : Fin 2) : ℝ := θ + π + (if i = 0 then -b else b)

/-- The two stopped rays in the plane. -/
def pf (F : WPField (sd 2).r → PlaneRay) (a : Fin 2 → ℝ) (T : ℝ) (z : ℂ) (g : PlaneField) : Fork :=
  fun i => ((ray F (a i) z g).prefixTo T).map (translate z)

/-- The two stopped rays in a domain. -/
def uf (U : Window) (T : ℝ) (z : ℂ) (γ : Fin 2 → Ray) : Fork := fun i => Ray.front U z (γ i) T

def alive (U : Window) (T : ℝ) (z : ℂ) (γ : Fin 2 → Ray) : Prop := ∀ i, Ray.live (around U z) (γ i) T

/-- The side of the pocket seen from path `i`: the left (upper) side of path `0`, the right (lower) side of path `1`. -/
def sgn (i : Fin 2) : ℝ := if i = 0 then 1 else -1

/-- `Q` stays off the seed and the tips, and lies on the prescribed side of each path. -/
structure Walled (x : Fin 2 → ℝ → ℂ) (z : ℂ) (T : ℝ) (Q : Set ℂ) : Prop where
  seed : z ∉ closure Q
  tip : ∀ i, x i T ∉ closure Q
  side : ∀ i, ∀ s < T, x i s ∈ closure Q → ∀ f : Flattening, f.straight (pass (x i)) s →
    ∀ᶠ v in 𝓝 (x i s), v ∈ Q → 0 < sgn i * (f.F v).im

/-- The property of a fork which the test asks for. -/
structure Good (z : ℂ) (T : ℝ) (Y : Fork) : Prop where
  encl : Y.encloses
  wall : ∃ e : Fin 2 → PlaneRay, (∀ i, Nice (e i) ∧ Y i = ((e i).prefixTo T).map (translate z)) ∧
    Walled (fun i => pos (e i) z) z T Y.pocket

/-- What the reader of the two rays has to satisfy. -/
structure Reads (a : Fin 2 → ℝ) (T : ℝ) (ob : ℂ × Patch → Option Fork) : Prop where
  meas : Measurable ob
  off : ∀ (z : ℂ) (B : Patch), z ∉ points B.dom → ob (z, B) = none
  proper : ∀ (U W : Window), W ≤ U → ∀ z ∈ points U, ∀ m : ℂ → ℝ, properMean U m →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Fld U) (γ : Ω → Fin 2 → Ray),
      SameField (.proper U m) 2 P (fun _ => z) a h γ →
      ∀ᵐ x ∂P, ob (z, ⟨W, restrictField W (h x)⟩) =
        if alive U T z (γ x) ∧ (uf U T z (γ x)).union ⊆ points W then some (uf U T z (γ x)) else none
  plane : ∀ F : WPField (sd 2).r → PlaneRay, PlaneVersion (sd 2) F → ∀ (z : ℂ) (W : Window),
    ∀ᵐ g ∂plaw (sd 2), ob (z, ⟨W, restrictField W g⟩) =
      if (pf F a T z g).union ⊆ points W then some (pf F a T z g) else none
  mod : ∀ (z : ℂ) (W : Window) (h h' : Fld W), reduceField (sd 2).r h = reduceField (sd 2).r h' →
    ob (z, ⟨W, h⟩) = ob (z, ⟨W, h'⟩)

/-- **Step 1: one reader for all domains.** -/
def ReaderStep : Prop := ∀ (a : Fin 2 → ℝ) (T : ℝ), ∃ ob, Reads a T ob

/-- **Step 2: a ray from outside does not enter.** -/
def WallStep : Prop :=
  ∀ (θ b T : ℝ), b ∈ Ioo 0 (π / 2) → ∀ (U : Window) (m : ℂ → ℝ), properMean U m → ∀ z ∈ points U,
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Fld U) (γ : Ω → Fin 2 → Ray),
      SameField (.proper U m) 2 P (fun _ => z) (ang θ b) h γ →
      ∀ (w : ℂ) (a : Ω → Ray), ordinarySample P (.proper U m) 2 w θ h a →
        ∀ᵐ x ∂P, alive U T z (γ x) → Good z T (uf U T z (γ x)) → w ∉ closure (uf U T z (γ x)).pocket →
          Disjoint (Ray.rangeAt U w (a x)) (uf U T z (γ x)).pocket

/-- **Step 3: a good pocket has positive probability in the plane.** -/
def PocketStep : Prop :=
  ∀ θ : ℝ, ∃ b ∈ Ioo 0 (π / 2), ∃ (z₀ : ℂ) (T lo hi : ℝ) (G : Set Fork), 1 < lo ∧ lo < ‖z₀‖ ∧ ‖z₀‖ < hi ∧ MeasurableSet G ∧
    (∀ Y ∈ G, Good z₀ T Y ∧ Y.union ⊆ {v | lo < ‖v‖ ∧ ‖v‖ < hi}) ∧
    ∃ F : WPField (sd 2).r → PlaneRay, PlaneVersion (sd 2) F ∧ 0 < plaw (sd 2) {g | pf F (ang θ b) T z₀ g ∈ G}

/-- **Step 4: the one-point estimate for one ray in the plane.** -/
def PointStep : Prop :=
  ∀ F : WPField (sd 2).r → PlaneRay, PlaneVersion (sd 2) F → ∀ φ : ℝ, ∃ C : ℝ, 0 < C ∧
    ∀ (z y : ℂ) (t : ℝ), y ≠ z → 0 < t →
      plaw (sd 2) {g | ∃ s, ‖ln F φ z g s - y‖ < t} ≤ ENNReal.ofReal (C * (t / ‖y - z‖) ^ (3 / 4 : ℝ))

end IGBlueprint.Lib.N39_2Fin
