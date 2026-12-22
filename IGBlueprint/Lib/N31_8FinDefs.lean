import IGBlueprint.Lib.Stm31_5
import IGBlueprint.Lib.Stm31_7
import IGBlueprint.S31InverseData
import IGBlueprint.Lib.N28_4FinNode
import IGBlueprint.Lib.N31_3FinDet

/-!
# Node 31.8: the steps

The jump set of the difference of two fields with the same rays is closed and lies in two countable unions of simple arcs, the
rays of the opposite angles in two plane fields which complete the local field (31.7). By Baire, near one of its points
it lies on one arc of each family. Straighten this arc: the difference is constant on each side of it, and if the two values
differ, then the whole arc is in the jump set, so the two rays share an arc. 31.5 gives the two values, which is impossible.

*Steps.* `Skeleton`: the interfaces, from 31.7. `Complete`: completions of two local fields at once. `PlaneBanks`: the
rules for two plane fields with an arbitrary coupling, from 31.5. `JumpArc`: the plane geometry. `Glue`: a distribution which is
locally constant. `Pairs`: determination from pairs of samples. `LocalLaw`: absolute continuity of the local field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N31_8Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin

/-- The frozen statement of node 31.5. -/
def Frozen31_5 : Prop := IGBlueprint.Lib.Stm.n31_5
/-- The frozen statement of node 31.7. -/
def Frozen31_7 : Prop := IGBlueprint.Lib.Stm.n31_7

/-! ### The interfaces -/

/-- `d` is a step function on the ball, constant off the opposite rays of the plane field `H`. -/
def Skel (k θ : ℝ) {U : Window} (d : Fld U) (o : ℂ) (s : ℝ) (H : PlaneField) : Prop :=
  ∃ Z ⊆ dyadicSeeds ⊤, Z.Finite ∧ Disjoint Z (closure (ball o s)) ∧
    ∃ g : ℂ → ℝ, Measurable g ∧ (∃ C, ∀ z ∈ ball o s, |g z| ≤ C) ∧ Represents d (ball o s) g ∧
      ∀ A, IsComp (ball o s \ ⋃ z ∈ Z, (planeGraphAt k (θ + π) H z).finiteTrace) A →
        ∃ c : ℤ, ∀ᵐ z ∂volume.restrict A, g z = period k * c

/-- **Step 1.** From 31.7, with additional rays on an enlarged space. -/
def Skeleton : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {U : Window} (P : Measure Ω) (m : ℂ → ℝ) (k θ : ℝ) (z : ℕ → ℂ)
    (h₁ h₂ : Ω → Fld U) (γ₁ γ₂ : Ω → ℕ → Ray), denseRays P m k θ z h₁ γ₁ → denseRays P m k θ z h₂ γ₂ →
    (∀ᵐ x ∂P, geometries U z (γ₁ x) = geometries U z (γ₂ x)) →
    ∀ (o : ℂ) (s : ℝ), 0 < s → insideCompactly (ballWin o (6 * s)) U →
      let V := ballWin o (4 * s)
      let r := period k
      ∃ K, Given (wpField r) (fun f => f.part V) id K ∧
        ∀ᵐ x ∂P, ∀ e : Side, let g := reduceField r (restrictField V (e.select (h₁ x) (h₂ x)))
          ∀ᵐ f ∂K g, f.part V = g ∧ Skel k θ (h₁ x - h₂ x) o s f.rep

/-- The local field has a law which is absolutely continuous to that of the plane field. -/
def LocalLaw : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {U : Window} (P : Measure Ω) (m : ℂ → ℝ) (k θ : ℝ) (z : ℕ → ℂ)
    (h : Ω → Fld U) (γ : Ω → ℕ → Ray), denseRays P m k θ z h γ →
    ∀ (o : ℂ) (s : ℝ), 0 < s → insideCompactly (ballWin o (6 * s)) U →
      let V := ballWin o (4 * s)
      let r := period k
      AEMeasurable (fun x => reduceField r (restrictField V (h x))) P ∧
        P.map (fun x => reduceField r (restrictField V (h x))) ≪ (wpField r).map fun f => f.part V

/-! ### Two completions at once -/

/-- **Step 2.** What holds almost surely for each coupling of `μ` with itself holds for two completions. -/
def Complete : Prop :=
  ∀ {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure X) [IsProbabilityMeasure μ] (q : X → Y) (K₁ K₂ : Y → Measure X) (G₁ G₂ : Ω → Y),
    Given μ q id K₁ → Given μ q id K₂ → AEMeasurable G₁ P → AEMeasurable G₂ P →
    P.map G₁ ≪ μ.map q → P.map G₂ ≪ μ.map q →
    ∀ R : X → X → Prop, (∀ Q : Measure (X × X), IsProbabilityMeasure Q → Q.map Prod.fst = μ → Q.map Prod.snd = μ →
      ∀ᵐ p ∂Q, R p.1 p.2) →
    ∀ S₁ S₂ : Ω → X → Prop, (∀ᵐ x ∂P, ∀ᵐ f ∂K₁ (G₁ x), S₁ x f) → (∀ᵐ x ∂P, ∀ᵐ f ∂K₂ (G₂ x), S₂ x f) →
      ∀ᵐ x ∂P, ∃ f₁ f₂, S₁ x f₁ ∧ S₂ x f₂ ∧ R f₁ f₂

/-! ### Rays in two plane fields -/

/-- The ray of angle `θ` from `z` in the plane field `H`. -/
def path (k θ : ℝ) (H : PlaneField) (z : ℂ) : ℝ → ℂ := ln (planeVersion (sd k)) θ z H

/-- What is used of one ray. -/
structure Tame (k θ : ℝ) (H : PlaneField) (z : ℂ) : Prop where
  ridge : Ridge (path k θ H z) z
  null : volume (range (path k θ H z)) = 0
  trace : (planeGraphAt k θ H z).finiteTrace = insert z (range (path k θ H z))

/-- The values of the difference `H` on the two sides of a common arc of two paths. -/
def BankRule (k θ φ : ℝ) (x y : ℝ → ℂ) (H : PlaneField) : Prop :=
  ∀ s t u v, (pass x).along (pass y) s t u v → ∃ n : ℤ, ∀ i ∈ Ioo s t, ∀ j ∈ uIoo u v, x i = y j →
    ∀ (e : Side) (F : Flattening), F.straight (pass x) i → ∀ R : ℝ, 0 < R → ∀ y₀ : ℝ,
      Represents H (incidentSide F e R) (fun _ => y₀) →
        y₀ = interfaceValue k (chi k * (φ - θ) + n * period k) (u < v) e

def Rules (k θ φ : ℝ) (H₁ H₂ : PlaneField) : Prop :=
  ∀ z ∈ dyadicSeeds ⊤, ∀ w ∈ dyadicSeeds ⊤, Tame k θ H₁ z ∧ Tame k φ H₂ w ∧
    BankRule k θ φ (path k θ H₁ z) (path k φ H₂ w) (H₁ - H₂)

/-- **Step 3.** From 31.5. -/
def PlaneBanks : Prop :=
  ∀ k θ φ : ℝ, flowing k → ∀ Q : Measure (WPField (period k) × WPField (period k)), IsProbabilityMeasure Q →
    Q.map Prod.fst = wpField (period k) → Q.map Prod.snd = wpField (period k) →
      ∀ᵐ p ∂Q, Rules k θ φ p.1.rep p.2.rep

/-! ### Plane geometry -/

/-- Almost everywhere constant near a point. -/
def Flat (g : ℂ → ℝ) (p : ℂ) : Prop := ∃ c : ℝ, ∃ W ∈ 𝓝 p, ∀ᵐ w ∂volume.restrict W, g w = c

/-- A common arc of `x` and `y` with two different values of `g` on its sides. -/
def Jump (B : Set ℂ) (g : ℂ → ℝ) (x y : ℝ → ℂ) : Prop :=
  ∃ s t u v, (pass x).along (pass y) s t u v ∧ ∃ i ∈ Ioo s t, ∃ j ∈ uIoo u v, x i = y j ∧
    ∃ F : Flattening, F.straight (pass x) i ∧ ∃ R : ℝ, 0 < R ∧ ∃ c : Side → ℝ, c .left ≠ c .right ∧
      ∀ e, incidentSide F e R ⊆ B ∧ ∀ᵐ w ∂volume.restrict (incidentSide F e R), g w = c e

/-- **Step 4.** A function which jumps only on two countable families of paths is constant, or it jumps along a common arc. -/
def JumpArc : Prop :=
  ∀ (B : Set ℂ), IsOpen B → IsPreconnected B → ∀ (g : ℂ → ℝ) (Z₁ Z₂ : Set ℂ) (x₁ x₂ : ℂ → ℝ → ℂ), Z₁.Countable → Z₂.Countable →
    (∀ z ∈ Z₁, (∀ s, LocArc (x₁ z) s) ∧ volume (range (x₁ z)) = 0) → (∀ z ∈ Z₂, ∀ s, LocArc (x₂ z) s) →
    (∀ p ∈ B, p ∉ ⋃ z ∈ Z₁, range (x₁ z) → Flat g p) → (∀ p ∈ B, p ∉ ⋃ z ∈ Z₂, range (x₂ z) → Flat g p) →
      (∃ c, ∀ᵐ w ∂volume.restrict B, g w = c) ∨ ∃ z ∈ Z₁, ∃ w ∈ Z₂, Jump B g (x₁ z) (x₂ w)

/-! ### The conclusion -/

/-- **Step 5.** A distribution which is constant near each point of a connected window is constant. -/
def Glue : Prop :=
  ∀ (U : Window) (d : Fld U), IsPreconnected (points U) →
    (∀ p ∈ points U, ∃ s : ℝ, 0 < s ∧ ∃ c, Represents d (ball p s) fun _ => c) → ∃ c, d = regular U fun _ => c

/-- **Step 6.** Two samples with the same observation have the same field: then the observation determines the field. The
samples carry one family of rays, or two. -/
def Pairs : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {U : Window} (P : Measure Ω) (m : ℂ → ℝ) (k θ φ : ℝ) (z w : ℕ → ℂ)
    (h : Ω → Fld U) (γ δ : Ω → ℕ → Ray), denseRays P m k θ z h γ → denseRays P m k φ w h δ →
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (Q : Measure Ω') (h₁ h₂ : Ω' → Fld U) (γ₁ γ₂ δ₁ δ₂ : Ω' → ℕ → Ray),
      denseRays Q m k θ z h₁ γ₁ ∧ denseRays Q m k θ z h₂ γ₂ ∧ denseRays Q m k φ w h₁ δ₁ ∧ denseRays Q m k φ w h₂ δ₂ ∧
      (∀ᵐ x ∂Q, geometries U z (γ₁ x) = geometries U z (γ₂ x)) ∧
      (∀ᵐ x ∂Q, geometries U w (δ₁ x) = geometries U w (δ₂ x)) ∧
      ((∀ᵐ x ∂Q, h₁ x = h₂ x) → Recovers P (fun x => (geometries U z (γ x), geometries U w (δ x))) h)

end IGBlueprint.Lib.N31_8Fin
