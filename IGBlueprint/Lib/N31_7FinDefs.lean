import IGBlueprint.S31InverseData
import IGBlueprint.Lib.N31_6FinArm
import IGBlueprint.Lib.N31_2FinDefs
import IGBlueprint.Lib.N31_3Fin

/-!
# Node 31.7: the separate steps

Statements of the steps, each a `def … : Prop`. The rays of the angle `θ` of one plane field are the paths `pos (E z) z`,
`E z = ray F θ z g`, and those of the angle `θ + π` are the paths `M z`, for dyadic seeds `z`.

* `ForkStep`: at a time at which a ray passes for the only time through its present point, rays from dyadic seeds on either
  side of it merge with it nearby (from node 27.1).
* `WorldStep`: the almost sure properties of all rays from dyadic seeds, collected in `Wld`.
* `SepStep`: deterministic. Finitely many opposite rays from seeds off the closed disc separate the dyadic points of the disc
  whose rays do not meet, through at most two further rays, before the exit from a larger disc.
* `HeightStep`: the difference of the integers of two samples is the same at two seeds whose rays meet before this exit.
* `MatchStep`: the completion of the local field to a plane field, whose rays are the given ones up to this exit.
* `DimStep`, `SobStep`, `RemStep`: the opposite rays are thin sets, and the difference of the fields has no part on a thin set.
* `PathStep`: the frozen curve `planeGraphAt` has the trace of the path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real

namespace IGBlueprint.Lib.N31_7Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N31_1Fin (Joined)
open IGBlueprint.Lib.N31_2Fin (dy)
open IGBlueprint.Lib.N31_6Fin (Hub Arm NoRun)

/-- The path with its seed. -/
def tr (x : ℝ → ℂ) (z : ℂ) : Set ℂ := insert z (range x)

/-- The path up to its exit from the disc, with its seed. -/
def pst (x : ℝ → ℂ) (z o : ℂ) (R : ℝ) : Set ℂ := insert z (x '' {t | ∀ s < t, x s ∈ ball o R})

/-- The path is at its point `x s` only near the time `s`. -/
def Sim (x : ℝ → ℂ) (s : ℝ) : Prop := ∀ N ∈ 𝓝 s, x s ∉ closure (x '' Nᶜ)

/-- On both sides of the path, near a point which is visited once, a path from a dyadic seed merges with it nearby. -/
def Fork (x : ℝ → ℂ) (L : ℂ → ℝ → ℂ) : Prop :=
  ∀ s, Sim x s → ∀ f : Flattening, f.straight (pass x) s → ∀ O ∈ 𝓝 (x s), ∀ d : Side,
    ∃ u ∈ dy, u ∈ O ∧ 0 < d.sign * (f.F u).im ∧ ∃ s' t', Mat x (L u) s' t' ∧ ∀ r ≤ t', L u r ∈ O

/-- The rays `pos (E z) z` of one angle and the paths `M z` of the opposite angle, for the dyadic seeds. -/
structure Wld (E : ℂ → PlaneRay) (M : ℂ → ℝ → ℂ) : Prop where
  hub : ∀ v ∈ dy, Hub (E v) v
  cr : ∀ u ∈ dy, ∀ v ∈ dy, ∀ s t, pos (E u) u s = pos (E v) v t → CR (pos (E u) u) (pos (E v) v) s t
  mrg : ∀ u ∈ dy, ∀ v ∈ dy, Mrg (pos (E u) u) (pos (E v) v)
  off : ∀ u ∈ dy, ∀ v ∈ dy, u ≠ v → ∀ t, pos (E u) u t ≠ v
  ridge : ∀ u ∈ dy, Ridge (M u) u
  mrg' : ∀ u ∈ dy, ∀ v ∈ dy, Mrg (M u) (M v)
  off' : ∀ u ∈ dy, ∀ v ∈ dy, u ≠ v → ∀ t, M u t ≠ v
  arm : ∀ u ∈ dy, ∀ v ∈ dy, u ≠ v → Arm (E v) v (M u) u ∧ NoRun (E v) v (M u)
  nets : ∀ (o : ℂ) (s : ℝ), 0 < s → ∃ J : Set ℂ, J.Finite ∧ J ⊆ dy ∩ ball o (3 / 2 * s) ∧
    ∀ w ∈ dy ∩ ball o s, ∃ j ∈ J, Joined (pos (E w) w) (pos (E j) j) (ball o (3 / 2 * s))
  fork : ∀ v ∈ dy, Fork (pos (E v) v) fun u => pos (E u) u

/-- **Step 1: both sides of a ray.** -/
def ForkStep : Prop :=
  ∀ {k : ℝ}, flowing k → ∀ {F : WPField (sd k).r → PlaneRay}, PlaneVersion (sd k) F → ∀ (θ : ℝ) (z : ℂ),
    ∀ᵐ g ∂plaw (sd k), Fork (ln F θ z g) fun u => ln F θ u g

/-- **Step 2: the almost sure properties of the rays.** -/
def WorldStep : Prop :=
  ∀ {k : ℝ}, flowing k → ∀ {F : WPField (sd k).r → PlaneRay}, PlaneVersion (sd k) F → ∀ θ : ℝ,
    ∀ᵐ g ∂plaw (sd k), Wld (fun z => ray F θ z g) fun z => ln F (θ + π) z g

/-- **Step 3: separation by opposite rays.** -/
def SepStep : Prop :=
  ∀ (E : ℂ → PlaneRay) (M : ℂ → ℝ → ℂ), Wld E M → ∀ (o : ℂ) (s : ℝ), 0 < s →
    ∃ Z ⊆ dy, Z.Finite ∧ Disjoint Z (closedBall o s) ∧
      ∀ A, IsPreconnected A → A ⊆ ball o s → (∀ u ∈ Z, Disjoint A (tr (M u) u)) →
        ∀ z ∈ dy ∩ A, ∀ z' ∈ dy ∩ A, ∃ i ∈ dy ∩ ball o (3 / 2 * s), ∃ j ∈ dy ∩ ball o (3 / 2 * s),
          let P := fun u => pst (pos (E u) u) u o (16 / 5 * s)
          (P z ∩ P i).Nonempty ∧ (P i ∩ P j).Nonempty ∧ (P j ∩ P z').Nonempty

/-- What the ray from `z` has seen at its exit from the disc. -/
def seen (U : Window) (o : ℂ) (R : ℝ) (z : ℂ) (γ : Ray) : Set ℂ :=
  (· + z) '' ((Ray.stop (around U z) (ballWin (o - z) R) γ).exitPath (ballWin (o - z) R)).finiteTrace

/-- **Step 4: the integers of two samples.** -/
def HeightStep : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {U : Window} (P : Measure Ω) (m : ℂ → ℝ) (k θ : ℝ) (z w : ℕ → ℂ) (a b : TreeSample U Ω),
    a.valid P m k θ z w → b.valid P m k θ z w → (∀ᵐ x ∂P, a.additional w x = b.additional w x) →
    ∀ (o : ℂ) (s : ℝ), 0 < s → insideCompactly (ballWin o (6 * s)) U →
      ∀ᵐ x ∂P, ∀ i j, w i ∈ ball o (8 / 5 * s) → w j ∈ ball o (8 / 5 * s) →
        (seen U o (16 / 5 * s) (w i) (a.extra x i) ∩ seen U o (16 / 5 * s) (w j) (a.extra x j)).Nonempty →
          a.bankIndex w x i - b.bankIndex w x i = a.bankIndex w x j - b.bankIndex w x j

/-- **Step 5: the completion.** `Q` is any set of plane fields of full measure. -/
def MatchStep : Prop :=
  ∀ {k : ℝ}, flowing k → ∀ {F : WPField (sd k).r → PlaneRay}, PlaneVersion (sd k) F →
    ∀ (U : Window) (o : ℂ) (s : ℝ), 0 < s → insideCompactly (ballWin o (6 * s)) U →
    ∃ K, Given (wpField (period k)) (fun f => f.part (ballWin o (4 * s))) id K ∧
      ∀ (θ : ℝ) (Q : Set PlaneField), (∀ᵐ g ∂plaw (sd k), g ∈ Q) →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (m : ℂ → ℝ) (w : ℕ → ℂ) (h : Ω → Fld U) (γ : Ω → ℕ → Ray),
        properMean U m → SameField (.proper U m) k P w (fun _ => θ) h γ →
        ∀ᵐ x ∂P, let g := reduceField (period k) (restrictField (ballWin o (4 * s)) (h x))
          ∀ᵐ f ∂K g, f.part (ballWin o (4 * s)) = g ∧ f.rep ∈ Q ∧ ∀ i, w i ∈ ball o (8 / 5 * s) →
            seen U o (16 / 5 * s) (w i) (γ x i) = pst (ln F θ (w i) f.rep) (w i) o (16 / 5 * s)

/-- **Step 6: a ray is a thin set.** -/
def DimStep : Prop :=
  ∀ {k : ℝ}, flowing k → ∀ {F : WPField (sd k).r → PlaneRay}, PlaneVersion (sd k) F → ∀ (θ : ℝ) (z : ℂ),
    ∀ᵐ g ∂plaw (sd k), dimH (tr (ln F θ z g) z) < ENNReal.ofReal (2 - 2 * (1 / 8))

/-- **Step 7: the regularity of the field.** -/
def SobStep : Prop :=
  ∀ (U : Window) (m : ℂ → ℝ), properMean U m → ∀ᵐ h ∂gffLaw U m, NegSobolev (1 / 8) h

/-- **Step 8: no part on a thin set.** -/
def RemStep : Prop :=
  ∀ (U : Window) (T : Fld U), NegSobolev (1 / 8) T → ∀ (o : ℂ) (s : ℝ), 0 < s → closedBall o s ⊆ points U →
    ∀ S : Set ℂ, IsClosed S → dimH S < ENNReal.ofReal (2 - 2 * (1 / 8)) →
    ∀ (g : ℂ → ℝ) (C : ℝ), Measurable g → (∀ p, |g p| ≤ C) →
      (∀ p ∈ ball o s \ S, ∃ ρ > 0, ball p ρ ⊆ ball o s \ S ∧ Represents T (ball p ρ) g) →
      Represents T (ball o s) g

/-- **Step 9: the trace of the frozen curve.** -/
def PathStep : Prop :=
  ∀ (e : PlaneRay) (z : ℂ), Nice e → (e.path.map (translate z)).finiteTrace = tr (pos e z) z

end IGBlueprint.Lib.N31_7Fin
