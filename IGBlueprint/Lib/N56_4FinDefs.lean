import IGBlueprint.Lib.Stm56_4
import IGBlueprint.S56CircleData
import IGBlueprint.Lib.N56_1FinDefs
import IGBlueprint.Lib.N56_2FinDefs
import IGBlueprint.Lib.N45_1FinLift

/-!
# Node 56.4: low-variance original-circle levels: the statement and its steps

`Shared56_4` is the text of the node; it is the same on the shared main. The only open input is the clause `inwardGraph K p (lowStrip K p)` of
53.4, for `narrow K` (`Inw`).

`Lv W j` is the set of the points of the original circle, other than the start, with at least `j` visits. `Dl r` is the disk statement: a circle point
with two visits is visited at collisions only, and near each of its points `Lv j` has the dimension `d_j`, for `2 ≤ j < J`.

`Lf` is what is used of the lifted inward path `d` between the walls `a` and `c` (`Sh a c z`: the sheets of the band at `z`).

The steps; each of them stands alone:
* `ColStep`, `LocStep` (deterministic), `RayStep`: the disk statement at the cut `0` of the plane ray. `RimStep`: the maximum.
* `GapStep`, `DenStep`: from the ray to all starts, for each property which is invariant under turns. `BackStep` (deterministic).
* `MirStep`: 38.3 at both sided starts.
* `DriftStep`, `TurnStep`, `HitStep`, `PlnStep`, `VisStep`: if the highest level were almost surely empty from one sided start, then it would be so
  from every start and at all rational cuts of the plane ray, against the maximum `J` there.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N56_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (upSet downSet)
open IGBlueprint.Lib.N55_1Fin (Bd Wl)
open IGBlueprint.Lib.N56_2Fin (Sh)
open IGBlueprint.Lib.N38_6Fin (Vis)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N45_1Fin (drv)
open IGBlueprint.Lib.N56_1Fin (Col)

/-- The statement of node 56.4. -/
def Shared56_4 : Prop := ∀ K r μ : ℝ, narrow K → r ∈ Ioo (period (dual K)/2) (2*lam K) → lowCircle K (r/lam K-2) μ

/-- The text of the frozen node. -/
theorem frozen (H : Shared56_4) : IGBlueprint.Lib.Stm.n56_4 := H

/-- **The open input**: one clause of 53.4. -/
def Inw : Prop := ∀ (K : ℝ) (p : Seed), narrow K → p.sector K → inwardGraph K p (lowStrip K p)

/-- The points of the circle other than the start with at least `j` visits. -/
def Lv (W : Angle) (j : ℕ) : Set ℂ := {z ∈ circle | z ≠ cis (W 0) ∧ Vis W j z}

/-- **The disk statement.** -/
structure Dl (K ρ : ℝ) (r : Radial) : Prop where
  col : ∀ t, r.tip t ∈ Lv r.W 2 → Col r t
  dim : ∀ j : ℕ, 2 ≤ j → j < bankJ K ρ → ∀ U : Set ℂ, IsOpen U → (Lv r.W j ∩ U).Nonempty →
    dimH (Lv r.W j ∩ U) = ENNReal.ofReal (circleDimension K ρ j)

/-- A chart of the side `S` of the line `f`, as in `Passage.bankChart`. -/
def Ch (f : ℝ → ℂ) (S : Set ℂ) (I : Set ℝ) (φ : ℂ → ℂ) : Prop :=
  ∀ x ∈ I, ∃ δ > 0,
    let U := Metric.ball (x : ℂ) δ
    let V := U ∩ H
    DifferentiableOn ℂ φ V ∧ ContinuousOn φ (U ∩ closure H) ∧
    InjOn φ (U ∩ closure H) ∧ (∀ y ∈ Ioo (x-δ) (x+δ), φ y ∈ range f) ∧
    φ '' V ⊆ S ∧ ∃ ε > 0, Metric.ball (φ x) ε ∩ S ⊆ φ '' V

/-- The dimension of the contacts of the line `f` with the line `g`, seen in charts of the side `S`. -/
def Cl (D : ℝ) (f : ℝ → ℂ) (S : Set ℂ) (g : ℝ → ℂ) : Prop :=
  ∀ I : Set ℝ, IsOpen I → ∀ φ, Ch f S I φ →
    dimH {x ∈ I | φ x ∈ range g} ≤ ENNReal.ofReal D ∧
      ({x ∈ I | φ x ∈ range g}.Nonempty → dimH {x ∈ I | φ x ∈ range g} = ENNReal.ofReal D)

/-- **The lifted inward path between the walls.** -/
structure Lf (K ρ : ℝ) (a c : Passage) (d : InwardLift) : Prop where
  str : N48_4Fin.Str a c
  band : ∀ t, d.L t ∈ Bd a c
  wall : ∀ u ∈ Wl a c, ∃ t, d.L t = u
  once : ∀ u, (Sh a c u).Nontrivial → ∀ i ∈ Sh a c u, ∀ s t, d.L s = deck (-i) u → d.L t = deck (-i) u → s = t
  two : ∀ s t u, s < t → t < u → d.L s = d.L t → d.L t ≠ d.L u
  mono : ∀ u, (Sh a c u).Nontrivial →
    (∀ i j s t, i < j → d.L s = deck (-i) u → d.L t = deck (-j) u → s < t) ∨
    (∀ i j s t, i < j → d.L s = deck (-i) u → d.L t = deck (-j) u → t < s)
  off : ∀ s t, s < t → ∃ q ∈ Ioo s t, d.L q ∈ upSet a.pos ∩ downSet c.pos
  up : ∀ (i : ℤ) (j : ℕ), 1 ≤ j → j < bankJ K ρ →
    Cl (circleDimension K ρ j) (deck i ∘ c.pos) (upSet (deck i ∘ c.pos)) (deck (i + j) ∘ a.pos)
  dn : ∀ (i : ℤ) (j : ℕ), 1 ≤ j → j < bankJ K ρ →
    Cl (circleDimension K ρ j) (deck i ∘ a.pos) (downSet (deck i ∘ a.pos)) (deck (i - j) ∘ c.pos)

/-- An inward path with its driver, in its own capacity clock. -/
structure Dr (d : InwardLift) (w : ℝ → ℝ) : Prop where
  val : d.valid
  time : d.time = id
  drv : d.drives w

/-- The tip at the cut `0` has one access. -/
def Acc (d : InwardLift) (w : ℝ → ℝ) : Prop := ∀ ζ ∈ circle, d.f 0 (pt ζ) = pt (d.X 0) → ζ = cis (w 0)

/-! ### The disk statement at one cut -/

/-- **Step 1.** A circle point with two visits is visited at collisions only. -/
def ColStep : Prop := ∀ (K ρ : ℝ) (a c : Passage) (d : InwardLift) (w v : ℝ → ℝ), Lf K ρ a c d → Dr d w → d.separator w v → ¬ d.openEnd →
  ∀ t : ℝ≥0, radialTip (drv w 0) t ∈ Lv (drv w 0) 2 → cis (v t) = cis (w t)

/-- **Step 2.** The local dimension, in the angle. -/
def LocStep : Prop := ∀ (K ρ : ℝ) (a c : Passage) (d : InwardLift) (w : ℝ → ℝ), Lf K ρ a c d → Dr d w → Acc d w →
  ∀ j : ℕ, 2 ≤ j → j < bankJ K ρ → ∀ z ∈ Lv (drv w 0) j, ∃ (θ : ℝ) (I : Set ℝ), IsOpen I ∧ θ ∈ I ∧ cis θ = z ∧ ∀ I' ⊆ I, IsOpen I' →
    dimH {x ∈ I' | cis x ∈ Lv (drv w 0) j} ≤ ENNReal.ofReal (circleDimension K ρ j) ∧
      ({x ∈ I' | cis x ∈ Lv (drv w 0) j}.Nonempty →
        dimH {x ∈ I' | cis x ∈ Lv (drv w 0) j} = ENNReal.ofReal (circleDimension K ρ j))

/-- **Step 3.** The plane ray gives such a path. -/
def RayStep : Prop := Inw → ∀ K ρ μ : ℝ, narrow K → crit K < ρ → ρ < 0 → ∀ᵐ e ∂wpLaw K ρ μ,
  ∃ (a c : Passage) (j : ℤ), Lf K ρ a c (e.logInward j) ∧ Dr (e.logInward j) (fun s => -e.U s + j*fullTurn) ∧
    (e.logInward j).separator (fun s => -e.U s + j*fullTurn) (fun s => -e.V s + j*fullTurn) ∧
    ¬ (e.logInward j).openEnd ∧ Acc (e.logInward j) (fun s => -e.U s + j*fullTurn)

/-- **Step 4.** The maximum. -/
def RimStep : Prop := Inw → ∀ K ρ μ : ℝ, narrow K → crit K < ρ → ρ < 0 → ∀ᵐ a ∂wpLaw K ρ μ, planeMultiplicity a (bankJ K ρ)

/-! ### All starts -/

/-- The property does not depend on the start angle, nor on the turn in which the force is counted. -/
def Inv (p : Radial → Prop) : Prop := ∀ (r s : Radial) (c : ℝ), AllGen r.W → AllGen s.W → (s.W = fun t => c + r.W t) →
  (∀ t, cis (s.V 0 t) = cis c * cis (r.V 0 t)) → p s → p r

/-- **Step 5.** -/
def GapStep : Prop := ∀ p, Inv p → ∀ q ρ μ : ℝ, 0 < q → -2 < ρ → (∀ᵐ a ∂wpLaw q ρ μ, p (a.inward 0)) →
  ∀ᵐ x ∂volume.restrict (Ioo 0 (2 * π)), ∀ w, ∀ᵐ r ∂OneRadial q ρ (-μ) w x, p r

/-- **Step 6.** -/
def DenStep : Prop := ∀ p, Inv p → ∀ q ρ μ : ℝ, 0 < q → -2 < ρ →
  (∀ᵐ x ∂volume.restrict (Ioo 0 (2 * π)), ∀ w, ∀ᵐ r ∂OneRadial q ρ μ w x, p r) →
  ∀ w, ∀ x ∈ Icc 0 (2 * π), ∀ᵐ r ∂OneRadial q ρ μ w x, ∀ ε > 0, ∃ τ < ε, p (r.rest τ)

/-- **Step 7.** -/
def BackStep : Prop := ∀ (K ρ : ℝ) (r : Radial), AllGen r.W → (∀ ε > 0, ∃ τ < ε, Dl K ρ (r.rest τ)) → Dl K ρ r

/-- **Step 8.** -/
def MirStep : Prop := ∀ K ρ μ w v : ℝ, narrow K → crit K < ρ → ρ < 0 → sidedStart v → ∀ᵐ r ∂OneRadial K ρ μ w v,
  dimH (r.firstCircle true) = ENNReal.ofReal (forcedDim K ρ) ∧ dimH (r.firstCircle false) = ENNReal.ofReal (2-8/K)

/-! ### The highest level -/

/-- **Step 9.** The drift does not matter for an almost surely empty level. -/
def DriftStep : Prop := ∀ (q ρ μ μ' w x : ℝ) (m : ℕ), 0 < q → -2 < ρ → x ∈ Icc 0 (2 * π) →
  (∀ᵐ r ∂OneRadial q ρ μ w x, Lv r.W m = ∅) → ∀ᵐ r ∂OneRadial q ρ μ' w x, Lv r.W m = ∅

/-- **Step 10.** Reflection and turns. -/
def TurnStep : Prop := ∀ (q ρ μ w x : ℝ) (m : ℕ), 0 < q → -2 < ρ → x ∈ Icc 0 (2 * π) →
  (∀ᵐ r ∂OneRadial q ρ μ w x, Lv r.W m = ∅) →
  (∀ w', ∀ᵐ r ∂OneRadial q ρ μ w' x, Lv r.W m = ∅) ∧ ∀ w', ∀ᵐ r ∂OneRadial q ρ (-μ) w' (2 * π - x), Lv r.W m = ∅

/-- **Step 11.** The restart at the first collision. -/
def HitStep : Prop := ∀ (K ρ μ : ℝ) (m : ℕ), 0 < K → -2 < ρ → 2 ≤ m → m < bankJ K ρ → 0 < circleDimension K ρ m →
  (∀ v, sidedStart v → ∀ w, ∀ᵐ r ∂OneRadial K ρ μ w v, Lv r.W m = ∅) →
  ∀ w, ∀ x ∈ Icc 0 (2 * π), (∀ᵐ r ∂OneRadial K ρ μ w x, Dl K ρ r) → ∀ᵐ r ∂OneRadial K ρ μ w x, Lv r.W m = ∅

/-- **Step 12.** From all starts to the plane ray, at all rational cuts. -/
def PlnStep : Prop := ∀ (q ρ μ : ℝ) (m : ℕ), 0 < q → -2 < ρ →
  (∀ w, ∀ x ∈ Icc 0 (2 * π), ∀ᵐ r ∂OneRadial q ρ (-μ) w x, Lv r.W m = ∅) →
  ∀ᵐ a ∂wpLaw q ρ μ, ∀ s : ℚ, Lv ((a.viewedAt s).inward 0).W m = ∅

/-- **Step 13.** A point which is visited before the cut and `m ≥ 2` times after it gives a circle point with `m` visits. -/
def VisStep : Prop := ∀ (K ρ : ℝ) (a c : Passage) (d : InwardLift) (w : ℝ → ℝ), Lf K ρ a c d → Dr d w → Acc d w → 1 < bankJ K ρ →
  ∀ (m : ℕ) (s : ℝ) (t : Fin m → ℝ≥0), 2 ≤ m → s < 0 → StrictMono t → (∀ i, 0 < t i ∧ d.X (t i) = d.X s) → d.X 0 ≠ d.X s →
  (Lv (drv w 0) m).Nonempty

end IGBlueprint.Lib.N56_4Fin
