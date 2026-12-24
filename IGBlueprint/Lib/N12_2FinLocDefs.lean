import IGBlueprint.Lib.N12_2FinDat
import IGBlueprint.Lib.N12_1Fin

/-!
# Node 12.2: the steps of the localization

`LocStep` from six steps which stand alone:

* `PickStep`: the selected copy is read from the visible paths in a window of rows, in either order of time;
* `ViewStep`: what is read from the paths is fixed by their parts near the two ends (geometry only);
* `JoinStep`: records with the same ends (geometry only);
* `FlipTV`: the paths in a window, given the middle at time `0`, seen near the ends, are almost symmetric (from 12.1);
* `FreshTV`: the later paths, seen near the ends, are almost independent of the present (from 12.1);
* `OscStep`: a density which depends on the output only through its ends is almost a function of the ends (from the locality of 11.4).

Here "near the ends" is the relation `N12_1Fin.Mat H`: exact matching off the band of half-height `H`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N12_2Fin

open IGBlueprint IGBlueprint.Lib

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {p : Profile}

/-! ### Paths -/

/-- The middles and the walks of a chain. -/
abbrev Tr := ℤ → Curve × Walks

def trk (k : ℝ) (p : Profile) (X : Chain) : Tr := fun j => (X.old j, (X j).walks p k)

namespace Tr

/-- Reversal of time at the row `0`. -/
def back (c : Tr) : Tr := fun j => ((c (1 - j)).1, (c (-j)).2)

def vis (c : Tr) (j : ℤ) : Visible := ((c j).1, shields (c j).2, (c (j + 1)).1)

def row (c : Tr) : Update := ((c 0).1, (c 0).2, (c 1).1)

end Tr

/-- Simple paths between the two ends. -/
def FineO (z : Output) : Prop := z.1 ∈ N12_1Fin.SW' ∧ Middle z.2

/-- The simple paths. -/
def Fine (c : Tr) : Prop := ∀ j, FineO ((c j).2, (c j).1)

/-- Agreement of outputs near the ends. -/
def MatO (H : ℝ) (z t : Output) : Prop :=
  ((N12_1Fin.Mat H z.1.1.1 t.1.1.1 ∧ N12_1Fin.Mat H z.1.1.2 t.1.1.2) ∧
    (N12_1Fin.Mat H z.1.2.1 t.1.2.1 ∧ N12_1Fin.Mat H z.1.2.2 t.1.2.2)) ∧ N12_1Fin.Mat H z.2 t.2

/-- Agreement of paths near the ends, in a window of rows. -/
def MatT (M : ℕ) (H : ℝ) (c d : Tr) : Prop := ∀ j : ℤ, |j| ≤ (M : ℤ) → MatO H ((c j).2, (c j).1) ((d j).2, (d j).1)

/-- The parts of a path up to its first exit from small balls at the two ends. -/
def ste (n : ℕ) (c : Curve) : Curve × Curve :=
  (c.through (sBall (pt 0) (1 / (n + 1)))ᶜ, c.rev.through (sBall pole (1 / (n + 1)))ᶜ)

abbrev SteO := ((Curve × Curve) × (Curve × Curve)) × ((Curve × Curve) × (Curve × Curve)) × (Curve × Curve)

/-- The second pass of a walk is stored in the reversed direction. -/
def steO (n : ℕ) (z : Output) : SteO :=
  ((ste n z.1.1.1, ste n z.1.1.2.rev), (ste n z.1.2.1, ste n z.1.2.2.rev), ste n z.2)

/-- What is kept of a copy with its records: the first middle, and the ends of the others. -/
def keep {A : Scheme} (n : ℕ) (z : Copy A × Update) : (Copy A × Curve) × SteO := ((z.1, z.2.1), steO n z.2.2)

namespace Sys

variable (S : Sys k p)

/-- The cut read from the visible paths in a window. -/
def levV (D : ℝ) (m : ℕ) (c : Tr) (j : ℤ) : End → ℕ :=
  fun e => (((S.T e).visibleMask e S.L D c.vis).limitTo j m).cut j

/-- The copy read from the visible paths in a window. -/
def pickV [Nonempty (Copy S.A)] (D : ℝ) (m : ℕ) (c : Tr) : Copy S.A := S.pickAt D (S.levV D m c 0) (S.levV D m c 1) c.row

end Sys

/-! ### The present and the future -/

/-- The rows after the present. -/
def fut (k : ℝ) (p : Profile) (X : Chain) : ℕ → Output := fun n => ((X (n + 1)).walks p k, X.old (n + 2))

/-- The past, the walks and the new middle. -/
def now (k : ℝ) (p : Profile) (X : Chain) : Pst × Output := (X.past 0, ((X 0).walks p k, X.old 1))

/-- The output with its ends restored. -/
def whole (q : Output × Remainders) : Output := (restoreWalks q.1.1 q.2.1, restoreCurve q.1.2 q.2.2)

/-- The ends fit the record. -/
def Fits (c : Curve) (a : Ends) : Prop := (a .bottom).finish = c.start ∧ (a .top).finish = c.finish

/-- The restored paths are simple, and the ends fit. -/
def Whole (q : Output × Remainders) : Prop :=
  FineO (whole q) ∧ Fits q.1.2 q.2.2 ∧ ∀ s i, Fits (walkArc q.1.1 s i) (q.2.1 s i)

/-! ### The steps -/

/-- **The decision in a window.** -/
def PickStep (S : Sys k p) : Prop := ∀ _ : Nonempty (Copy S.A), ∀ (A : Measure Update) (P : Measure Chain), ChainOf k p A P →
  ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∃ D₁ : ℝ, ∀ D, D₁ ≤ D →
    P {X | ¬ (S.pickV D m (trk k p X) = S.pick D X ∧ S.pickV D m (trk k p X).back = turn (S.pick D X))} ≤ ENNReal.ofReal ε

/-- **What is read far out depends only on the ends.** -/
def ViewStep (S : Sys k p) : Prop := ∀ _ : Nonempty (Copy S.A), ∀ H : ℝ, 0 < H →
  (∀ m : ℕ, ∃ D₁ : ℝ, ∀ D, D₁ ≤ D → ∀ c d : Tr, Fine c → Fine d → MatT (m + 3) H c d → S.pickV D m c = S.pickV D m d) ∧
  ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∃ D₁ : ℝ, ∀ D, D₁ ≤ D → ∀ (C : Copy S.A) (u v : Update), FineO u.2 → FineO v.2 → u.old = v.old →
    MatO H u.2 v.2 → keep n (C, S.obs D C u) = keep n (C, S.obs D C v)

/-- **Restoring the ends** keeps what is known near the ends (geometry only). -/
def JoinStep : Prop := ∀ (z t : Output) (r : Remainders), Whole (z, r) → Whole (t, r) →
  (∀ n : ℕ, steO n z = steO n t → ste n (whole (z, r)).2 = ste n (whole (t, r)).2) ∧
  ∀ H : ℝ, 0 < H → MatO H z t → MatO H (whole (z, r)) (whole (t, r))

/-- **Symmetry near the ends.** -/
def FlipTV (k : ℝ) (p : Profile) : Prop := ∀ (A : Measure Update) (P : Measure Chain), ChainOf k p A P → A.map Update.swap ≪ A →
  ∀ (M : ℕ) (ε : ℝ), 0 < ε → ∃ H₀ : ℝ, 0 < H₀ ∧ ∀ H, H₀ ≤ H → ∀ B : Set Tr, MeasurableSet B →
    (∀ c d, Fine c → Fine d → (c 0).1 = (d 0).1 → MatT M H c d → (c ∈ B ↔ d ∈ B)) →
      |P.real {X | trk k p X ∈ B} - P.real {X | (trk k p X).back ∈ B}| ≤ ε

/-- **Independence near the ends.** -/
def FreshTV (k : ℝ) (p : Profile) : Prop := ∀ (A : Measure Update) (P : Measure Chain), ChainOf k p A P →
  ∀ (M n : ℕ) (ε : ℝ), 0 < ε → ∃ Λ : Kernel (Curve × Curve) (ℕ → Output), IsMarkovKernel Λ ∧ ∃ H₀ : ℝ, 0 < H₀ ∧
    ∀ H, H₀ ≤ H → ∀ B : Set ((Pst × Output) × (ℕ → Output)), MeasurableSet B →
      (∀ a f g, (∀ i, FineO (f i)) → (∀ i, FineO (g i)) → (∀ i ≤ M, MatO H (f i) (g i)) → ((a, f) ∈ B ↔ (a, g) ∈ B)) →
        |P.real {X | (now k p X, fut k p X) ∈ B} - (∫⁻ X, Λ (ste n (X.old 1)) (Prod.mk (now k p X) ⁻¹' B) ∂P).toReal| ≤ ε

/-- The records weighted by a function of the past, the output and its ends. -/
def Sys.wLaw (S : Sys k p) (P : Measure Chain) (D : ℝ) (Φ : Copy S.A → Pst × (Output × Remainders) → ℝ≥0∞) : Measure (Copy S.A × Update) :=
  Measure.sum fun C : {C : Copy S.A // C.compatible} =>
    ((P.restrict {X | X ∈ S.past D C.1 ∧ Sys.upd k p X ∈ S.fit D C.1}).withDensity fun X =>
      Φ C.1 (X.past 0, C.1.observe p S.L D ((X 0).walks p k, X.old 1))).map fun X => (C.1, S.obs D C.1 (Sys.upd k p X))

/-- **Small oscillation of the density.** -/
def OscStep (S : Sys k p) : Prop := ∀ (A : Measure Update) (P : Measure Chain), ChainOf k p A P →
  ∀ (n I : ℕ) (ε : ℝ), 0 < ε → ∃ H : ℝ, 0 < H ∧ ∃ D₁ : ℝ, ∀ D, D₁ ≤ D →
    ∀ Φ : Copy S.A → Pst × (Output × Remainders) → ℝ≥0∞, (∀ C, Measurable (Φ C)) → (∀ C q, Φ C q ≤ 1) →
      (∀ C q, I < idx C → Φ C q = 0) →
      (∀ C y z t r, Whole (z, r) → Whole (t, r) → steO n z = steO n t → MatO H z t → Φ C (y, (z, r)) = Φ C (y, (t, r))) →
        ∃ (u : (Copy S.A × Curve) × SteO → ℝ) (W : Copy S.A × Update → ℝ≥0∞), Measurable u ∧ (∀ x, 0 ≤ u x) ∧ Measurable W ∧
          S.wLaw P D Φ = (S.qLaw P D).withDensity W ∧
          ∫⁻ z, ENNReal.ofReal |u (keep n z) - (W z).toReal| ∂S.qLaw P D ≤ ENNReal.ofReal ε

end IGBlueprint.Lib.N12_2Fin
