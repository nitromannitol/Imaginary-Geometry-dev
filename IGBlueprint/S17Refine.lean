import IGBlueprint.Lib.N17_2Big
import IGBlueprint.CounterBands
import IGBlueprint.Derivatives

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! The refinement argument does not use the counterflow word.
An enumeration of the open pockets is a common measurable labeling,
e.g. by first rational probes, not their traversal order. The latter
is recorded separately and need not be a well-order. -/

structure Layout where
  active : ℕ → Bool
  disk : ℕ → Chamber
  earlier : ℕ → ℕ → Bool

namespace Layout

instance : MeasurableSpace Layout := observed fun L : Layout => (L.active,L.disk,L.earlier)

def used (L : Layout) := {i | L.active i = true}

def valid (L : Layout) :=
  (∀ i ∈ L.used, (L.disk i).marked ∧ (L.disk i).U ⊆ half) ∧
    ∀ i ∈ L.used, ∀ j ∈ L.used, i ≠ j → Disjoint (L.disk i).U (L.disk j).U

def realized (L : Layout) (t : ℝ) (c : Curve) (u v : ℕ → ℝ) :=
  L.valid ∧
  (∀ i ∈ L.used,
    0 ≤ u i ∧ u i < v i ∧ v i ≤ 1 ∧ (v i ≤ t ∨ t ≤ u i) ∧
    c.run (u i) = (L.disk i).enter ∧ c.run (v i) = (L.disk i).leave ∧
    (c.part (u i) (v i)).trace ⊆ closure (L.disk i).U ∧
    frontier (L.disk i).U ⊆ (c.part (u i) (v i)).trace) ∧
  (∀ i ∈ L.used, ∀ j ∈ L.used, i ≠ j →
    (v i ≤ u j ∨ v j ≤ u i) ∧ (L.earlier i j = true ↔ v i ≤ u j)) ∧
  ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ i ∈ L.used, (Ioo a b ∩ Ioo (u i) (v i)).Nonempty

def product (L : Layout) (P μ : Measure Curve) (u v : Curve → ℕ → ℝ) :=
  let Y := fun i c => c.part (u c i) (v c i)
  (∀ i ∈ L.used, HasLawOn μ (Y i) (inChart (L.disk i).chart P)) ∧
    iIndepFun (fun i : L.used => Y i.val) μ

end Layout

/-- The two laws both point from zero to infinity. A first cut in
the opposite direction is therefore read at the last corresponding
visit. Endpoints of traversal intervals need not be first visits. -/
def HasCut (P : Measure Curve) (z : Sph) (back : Bool) (ν : Measure Layout) :=
  ∃ (D₀ : Curve → Layout) (u v : Curve → ℕ → ℝ),
    HasLawOn P D₀ ν ∧ AEMeasurable u P ∧ AEMeasurable v P ∧
    (∀ᵐ c ∂P, (D₀ c).realized (if back then sSup (c.times z) else c.firstTime {z}) c (u c) (v c)) ∧
    Conditional P D₀ id (fun L μ => L.product P μ u v)

def InvariantChord (P : Measure Curve) :=
  IsProbabilityMeasure P ∧ (∀ a, 0 < a → inChart (dilation a) P = P) ∧
  (∀ᵐ c ∂P, halfChord c ∧ frontier half ⊆ c.trace)

/-- 17.2. The Jordan representative is fixed by normalizing the
distinguished ends. Every third boundary point can be chosen. -/
theorem n17_2 (P : Measure Curve) (hp : InvariantChord P)
    (cuts : ∀ z ∈ frontier half \ {pt 0,pole}, ∃ ν,
      HasCut P z false ν ∧ HasCut (reverseLaw P) z true ν) :
    reverseLaw P = P := by
  obtain ⟨hP, hdil, hae⟩ := hp
  have hg : Measurable fun L : Layout => (L.active, L.disk, L.earlier) := comap_measurable _
  have hact : ∀ i, Measurable fun L : Layout => L.active i := fun i =>
    (measurable_pi_apply i).comp (measurable_fst.comp hg)
  have hdsk : ∀ i, Measurable fun L : Layout => L.disk i := fun i =>
    (measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp hg))
  have hear : ∀ i j, Measurable fun L : Layout => L.earlier i j := fun i j =>
    (measurable_pi_apply j).comp
      ((measurable_pi_apply i).comp (measurable_snd.comp (measurable_snd.comp hg)))
  have hrev : IsProbabilityMeasure (reverseLaw P) := by
    obtain ⟨ν, ⟨D₀, -, -, h0, -⟩, ⟨D₁, -, -, h1, -⟩⟩ :=
      cuts _ IGBlueprint.Lib.N17_2Couple.realPt_one_mem
    exact IGBlueprint.Lib.N17_2Couple.isProb_of_laws P (reverseLaw P) ν D₀ D₁ h0 h1
  exact IGBlueprint.Lib.N17_2Close.reverseLaw_eq_of_step P hdil (hae.mono fun c hc => hc.1.2.2)
    (IGBlueprint.Lib.N17_2Big.chamber_step hact hdsk hear P hdil hae cuts)

end IGBlueprint
