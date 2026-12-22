import IGBlueprint.S27OrderData
import IGBlueprint.S04Local
import IGBlueprint.S25Bank
import IGBlueprint.Lib.N42_1WordField
import IGBlueprint.Lib.N5_2FixedGraph

/-!
# Node 27.4, part 8: top-level conditional assembly of `n27_4`

Assembles the seven sorry-free 27.4 helper modules (`N27_4LocalRef`, `N27_4Secant`,
`N27_4SlitTransfer`, `N27_4RefPair`, `N27_4Caps`, `N27_4GateReady`, `N27_4Corridor`)
into the exact conclusion of `IGBlueprint.n27_4`, parameterized by the countable
corridor-equivalence witness `CorridorWitness` (which is constructed from the two-slit
conditioned reference pair `(L, R, h₀)` via `n5_3`, `n25_5`, and `(n4_1 k hk.1).2`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib

/-- A countable corridor-equivalence witness for `(k, e, g)`:
for a countable index type `ι`, each corridor `W i ≤ hWin` carries a measurable event `E i`
such that:
1. Almost surely under `g.steps.law`, every contact pair `(s, t)` (and every pair of contact pairs
   `(p, q)`) in `gateContacts` is captured by some corridor `E i`.
2. On each `E i`, the joint law of `(first, second, restrictField (W i) h)` transfers:
   - a countable valid `RecordCap` family `(B i j, R i j)` with `μ.map obs ≪ localReference`,
     covering all contacts captured on `E i`,
   - all five `gateOrder` clauses (`onSide`, `signed`, `noCommonNear`, pairwise contact order,
     and non-returning on any countable family of closed sets `K : ℕ → Set ℂ`) almost surely
     for contacts captured on `E i`. -/
structure CorridorWitness (k : ℝ) (e : Side) (g : GatePair) where
  ι : Type
  [hι : Countable ι]
  E : ι → Set HField
  hE_meas : ∀ i, MeasurableSet (E i)
  /-- Contacts captured inside corridor `i`. -/
  inCorr : ι → HField → ℝ × ℝ → Prop
  hcover_one : ∀ᵐ h ∂g.steps.law, ∀ p ∈ (g.first k h).gateContacts (g.second k h),
    ∃ i, h ∈ E i ∧ inCorr i h p
  hcover_two : ∀ᵐ h ∂g.steps.law, ∀ p ∈ (g.first k h).gateContacts (g.second k h),
    ∀ q ∈ (g.first k h).gateContacts (g.second k h),
      ∃ i, h ∈ E i ∧ inCorr i h p ∧ inCorr i h q
  /-- Countable `RecordCap` family on each corridor `i`. -/
  κ : ι → Type
  [hκ : ∀ i, Countable (κ i)]
  B : ∀ i, κ i → Set HField
  R : ∀ i, κ i → HField → RecordCap
  hB_meas : ∀ i j, MeasurableSet (B i j)
  hB_obs : ∀ i j,
    let μ := g.steps.law.restrict (E i ∩ B i j)
    let obs := fun h => ((R i j h).segment (g.second k h), (R i j h).field k g.β h)
    AEMeasurable obs μ ∧
    μ.map obs ≪ localReference k (Word.one e.opp 0 (e.sign * g.height k / lam k - 2)) ∧
    ∀ᵐ h ∂μ, (R i j h).valid e (g.first k h) (g.second k h)
  hB_cov : ∀ i, ∀ᵐ h ∂g.steps.law.restrict (E i),
    ∀ p ∈ (g.first k h).gateContacts (g.second k h), inCorr i h p →
      ∃ j, h ∈ B i j ∧ (R i j h).covers (g.first k h) (g.second k h) p.1 p.2
  /-- Almost-sure `gateOrder` properties inside corridor `i` for any countable closed family `K`. -/
  horder : ∀ (K : ℕ → Set ℂ), (∀ n, IsClosed (K n)) → ∀ i,
    ∀ᵐ h ∂g.steps.law.restrict (E i),
      (∀ p ∈ (g.first k h).gateContacts (g.second k h), inCorr i h p →
        (g.first k h).onSide (g.second k h) p.1 p.2 e ∧
        (g.first k h).signed (g.second k h) k p.1 p.2 e (g.height k) ∧
        (g.first k h).noCommonNear (g.second k h) p.1 p.2 ∧
        (∀ n, ¬ (g.first k h).returning p.1 (K n) ∧ ¬ (g.second k h).returning p.2 (K n))) ∧
      (∀ p ∈ (g.first k h).gateContacts (g.second k h),
        ∀ q ∈ (g.first k h).gateContacts (g.second k h),
          inCorr i h p → inCorr i h q → (p.1 ≤ q.1 ↔ p.2 ≤ q.2))

attribute [instance] CorridorWitness.hι CorridorWitness.hκ

/-- Full assembly of `IGBlueprint.n27_4` from `recovers_localReference` (from `n4_6`) and
a `CorridorWitness k e g`. -/
theorem n27_4_of_corridorWitness {k : ℝ} {e : Side} {g : GatePair}
    (hk : flowing k) (hg : g.ordered k e)
    (hrec : Recovers (localReference k (Word.one e.opp 0 (e.sign * g.height k / lam k - 2)))
      Prod.snd Prod.fst)
    (W : CorridorWitness k e g) :
    g.sideGraph k e ∧
    ∀ K : ℕ → Set ℂ, (∀ i, IsClosed (K i)) →
      ∀ᵐ h ∂g.steps.law, (g.first k h).gateOrder (g.second k h) k e (g.height k) K := by
  constructor
  · -- Part 1: `g.sideGraph k e`.
    let idx := Σ i : W.ι, W.κ i
    haveI : Countable idx := inferInstance
    let B' : idx → Set HField := fun x => W.E x.1 ∩ W.B x.1 x.2
    let R' : idx → HField → RecordCap := fun x => W.R x.1 x.2
    have hcov_all : ∀ᵐ h ∂g.steps.law, ∀ i : W.ι, h ∈ W.E i →
        ∀ p ∈ (g.first k h).gateContacts (g.second k h), W.inCorr i h p →
          ∃ j, h ∈ W.B i j ∧ (W.R i j h).covers (g.first k h) (g.second k h) p.1 p.2 := by
      rw [ae_all_iff]
      intro i
      exact (ae_restrict_iff' (W.hE_meas i)).1 (W.hB_cov i)
    have hcov : ∀ᵐ h ∂g.steps.law, ∀ p ∈ (g.first k h).gateContacts (g.second k h),
        ∃ x : idx, h ∈ B' x ∧ (R' x h).covers (g.first k h) (g.second k h) p.1 p.2 := by
      filter_upwards [W.hcover_one, hcov_all] with h hc1 hca p hp
      obtain ⟨i, hiE, hiIn⟩ := hc1 p hp
      obtain ⟨j, hjB, hjCov⟩ := hca i hiE p hp hiIn
      exact ⟨⟨i, j⟩, ⟨hiE, hjB⟩, hjCov⟩
    refine ⟨hrec, ?_⟩
    by_cases hne : Nonempty idx
    · obtain ⟨φ, hφ⟩ := exists_surjective_nat idx
      refine ⟨fun n => B' (φ n), fun n => R' (φ n),
        fun n => ⟨(W.hE_meas (φ n).1).inter (W.hB_meas (φ n).1 (φ n).2),
          W.hB_obs (φ n).1 (φ n).2⟩, ?_⟩
      filter_upwards [hcov] with h hh p hp
      obtain ⟨x, hxB, hxCov⟩ := hh p hp
      obtain ⟨n, rfl⟩ := hφ x
      exact ⟨n, hxB, hxCov⟩
    · refine ⟨fun _ => ∅, fun _ _ => ⟨⟨2, id, fun _ _ => 0⟩, fun _ => 0, 0, 0, 0⟩, fun _ => ?_, ?_⟩
      · refine ⟨MeasurableSet.empty, ?_, ?_, ?_⟩
        · simp [Measure.restrict_empty]
        · simp [Measure.restrict_empty]
        · simp [Measure.restrict_empty]
      · filter_upwards [hcov] with h hh p hp
        obtain ⟨x, -, -⟩ := hh p hp
        exact (hne ⟨x⟩).elim
  · -- Part 2: `gateOrder` for any countable family of closed sets `K`.
    intro K hK
    have hall : ∀ᵐ h ∂g.steps.law, ∀ i : W.ι, h ∈ W.E i →
        (∀ p ∈ (g.first k h).gateContacts (g.second k h), W.inCorr i h p →
          (g.first k h).onSide (g.second k h) p.1 p.2 e ∧
          (g.first k h).signed (g.second k h) k p.1 p.2 e (g.height k) ∧
          (g.first k h).noCommonNear (g.second k h) p.1 p.2 ∧
          (∀ n, ¬ (g.first k h).returning p.1 (K n) ∧ ¬ (g.second k h).returning p.2 (K n))) ∧
        (∀ p ∈ (g.first k h).gateContacts (g.second k h),
          ∀ q ∈ (g.first k h).gateContacts (g.second k h),
            W.inCorr i h p → W.inCorr i h q → (p.1 ≤ q.1 ↔ p.2 ≤ q.2)) := by
      rw [ae_all_iff]
      intro i
      exact (ae_restrict_iff' (W.hE_meas i)).1 (W.horder K hK i)
    filter_upwards [W.hcover_one, W.hcover_two, hall] with h hc1 hc2 ha p hp
    obtain ⟨i, hiE, hiIn⟩ := hc1 p hp
    obtain ⟨hon, hsgn, hnc, hret⟩ := (ha i hiE).1 p hp hiIn
    refine ⟨hon, hsgn, hnc, ?_, hret⟩
    intro q hq
    obtain ⟨j, hjE, hjp, hjq⟩ := hc2 p hp q hq
    exact (ha j hjE).2 p hp q hq hjp hjq

end IGBlueprint.Lib.N27_4
