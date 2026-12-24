import IGBlueprint.Bridges
import IGBlueprint.Lib.N13_1Fin
import IGBlueprint.Lib.N13_2Fin
import IGBlueprint.Lib.N13_3Fin
import IGBlueprint.Lib.N13_4Fin
import IGBlueprint.Lib.N11_4Nodes

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 13.1. The normalization claim is almost sure. For every admissible
stub pair the positive measure itself has the stated density up to scale. -/
theorem n13_1 (k : ℝ) (hk : ordinary k) (p : Profile) (hp : p.valid) (hw : p.one = none)
    (n : ℝ) (hn : p.clearEnds n) (G : Channel) (hg : G.good) :
    G.conditioned p k n (G.input p k) ∧
    ∀ e, StubPair.inside e G.region n →
      IsProbabilityMeasure (G.U p k e) ∧ IsProbabilityMeasure (G.base k e) ∧
      (∀ᵐ x ∂G.base k e, G.admitted e n x) ∧
      0 < G.R p k e univ ∧ Equivalent (G.R p k e) (G.base k e) ∧
      proportional (G.R p k e) (weight (G.base k e) (G.density p k e)) ∧
      ∀ x, G.admitted e n x → 0 < G.density p k e x ∧
        ∀ (U : ℕ → Channel) (f : ℕ → StubPair) (y : ℕ → Curve),
          (∀ i, (U i).admitted (f i) n (y i)) → G.approaches U →
          Tendsto (fun i => (f i).dist e) atTop (𝓝 0) → directedLimit atTop y x →
          Tendsto (fun i => (U i).density p k (f i) (y i)) atTop
            (𝓝 (G.density p k e x)) := by
  exact (Lib.N13_1Fin.n13_1_of n7_4) k hk p hp hw n hn G hg

/-- 13.2. The overlap can be taken on the pair of walks on each side
before projection to the exposed shields. -/
theorem n13_2 (k : ℝ) (hk : ordinary k) (p : Profile) (hp : p.valid) (hw : p.one = none)
    (n : ℝ) (hn : p.clearEnds n) (e : StubPair) (he : e.inside half n) :
    (∀ x y, whole.admitted e n x → whole.admitted e n y →
      CommonPart (p.K k x) (p.K k y) ∧
      CommonPart ((p.K k x).map shields) ((p.K k y).map shields)) ∧
    (∀ s : Shields, let G : Channel := some s
                    usable s → e.inside G.region n → G.R p k e ≪ whole.R p k e) ∧
    ∀ ε : ℝ, 0 < ε → 0 < ((p.Q k).map (takeStubs n)) {f | e.dist f < ε} := by
  exact (Lib.N13_2Fin.n13_2_of n7_4) k hk p hp hw n hn e he

/-- 13.3. The posterior of the input given the shields is a hypothesis
here. It will be supplied by 12.2 for a stationary law. -/
theorem n13_3 (k : ℝ) (hk : ordinary k) (p : Profile) (hp : p.valid) (hw : p.one = none)
    (n : ℝ) (hn : p.clearEnds n) (ν : Measure Curve) (J : Measure (Curve × Shields))
    (hj : IsProbabilityMeasure J) (hx : J.map Prod.fst = ν) (hm : ∀ᵐ x ∂ν, Middle x)
    (hK : Given J Prod.fst Prod.snd (fun x => (p.K k x).map shields))
    (hH : Given J Prod.snd Prod.fst (p.redraw k)) :
    whole.conditioned p k n ν := by
  exact Lib.N13_3Fin.n13_3 k hk p hp hw n hn ν J hj hx hm hK hH

/-- 13.4. A common limit for arbitrary choices. The bound on the
probability holds separately at each large n. -/
theorem n13_4 (k : ℝ) (hk : ordinary k) (p : Profile) (hp : p.valid) (hw : p.one = none) :
    (∃ μ, IsProbabilityMeasure μ ∧ Equivalent μ (p.Q k) ∧ ∀ f : ℝ → StubPair,
       (∀ᶠ n : ℝ in atTop, (f n).inside half n) →
       WeakFor Curve.fd atTop (fun n => whole.U p k (f n)) μ) ∧
    ∀ ν, p.stationary k ν → ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 < B ∧
      ∀ᶠ n : ℝ in atTop, 1-ε ≤ ν.real {x | let e := takeStubs n x
        whole.W p k e x ≤ B ∧ ENNReal.ofReal (1/B) ≤ whole.R p k e univ} := by
  exact Lib.N13_4Fin.n13_4 k hk p hp hw

/-- 13.5. IG II 8.4. Equality of the new marginal with the initial
marginal uniquely specifies Q for arbitrary finite real wall profiles. -/
theorem n13_5 (k : ℝ) (hk : ordinary k) (p : Profile) (hp : p.valid) (hw : p.one = none) :
    ∀ μ, p.stationary k μ ↔ μ = p.Q k := by
  exact Lib.N11_4.node13_5 k hk p hp hw

end IGBlueprint
