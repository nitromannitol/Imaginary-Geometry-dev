import IGBlueprint.Lib.N28_1FinTrials

/-! Node 28.1: clean loop closings at arbitrarily early record stops, and the
interval rule after a record stop at which a loop closes. No other node is
used as a hypothesis. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N28_1Fin
open IGBlueprint IGBlueprint.Lib

/-- The first clean closing seen from after a deterministic time is a record
stop. -/
theorem recordStop_firstClean {p : Seed} (hp : p.good) (hq : p.q < 4) (hc : p.ρ < avoid p.q) (k : ℕ) :
    RecordStop p.rayLaw PlaneRay.past (firstClean (-(k : ℝ))) := by
  refine recordStop_of_known fun t => ?_
  have h1 : Known p.rayLaw (observed fun a : PlaneRay => a.past t)
      (⋃ u : {u : ℚ // -(k : ℝ) ≤ u}, {a : PlaneRay | Suc a.η a.X (u : ℚ) t}) :=
    known_iUnion fun u => known_suc hp hq (u : ℚ) t
  refine N21_3.known_congr h1 ?_
  filter_upwards [ae_goodPlane hp hq,ae_exists_clean hp hq hc] with a h ha
  simp only [mem_ofPred_eq,firstClean_le_iff h (ha.1 k),mem_iUnion,Subtype.exists,exists_prop]

/-- **Node 28.1**, with no hypothesis beyond those of the statement. -/
theorem n28_1_of (p : Seed) (hp : p.good) (hk : p.q < 4) (hc : p.ρ < avoid p.q) :
    (∃ Z : ℕ → PlaneRay → ℝ, (∀ n, RecordStop p.rayLaw PlaneRay.past (Z n)) ∧
      ∀ᵐ a ∂p.rayLaw, (∀ n, a.clean (Z n a)) ∧
        Tendsto (fun n => Z n a) atTop atBot) ∧
    ∀ τ, RecordStop p.rayLaw PlaneRay.past τ →
      (∀ᵐ a ∂p.rayLaw, (∃ u, a.closes u (τ a)) → a.coversFuture (τ a)) ∧
      ∀ t, Known p.rayLaw (observed (fun a : PlaneRay => a.past t))
        {a | τ a ≤ t ∧ ¬ InjOn a.η (Icc (τ a) t)} := by
  refine ⟨⟨fun k => firstClean (-(k : ℝ)),recordStop_firstClean hp hk hc,?_⟩,
    fun τ hτ => ⟨ae_covers hp hk hτ,known_repeat hp hk hτ⟩⟩
  filter_upwards [ae_goodPlane hp hk,ae_exists_clean hp hk hc] with a h ha
  refine ⟨fun k => firstClean_clean h (ha.1 k),tendsto_atBot.2 fun b => ?_⟩
  obtain ⟨M,hM⟩ := exists_nat_ge (-b)
  obtain ⟨u,hu⟩ := ha.2 M
  obtain ⟨K,hK⟩ := exists_nat_ge (-(u : ℝ))
  filter_upwards [eventually_ge_atTop K] with k hk'
  have hKk : (K : ℝ) ≤ k := Nat.cast_le.2 hk'
  exact ((firstClean_le_iff h (ha.1 k)).2 ⟨u,by linarith,hu⟩).trans (by linarith)

end IGBlueprint.Lib.N28_1Fin
