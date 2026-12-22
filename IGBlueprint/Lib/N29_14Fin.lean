import IGBlueprint.Lib.Stm29_14
import IGBlueprint.Lib.Stm29_2
import IGBlueprint.Lib.Stm29_1
import IGBlueprint.Lib.Stm29_5
import IGBlueprint.Lib.N29_14FinTwo
import IGBlueprint.Lib.N29_14FinPair
import IGBlueprint.Lib.N29_5Closed
import IGBlueprint.Lib.N29_8Plane
import IGBlueprint.Lib.N27_5Closed
import IGBlueprint.Lib.N28_2Proof
import IGBlueprint.S28ReturnsData

/-!
# Node 29.14, an unoccupied component

`n29_14`: the frozen statement of node 29.14, without hypotheses. At `κ = 2` and weight `2` the canonical ray is simple
and the three rays with the angles `0`, `π`, `2π` are pairwise disjoint. Hence the first ray has one lens, the crossing
of the last ray cuts it into two regions with the same two ends, and the middle ray runs through the right one only.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N29_14Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Geo IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N29_8Fin IGBlueprint.Lib.N29_9Fin

/-- **The statement for one sample.** -/
theorem one_sample {p : Seed} {e : Fin 3 → PlaneRay} {j : Fin 3 → ℤ} (hn : ∀ k, Nice (e k) ∧ Fine (e k))
    (hi : Function.Injective (e 0).η) {θ φ ψ : ℝ}
    (h01 : Pair p θ φ ((e 0).addIndex (j 0)) ((e 1).addIndex (j 1)))
    (h02 : Pair p θ ψ ((e 0).addIndex (j 0)) ((e 2).addIndex (j 2)))
    (h12 : Pair p φ ψ ((e 1).addIndex (j 1)) ((e 2).addIndex (j 2)))
    (d01 : Apart (e 0) (e 1)) (d02 : Apart (e 0) (e 2)) (d12 : Apart (e 1) (e 2)) :
    ∃ l : Lens, l.based p θ ((e 0).addIndex (j 0)).sequence ∧
      (∀ i : Lens, i.based p θ ((e 0).addIndex (j 0)).sequence → i.dom = l.dom) ∧
      twoRegions (l.transit p ψ ((e 2).addIndex (j 2)).sequence) (l.transit p φ ((e 1).addIndex (j 1)).sequence) := by
  have hA : Solo ((e 0).addIndex (j 0)) := solo_of (hn 0).1 (hn 0).2 hi (h01.below.1.trans h01.below.2)
  obtain ⟨r, -, hr⟩ := dense_gap h01 zero_lt_one
  obtain ⟨l, hl, -, -⟩ := exists_lens_at h01 hr
  exact ⟨l, hl, fun i hi => hA.dom_unique hl.1 hi.1, regions hA h01 h02 hl.1 d01 d02 d12 h12.below.1⟩

/-- **An unoccupied component.** -/
theorem n29_14 : IGBlueprint.Lib.Stm.n29_14 := by
  intro Ω _ P h γ hg p
  obtain ⟨hρ, hr, hl0, hσ, hq⟩ := constants
  change p.ρ = 2 at hρ
  change p.r = 4 * lam 2 at hr
  change π * p.σ = lam 2 at hσ
  change p.q = 2 at hq
  have hπ := Real.pi_pos
  have hσ0 : 0 < p.σ := by
    by_contra h0
    nlinarith [mul_nonneg hπ.le (neg_nonneg.2 (not_lt.1 h0))]
  have hp : p.good := ⟨by rw [hq]; norm_num, by rw [hρ]; norm_num⟩
  have hk : p.q < 4 := by rw [hq]; norm_num
  refine ⟨hρ, hr, ?_, ?_⟩
  · unfold coneWord
    rw [hq, hr, show 2 * π * p.σ = 2 * lam 2 by rw [← hσ]; ring]
    congr 1 <;> field_simp <;> ring
  -- the inputs
  have h275 : type_of% @IGBlueprint.n27_5 := N27_5Closed.n27_5
  have h282 : type_of% @IGBlueprint.n28_2 := @N28_2Proof.n28_2
  have h291 : IGBlueprint.Lib.Stm.n29_1 := N29_2Closed.n29_1_of @h275 @h282
  have h292 : IGBlueprint.Lib.Stm.n29_2 := N29_2Closed.n29_2_of @h275 @h282
  have h295 : IGBlueprint.Lib.Stm.n29_5 := N29_5Closed.n29_5_of @h275 @h282
  have hPl : PlaneGraphs := N29_8Plane.plane_graphs_all @h275 @h282
  -- the angles
  have hrσ : p.r / p.σ = 4 * π := by rw [div_eq_iff hσ0.ne', hr, ← hσ]; ring
  have hav : avoid p.q ≤ p.ρ := by rw [hq, hρ]; unfold avoid; norm_num
  have near : ∀ {d : ℝ}, d = π → d ∈ Ioo 0 (p.r / p.σ) ∧ avoid p.q ≤ (p.r - d * p.σ) / lam p.q - 2 ∧
      avoid p.q ≤ d * p.σ / lam p.q - 2 := by
    rintro d rfl
    rw [hrσ, hσ, hr, hq]
    refine ⟨⟨hπ, by linarith⟩, ?_, ?_⟩
    · rw [show (4 * lam 2 - lam 2) / lam 2 = 3 by field_simp; ring]; unfold avoid; norm_num
    · rw [div_self hl0.ne']; unfold avoid; norm_num
  have far : ∀ {d : ℝ}, d = 2 * π → d ∈ Ioo 0 (p.r / p.σ) ∧ avoid p.q ≤ (p.r - d * p.σ) / lam p.q - 2 ∧
      avoid p.q ≤ d * p.σ / lam p.q - 2 := by
    rintro d rfl
    rw [hrσ, show 2 * π * p.σ = 2 * lam 2 by rw [← hσ]; ring, hr, hq]
    refine ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩
    · rw [show (4 * lam 2 - 2 * lam 2) / lam 2 = 2 by field_simp; ring]; unfold avoid; norm_num
    · rw [show 2 * lam 2 / lam 2 = 2 by field_simp]; unfold avoid; norm_num
  obtain ⟨e, j, S⟩ := exists_smp3 hp hk hg
  have S01 := S.pair (s := ![0, 1]) (by decide)
  have S02 := S.pair (s := ![0, 2]) (by decide)
  have S12 := S.pair (s := ![1, 2]) (by decide)
  obtain ⟨a1, a2, a3⟩ := near (d := π - 0) (sub_zero _)
  obtain ⟨b1, b2, b3⟩ := far (d := 2 * π - 0) (sub_zero _)
  obtain ⟨c1, c2, c3⟩ := near (d := 2 * π - π) (by ring)
  filter_upwards [S.nice, S.seq, ae_simple S01 hav, ae_raw h291 h292 S01 a1, ae_raw h291 h292 S02 b1,
    ae_raw h291 h292 S12 c1, ae_apart h291 h292 h295 hPl S01 a1 hav a2 a3, ae_apart h291 h292 h295 hPl S02 b1 hav b2 b3,
    ae_apart h291 h292 h295 hPl S12 c1 hav c2 c3] with x x1 x2 x3 x4 x5 x6 x7 x8 x9
  rw [x2 0, x2 1, x2 2]
  exact ⟨limit_simple (x1 0).1 (x1 0).2 x3 _, one_sample (p := p) (e := e x) (j := j x) x1 x3 x4 x5 x6 x7 x8 x9⟩

end IGBlueprint.Lib.N29_14Fin
