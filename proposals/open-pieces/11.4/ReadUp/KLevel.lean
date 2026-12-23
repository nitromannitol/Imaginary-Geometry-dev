import IGBlueprint.Lib.N10_9FinMod
import IGBlueprint.Lib.N10_9MsFin
import IGBlueprint.Lib.N15_7FinGap
import IGBlueprint.Lib.N15_1RetF
import IGBlueprint.Lib.N11_3FinGeo

/-!
A compact family of simple curves of the half plane stays at bounded levels, seen from either end.
-/

open Set Filter Topology
open scoped unitInterval

namespace IGBlueprint.R11w.Redrawn

open IGBlueprint IGBlueprint.Lib

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
attribute [-instance] curveTopology

theorem half_near (e : End) {p : Sph} (hp : p ∈ half) : ∃ n : ℕ, p ∈ e.near (-(n : ℝ)) := by
  have ht : e.turn p ∈ half := by
    cases e
    · simpa [End.turn] using hp
    · have h : End.top.turn p = exchange p := by simp [End.turn]
      rw [h]; exact N15_7Fin.bij_exchange.mapsTo hp
  obtain ⟨n, hn⟩ := exists_nat_gt (level (e.turn p))
  refine ⟨n, ?_⟩
  show low (-(-(n : ℝ))) (e.turn p)
  rw [neg_neg]
  exact Or.inr ⟨fun h => N15_1.pole_notMem_half (h ▸ ht), hn⟩

theorem near_grow (e : End) {m n : ℕ} (h : m ≤ n) : e.near (-(m : ℝ)) ⊆ e.near (-(n : ℝ)) := by
  intro p hp
  change low (-(-(m : ℝ))) (e.turn p) at hp
  show low (-(-(n : ℝ))) (e.turn p)
  rw [neg_neg] at hp ⊢
  rcases hp with hp | ⟨h1, h2⟩
  · exact Or.inl hp
  · exact Or.inr ⟨h1, h2.trans_le (by exact_mod_cast h)⟩

/-- One level bounds a whole compact family. -/
theorem family_level {K : Set Curve} (hK : compactCurves K)
    (hKs : ∀ c ∈ K, c.trace ⊆ half ∧ c.Simple) (e : End) :
    ∃ M : ℕ, ∀ c ∈ K, c.trace ⊆ e.near (-(M : ℝ)) := by
  by_contra hcon
  push Not at hcon
  choose f hf hfn using hcon
  obtain ⟨c, hc, u, hu, hl⟩ := N10_9Fin.compact_lim hK hf
  have hcomp : IsCompact c.trace :=
    isCompact_Icc.image_of_continuousOn (N11_3Fin.run_cont c)
  obtain ⟨M, hM⟩ : ∃ M : ℕ, c.trace ⊆ e.near (-(M : ℝ)) := by
    obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover (fun n : ℕ => e.near (-(n : ℝ)))
      (fun n => N10_9Fin.isOpen_near e _)
      (fun p hp => mem_iUnion.2 (half_near e ((hKs c hc).1 hp)))
    refine ⟨t.sup id, fun p hp => ?_⟩
    obtain ⟨n, hn, hpn⟩ := mem_iUnion₂.1 (ht hp)
    exact near_grow e (Finset.le_sup (f := id) hn) hpn
  obtain ⟨δ, hδ, hsub⟩ := hcomp.exists_thickening_subset_open (N10_9Fin.isOpen_near e _) hM
  have hne : c.start ≠ c.finish := fun h =>
    zero_ne_one ((hKs c hc).2 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) h)
  have hev : ∀ᶠ k in atTop, dist (f (u k)) c < δ / 2 ∧ M ≤ u k :=
    (hl.eventually (gt_mem_nhds (half_pos hδ))).and
      (hu.tendsto_atTop.eventually_ge_atTop M)
  obtain ⟨k, hk, hMk⟩ := hev.exists
  refine hfn (u k) ?_
  rintro p ⟨s, hs, rfl⟩
  have hne' : c.start ≠ c.finish := hne
  obtain ⟨φ, -, hφ⟩ := N10_9Fin.transfer (b := f (u k)) (c := c) hne' hk
  refine near_grow e hMk (hsub (Metric.mem_thickening_iff.2
    ⟨c.rep (φ ⟨s, hs⟩), ⟨_, (φ ⟨s, hs⟩).2, N17_2Chart.run_coe c _⟩, ?_⟩))
  rw [show (f (u k)).run s = (f (u k)).rep ⟨s, hs⟩ from N17_2Chart.run_coe _ ⟨s, hs⟩]
  exact (hφ _).trans_lt (half_lt_self hδ)

#print axioms family_level

end IGBlueprint.R11w.Redrawn

