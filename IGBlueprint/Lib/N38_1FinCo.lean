import IGBlueprint.Lib.N38_1FinDn

/-!
# Node 38.1: the counts and the visits

`countStep`: for a path with distinct ends there are `k` visits separated by moves to a positive distance if and only if
the clock has at least `k` times of visit.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N38_1Fin

open IGBlueprint IGBlueprint.Lib

attribute [-instance] curveTopology

variable {c : Curve} {z : Sph} {k : ℕ}

theorem visits_of_many (h : Many c k z) : (k : ℕ∞) ≤ c.visits z := by
  obtain ⟨δ, hδ, t, h1, h2, h3⟩ := h
  have hlt : ∀ i j, i < j → j < k → t (2 * i) < t (2 * j) := fun i j hij hj => by
    refine lt_of_le_of_ne (h1 (by omega)) fun he => ?_
    have h4 : t (2 * i + 1) = t (2 * i) := le_antisymm ((h1 (by omega)).trans he.ge) (h1 (by omega))
    have h5 := h3 i (by omega)
    rw [h4, h2 i (by omega), CurveBorel.sdist_self] at h5
    linarith
  have hi : Function.Injective fun i : Fin k => ((t (2 * i) : unitInterval) : ℝ) := fun i j he => by
    have he' : t (2 * i) = t (2 * j) := Subtype.ext he
    rcases lt_trichotomy (i : ℕ) j with h | h | h
    · exact absurd he' (hlt _ _ h j.2).ne
    · exact Fin.ext h
    · exact absurd he' (hlt _ _ h i.2).ne'
  have hs : ((Finset.univ.map ⟨_, hi⟩ : Finset ℝ) : Set ℝ) ⊆ c.times z := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hx)
    exact ⟨(t (2 * i)).2, (N17_2Chart.run_coe c _).trans (h2 i i.2)⟩
  have h6 := encard_le_encard hs
  rw [encard_coe_eq_coe_finsetCard, Finset.card_map, Finset.card_univ, Fintype.card_fin] at h6
  exact h6

theorem many_of_visits (h0 : c.start ≠ c.finish) (h : (k : ℕ∞) ≤ c.visits z) : Many c k z := by
  obtain ⟨S, hS, hk⟩ := exists_subset_encard_eq h
  have hf : S.Finite := finite_of_encard_eq_coe hk
  have hcard : hf.toFinset.card = k := by
    rw [hf.encard_eq_coe_toFinset_card] at hk
    exact_mod_cast hk
  let e := hf.toFinset.orderEmbOfFin hcard
  have he : ∀ i, e i ∈ c.times z := fun i => hS (hf.mem_toFinset.1 (Finset.orderEmbOfFin_mem _ hcard i))
  let s : ℕ → unitInterval := fun n => if h : n < k then ⟨e ⟨n, h⟩, (he _).1⟩ else 1
  have hs : ∀ n (h : n < k), s n = ⟨e ⟨n, h⟩, (he _).1⟩ := fun n h => dite_eq_left h
  have hlt : ∀ i, i + 1 < k → s i < s (i + 1) := fun i hi => by
    rw [hs i (by omega), hs (i + 1) hi]
    exact e.strictMono (Fin.mk_lt_mk.2 i.lt_succ_self)
  refine many_of_times h0 (s := s) (monotone_nat_of_le_succ fun n => ?_) hlt fun i hi => ?_
  · by_cases hn : n + 1 < k
    · exact (hlt n hn).le
    · rw [show s (n + 1) = 1 from dite_eq_right hn]
      exact unitInterval.le_one _
  · rw [hs i hi]
    exact (N17_2Chart.run_coe c _).symm.trans (he ⟨i, hi⟩).2

/-- **The counts and the visits.** -/
theorem countStep : CountStep := fun _ h0 _ _ => ⟨visits_of_many, many_of_visits h0⟩

end IGBlueprint.Lib.N38_1Fin
