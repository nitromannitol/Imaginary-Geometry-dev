import IGBlueprint.Lib.N51_3FinPrg
import IGBlueprint.Lib.N68_4FinTra

/-!
# Node 68.4: the clock of the branch of a seed

`Br A z C c a`: `c i` is the branch to the seed `i`, cut at `a i` by its cell. Before the block of `i` the region of the seed off the path is its region off a proper beginning
of the branch (`region`); the path is at each point `c i σ` at an increasing time `θ σ`, and `θ σ` tends to the beginning of the block (`clock`). `br_of`: this follows from
the insertion of the blocks into the tour of the boundary (51.3).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N68_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N51_3Fin (Flt mt bt)
open IGBlueprint.Lib.N36_2Fin (Past Sv)

/-- The branch of each seed and the path before its block. -/
structure Br (A : Curve) (z : SeedList) (C : ℕ → Region) (c : ℕ → Curve) (a : ℕ → ℝ) : Prop where
  aI : ∀ i, a i ∈ Ioc (0 : ℝ) 1
  zero : ∀ i, (c i).run 0 = pt 0
  cut : ∀ i, N51_1Fin.Tre.Cut (c i) ((c i).part 0 (a i)) (z i)
  region : ∀ i, ∀ r ∈ Ico 0 (A.firstIn (C i)), pt (z i) ∉ Past A r ∧ ∃ σ ∈ Ico 0 (a i), Past (c i) σ ⊆ Past A r ∧
    Sv (Past A r) (pt (z i)) = Sv (Past (c i) σ) (pt (z i))
  clock : ∀ i, ∃ θ : ℝ → ℝ, StrictMonoOn θ (Icc 0 (a i)) ∧ (∀ σ ∈ Icc 0 (a i), θ σ ∈ unitInterval ∧ A.run (θ σ) = (c i).run σ) ∧ θ (a i) = A.firstIn (C i) ∧
    ∀ ε > 0, ∃ σ ∈ Ico 0 (a i), A.firstIn (C i) - ε < θ σ

variable {A Z : Curve} {z : SeedList} {C : ℕ → Region} {b c : ℕ → Curve} {a : ℕ → ℝ} {t : ℕ → ℝ} {T : ℝ → ℝ} {S : Set Sph} {B : Sph → Curve} {e : BoundaryList} {v : Curve → ℝ}

/-- **The clock of the branches**, from the insertion of the blocks. -/
theorem br_of (h : Flt Z t C b A T) (hS : ∀ i, N51_3Fin.Sit S B e Z v (c i) (a i) (z i)) (ht : ∀ i, t i = mt S B v (c i) (a i))
    (hC : ∀ i, C i = ((c i).part 0 (a i)).atPoint (z i)) (hd : ∀ i j, pt (z i) ∈ C j → t i = t j) : Br A z C c a := by
  have hTm := h.clock.2.1
  have before : ∀ i r, r ∈ Ico 0 (A.firstIn (C i)) → r ∈ unitInterval ∧ T r < t i := fun i r hr => by
    obtain ⟨h1, h2, h3⟩ := h.rng i
    have hrI : r ∈ unitInterval := ⟨hr.1, by linarith [hr.2]⟩
    refine ⟨hrI, lt_of_le_of_ne ((hTm hrI ⟨h1, h2.trans h3⟩ hr.2.le).trans_eq (h.at_first i)) fun e' => ?_⟩
    exact absurd (((h.block i).2.2 r hrI).1 e').1 hr.2.not_ge
  refine ⟨fun i => ⟨(hS i).pos, (hS i).mem.2⟩, fun i => (hS i).zero, fun i => (hS i).cut, fun i r hr => ?_, fun i => ?_⟩
  · obtain ⟨hrI, hlt⟩ := before i r hr
    obtain ⟨h1, h2⟩ := h.before hS ht hC hd hrI hlt
    have h0 := (h.maps hrI).1
    exact ⟨h1, _, ⟨((hS i).bt_mem _).1, (hS i).bt_lt h0 (ht i ▸ hlt)⟩,
      ((hS i).past_sub ((hS i).bt_mem _)).trans ((N36_2Fin.past_mono Z ((hS i).mt_bt h0)).trans (h.sup hrI)), h2⟩
  · -- the first time at which the tour is at the given position
    have ex : ∀ x ∈ unitInterval, ∃ r ∈ unitInterval, T r = x ∧ (∀ u ∈ unitInterval, T u = x → r ≤ u) ∧ A.run r = Z.run x := fun x hx => by
      have hK : IsClosed (unitInterval ∩ T ⁻¹' {x}) := h.clock.1.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
      have hne : (unitInterval ∩ T ⁻¹' {x}).Nonempty := by
        obtain ⟨r, hr, e'⟩ := h.clock.2.2.superset hx; exact ⟨r, hr, e'⟩
      have hb : BddBelow (unitInterval ∩ T ⁻¹' {x}) := ⟨0, fun _ hu => hu.1.1⟩
      obtain ⟨m1, m2⟩ := hK.csInf_mem hne hb
      have m2' : T (sInf (unitInterval ∩ T ⁻¹' {x})) = x := m2
      refine ⟨_, m1, m2', fun u hu hu' => csInf_le hb ⟨hu, hu'⟩, ?_⟩
      rw [h.run _ m1, m2']
      rintro ⟨s, hs, u, hu, h1, h2, h3⟩
      have h4 : T s = x := le_antisymm ((hTm hs m1 h1.le).trans_eq m2') (h3 ▸ m2'.symm.trans_le (hTm m1 hu h2.le))
      exact absurd (csInf_le hb ⟨hs, h4⟩) h1.not_ge
    choose! ρ r1 r2 r3 r4 using ex
    have mI : ∀ σ ∈ Icc 0 (a i), mt S B v (c i) σ ∈ unitInterval := fun σ hσ => ((hS i).mt_run hσ).1
    have aa : a i ∈ Icc 0 (a i) := ⟨(hS i).pos.le, le_rfl⟩
    obtain ⟨h1, h2, h3⟩ := h.rng i
    have ea : ρ (mt S B v (c i) (a i)) = A.firstIn (C i) := by
      refine le_antisymm (r3 _ (mI _ aa) _ ⟨h1, h2.trans h3⟩ ((h.at_first i).trans (ht i))) ?_
      exact (((h.block i).2.2 _ (r1 _ (mI _ aa))).1 ((r2 _ (mI _ aa)).trans (ht i).symm)).1
    refine ⟨fun σ => ρ (mt S B v (c i) σ), fun x hx y hy hxy => ?_, fun σ hσ => ⟨r1 _ (mI σ hσ), (r4 _ (mI σ hσ)).trans ((hS i).mt_run hσ).2⟩, ea, fun ε hε => ?_⟩
    · by_contra hn
      have h4 := hTm (r1 _ (mI y hy)) (r1 _ (mI x hx)) (not_lt.1 hn)
      rw [r2 _ (mI y hy), r2 _ (mI x hx)] at h4
      exact absurd ((hS i).mt_strict hx hy hxy) h4.not_gt
    · by_cases hs : A.firstIn (C i) - ε < 0
      · exact ⟨0, ⟨le_rfl, (hS i).pos⟩, hs.trans_le (r1 _ (mI 0 ⟨le_rfl, (hS i).pos.le⟩)).1⟩
      · obtain ⟨hrI, hlt⟩ := before i (A.firstIn (C i) - ε) ⟨not_lt.1 hs, by linarith⟩
        have h0 := (h.maps hrI).1
        obtain ⟨σ, s1, s2⟩ := exists_between ((hS i).bt_lt h0 (ht i ▸ hlt))
        have hσ : σ ∈ Icc 0 (a i) := ⟨((hS i).bt_mem _).1.trans s1.le, s2.le⟩
        refine ⟨σ, ⟨hσ.1, s2⟩, ?_⟩
        by_contra hn
        have h4 := hTm (r1 _ (mI σ hσ)) hrI (not_lt.1 hn)
        rw [r2 _ (mI σ hσ)] at h4
        exact absurd (N51_3Fin.Sit.lt_mt hσ s1) h4.not_gt

end IGBlueprint.Lib.N68_4Fin
