import IGBlueprint.Lib.N5_1Full
import IGBlueprint.Lib.N7_2FinMeas
import IGBlueprint.Lib.N6_4FinMiss

/-!
# Node 7.2: almost sure avoidance of a protected shore

If every partial sum on the shore `s` is at least `avoid k`, almost every curve of the word misses
the open shore: the marks by node 4.4, the intervals between marks by node 5.1.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N7_2Fin

open IGBlueprint IGBlueprint.Lib

variable {k : ℝ}

theorem avoid_gt {k : ℝ} (hk : 0 < k) : -2 < avoid k := by unfold avoid; linarith

theorem Shp.mem_sites (S : Shp) (σ : Vals S) (s : Side) (i : Fin (S.n s)) :
    S.x s i ∈ (S.word σ).sites s := by
  refine ⟨jmp (σ s) i, ?_⟩
  rw [S.atSide]
  exact List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨i, rfl⟩)

theorem Shp.zero_sites (S : Shp) (σ : Vals S) (s : Side) : (0 : ℝ) ∈ (S.word σ).sites s := by
  refine ⟨σ s 0, ?_⟩
  rw [S.atSide]
  exact List.mem_cons_self

/-- **Almost sure avoidance of a shore with high partial sums.** -/
theorem ae_avoid (S : Shp) {σ : Vals S} (hko : ordinary k) (hu : (S.word σ).legal) {s : Side}
    (hv : ∀ j, avoid k ≤ σ s j) :
    ∀ᵐ c ∂chordal k (S.word σ), Disjoint c.trace s.physicalRay := by
  have hcum : ∀ r, 0 ≤ r → avoid k ≤ (S.word σ).cum s r := fun r hr => by
    obtain ⟨j, hj⟩ := S.cum_val σ s hr; rw [hj]; exact hv j
  have h1 : ∀ᵐ c ∂chordal k (S.word σ), ∀ i, realPt (S.x s i) ∉ c.trace := by
    rw [ae_all_iff]
    intro i
    refine N6_4Fin.ae_ne_site hko hu (S.mem_sites σ s i) (S.mem s i) ⟨0, S.zero_sites σ s, ?_⟩ ?_
    · rw [abs_zero]; exact abs_pos.2 (ray_ne (S.mem s i))
    · refine lt_of_lt_of_le ?_ (hcum _ (abs_nonneg _))
      unfold crit avoid; linarith
  have h2 : ∀ᵐ c ∂chordal k (S.word σ), ∀ p q : ℚ, Ioo (p : ℝ) q ⊆ s.ray →
      (∀ i, S.x s i ∉ Ioo (p : ℝ) q) → Disjoint c.realTrace (Ioo (p : ℝ) q) := by
    rw [ae_all_iff]; intro p
    rw [ae_all_iff]; intro q
    by_cases hs : Ioo (p : ℝ) q ⊆ s.ray
    · by_cases hm : ∀ i, S.x s i ∉ Ioo (p : ℝ) q
      · rcases (Ioo (p : ℝ) q).eq_empty_or_nonempty with he | ⟨t, ht⟩
        · exact ae_of_all _ fun c _ _ => by rw [he]; exact disjoint_empty _
        · have hJ : OpenReading (S.word σ) s (Ioo (p : ℝ) q) ((S.word σ).cum s |t|) := by
            refine ⟨isOpen_Ioo, isConnected_Ioo (ht.1.trans ht.2), hs, fun x hx => ?_⟩
            rw [S.cum_eq σ s (abs_nonneg _), S.cum_eq σ s (abs_nonneg _)]
            congr 1
            refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
            rw [abs_ray (S.mem s i), abs_ray (hs hx), abs_ray (hs ht)]
            have hmi := hm i
            simp only [mem_Ioo, not_and_or, not_lt] at hmi
            cases s <;> simp only [Side.sign] <;> rcases hmi with h | h <;> constructor <;>
              intro h' <;> linarith [hx.1, hx.2, ht.1, ht.2]
          filter_upwards [IGBlueprint.Lib.N5_1Full.n5_1_full k (S.word σ) s _ _ hko (N5_2.ready_of_legal hu) hJ
            (hcum _ (abs_nonneg _))] with c hc _ _ using hc
      · exact ae_of_all _ fun c _ h => absurd h hm
    · exact ae_of_all _ fun c h => absurd h hs
  filter_upwards [h1, h2] with c hc1 hc2
  refine Set.disjoint_right.2 ?_
  rintro _ ⟨t, ht, rfl⟩ hmem
  by_cases hx : ∃ i, S.x s i = t
  · obtain ⟨i, rfl⟩ := hx; exact hc1 i hmem
  · push Not at hx
    have ho : IsOpen (s.ray ∩ ⋂ i, {S.x s i}ᶜ) :=
      (ray_open s).inter (isOpen_iInter_of_finite fun i => isOpen_compl_singleton)
    obtain ⟨p', q', hpq, hsub⟩ := (mem_nhds_iff_exists_Ioo_subset).1
      (ho.mem_nhds ⟨ht, mem_iInter.2 fun i => (hx i).symm⟩)
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn hpq.1
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hpq.2
    have hsub' : Ioo (p : ℝ) q ⊆ s.ray ∩ ⋂ i, {S.x s i}ᶜ := (Ioo_subset_Ioo hp1.le hq2.le).trans hsub
    refine Set.disjoint_left.1 (hc2 p q (fun x hx => (hsub' hx).1) fun i hi =>
      mem_iInter.1 (hsub' hi).2 i rfl) (show t ∈ c.realTrace from hmem) ⟨hp2, hq1⟩

end IGBlueprint.Lib.N7_2Fin
