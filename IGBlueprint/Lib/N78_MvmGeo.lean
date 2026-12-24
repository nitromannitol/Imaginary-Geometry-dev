import IGBlueprint.Lib.N78_MvmJoi
import IGBlueprint.Lib.N78_MvkFin

/-!
# Node 78.1, `MergeTieStep`: the line stopped soon after the merge point

`exists_merge`: `X` stopped at `D` ends at a point of the seed line `L ⊆ D`, and `L` goes on inside `X`. Then `X` stopped at a set of the countable family
`N78_Mvk.fam` merges with `L` in the sense of `Merge`, and adds only points of `L`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N78_Mvm

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Mva IGBlueprint.Lib.N78_Mvk

attribute [local instance] CurveBorel.sph_secondCountable

local notation "I" => unitInterval

variable {X L : Curve} {D : Set Sph} {t : ℝ}

theorem exists_merge (hX : X.Simple) (hp : X.run 1 ∉ half) (h0 : X.run 0 ∉ half) (hXc : X.trace ⊆ closure half) (hL : L.trace ⊆ closure half)
    (hin : ∀ v ∈ I, L.run v ≠ L.finish → L.run v ∈ half) (hfi : L.finish ∉ half) (hD : L.trace ⊆ D) (ht : t ∈ Ioo (0 : ℝ) 1)
    (he : L.run t = (X.through D).finish) (hne : L.run t ≠ L.finish) (hsub : L.run '' Icc t 1 ⊆ X.trace)
    (honce : ∀ v ∈ I, L.run v = L.run t → v = t) (hinj : InjOn L.run (Icc t 1)) :
    ∃ i, ∃ u, Merge (X.through (fam i)) L u t ∧ (X.through (fam i)).part 0 u = X.through D ∧
      (X.through (fam i)).finiteTrace ⊆ (X.through D).finiteTrace ∪ L.finiteTrace := by
  have htI : t ∈ I := ⟨ht.1.le, ht.2.le⟩
  have h1I : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  set T0 := X.firstTime D with hT0d
  have hT0 : T0 ∈ I := N15_3G1Cut.firstTime_mem X D
  have hp0 : X.run T0 = L.run t := by
    rw [he, show (X.through D).finish = (X.through D).run 1 from rfl, run_through X D h1I, mul_one]
  have hh : X.run T0 ∈ half := hp0 ▸ hin t htI hne
  have T0p : 0 < T0 := hT0.1.lt_of_ne fun h => h0 (h ▸ hh)
  have T01 : T0 < 1 := hT0.2.lt_of_ne fun h => hp (h ▸ hh)
  have hoff : ∀ v ∈ I, X.run v ∈ L.trace → T0 ≤ v := fun v hv h => time_le hv (hD h)
  obtain ⟨G, hG, hGv⟩ := inv_cont hX
  have hGr : ∀ r ∈ Icc t 1, G (L.run r) ∈ I ∧ X.run (G (L.run r)) = L.run r := fun r hr => by
    obtain ⟨v, hv, e⟩ := hsub ⟨r, hr, rfl⟩
    rw [← e, hGv v hv]; exact ⟨hv, rfl⟩
  have hrI : Icc t 1 ⊆ I := Icc_subset_Icc_left ht.1.le
  have hge : ∀ r ∈ Icc t 1, T0 ≤ G (L.run r) := fun r hr => hoff _ (hGr r hr).1 (by rw [(hGr r hr).2]; exact ⟨r, hrI hr, rfl⟩)
  have hρc : ContinuousOn (fun r => G (L.run r)) (Icc t 1) :=
    hG.comp ((N1_2.continuousOn_run L).mono hrI) fun r hr => hsub ⟨r, hr, rfl⟩
  have hρt : G (L.run t) = T0 := by rw [← hp0, hGv _ hT0]
  have t1 : (1 : ℝ) ∈ Icc t 1 := ⟨ht.2.le, le_rfl⟩
  have ht' : t ∈ Icc t 1 := ⟨le_rfl, ht.2.le⟩
  set s1 := G (L.run 1) with hs1
  have hs1' : T0 < s1 := (hge 1 t1).lt_of_ne fun h => hne (by
    rw [← hp0, h, (hGr 1 t1).2]; rfl)
  -- a time up to which the line stays inside
  obtain ⟨T2, hT2, hins⟩ : ∃ T2 > T0, ∀ v ∈ Icc T0 T2, X.run v ∈ half := by
    have h1 : ∀ᶠ v in 𝓝[I] T0, X.run v ∈ half := ((N1_2.continuousOn_run X) T0 hT0).eventually (half_open.mem_nhds hh)
    obtain ⟨ε, hε, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
    refine ⟨min (T0 + ε / 2) 1, lt_min (by linarith) T01, fun v hv => h2 ⟨?_, hT0.1.trans hv.1, hv.2.trans (min_le_right _ _)⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have := hv.2.trans (min_le_left _ _)
    constructor <;> linarith [hv.1]
  set σ := min s1 T2 with hσd
  have hσ0 : T0 < σ := lt_min hs1' hT2
  have hσI : σ ∈ I := ⟨hT0.1.trans hσ0.le, (min_le_left _ _).trans (hGr 1 t1).1.2⟩
  obtain ⟨B, hB1, hB2⟩ := small_off hX hσI hσ0
  have hTσ : X.firstTime (fam (B, false)) ≤ σ := time_le hσI (show X.run σ ∈ fam (B, false) from subset_closure hB1)
  refine ⟨(B, false), ?_⟩
  set T1 := X.firstTime (fam (B, false)) with hT1d
  have hT1 : T1 ∈ I := N15_3G1Cut.firstTime_mem X _
  have hT01 : T0 < T1 := by
    by_contra h
    obtain ⟨h3, h4 | h4⟩ := N5_4Fin.firstTime_hit (fam_closed (B, false)) X
    · exact hB2 _ ⟨h3.1, not_lt.1 h⟩ h4
    · exact h (T01.trans_eq h4.symm)
  have T1p : 0 < T1 := T0p.trans hT01
  have hY : ∀ {v : ℝ}, v ∈ I → (X.through (fam (B, false))).run v = X.run (T1 * v) := fun hv => run_through X _ hv
  have hu : T0 / T1 ∈ Ioo (0 : ℝ) 1 := ⟨div_pos T0p T1p, (div_lt_one T1p).2 hT01⟩
  have huT : T1 * (T0 / T1) = T0 := mul_div_cancel₀ _ T1p.ne'
  have huI : T0 / T1 ∈ I := ⟨hu.1.le, hu.2.le⟩
  have hsc : ∀ v ∈ Icc (T0 / T1) 1, v ∈ I ∧ T1 * v ∈ Icc T0 T1 := fun v hv =>
    ⟨⟨hu.1.le.trans hv.1, hv.2⟩, by have := mul_le_mul_of_nonneg_left hv.1 T1p.le; rwa [huT] at this, mul_le_of_le_one_right T1p.le hv.2⟩
  have hafter : ∀ v ∈ Icc T0 T1, X.run v ∈ L.run '' Icc t 1 := fun v hv => by
    obtain ⟨r, hr, e⟩ := intermediate_value_Icc ht.2.le hρc (show v ∈ Icc (G (L.run t)) (G (L.run 1)) from
      ⟨hρt.trans_le hv.1, hv.2.trans (hTσ.trans (min_le_left _ _))⟩)
    exact ⟨r, hr, by rw [← e]; exact (hGr r hr).2.symm⟩
  have hYsub : (X.through (fam (B, false))).trace ⊆ X.trace := N78_Mct.trace_through _ _
  refine ⟨T0 / T1, ⟨through_simple hX T1p, ?_, hYsub.trans hXc, hu, ?_, ht, ?_, ?_, ?_, ?_, hL, hin, hfi, honce, hinj⟩, ?_, ?_⟩
  · rw [hY ⟨le_rfl, zero_le_one⟩, mul_zero]; exact h0
  · intro v hv
    obtain ⟨a, b⟩ := hsc v hv
    rw [hY a]
    exact hins _ ⟨b.1, b.2.trans (hTσ.trans (min_le_right _ _))⟩
  · rw [hY huI, huT, hp0]
  · intro v hv h
    have hvI : v ∈ I := ⟨hv.1, hv.2.le.trans hu.2.le⟩
    rw [hY hvI] at h
    have h2 := mul_lt_mul_of_pos_left hv.2 T1p
    rw [huT] at h2
    exact absurd (hoff _ (unitInterval.mul_mem hT1 hvI) h) (not_le.2 h2)
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨a, b⟩ := hsc v hv
    rw [hY a]; exact hafter _ b
  · have h1 : ∀ᶠ r in 𝓝[Icc t 1] t, G (L.run r) < T1 := (hρc t ht').eventually (gt_mem_nhds (hρt.trans_lt hT01))
    obtain ⟨ε, hε, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
    refine ⟨min (t + ε / 2) 1, ⟨lt_min (by linarith) ht.2, min_le_right _ _⟩, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    have hr1 : r ∈ Icc t 1 := ⟨hr.1, hr.2.trans (min_le_right _ _)⟩
    have h3 : G (L.run r) < T1 := h2 ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have := hr.2.trans (min_le_left _ _)
      constructor <;> linarith [hr.1], hr1⟩
    have h4 : G (L.run r) / T1 ∈ Icc (T0 / T1) 1 := ⟨div_le_div_of_nonneg_right (hge r hr1) T1p.le, (div_le_one T1p).2 h3.le⟩
    exact ⟨_, h4, by rw [hY (hsc _ h4).1, mul_div_cancel₀ _ T1p.ne']; exact (hGr r hr1).2⟩
  · show (X.part 0 T1).part 0 (T0 / T1) = X.part 0 T0
    rw [N1_1.part_part X hT1 huI, huT]
  · rintro x ⟨v, hv, e⟩
    rw [hY hv] at e
    rcases le_total (T1 * v) T0 with h | h
    · refine .inl ⟨T1 * v / T0, ⟨div_nonneg (mul_nonneg T1p.le hv.1) T0p.le, (div_le_one T0p).2 h⟩, ?_⟩
      rw [run_through X D ⟨div_nonneg (mul_nonneg T1p.le hv.1) T0p.le, (div_le_one T0p).2 h⟩, mul_div_cancel₀ _ T0p.ne', e]
    · obtain ⟨r, hr, e'⟩ := hafter _ ⟨h, mul_le_of_le_one_right T1p.le hv.2⟩
      exact .inr ⟨r, hrI hr, e'.trans e⟩

end IGBlueprint.Lib.N78_Mvm
