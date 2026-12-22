import IGBlueprint.Lib.N27_1_TipAt
import IGBlueprint.Lib.N22_1AbsoluteRead
import IGBlueprint.Lib.N22_1ExitRead

/-! # Piece 5b of node 27.1: a Borel reader of the clock and the log path -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open TipCut
open N22_1 InteractingSLE.GFF
open RefLaw RefScale RefSucc
open InteractingSLE.Chart (pullField)
open N25_2
open N29_1

namespace Items

section
namespace WallReadout

-- 5b
theorem clockReader (U : Window) : ∃ R, correct U R := by
  let T : Ray → ℕ → ℝ := fun v m => (N20_0.planeContinuous (v m)).exitTime (exhauster U m)
  have hT : Measurable T := measurable_pi_iff.2 fun m =>
    (N22_1.measurable_exitTime_version _).comp (measurable_pi_apply m)
  let d : ℕ → ℤ → ℝ := fun k j => (j : ℝ) / 2 ^ k
  choose M hM hMr using fun p : ℕ × ℤ => tipAt (d p.1 p.2)
  let N : ℝ → Ray → ℕ := fun q v => sInf {n | q ≤ T v n}
  have hN (q : ℝ) : Measurable (N q) := by
    refine measurable_to_countable' fun n => ?_
    have hle (m : ℕ) : MeasurableSet {v : Ray | q ≤ T v m} :=
      measurableSet_le measurable_const ((measurable_pi_apply m).comp hT)
    have he : N q ⁻¹' {n} = ({v | q ≤ T v n} ∩ ⋂ m, ⋂ (_ : m < n), {v | q ≤ T v m}ᶜ) ∪
        (if n = 0 then ⋂ m, {v | q ≤ T v m}ᶜ else ∅) := by
      ext v
      simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_iInter,
        mem_compl_iff, mem_setOf_eq]
      by_cases hne : {m | q ≤ T v m}.Nonempty
      · have hmem := Nat.sInf_mem hne
        constructor
        · intro h
          subst h
          exact Or.inl ⟨hmem, fun m hm => Nat.notMem_of_lt_sInf hm⟩
        · rintro (⟨h1, h2⟩ | h)
          · refine le_antisymm (Nat.sInf_le h1) (le_of_not_gt fun hlt => h2 _ hlt hmem)
          · split_ifs at h with h0
            · obtain ⟨m, hm⟩ := hne
              exact ((mem_iInter.1 h m) hm).elim
            · exact h.elim
      · have h0 : N q v = 0 := by
          change sInf {m | q ≤ T v m} = 0
          rw [not_nonempty_iff_eq_empty.1 hne, Nat.sInf_empty]
        have hno (m : ℕ) : ¬ q ≤ T v m := fun h => hne ⟨m, h⟩
        constructor
        · intro h
          have hn0 : n = 0 := h.symm.trans h0
          right
          rw [if_pos hn0]
          exact mem_iInter.2 hno
        · rintro (⟨h1, -⟩ | h)
          · exact (hno _ h1).elim
          · split_ifs at h with hn0
            · rw [h0, hn0]
            · exact h.elim
    rw [he]
    refine ((hle n).inter (MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => (hle m).compl)).union ?_
    split_ifs
    · exact MeasurableSet.iInter fun m => (hle m).compl
    · exact MeasurableSet.empty
  have hray (q : ℝ) : Measurable fun v : Ray => (N20_0.planeContinuous (v (N q v))).absolute q := by
    have h1 : Measurable fun p : ℕ × Ray => (N20_0.planeContinuous (p.2 p.1)).absolute q :=
      measurable_from_prod_countable_right fun n =>
        N22_1.measurable_absolute_cont
          (N20_0.measurable_planeContinuous.comp (measurable_pi_apply n))
          (fun _ => N20_0.planeContinuous_cont _) measurable_const
    exact h1.comp ((hN q).prodMk measurable_id)
  let G : ℕ → ℤ → Ray → ℂ := fun k j v =>
    M (k,j) ((N20_0.planeContinuous (v (N (d k j) v))).absolute (d k j))
  have hG (k : ℕ) : Measurable fun p : ℤ × Ray => G k p.1 p.2 :=
    measurable_from_prod_countable_right fun j => (hM (k,j)).comp (hray (d k j))
  let Z : Ray × ℝ → ℂ := fun p => limUnder atTop fun k : ℕ => G k ⌊p.2 * 2 ^ k⌋ p.1
  have hZ : Measurable Z := by
    refine (StronglyMeasurable.limUnder fun k => ?_).measurable
    refine Measurable.stronglyMeasurable ?_
    exact (hG k).comp ((Int.measurable_floor.comp (measurable_snd.mul_const _)).prodMk measurable_fst)
  refine ⟨⟨T, Z⟩, hT, hZ, fun v hv => ?_⟩
  obtain ⟨hreg, hcont, -, htip⟩ := hv
  have hpc (m : ℕ) : N20_0.planeContinuous (v m) = v m := by
    simp [N20_0.planeContinuous, (hcont m).1]
  have hTv : T v = Ray.endTime U v := by
    funext m
    change (N20_0.planeContinuous (v m)).exitTime (exhauster U m) = (v m).exitTime (exhauster U m)
    rw [hpc]
  refine ⟨hTv, fun t ht => ?_⟩
  obtain ⟨hJo, -, hJd, hfc, -, -, hexp⟩ := hreg
  let q : ℕ → ℝ := fun k => d k ⌊t * 2 ^ k⌋
  have hq1 (k : ℕ) : q k ≤ t := by
    change (⌊t * 2 ^ k⌋ : ℝ) / 2 ^ k ≤ t
    rw [div_le_iff₀ (by positivity)]
    exact Int.floor_le _
  have hq2 (k : ℕ) : t - (1/2 : ℝ) ^ k ≤ q k := by
    change t - (1/2 : ℝ) ^ k ≤ (⌊t * 2 ^ k⌋ : ℝ) / 2 ^ k
    rw [le_div_iff₀ (by positivity), sub_mul, one_div, inv_pow, inv_mul_cancel₀ (by positivity)]
    exact (Int.sub_one_lt_floor _).le
  have hqlim : Tendsto q atTop (𝓝 t) := by
    have h0 : Tendsto (fun k : ℕ => t - (1/2 : ℝ) ^ k) atTop (𝓝 t) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ)) (by norm_num)
        (by norm_num)).const_sub t
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h0 tendsto_const_nhds hq2 hq1
  have hlive (k : ℕ) : Ray.live U v (q k) := hJd t ht (hq1 k)
  have hread (k : ℕ) : G k ⌊t * 2 ^ k⌋ v = Ray.logPath U v (q k) := by
    have hNv : N (q k) v = sInf {n | q k ≤ Ray.endTime U v n} := by
      change sInf {n | q k ≤ T v n} = _
      rw [hTv]
    have hb : (N20_0.planeContinuous (v (N (q k) v))).absolute (q k) = Ray.atClock U v (q k) := by
      rw [hpc, hNv]
      rfl
    change M (k,⌊t * 2 ^ k⌋) ((N20_0.planeContinuous (v (N (q k) v))).absolute (q k)) = _
    rw [hb]
    let n := sInf {n | q k ≤ Ray.endTime U v n}
    have hη : Continuous (Ray.atClock U v (q k)).η :=
      (hcont n).1.1.2.comp (continuous_const.min continuous_id)
    have h0 : Tendsto (Ray.atClock U v (q k)).η atBot (𝓝 0) := by
      refine (hcont n).2.congr' ?_
      filter_upwards [eventually_le_atBot (q k)] with s hs
      change (v n).η s = (v n).η (min (q k) s)
      rw [min_eq_right hs]
    have hne : (Ray.atClock U v (q k)).η (q k) ≠ 0 := by
      rw [← hexp (q k) (hlive k)]
      exact Complex.exp_ne_zero _
    exact hMr (k,⌊t * 2 ^ k⌋) _ hη h0 (htip _ (hlive k)) hne
  have hlim : Tendsto (fun k : ℕ => G k ⌊t * 2 ^ k⌋ v) atTop (𝓝 (Ray.logPath U v t)) := by
    simp_rw [hread]
    exact (hfc.continuousAt (hJo.mem_nhds ht)).tendsto.comp hqlim
  exact hlim.limUnder_eq

end WallReadout
end
end Items
end IGBlueprint.Lib.N27_1.Q025
