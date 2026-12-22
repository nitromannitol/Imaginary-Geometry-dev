import IGBlueprint.Lib.N40_3FinPerStp
import IGBlueprint.Lib.N35_2FinMarkov

/-!
# Node 40.3: the first collision after a given time

`zst j n q`: the first time after the plane time `q` (and at most `n` later) at which the gap of the source is `0` or
`2 * π`, counted from the state. `zst_stp`: it is a measurable stop after every good state.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Cor IGBlueprint.Lib.N40_2Rep IGBlueprint.Lib.N35_2Fin
open IGBlueprint.Lib.N21_2Fin (radC radC_of_mem radC_mem measurable_radC measurable_radC_W measurable_radC_V)

variable {p : Seed} {S : List (ℝ × ℤ)} {j : ℕ} {θ K : ℝ}

/-- It vanishes when the gap of the plane ray is `0` or `2 * π`. -/
def gz (j : ℕ) (d : Radial) : Angle := fun t => (d.W t - d.V j t) * (2 * π - (d.W t - d.V j t))

theorem gz_cont {d : Radial} (h : d ∈ N21_3.Cset) : Continuous (gz j d) :=
  (h.1.sub (h.2 j)).mul (continuous_const.sub (h.1.sub (h.2 j)))

theorem obs_gz : Obs (gz j) := by
  intro u t hu
  have hW : Measurable fun z : PastR => z.1 u := (measurable_pi_apply u).comp measurable_fst
  have hV : Measurable fun z : PastR => z.2.1 j u :=
    (measurable_pi_apply u).comp ((measurable_pi_apply j).comp measurable_snd.fst)
  refine ⟨fun z => (z.1 u - z.2.1 j u) * (2 * π - (z.1 u - z.2.1 j u)),
    (hW.sub hV).mul (measurable_const.sub (hW.sub hV)), fun r => ?_⟩
  simp only [gz, Radial.past, min_eq_right hu]

/-- The time from the state to the plane time `q`. -/
def st (q : ℝ) (y : St) : ℝ≥0 := (q - y.2.2.1).toNNReal

theorem measurable_st (q : ℝ) : Measurable (st q) := (measurable_const.sub measurable_snd.snd.fst).real_toNNReal

/-- The first collision after the plane time `q`. -/
def zst (j n : ℕ) (q : ℝ) (y : St) (d : Radial) : ℝ≥0 := visitStop (gz j) 0 (st q y) (st q y + n) d

theorem zst_stp (hp : p.sector K) (hs : N40_2Rep.Stage p S j θ) (n : ℕ) (q : ℝ) : Stp p S j (zst j n q) := by
  refine ⟨?_, fun y e hy => ?_⟩
  · have ms : Measurable fun x : St × Radial => st q x.1 := (measurable_st q).comp measurable_fst
    refine measurable_of_Iic fun t => ?_
    have h1 : (fun x : St × Radial => zst j n q x.1 (radC x.2)) ⁻¹' Iic t = {x | st q x.1 + n ≤ t} ∪
        ({x | st q x.1 ≤ t} ∩ ⋂ m : ℕ, ⋃ r : ℚ, {x | |gz j (radC x.2) (smp (st q x.1) t r) - 0| ≤ 1 / ((m : ℝ) + 1)}) := by
      ext x
      have hc := gz_cont (j := j) (radC_mem x.2)
      simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_iInter, mem_iUnion, mem_ofPred_eq]
      by_cases h2 : st q x.1 + n ≤ t
      · exact iff_of_true ((visitStop_le (f := gz j)).trans h2) (Or.inl h2)
      have h3 := not_le.1 h2
      unfold zst
      rw [visitStop_le_iff hc h3]
      by_cases h4 : st q x.1 ≤ t
      · rw [← mem_visitEv hc h4]
        exact ⟨fun h => Or.inr ⟨h4, h⟩, fun h => (h.resolve_left h2).2⟩
      · refine iff_of_false (fun ⟨u, hu, _⟩ => h4 (hu.1.trans hu.2)) fun h => h4 (h.resolve_left h2).1
    rw [h1]
    refine (measurableSet_le (ms.add_const _) measurable_const).union ((measurableSet_le ms measurable_const).inter
      (MeasurableSet.iInter fun m => MeasurableSet.iUnion fun r => measurableSet_le ?_ measurable_const))
    have m1 : Measurable fun x : St × Radial => smp (st q x.1) t r := by unfold smp; fun_prop
    have m2 : Measurable fun x : St × Radial => (radC x.2).W (smp (st q x.1) t r) := measurable_atRW measurable_snd m1
    have m3 : Measurable fun x : St × Radial => (radC x.2).V j (smp (st q x.1) t r) := measurable_atRV measurable_snd m1 j
    unfold gz
    exact (((m2.sub m3).mul (measurable_const.sub (m2.sub m3))).sub_const 0).abs
  · exact recordStop_visitStop obs_gz ((hs.ae_from hp hy.shp hy.ord).mono fun d hd => gz_cont hd.reg.cont) 0 le_self_add

/-- **The stop is the given first collision.** -/
theorem zst_eq {d : Radial} (hd : d ∈ N21_3.Cset) {n : ℕ} {q : ℝ} {y : St} {v : ℝ≥0} (h1 : st q y ≤ v)
    (h2 : v ≤ st q y + n) (h3 : gz j d v = 0) (h4 : ∀ u, st q y ≤ u → u < v → gz j d u ≠ 0) : zst j n q y d = v := by
  have hc := gz_cont (j := j) hd
  refine le_antisymm (csInf_le (OrderBot.bddBelow _) (mem_insert_of_mem _ ⟨⟨h1, h2⟩, h3⟩)) ?_
  refine le_csInf ⟨_, mem_insert _ _⟩ fun u hu => ?_
  rcases mem_insert_iff.1 hu with rfl | ⟨h5, h6⟩
  · exact h2
  · by_contra h7
    exact h4 u h5.1 (not_le.1 h7) h6

end IGBlueprint.Lib.N40_3Fin
