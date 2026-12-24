import IGBlueprint.Lib.N69_1FinRdy
import IGBlueprint.Lib.N47_3FinRet
import IGBlueprint.Lib.N47_3FinCon
import IGBlueprint.Lib.N47_4FinTls

/-!
# Node 69.1: a program in a gap runs to the pole

`Prg K D F q G`: the plan of the program `q` is good for the outward field `G`; this holds almost surely for all programs of the pool (`ae_prg`).
`Prg.go`: every step is active and the strand never ends. `Prg.at_run`: the program is a stage of its plan, and it ends at the pole.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_4Fin IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N47_3Fin (planOf planOf_length planOf_get mem_planOf hitTurn hitTurn_valid after mv)
open IGBlueprint.Lib.N42_3Fin (hK_dual)

variable {K : ℝ} {b : Steps} {v : BoundaryPlan} {D : HitBook} {F : SphereMap} {q : HitProgram} {G : HField}

theorem countable_pool : Pool.Countable := by
  have h1 : {p : HitProgram | p.rational}.Countable := by
    let f : ℚ × HitName → ℝ × HitName := fun q => ((q.1 : ℝ), q.2)
    let F : List (ℚ × HitName) × Option ℚ → HitProgram := fun q => ⟨q.1.map f, q.2.map (Rat.cast : ℚ → ℝ)⟩
    refine (countable_range F).mono fun p hp => ?_
    have h2 : p.tests ∈ range (List.map f) := by
      rw [Set.range_list_map]
      intro x hx
      obtain ⟨q, hq⟩ := (hp.2 x.1 (List.mem_append_left _ (List.mem_map_of_mem hx))).2
      exact ⟨(q, x.2), Prod.ext hq rfl⟩
    obtain ⟨l, hl⟩ := h2
    rcases ho : p.last with _ | x
    · exact ⟨(l, none), by simp only [F, hl, Option.map_none]; rw [← ho]⟩
    · obtain ⟨q, hq⟩ := (hp.2 x (List.mem_append_right _ (by simp [ho]))).2
      exact ⟨(l, some q), by simp only [F, hl, Option.map_some]; rw [show ((q : ℚ) : ℝ) = x from hq, ← ho]⟩
  exact h1.mono fun p hp => hp.1

theorem two_permits (hK : 4 < K) (hb : Two K b) (hv : ∀ i ∈ v, |i.θ| < π / 2) : b.permits (dual K) v := by
  intro i hi s x hx _
  have hk := hK_dual hK
  set k := dual K
  have hl : 0 < lam k := lam_pos hk.1
  have hc : 0 < chi k := N27_5Fin.chi_pos hk
  have e2 : π * chi k = (2 - k / 2) * lam k := N16_1Fin.pi_chi hk.1
  have e4 : lp k = lam k * k / 4 := N7_4Fin.lp_eq hk.1
  obtain ⟨a1, a2⟩ := abs_lt.1 (hv i hi)
  have ha : avoid k < 0 := by unfold avoid; linarith [hk.2]
  show avoid k - 2 < -1 + s.sign * (b.value x + i.θ * chi k) / lam k
  rw [hb x (ray_ne hx)]
  cases s
  · have hy' : x < 0 := N29_7Fin.mem_ray.2.1 hx
    rw [ite_eq_left hy']
    show avoid k - 2 < -1 + (-1 : ℝ) * (lp k + i.θ * chi k) / lam k
    have h11 : i.θ * chi k < π / 2 * chi k := mul_lt_mul_of_pos_right a2 hc
    have h12 : (lp k + i.θ * chi k) / lam k < 1 := by rw [div_lt_one hl]; nlinarith
    rw [neg_one_mul, neg_div]; linarith
  · have hy' : 0 < x := N29_7Fin.mem_ray.1.1 hx
    rw [ite_eq_right (not_lt.2 hy'.le)]
    show avoid k - 2 < -1 + (1 : ℝ) * (-lp k + i.θ * chi k) / lam k
    have h11 : -(π / 2) * chi k < i.θ * chi k := mul_lt_mul_of_pos_right a1 hc
    have h12 : -1 < (-lp k + i.θ * chi k) / lam k := by rw [lt_div_iff₀ hl]; nlinarith
    rw [one_mul]; linarith

theorem rat_abs {θ : ℝ} (h : θ ∈ rationalAngles) : |θ - π| < π / 2 := by
  have h1 : θ ∈ Ioo (π / 2) (3 * π / 2) := h.1
  rw [abs_lt]; constructor <;> linarith [h1.1, h1.2]

theorem plan_abs (hq : q ∈ Pool) : ∀ i ∈ planOf q D F, |i.θ| < π / 2 := fun i hi => by
  obtain ⟨j, hj, rfl⟩ := mem_planOf hi
  refine rat_abs (hq.1.2 _ ?_)
  rw [List.getElem?_eq_getElem hj]; exact List.getElem_mem hj

theorem pool_valid (hF : ContinuousOn F half) (hq : q ∈ Pool) : (planOf q D F).valid := by
  refine N47_2Fin.plan_valid (fun h => hq.1.1 ?_) (fun i hi => ?_) fun i hi => (plan_abs hq i hi).le
  · rw [← List.length_eq_zero_iff, ← planOf_length (D := D) (F := F), h]; rfl
  · obtain ⟨j, -, rfl⟩ := mem_planOf hi
    exact hitTurn_valid hF _ _

/-- What is used about one program in one field. -/
structure Prg (K : ℝ) (v : BoundaryPlan) (G : HField) : Prop where
  ang : ∀ i ∈ v, |i.θ| < π / 2
  path : Path (dual K) (tb K) v G

theorem tb_law (hK : 4 < K) : (tb K).law = (wallB K).law :=
  N47_2Fin.law_congr (N47_2Fin.tipSteps_valid _ _) (N42_3Fin.outer_valid) (finite_singleton 0) fun y hy => by
    rw [tb_two hK y hy, wallB_two hK y hy]

theorem ae_plan (hK : 4 < K) (hv : v.valid) (ha : ∀ i ∈ v, |i.θ| < π / 2) : ∀ᵐ G ∂(wallB K).law, Prg K v G := by
  rw [← tb_law hK]
  exact (ae_path (hK_dual hK) (N47_2Fin.tipSteps_valid _ _) hv (two_permits hK (tb_two hK) ha)).mono fun G h => ⟨ha, h⟩

theorem ae_prg (hK : 4 < K) (hF : ContinuousOn F half) : ∀ᵐ G ∂(wallB K).law, ∀ q ∈ Pool, Prg K (planOf q D F) G :=
  (ae_ball_iff countable_pool).2 fun _ hq => ae_plan hK (pool_valid hF hq) (plan_abs hq)

theorem ang_pi (h : ∀ i ∈ v, |i.θ| < π / 2) : ∀ i ∈ v, ∀ j ∈ v, |i.θ - j.θ| ≤ π := fun i hi j hj => by
  have a1 := abs_lt.1 (h i hi)
  have a2 := abs_lt.1 (h j hj)
  rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

/-- The stage `n` of a plan. -/
abbrev sg (K : ℝ) (v : BoundaryPlan) (G : HField) (n : ℕ) : Outward := Outward.atStage (dual K) (tb K) v G n

/-- **Every step is active, and the strand never ends.** -/
theorem Prg.go (hK : 4 < K) (hP : Prg K v G) {n : ℕ} (he : ¬ (sg K v G n).ended v) : ∃ i ∈ v, v[(sg K v G n).index]? = some i ∧
    (sg K v G n).state.done = false ∧ (sg K v G n).state.runs (dual K) i.θ ∧
      N42_1Fin.Good (dual K) ((sg K v G n).state.turn (dual K) i.θ) ((sg K v G n).state.strand (dual K) i.θ) ∧
        ((sg K v G n).state.strand (dual K) i.θ).life = ⊤ ∧ sg K v G (n + 1) = (sg K v G n).flow (dual K) i := by
  obtain ⟨hd, i, hi, hidx⟩ := exists_turn he
  have hf := ((hP.path.st n).live hd).1
  have hr : (sg K v G n).state.runs (dual K) i.θ := ⟨hd, by rw [turn_eq]; exact ready_fit hK (tb_two hK) hf hi (hP.ang i hi)⟩
  have hg := hP.path.launch n i hidx hr
  exact ⟨i, hi, hidx, hd, hr, hg, life_top hK (tb_two hK) (ang_pi hP.ang) hf hi (hP.ang i hi) hg, by rw [sg, atStage_succ, step_flow he hidx hr]⟩

theorem ini_h (K : ℝ) (G : HField) : (ini K G).state.h = G := N42_1Fin.pullAdd_zero G

theorem isClosed_aim (q : HitProgram) (D : HitBook) (i : ℕ) : IsClosed (q.aim D i) := by
  unfold HitProgram.aim
  split
  exacts [isClosed_empty, N47_4Fin.isClosed_test D _]

/-- The program is its plan. -/
theorem at_plan (hF : Chart F) (hP : Prg K (planOf q D F) G) (n : ℕ) : q.atStep D F (dual K) (ini K G) n = sg K (planOf q D F) G n := by
  have e : after (planOf q D F) [] = planOf q D F := (List.map_congr_left fun i _ => rfl).trans (List.map_id _)
  have h := N47_3Fin.atStep_eq (k := dual K) (b := tb K) (p := q) (D := D) (F := F) (F₀ := F) (f₀ := id) (l := []) (h := G)
    (isClosed_aim q D) hF.cont continuousOn_id (mapsTo_id _) (fun z => rfl) (fun _ => rfl) (by rw [e]; exact hP.path) n
  rw [e] at h
  unfold HitProgram.atStep
  rw [ini_h]; exact h

theorem ended_iff {x : Outward} : q.ended x ↔ x.ended (planOf q D F) := by
  unfold HitProgram.ended Outward.ended; rw [planOf_length]

theorem first_end (hK : 4 < K) (hP : Prg K v G) : ∃ n, (sg K v G n).ended v ∧ ∀ m < n, ¬ (sg K v G m).ended v := by
  have h : ∃ n, (sg K v G n).ended v := ⟨_, ended_bound (hK_dual hK) (ang_pi hP.ang) hP.path⟩
  exact ⟨Nat.find h, Nat.find_spec h, fun m hm => Nat.find_min h hm⟩

theorem inf_first {S : Set ℕ} {n : ℕ} (h : n ∈ S) (h' : ∀ m < n, m ∉ S) : sInf S = n :=
  le_antisymm (Nat.sInf_le h) (le_csInf ⟨n, h⟩ fun m hm => not_lt.1 fun h1 => h' m h1 hm)

/-- **The result of a program.** -/
theorem run_at (hK : 4 < K) (hF : Chart F) {h : HField} (hP : Prg K (planOf q D F) (centeredOut (dual K) h)) :
    ∃ N, runG D K F q h = sg K (planOf q D F) (centeredOut (dual K) h) N ∧ (sg K (planOf q D F) (centeredOut (dual K) h) N).ended (planOf q D F) ∧
      ∀ m < N, ¬ (sg K (planOf q D F) (centeredOut (dual K) h) m).ended (planOf q D F) := by
  generalize hG : centeredOut (dual K) h = G at hP ⊢
  have hr : runG D K F q h = q.atStep D F (dual K) (ini K G) (sInf {n | q.ended (q.atStep D F (dual K) (ini K G) n)}) := by rw [← hG]; rfl
  obtain ⟨N, h1, h2⟩ := first_end hK hP
  have hS : sInf {n | q.ended (q.atStep D F (dual K) (ini K G) n)} = N := by
    refine inf_first ?_ fun m hm h3 => h2 m hm ?_
    · show q.ended _
      rw [at_plan hF hP N]; exact ended_iff.2 h1
    · have h4 : q.ended (q.atStep D F (dual K) (ini K G) m) := h3
      rw [at_plan hF hP m] at h4; exact ended_iff.1 h4
  exact ⟨N, by rw [hr, hS, at_plan hF hP], h1, h2⟩

theorem ended_done (hq : q ∈ Pool) {n : ℕ} (he : (sg K (planOf q D F) G n).ended (planOf q D F)) : (sg K (planOf q D F) G n).state.done = true := by
  have e : after (planOf q D F) [] = planOf q D F := (List.map_congr_left fun i _ => rfl).trans (List.map_id _)
  have hc := N47_3Fin.planOf_complete (D := D) (F := F) hq.2 []
  rw [e] at hc
  exact he.elim id fun h => complete_done hc _ h

/-- **A program ends at the pole.** -/
theorem prg_facts (hK : 4 < K) (hF : Chart F) (hq : q ∈ Pool) {h : HField} (hP : Prg K (planOf q D F) (centeredOut (dual K) h)) :
    (runG D K F q h).state.done = true ∧ (wayG D K F q h).Simple ∧ (wayG D K F q h).start = pt 0 ∧ (wayG D K F q h).finish = pole ∧
      (wayG D K F q h).trace ⊆ closure half := by
  obtain ⟨N, h1, h2, -⟩ := run_at hK hF hP
  have h3 := hP.path.st N
  have h4 := ended_done hq h2
  unfold wayG
  rw [h1]
  refine ⟨h4, h3.tame.simple ⟨pt 0, ?_, pole, ?_, (OnePoint.infty_ne_coe _).symm⟩, h3.tame.start, h3.dead h4, h3.tame.sub⟩
  · rw [← h3.tame.start]; exact N7_3Fin.start_mem _
  · rw [← h3.dead h4]; exact N7_3Fin.finish_mem _

end IGBlueprint.Lib.N69_1Fin
