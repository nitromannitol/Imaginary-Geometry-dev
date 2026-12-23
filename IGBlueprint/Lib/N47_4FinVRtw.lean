import IGBlueprint.Lib.N47_4FinVTwn

/-!
# Node 47.4: the run of a longer program after its first letter

`run_twin`: if all tests of a hit program which starts anew at the end of a letter are met at interior tips, the run of the program with this letter
in front goes on in the same way.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N47_3Fin
open IGBlueprint.Lib.N59_1Fin (LaunchE)

variable {k : ℝ} {b : Steps} {F : SphereMap} {D : HitBook} {l : WordLog} {g : HField} {θ : ℝ} {i : HitName} {T : List (ℝ × HitName)} {q : Option ℝ}

/-- The turn of one letter with its test, behind a log. -/
def fst₁ (θ : ℝ) (i : HitName) (D : HitBook) (F : SphereMap) (l : WordLog) : BoundaryTurn := shiftT l (hitTurn F (pt '' D.tests i) (θ - π))

theorem planOf_cons : after (planOf ⟨(θ, i) :: T, q⟩ D F) l = fst₁ θ i D F l :: after (planOf ⟨T, q⟩ D F) l := by
  unfold planOf after HitProgram.letters
  rw [List.map_cons, List.cons_append, List.mapIdx_cons]
  rfl

theorem planOf_one : after (planOf ⟨[(θ, i)], none⟩ D F) l = [fst₁ θ i D F l] := planOf_cons

/-- The plan of the program with one more letter in front. -/
abbrev PC (θ : ℝ) (i : HitName) (l' : List (angs × ℕ)) (ψ : angs) (D : HitBook) (F : SphereMap) (l : WordLog) : BoundaryPlan :=
  fst₁ θ i D F l :: PL l' ψ D F l

theorem inside_stp {x : Outward} : x.insideTip ↔ x.state.past.finish ∈ half ∧ Stp x := Iff.rfl

theorem walk_not_stp {x : Outward} {j : BoundaryTurn} : ¬ Stp (x.goAlong k j) := by
  rintro ⟨e, h1, -, h2, -⟩
  have h4 : (x.goAlong k j).log.getLast? = some _ := List.getLast?_concat
  rw [h4, Option.some_inj] at h1
  subst h1
  exact Bool.noConfusion h2

/-- **The new run and the old run.** -/
theorem run_twin (hk : 0 < k) {l' : List (angs × ℕ)} {ψ : angs} {N : ℕ} {e : Outward} (he : Outward.atStage k b (PC θ i l' ψ D F l) g N = e)
    (hl : e.state.done = false) (hi : e.index = 1) (hy : Path k b (PC θ i l' ψ D F l) g)
    (hx : Path k (e.stepMean k) (PL l' ψ D F (l ++ e.log)) e.state.h)
    (hEy : ∀ n, LaunchE k (Can k) (PC θ i l' ψ D F l) (Outward.atStage k b (PC θ i l' ψ D F l) g n))
    (hEx : ∀ n, LaunchE k (Can k) (PL l' ψ D F (l ++ e.log)) (Outward.atStage k (e.stepMean k) (PL l' ψ D F (l ++ e.log)) e.state.h n))
    (hf : ∀ j < l'.length, (Outward.atStage k (e.stepMean k) (PL l' ψ D F (l ++ e.log)) e.state.h (j + 1)).insideTip) {j : ℕ} (hj : j ≤ l'.length) :
    Tw k e.state.chart e.log (Outward.atStage k (e.stepMean k) (PL l' ψ D F (l ++ e.log)) e.state.h j) (Outward.atStage k b (PC θ i l' ψ D F l) g (N + j)) ∧
      (Outward.atStage k (e.stepMean k) (PL l' ψ D F (l ++ e.log)) e.state.h j).index = j ∧
        ∀ m < j, (Outward.atStage k b (PC θ i l' ψ D F l) g (N + m + 1)).insideTip := by
  have hst := hy.st N
  rw [he] at hst
  have hfit := (hst.live hl).1
  induction j with
  | zero =>
    refine ⟨?_, rfl, fun m hm => absurd hm (Nat.not_lt_zero _)⟩
    rw [Nat.add_zero, he]
    exact Tw.start hk hl hfit.ord hi hfit.geo.tip.symm
  | succ j ih =>
    obtain ⟨h1, h2, h3⟩ := ih (Nat.le_of_succ_le hj)
    have hj' : j < l'.length := Nat.lt_of_succ_le hj
    have h4 := hf j hj'
    have sx := hx.st j
    have sy := hy.st (N + j)
    have lx := hx.launch j
    have ly := hy.launch (N + j)
    have cx := hEx j
    have cy := hEy (N + j)
    have sx' := hx.st (j + 1)
    have sy' := hy.st (N + j + 1)
    rw [← Nat.add_assoc]
    rw [atStage_succ] at h4 sx' sy' ⊢
    rw [atStage_succ (n := N + j)]
    set x := Outward.atStage k (e.stepMean k) (PL l' ψ D F (l ++ e.log)) e.state.h j with hxd
    set y := Outward.atStage k b (PC θ i l' ψ D F l) g (N + j) with hyd
    have ex : ¬ x.ended (PL l' ψ D F (l ++ e.log)) := by
      rintro (h5 | h5)
      · rw [h1.dx] at h5; exact Bool.noConfusion h5
      · rw [pl_length, h2] at h5; omega
    have ey : ¬ y.ended (PC θ i l' ψ D F l) := by
      rintro (h5 | h5)
      · rw [h1.dy] at h5; exact Bool.noConfusion h5
      · rw [List.length_cons, pl_length, h1.idx, h2] at h5; omega
    have gx : (PL l' ψ D F (l ++ e.log))[x.index]? = some (shiftT (l ++ e.log) (hitTurn F (pt '' D.tests (nm l'[j].2)) l'[j].1)) := by rw [h2]; exact pl_get hj'
    have gy : (PC θ i l' ψ D F l)[y.index]? = some (shiftT l (hitTurn F (pt '' D.tests (nm l'[j].2)) l'[j].1)) := by
      rw [h1.idx, h2, Nat.add_comm 1 j, List.getElem?_cons_succ]; exact pl_get hj'
    have hr : x.state.runs k (l'[j].1 : ℝ) := by
      by_contra hr
      rw [step_walk ex gx hr] at h4
      exact walk_not_stp h4.2
    have hr' : y.state.runs k (l'[j].1 : ℝ) := (h1.runs _).1 hr
    rw [step_flow ex gx hr] at h4 sx' ⊢
    rw [step_flow ey gy hr'] at sy' ⊢
    have key := h1.flow hk (i := shiftT (l ++ e.log) (hitTurn F (pt '' D.tests (nm l'[j].2)) l'[j].1))
      (j := shiftT l (hitTurn F (pt '' D.tests (nm l'[j].2)) l'[j].1)) rfl sx sy (lx _ gx hr) (ly _ gy hr') (cx _ gx hr) (cy _ gy hr')
      (fun a a' ha => by
        show robT _ (logG F ((l ++ e.log) ++ x.log)) a.η = robT _ (logG F (l ++ y.log)) a'.η
        have h5 : logG F ((l ++ e.log) ++ x.log) = logG F (l ++ y.log) := by
          funext z; unfold logG
          rw [mv_append, mv_append, mv_append, h1.lg]
        rw [h5, ha]) h4.2
    obtain ⟨k1, k2, k3⟩ := key
    refine ⟨k1, by rw [k3, h2], fun m hm => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with h5 | rfl
    · exact h3 m h5
    · rw [atStage_succ, ← hyd, step_flow ey gy hr']
      refine ⟨?_, k2⟩
      have t1 := ((sy'.live k1.dy).1.geo).tip
      have t2 := ((sx'.live k1.dx).1.geo).tip
      rw [← t1, k1.ch, Function.comp_apply, t2]
      exact (hfit.geo.up h4.1).1

end IGBlueprint.Lib.N47_4Fin
