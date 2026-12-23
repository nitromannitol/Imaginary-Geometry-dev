import IGBlueprint.Lib.N42_4FinRdz
import IGBlueprint.Lib.N40_1FinFamily
import IGBlueprint.Lib.N27_3FinReaderB

/-!
# Node 42.4: the tips of programs of constant times are limits of points of the lines

`reach`: in a fibre in which each offered plan is a program with own tests (`Fbr`), a program which first follows a plan and then
has constant times is a limit of programs which follow plans with more changes. So its tip is a limit of points of the lines.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N42_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N40_1Fin (Al al_append tip cs AV ct limit_family sm_of valid_const)

variable {D : PlaneDictionary} {p : Seed} {d : Walls} {l : Lens} {T : StrictPlan → ℕ → OwnTest} {μ : Measure PlaneField}

structure Fbr (D : PlaneDictionary) (p : Seed) (d : Walls) (l : Lens) (T : StrictPlan → ℕ → OwnTest) (μ : Measure PlaneField) :
    Prop where
  prob : IsProbabilityMeasure μ
  flow : flowing p.q
  law : HasLawOn μ (l.field p 0) (gapHeights p.q).law
  val : ∀ u n, (T u n).valid
  rdy : ∀ᵐ h ∂μ, Rdy D p d l T h

theorem three_mem : (3 : ℝ) ∈ rationalAngles := (offers_three (fun _ _ _ _ => none)).1

theorem angle_rat {u : StrictPlan} (hu : u ∈ C3 D) (n : ℕ) : u.angle n ∈ rationalAngles := angle_mem hu.1 n

/-- **Constant times after a plan.** -/
theorem reach (F : Fbr D p d l T μ) (m : List (ℝ × ℝ≥0)) : ∀ u ∈ C3 D, (∀ i ∈ m, i.1 ∈ rationalAngles) →
    (∀ i ∈ m.head?, i.1 = u.angle u.changes.length) → ∀ᵐ h ∂μ,
      Al p.q (gst p.q (l.field p 0 h)) (seg (prg T u) u.changes.length ++ cs m) →
        tip ((gst p.q (l.field p 0 h)).run p.q (seg (prg T u) u.changes.length ++ cs m)) ∈ closure (Rdy.onLines D p l h) := by
  have := F.prob
  induction m with
  | nil =>
    intro u hu _ _
    filter_upwards [F.rdy] with h R hA
    obtain ⟨S, S₀, C⟩ := R.base
    have e : seg (prg T u) u.changes.length ++ cs [] = seg (prg T u) u.changes.length := List.append_nil _
    rw [e] at hA ⊢
    exact subset_closure (R.on_line C hu hA)
  | cons i m ih =>
    intro u hu hm hh
    obtain ⟨θ, q⟩ := i
    obtain rfl : θ = u.angle u.changes.length := hh (θ, q) rfl
    -- the next angle
    obtain ⟨θ', hθ', hθ1⟩ : ∃ θ' ∈ rationalAngles, ∀ i ∈ m.head?, i.1 = θ' := by
      rcases m with _ | ⟨j, m⟩
      · exact ⟨3, three_mem, fun i hi => absurd hi (by simp)⟩
      · exact ⟨j.1, hm j (by simp), fun i hi => by rw [← Option.some.inj hi]⟩
    have hb : (gapHeights p.q).valid := N40_4Fin.heights_valid _
    have hmap : μ.map (l.field p 0) = (gapHeights p.q).law := F.law.2
    have hsm : N40_1Fin.sm p.q (u.angle u.changes.length) m := by
      refine sm_of (A := strictAngles) (α := π / 2) F.flow (fun x hx => ⟨hx.1, by linarith [hx.2]⟩) (angle_rat hu _).1 fun i hi => ?_
      exact (hm i (List.mem_cons_of_mem _ hi)).1
    -- the next changes come at all times
    have hd : ∀ᵐ g ∂(gapHeights p.q).law, g ∈ AV p.q (gapHeights p.q) 0 (seg (prg T u) u.changes.length) →
        (ct p.q (gapHeights p.q) 0 (seg (prg T u) u.changes.length) g).available p.q (u.angle u.changes.length, fun _ _ => (q : ℝ≥0∞)) →
        ∀ v, (q : ℝ≥0∞) < v →
          v ≤ ((ct p.q (gapHeights p.q) 0 (seg (prg T u) u.changes.length) g).strand p.q (u.angle u.changes.length)).life →
          ∃ n, T (nxt D u θ' n) u.changes.length (ct p.q (gapHeights p.q) 0 (seg (prg T u) u.changes.length) g).record
            ((ct p.q (gapHeights p.q) 0 (seg (prg T u) u.changes.length) g).strand p.q (u.angle u.changes.length)) ∈
              Ioo (q : ℝ≥0∞) v := by
      rw [← hmap]
      refine N27_3Fin.ae_map_std' (N24_2Fin.stdAe_std _) F.law.1 (N24_2Fin.stdAe_std _) ?_
      filter_upwards [F.rdy] with h R hA ha v hq hv
      obtain ⟨S, S₀, C⟩ := R.base
      exact R.hit C hu hθ' hA ha.1 hq hv
    have hlim := limit_family (x₀ := 0) (u := seg (prg T u) u.changes.length) (θ := u.angle u.changes.length) (T := fun _ _ => (q : ℝ≥0∞))
      (E := fun n => T (nxt D u θ' n) u.changes.length) F.flow hb (fun i hi => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hi; exact F.val _ _) (valid_const _) (fun n => F.val _ _) hd m hsm
    rw [← hmap] at hlim
    have hih : ∀ᵐ h ∂μ, ∀ n, _ := ae_all_iff.2 fun n => ih (nxt D u θ' n) (nxt_mem hu hθ' n)
      (fun i hi => hm i (List.mem_cons_of_mem _ hi)) fun i hi => by
        rw [hθ1 i hi]
        have : (nxt D u θ' n).changes.length = u.changes.length + 1 := by
          show (u.changes ++ [_]).length = _; rw [List.length_append]; rfl
        rw [this]; exact angle_last.symm
    filter_upwards [F.rdy, ae_of_ae_map F.law.1 hlim, hih] with h R h1 h2 hA
    obtain ⟨S, S₀, C⟩ := R.base
    refine closure_minimal ?_ isClosed_closure (h1 hA)
    rintro z ⟨n, hn, rfl⟩
    obtain ⟨h3, h4⟩ := R.step C hu hθ' (n := n) (m := cs m) hn
    have h5 := h2 n h3
    rw [← h4] at h5
    exact h5

end IGBlueprint.Lib.N42_4Fin
