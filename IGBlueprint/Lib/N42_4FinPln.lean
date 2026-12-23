import IGBlueprint.Lib.N42_4FinFol

/-!
# Node 42.4: changes of a plan

`stg`: the times of the changes increase; the run is not finished exactly if all changes were made. `snc_cases`: one more change.
`first_stage`, `same_start`: before the first change the run is the run without changes.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N42_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.StrictPlan (run)
open IGBlueprint.HeldRay (step change)
open IGBlueprint.Lib.N40_4Fin (SameTo)
open IGBlueprint.Lib.N22_1Fin (SamePast)

variable {p : Seed} {u : StrictPlan} {h : PlaneField} {T : PlaneStop} {θ θ₀ : ℝ} {v : List (PlaneStop × ℝ)} {c : HeldRay}

/-- One more change. -/
def snc (u : StrictPlan) (T : PlaneStop) (θ : ℝ) : StrictPlan := ⟨u.first, u.changes ++ [(T, θ)]⟩

theorem run_snc : run (snc u T θ) p h = step p h (run u p h) (T, θ) := N40_3Fin.run_snoc

theorem snc_valid : (snc u T θ).valid ↔ u.valid ∧ T.valid ∧ θ ∈ strictAngles := N40_3Fin.snoc_valid

theorem plan_ind {P : StrictPlan → Prop} (h0 : ∀ θ, P ⟨θ, []⟩) (h1 : ∀ u T θ, P u → P (snc u T θ)) (u : StrictPlan) : P u := by
  obtain ⟨θ₀, v⟩ := u
  induction v using List.reverseRecOn with
  | nil => exact h0 _
  | append_singleton v j ih => exact h1 ⟨θ₀, v⟩ j.1 j.2 ih

theorem angle_snc {i : ℕ} (hi : i ≤ u.changes.length) : (snc u T θ).angle i = u.angle i := by
  unfold StrictPlan.angle snc
  rw [List.take_append_of_le_length hi]

theorem angle_last : (snc u T θ).angle (u.changes.length + 1) = θ := by
  unfold StrictPlan.angle snc
  rw [List.take_of_length_le (by simp)]
  simp

/-- The three cases of one more change. -/
theorem snc_cases (hT : T.valid) :
    ((run (snc u T θ) p h).done = true ∧ (run (snc u T θ) p h).stages = (run u p h).stages ∧
      (run (snc u T θ) p h).e = (run u p h).e ∧ (run (snc u T θ) p h).marks = (run u p h).marks ∧
      ((run u p h).done = false → T (run u p h).stages (run u p h).e = none)) ∨
    ∃ t, (run u p h).done = false ∧ T (run u p h).stages (run u p h).e = some t ∧
      run (snc u T θ) p h = change (run u p h) p h t θ ∧ ∀ x ∈ (run u p h).stages, x.2 < t := by
  rw [run_snc]
  rcases hd : (run u p h).done with _ | _
  · rcases ht : T (run u p h).stages (run u p h).e with _ | t
    · left
      rw [N40_3Fin.step_none hd ht]
      exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
    · exact Or.inr ⟨t, rfl, rfl, N40_3Fin.step_some hd ht, hT.2.1 _ _ _ ht⟩
  · left
    rw [N40_3Fin.step_done hd]
    exact ⟨hd, rfl, rfl, rfl, fun h => Bool.noConfusion h⟩

/-- The record of a run. -/
structure Stg (u : StrictPlan) (c : HeldRay) : Prop where
  sorted : c.stages.Pairwise fun x y => x.2 < y.2
  live : c.done = false → c.stages.length = u.changes.length ∧ c.angle = u.angle u.changes.length
  dead : c.done = true → c.stages.length < u.changes.length

theorem Stg.len (hs : Stg u c) : c.stages.length ≤ u.changes.length := by
  rcases h : c.done with _ | _
  · exact (hs.live h).1.le
  · exact (hs.dead h).le

theorem Stg.alive (hs : Stg u c) (h : u.changes.length ≤ c.stages.length) : c.done = false := by
  rcases h' : c.done with _ | _
  · rfl
  · exact absurd (hs.dead h') (not_lt.2 h)

theorem stg (u : StrictPlan) : u.valid → Stg u (run u p h) := by
  refine plan_ind (P := fun u => u.valid → Stg u (run u p h)) (fun θ _ => ⟨List.Pairwise.nil, fun _ => ⟨rfl, rfl⟩, fun h => Bool.noConfusion h⟩) ?_ u
  intro u T θ ih hv
  obtain ⟨hu, hT, -⟩ := snc_valid.1 hv
  have H := ih hu
  have hl : (snc u T θ).changes.length = u.changes.length + 1 := by simp [snc]
  rcases snc_cases (p := p) (h := h) (u := u) (θ := θ) hT with ⟨h1, h2, -⟩ | ⟨t, h1, -, h2, h3⟩
  · refine ⟨h2 ▸ H.sorted, fun h => Bool.noConfusion (h1.symm.trans h), fun _ => ?_⟩
    rw [h2, hl]; exact Nat.lt_succ_of_le H.len
  · rw [h2]
    refine ⟨?_, fun _ => ⟨?_, ?_⟩, fun h => Bool.noConfusion h⟩
    · rw [N40_3Fin.change_stages]
      refine List.pairwise_append.2 ⟨H.sorted, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
      rw [List.mem_singleton.1 hy]; exact h3 x hx
    · rw [N40_3Fin.change_stages, List.length_append, (H.live h1).1, hl]; rfl
    · rw [hl, angle_last]; rfl

/-! ### The run up to the first change -/

theorem same_refl (c : HeldRay) (r : ℝ) : SameTo c c r := ⟨⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ => rfl, rfl⟩

/-- The run without a change up to the time `r`. -/
theorem same_start {r : ℝ} (u : StrictPlan) : u.valid → (∀ x ∈ (run u p h).stages, r < x.2) →
    SameTo (HeldRay.start p h u.first) (run u p h) r := by
  refine plan_ind (P := fun u => u.valid → (∀ x ∈ (run u p h).stages, r < x.2) →
    SameTo (HeldRay.start p h u.first) (run u p h) r) (fun θ _ _ => same_refl _ _) ?_ u
  intro u T θ ih hv hr
  obtain ⟨hu, hT, -⟩ := snc_valid.1 hv
  rcases snc_cases (p := p) (h := h) (u := u) (θ := θ) hT with ⟨-, h2, h3, h4, -⟩ | ⟨t, h1, -, h2, h3⟩
  · have H := ih hu (h2 ▸ hr)
    refine ⟨?_, ?_, ?_⟩
    · rw [h3]; exact H.ray
    · rw [h4]; exact H.marks
    · rw [h2]; exact H.stages
  · rw [h2] at hr ⊢
    rw [N40_3Fin.change_stages] at hr
    have H := ih hu fun x hx => hr x (List.mem_append_left _ hx)
    have ht : r < t := hr ((run u p h).angle, t) (by simp)
    refine ⟨⟨fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩, fun s hs => ?_, ?_⟩
    · exact (ite_eq_left (lt_of_le_of_lt hs ht)).trans (H.ray.U hs)
    · exact (ite_eq_left (lt_of_le_of_lt hs ht)).trans (H.ray.X hs)
    · exact (ite_eq_left (lt_of_le_of_lt hs ht)).trans (H.ray.η hs)
    · exact (ite_eq_left (lt_of_le_of_lt hs ht)).trans (H.marks s hs)
    · rw [N40_3Fin.change_stages, List.filter_append, H.stages]
      simp only [List.filter_cons, List.filter_nil, not_le.2 ht, decide_false, Bool.false_eq_true, ite_false, List.append_nil]
      rfl

/-- The first change is made by the first stop. -/
theorem first_stage (T : PlaneStop) (θ : ℝ) (v : List (PlaneStop × ℝ)) : (⟨θ₀, (T, θ) :: v⟩ : StrictPlan).valid →
    (T [] (HeldRay.start p h θ₀).e = none → (run ⟨θ₀, (T, θ) :: v⟩ p h).done = true ∧ (run ⟨θ₀, (T, θ) :: v⟩ p h).stages = []) ∧
      ∀ t, T [] (HeldRay.start p h θ₀).e = some t → ∃ R, (run ⟨θ₀, (T, θ) :: v⟩ p h).stages = (θ₀, t) :: R := by
  induction v using List.reverseRecOn with
  | nil =>
    intro _
    have e : run ⟨θ₀, [(T, θ)]⟩ p h = step p h (HeldRay.start p h θ₀) (T, θ) := rfl
    rw [e]
    refine ⟨fun ht => ?_, fun t ht => ?_⟩
    · rw [N40_3Fin.step_none rfl ht]; exact ⟨rfl, rfl⟩
    · rw [N40_3Fin.step_some rfl ht]; exact ⟨[], rfl⟩
  | append_singleton v j ih =>
    intro hv
    have e : (⟨θ₀, (T, θ) :: (v ++ [j])⟩ : StrictPlan) = snc ⟨θ₀, (T, θ) :: v⟩ j.1 j.2 := rfl
    rw [e] at hv ⊢
    obtain ⟨hu, hT, -⟩ := snc_valid.1 hv
    obtain ⟨h1, h2⟩ := ih hu
    rcases snc_cases (p := p) (h := h) (u := ⟨θ₀, (T, θ) :: v⟩) (θ := j.2) hT with ⟨a1, a2, -⟩ | ⟨t, a1, -, a2, a3⟩
    · rw [a2]
      exact ⟨fun ht => ⟨a1, (h1 ht).2⟩, h2⟩
    · rw [a2, N40_3Fin.change_stages]
      refine ⟨fun ht => absurd ((h1 ht).1.symm.trans a1) (by simp), fun s hs => ?_⟩
      obtain ⟨R, hR⟩ := h2 s hs
      exact ⟨R ++ [((run ⟨θ₀, (T, θ) :: v⟩ p h).angle, t)], by rw [hR]; rfl⟩

/-- No change up to `r`, in terms of the first stop. -/
theorem late_iff (hu : (⟨θ₀, (T, θ) :: v⟩ : StrictPlan).valid) {r : ℝ} :
    (∀ x ∈ (run ⟨θ₀, (T, θ) :: v⟩ p h).stages, r < x.2) ↔ ¬ T.byTime [] (HeldRay.start p h θ₀).e r := by
  obtain ⟨h1, h2⟩ := first_stage (p := p) (h := h) T θ v hu
  constructor
  · rintro hr ⟨s, hs, ht⟩
    obtain ⟨R, hR⟩ := h2 s ht
    exact absurd (hr (θ₀, s) (by rw [hR]; simp)) (not_lt.2 hs)
  · intro hr x hx
    rcases ht : T [] (HeldRay.start p h θ₀).e with _ | t
    · rw [(h1 ht).2] at hx; exact absurd hx (List.not_mem_nil)
    · obtain ⟨R, hR⟩ := h2 t ht
      have h3 : r < t := not_le.1 fun h => hr ⟨t, h, ht⟩
      have h4 := (stg (p := p) (h := h) _ hu).sorted
      rw [hR] at hx h4
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h3
      · exact h3.trans ((List.pairwise_cons.1 h4).1 x hx)

end IGBlueprint.Lib.N42_4Fin
