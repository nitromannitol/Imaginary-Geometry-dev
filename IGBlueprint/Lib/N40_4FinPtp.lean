import IGBlueprint.Lib.N40_4FinPtg

/-!
# Node 40.4: the values at the tip of the tail, for a good field

`Gp.last`: the changes of the held ray are before the times of the tail. `Gp.tipval`: the mean of the residual in the chart of the own
state has the values of the outgoing word at the tip of the tail.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.StrictPlan (run)
open IGBlueprint.Lib.N29_8Fin (Run runPath Cross run_ck run_valid run_inj ck kp kp_ck ck_mono ck_pos exists_side)
open IGBlueprint.Lib.N29_8Geo (timesIn posIn)
open IGBlueprint.Lib.N42_1Fin (Conf Geo)
open IGBlueprint.Lib.N42_4Fin (Crs crs_of ck_mem ck_lt)

variable {p : Seed} {u : StrictPlan} {l : Lens} {d : Walls} {n i m : ℕ} {T : ℕ → OwnTest} {h : PlaneField} {σ : ℕ → ℝ} {b : Eh} {c : SwitchState}
  {G : ℂ → ℂ} {B : ℂ → ℝ} {W W' : ℝ≥0 → ℝ} {Z' : ℝ → ℂ} {q : ℝ}

theorem Gp.stages (hu : u.valid) (H : Gp u p d l T n i b σ c h) :
    (run (cut u (n + i)) p h).stages = (run u p h).stages.take (n + i) := stages_cut u hu _

/-- The held run is alive and has the angle `u.angle (n + i)`. -/
theorem Gp.alive (hu : u.valid) (hv : l.valid) (H : Gp u p d l T n i b σ c h) :
    (run (cut u (n + i)) p h).done = false ∧ (run (cut u (n + i)) p h).angle = u.angle (n + i) := by
  have hbf := H.bf
  subst hbf
  obtain ⟨S, S', R, R', L⟩ := loc_of hu hv H.gd.nic.btw H.gd.nic.crs H.arv.le
  have h1 := L.cts.live
  have hs := N42_4Fin.stg (p := p) (h := h) (cut u (before u p l h + i)) (cut_valid hu _)
  obtain ⟨h2, h3⟩ := hs.live h1
  refine ⟨h1, h3.trans ?_⟩
  unfold StrictPlan.angle cut
  simp only [List.length_take, List.take_take]
  congr 3
  rcases le_total (before u p l h + i) u.changes.length with h | h
  · rw [min_eq_left h, min_self]
  · rw [min_eq_right h, min_eq_left h, List.take_of_length_le le_rfl, List.take_of_length_le h]

/-- The changes of the held ray, from a later piece. -/
theorem Gp.last_succ (hu : u.valid) (hv : l.valid) (H : Gp u p d l T n (m + 1) b σ c h) :
    ∀ x ∈ (run (cut u (n + (m + 1))) p h).stages, x.2 ≤ σ m := by
  intro x hx
  rw [H.stages hu] at hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
  obtain ⟨S, S', C⟩ := crs_of hv H.gd.nic.full.1.hb H.gd.nic.full.2
  obtain ⟨h1, -, -⟩ := mark_at hu H.gd.nic.full.1 C (j := m) H.arv.le
  have hbf := H.bf
  subst hbf
  rw [List.length_take] at hj
  rw [List.getElem_take, ← H.tm m (Nat.lt_succ_self m), chT_eq h1]
  have hjn : j ≤ before u p l h + m := by omega
  rcases Nat.lt_or_eq_of_le hjn with h2 | h2
  · exact (List.pairwise_iff_getElem.1 (N42_4Fin.stg u hu).sorted _ _ _ _ h2).le
  · subst h2; exact le_rfl

/-- The changes of the held ray before the entry. -/
theorem Gp.last_zero (hu : u.valid) (H : Gp u p d l T n 0 b σ c h) {S S' : ℝ} (C : Crs l (line u p h).pos S S') :
    ∀ x ∈ (run (cut u (n + 0)) p h).stages, at' x.2 ≤ S := by
  intro x hx
  rw [H.stages hu] at hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
  have hbf := H.bf
  subst hbf
  rw [List.length_take] at hj
  rw [List.getElem_take]
  by_contra h0
  have hlen := before_len H.gd.nic.full.1.hb C
  have hsrt := List.pairwise_iff_getElem.1 (N42_4Fin.stg (p := p) (h := h) u hu).sorted
  set L := (run u p h).stages with hL
  have h1 : (L.filter fun x => decide (N42_4Fin.ck x.2 ≤ S)).length ≤ j := by
    have h2 : (L.drop j).filter (fun x => decide (N42_4Fin.ck x.2 ≤ S)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro y hy h3
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.1 hy
      rw [List.getElem_drop] at h3
      have h4 : at' (L[j + r]'(by rw [List.length_drop] at hr; omega)).2 ≤ S := of_decide_eq_true h3
      refine h0 (le_trans ?_ h4)
      rcases Nat.eq_zero_or_pos r with h5 | h5
      · subst h5; exact le_rfl
      · exact (ck_lt.2 (hsrt j (j + r) _ _ (by omega))).le
    calc (L.filter fun x => decide (N42_4Fin.ck x.2 ≤ S)).length
        = ((L.take j ++ L.drop j).filter fun x => decide (N42_4Fin.ck x.2 ≤ S)).length := by rw [List.take_append_drop]
      _ ≤ j := by
          rw [List.filter_append, h2, List.append_nil]
          exact (List.length_filter_le _ _).trans (by rw [List.length_take]; exact min_le_left _ _)
  omega

end IGBlueprint.Lib.N40_4Fin
