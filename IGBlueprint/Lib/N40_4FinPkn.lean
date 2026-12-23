import IGBlueprint.Lib.N40_4FinPrg

/-!
# Node 40.4: the entry history is known from the past of the ray after the entry

`cut_pre`: a run agrees with the run of its first `N` changes before the next change. `gap_known`: if the entry comes before the time
`q`, and at most `N` changes come before the entry, then the ray of the first `N` changes up to `q` determines the entry history.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.StrictPlan (run)
open IGBlueprint.HeldRay (change)
open IGBlueprint.Lib.N22_1Fin (Good)
open IGBlueprint.Lib.N42_4Fin (snc snc_valid snc_cases plan_ind stg Crs before_some)

variable {p : Seed} {u : StrictPlan} {h h' : PlaneField} {P : PlaneStop} {θ : ℝ} {q : ℝ} {K : ℝ} {d d' : Walls} {l : Lens}

theorem snc_stages (hP : P.valid) : (run (snc u P θ) p h).stages = (run u p h).stages ∨
    ∃ x, (run (snc u P θ) p h).stages = (run u p h).stages ++ [x] ∧ (run u p h).done = false := by
  rcases snc_cases (p := p) (h := h) (u := u) (θ := θ) hP with ⟨-, b2, -⟩ | ⟨t, b1, b2, b3, b4⟩
  · exact Or.inl b2
  · exact Or.inr ⟨_, by rw [b3]; rfl, b1⟩

/-- The changes of the run of the first part of a plan. -/
theorem stages_cut (u : StrictPlan) : u.valid → ∀ j, (run (cut u j) p h).stages = (run u p h).stages.take j := by
  refine plan_ind (P := fun u => u.valid → ∀ j, (run (cut u j) p h).stages = (run u p h).stages.take j) ?_ ?_ u
  · intro θ _ j
    have : cut ⟨θ, []⟩ j = ⟨θ, []⟩ := by unfold cut; simp
    rw [this]; exact List.take_nil.symm
  · intro u P θ ih hv j
    obtain ⟨hu, hP, -⟩ := snc_valid.1 hv
    rcases le_or_gt j u.changes.length with hj | hj
    · rw [cut_snc_le hj, ih hu]
      rcases snc_stages (p := p) (h := h) (u := u) (θ := θ) hP with h1 | ⟨x, h1, h2⟩
      · rw [h1]
      · rw [h1, List.take_append_of_le_length (by rw [((stg (p := p) (h := h) u hu).live h2).1]; exact hj)]
    · rw [cut_full _ (by rw [snc_len]; exact hj), List.take_of_length_le]
      exact (stg (p := p) (h := h) _ hv).len.trans (by rw [snc_len]; exact hj)

/-- **A run before its change `N`.** -/
theorem cut_pre (u : StrictPlan) : u.valid → ∀ N t, (∀ x, (run u p h).stages[N]? = some x → t < x.2) →
    Agr (run u p h).e (run (cut u N) p h).e t := by
  refine plan_ind (P := fun u => u.valid → ∀ N t, (∀ x, (run u p h).stages[N]? = some x → t < x.2) →
    Agr (run u p h).e (run (cut u N) p h).e t) ?_ ?_ u
  · intro θ _ N t _
    have : cut ⟨θ, []⟩ N = ⟨θ, []⟩ := by unfold cut; simp
    rw [this]; exact fun _ _ => ⟨rfl, rfl, rfl⟩
  · intro u P θ ih hv N t hN
    obtain ⟨hu, hP, -⟩ := snc_valid.1 hv
    rcases le_or_gt N u.changes.length with hj | hj
    swap
    · rw [cut_full _ (by rw [snc_len]; exact hj)]; exact fun _ _ => ⟨rfl, rfl, rfl⟩
    rw [cut_snc_le hj]
    rcases snc_low (p := p) (h := h) (u := u) (θ := θ) hP t with ⟨t₁, ht, a1, a2, a3, a4⟩ | ⟨a1, -, -⟩
    · exfalso
      have hl := ((stg (p := p) (h := h) u hu).live a1).1
      have e : (run (snc u P θ) p h).stages = (run u p h).stages ++ [((run u p h).angle, t₁)] := by rw [a3]; rfl
      rw [e] at hN
      rcases hj.lt_or_eq with h1 | h1
      · have h2 : N < (run u p h).stages.length := by rw [hl]; exact h1
        have h3 := hN _ (by rw [List.getElem?_append_left h2, List.getElem?_eq_getElem h2])
        exact absurd (h3.trans (a4 _ (List.getElem_mem h2))) (not_lt.2 ht)
      · have h3 := hN ((run u p h).angle, t₁) (by rw [h1, ← hl]; exact List.getElem?_concat_length)
        exact absurd h3 (not_lt.2 ht)
    · refine a1.trans (ih hu N t fun x hx => hN x ?_)
      rcases snc_stages (p := p) (h := h) (u := u) (θ := θ) hP with h1 | ⟨y, h1, -⟩
      · rw [h1]; exact hx
      · rw [h1, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hx).1]; exact hx

/-- The change `N` of the second run comes not before the time `s`. -/
theorem next_after (hu : u.valid) (hG : ∀ n, (run (cut u n) p h).e ∈ Good) (hG' : ∀ n, (run (cut u n) p h').e ∈ Good) {N : ℕ}
    (hA : Agr (run (cut u N) p h).e (run (cut u N) p h').e q) {s : ℝ} (hs : s ≤ q)
    (hN : ∀ x, (run u p h).stages[N]? = some x → s < x.2) : ∀ x, (run u p h').stages[N]? = some x → s < x.2 := by
  intro x hx
  by_contra hc
  have hc := not_lt.1 hc
  obtain ⟨hl, hx'⟩ := List.getElem?_eq_some_iff.1 hx
  have hlu : N < u.changes.length := hl.trans_le (stg (p := p) (h := h') u hu).len
  obtain ⟨T, θ⟩ : PlaneStop × ℝ := u.changes[N]
  obtain ⟨⟨T, θ⟩, hT⟩ : ∃ y, u.changes[N]? = some y := ⟨_, List.getElem?_eq_getElem hlu⟩
  have hc1 := cut_succ hT
  have hv : (snc (cut u N) T θ).valid := hc1 ▸ cut_valid hu (N + 1)
  have hP := (snc_valid.1 hv).2.1
  have s1 : (run (snc (cut u N) T θ) p h').stages = (run u p h').stages.take (N + 1) := by rw [← hc1]; exact stages_cut u hu _
  have s0 := stages_cut (p := p) (h := h') u hu N
  have hlen : (run (snc (cut u N) T θ) p h').stages.length = N + 1 := by rw [s1, List.length_take]; omega
  have hlen0 : (run (cut u N) p h').stages.length = N := by rw [s0, List.length_take]; omega
  rcases snc_cases (p := p) (h := h') (u := cut u N) (θ := θ) hP with ⟨-, b2, -⟩ | ⟨t, b1, b2, b3, b4⟩
  · rw [b2, hlen0] at hlen; omega
  have ht : t = x.2 := by
    have e1 : (run (snc (cut u N) T θ) p h').stages[N]? = some ((run (cut u N) p h').angle, t) := by
      rw [b3]
      show ((run (cut u N) p h').stages ++ [((run (cut u N) p h').angle, t)])[N]? = _
      conv_lhs => rw [← hlen0]
      rw [hlen0]
      exact (congrArg (fun k => ((run (cut u N) p h').stages ++ [((run (cut u N) p h').angle, t)])[k]?) hlen0.symm).trans List.getElem?_concat_length
    rw [s1, List.getElem?_take, ite_eq_left (Nat.lt_succ_self N), hx] at e1
    exact (congrArg Prod.snd (Option.some.inj e1)).symm
  have g : ∀ {g : PlaneField}, (∀ n, (run (cut u n) p g).e ∈ Good) → ∀ n, (run (cut (snc (cut u N) T θ) n) p g).e ∈ Good := fun hg n => by
    rw [← hc1, cut_cut]; exact hg _
  have g0 : ∀ {g : PlaneField}, (∀ n, (run (cut u n) p g).e ∈ Good) → ∀ n, (run (cut (cut u N) n) p g).e ∈ Good := fun hg n => by
    rw [cut_cut]; exact hg _
  have hts : t ≤ q := by rw [ht]; exact hc.trans hs
  -- the run of the first `N` changes of the first field is alive
  have hpast : ∀ r ≤ q, (run (cut u N) p h').e.past r = (run (cut u N) p h).e.past r := fun r hr => (hA.past hr).symm
  have hpre := pre_det (cut u N) (cut_valid hu N) (g0 hG') (g0 hG) q hpast t hts
  have h3 : (run (cut u N) p h').stages.filter (fun i => decide (i.2 ≤ t)) = (run (cut u N) p h').stages :=
    List.filter_eq_self.2 fun x hx => decide_eq_true (b4 x hx).le
  rw [h3] at hpre
  have hl1 : (cut u N).changes.length = N := by unfold cut; rw [List.length_take]; omega
  have hle := (stg (p := p) (h := h) (cut u N) (cut_valid hu N)).len
  have h4 : ((run (cut u N) p h).stages.filter fun i => decide (i.2 ≤ t)) = (run (cut u N) p h).stages :=
    List.filter_sublist.eq_of_length_le (by rw [← hpre, hlen0]; exact hle.trans hl1.le)
  rw [h4] at hpre
  have hd := (stg (p := p) (h := h) (cut u N) (cut_valid hu N)).alive (by rw [← hpre, hlen0, hl1])
  have h5 := next_det (cut_valid hu N) hP (g0 hG') (g0 hG) b1 hd b2 fun r hr => hpast r (hr.trans hts)
  have h6 : run (snc (cut u N) T θ) p h = change (run (cut u N) p h) p h t θ := by
    rw [N42_4Fin.run_snc]; exact N40_3Fin.step_some hd h5
  have h7 : (run (snc (cut u N) T θ) p h).stages[N]? = some ((run (cut u N) p h).angle, t) := by
    rw [h6]
    have hl2 : (run (cut u N) p h).stages.length = N := by rw [← hpre, hlen0]
    exact (congrArg (fun k => ((run (cut u N) p h).stages ++ [((run (cut u N) p h).angle, t)])[k]?) hl2.symm).trans List.getElem?_concat_length
  have h8 : (run (snc (cut u N) T θ) p h).stages[N]? = (run u p h).stages[N]? := by
    rw [← hc1, stages_cut u hu, List.getElem?_take, ite_eq_left (Nat.lt_succ_self N)]
  rw [h8] at h7
  exact absurd (hN _ h7) (not_lt.2 (by rw [ht]; exact hc))

end IGBlueprint.Lib.N40_4Fin
