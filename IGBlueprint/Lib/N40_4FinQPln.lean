import IGBlueprint.Lib.N42_4FinSnc
import IGBlueprint.Lib.N40_4FinSwd

/-!
# Node 40.4: the changes of a plan one by one

`Cts u p h j`: the run of the plan with the first `j` changes, against the run of the whole plan. `cts_of`: it holds up to the number of
changes which are made. `stages_det`, `next_det`: two runs with the same past have the same changes.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.StrictPlan (run)
open IGBlueprint.HeldRay (change)
open IGBlueprint.Lib.N22_1Fin (Good SamePast)
open IGBlueprint.Lib.N29_5Fin (lineArc)
open IGBlueprint.Lib.N42_4Fin (snc snc_valid snc_cases snc_line plan_ind stg ck ck_lt ck_mem)

variable {p : Seed} {u : StrictPlan} {h h' : PlaneField} {d d' : Walls} {T : PlaneStop} {θ : ℝ}

theorem cut_full (u : StrictPlan) {n : ℕ} (hn : u.changes.length ≤ n) : cut u n = u := by
  unfold cut; rw [List.take_of_length_le hn]

theorem cut_snc_le {n : ℕ} (hn : n ≤ u.changes.length) : cut (snc u T θ) n = cut u n := by
  unfold cut snc; simp only [List.take_append_of_le_length hn]

theorem snc_len : (snc u T θ).changes.length = u.changes.length + 1 := by simp [snc]

theorem cut_min (n : ℕ) : cut u n = cut (snc u T θ) (min n u.changes.length) := by
  rw [cut_snc_le (min_le_right _ _)]
  rcases le_total n u.changes.length with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, cut_full u h, cut_full u le_rfl]

theorem cut_succ {n : ℕ} (h : u.changes[n]? = some (T, θ)) : cut u (n + 1) = snc (cut u n) T θ := by
  unfold cut snc; rw [List.take_add_one, h]; rfl

/-- The first `j` changes. -/
structure Cts (u : StrictPlan) (p : Seed) (h : PlaneField) (j : ℕ) : Prop where
  live : (run (cut u j) p h).done = false
  st : (run (cut u j) p h).stages = (run u p h).stages.take j
  next : ∀ hj : j < (run u p h).stages.length, ∃ T θ, u.changes[j]? = some (T, θ) ∧
    T (run (cut u j) p h).stages (run (cut u j) p h).e = some ((run u p h).stages[j]).2 ∧
      ∀ V ∈ Icc (0 : ℝ) (ck ((run u p h).stages[j]).2), lineArc (line (cut u j) p h).pos V = lineArc (line u p h).pos V
  whole : j = (run u p h).stages.length → (line (cut u j) p h).pos = (line u p h).pos
  stop : j = (run u p h).stages.length → ∀ T θ, u.changes[j]? = some (T, θ) →
    T (run (cut u j) p h).stages (run (cut u j) p h).e = none

theorem cts_of (u : StrictPlan) : u.valid → (∀ n, Btw (cut u n) p d h) → ∀ j ≤ (run u p h).stages.length, Cts u p h j := by
  refine plan_ind (P := fun u => u.valid → (∀ n, Btw (cut u n) p d h) → ∀ j ≤ (run u p h).stages.length, Cts u p h j) ?_ ?_ u
  · intro θ _ _ j hj
    obtain rfl : j = 0 := Nat.le_zero.1 hj
    exact ⟨rfl, rfl, fun hj => absurd hj (Nat.not_lt_zero _), fun _ => rfl, fun _ T θ h => by simp at h⟩
  · intro u T θ ih hv hB
    obtain ⟨hu, hT, -⟩ := snc_valid.1 hv
    have hB' : ∀ n, Btw (cut u n) p d h := fun n => by rw [cut_min (T := T) (θ := θ) n]; exact hB _
    have B : Btw u p d h := by have := hB' u.changes.length; rwa [cut_full u le_rfl] at this
    have B' : Btw (snc u T θ) p d h := by have := hB (snc u T θ).changes.length; rwa [cut_full _ le_rfl] at this
    have hs := stg (p := p) (h := h) u hu
    rcases snc_line (θ := θ) hT B B' with ⟨-, h2, h3, h4⟩ | ⟨t, h1, h2, h3, h4, h5⟩
    · intro j hj
      rw [h2] at hj
      have hjl : j ≤ u.changes.length := hj.trans hs.len
      obtain ⟨a1, a2, a3, a4, a5⟩ := ih hu hB' j hj
      refine ⟨by rw [cut_snc_le hjl]; exact a1, by rw [cut_snc_le hjl, h2]; exact a2, ?_, ?_, ?_⟩
      · rw [cut_snc_le hjl, h2, h3]
        intro hj'
        obtain ⟨T', θ', b1, b2, b3⟩ := a3 hj'
        exact ⟨T', θ', by show (u.changes ++ _)[j]? = _; rw [List.getElem?_append_left (hj'.trans_le hs.len)]; exact b1, b2, b3⟩
      · rw [cut_snc_le hjl, h2, h3]; exact a4
      · rw [cut_snc_le hjl, h2]
        intro hj' T' θ' hT'
        have hT2 : (u.changes ++ [(T, θ)])[j]? = some (T', θ') := hT'
        rcases Nat.lt_or_ge j u.changes.length with hj2 | hj2
        · rw [List.getElem?_append_left hj2] at hT2
          exact a5 hj' T' θ' hT2
        · obtain rfl : j = u.changes.length := hjl.antisymm hj2
          rw [List.getElem?_concat_length] at hT2
          have e : T = T' := congrArg Prod.fst (Option.some.inj hT2)
          rw [cut_full u le_rfl] at a1 ⊢
          rw [← e]; exact h4 a1
    · have hl := (hs.live h1).1
      intro j hj
      rw [h3, List.length_append, List.length_singleton] at hj
      rcases Nat.lt_or_ge j (run u p h).stages.length with hj1 | hj1
      · have hjl : j ≤ u.changes.length := hj1.le.trans hs.len
        obtain ⟨a1, a2, a3, a4, -⟩ := ih hu hB' j hj1.le
        obtain ⟨T', θ', b1, b2, b3⟩ := a3 hj1
        refine ⟨by rw [cut_snc_le hjl]; exact a1, by
          rw [cut_snc_le hjl, h3, List.take_append_of_le_length hj1.le]; exact a2, fun hj' => ?_, fun hj' => ?_, fun hj' => ?_⟩
        · have e : ((run (snc u T θ) p h).stages[j]) = (run u p h).stages[j] := by
            simp only [h3]; exact List.getElem_append_left hj1
          rw [e, cut_snc_le hjl]
          refine ⟨T', θ', by show (u.changes ++ _)[j]? = _; rw [List.getElem?_append_left (hj1.trans_le hs.len)]; exact b1, b2, fun V hV => ?_⟩
          rw [h5 V ⟨hV.1, hV.2.trans (ck_lt.2 (h4 _ (List.getElem_mem hj1))).le⟩]
          exact b3 V hV
        · rw [h3, List.length_append, List.length_singleton] at hj'; omega
        · rw [h3, List.length_append, List.length_singleton] at hj'; omega
      · rcases Nat.eq_or_lt_of_le hj1 with hj2 | hj2
        · have hjl : j = u.changes.length := hj2.symm.trans hl
          have ec : cut (snc u T θ) j = u := by rw [cut_snc_le hjl.le, cut_full u hjl.ge]
          refine ⟨by rw [ec]; exact h1, by rw [ec, h3, ← hj2, List.take_left], fun hj' => ?_, fun hj' => ?_, fun hj' => ?_⟩
          · have e : ((run (snc u T θ) p h).stages[j]) = ((run u p h).angle, t) := by
              simp only [h3, ← hj2]; exact List.getElem_concat_length rfl _
            rw [e, ec]
            refine ⟨T, θ, ?_, h2, fun V hV => (h5 V hV).symm⟩
            show (u.changes ++ [(T, θ)])[j]? = _
            rw [hjl]; exact List.getElem?_concat_length
          · rw [h3, List.length_append, List.length_singleton] at hj'; omega
          · rw [h3, List.length_append, List.length_singleton] at hj'; omega
        · have hjl : (snc u T θ).changes.length ≤ j := by rw [snc_len]; omega
          have hd : (run (snc u T θ) p h).done = false := by
            refine (stg (p := p) (h := h) _ hv).alive ?_
            rw [h3, List.length_append, List.length_singleton, snc_len]; omega
          refine ⟨by rw [cut_full _ hjl]; exact hd, ?_, fun hj' => ?_, fun _ => by rw [cut_full _ hjl], fun _ T' θ' hT' => ?_⟩
          · rw [cut_full _ hjl, List.take_of_length_le]
            rw [h3, List.length_append, List.length_singleton]; omega
          · rw [h3, List.length_append, List.length_singleton] at hj'; omega
          · rw [List.getElem?_eq_none hjl] at hT'; exact absurd hT' (by simp)

/-! ### The same past gives the same changes -/

theorem stop_det (hT : T.valid) {L : Instructions} {e e' : PlaneRay} {r : ℝ} (h1 : T L e = some r) (h2 : e.past r = e'.past r) :
    ∃ r' ≤ r, T L e' = some r' := (hT.2.2 L e e' r h2).1 ⟨r, le_rfl, h1⟩

theorem stop_same (hT : T.valid) {L : Instructions} {e e' : PlaneRay} {r r' : ℝ} (h1 : T L e = some r) (h1' : T L e' = some r')
    (h2 : e.past (min r r') = e'.past (min r r')) : r = r' := by
  rcases le_total r r' with h | h
  · rw [min_eq_left h] at h2
    obtain ⟨s, hs, h3⟩ := stop_det hT h1 h2
    rw [h1'] at h3
    exact h.antisymm (by rw [Option.some.inj h3]; exact hs)
  · rw [min_eq_right h] at h2
    obtain ⟨s, hs, h3⟩ := stop_det hT h1' h2.symm
    rw [h1] at h3
    exact le_antisymm (by rw [Option.some.inj h3]; exact hs) h

theorem past_change {c : HeldRay} {t : ℝ} (hg : c.e ∈ Good) (hg' : (change c p h t θ).e ∈ Good) {s : ℝ} (hs : s ≤ t) :
    (change c p h t θ).e.past s = c.e.past s := by
  have key : ∀ {β : Type} [TopologicalSpace β] [T2Space β] {f g : ℝ → β}, Continuous f → Continuous g → (∀ x < t, f x = g x) →
      ∀ x ≤ t, f x = g x := fun {β} _ _ {f g} hf hg h x hx => by
    have h1 : EqOn f g (closure (Iio t)) := (show EqOn f g (Iio t) from fun x hx => h x hx).closure hf hg
    rw [closure_Iio] at h1
    exact h1 hx
  funext x
  have hx : min x s ≤ t := (min_le_right _ _).trans hs
  have e1 := key hg'.1 hg.1 (fun y hy => ite_eq_left hy) _ hx
  have e2 := key hg'.2.2 hg.2.2 (fun y hy => ite_eq_left hy) _ hx
  have e3 := key hg'.2.1 hg.2.1 (fun y hy => ite_eq_left hy) _ hx
  show (cis _, _, _) = (cis _, _, _)
  rw [e1, e2, e3]

/-- **The changes of two runs with the same past.** -/
theorem stages_det (u : StrictPlan) : u.valid → (∀ n, (run (cut u n) p h).e ∈ Good) → (∀ n, (run (cut u n) p h').e ∈ Good) →
    (run u p h).done = false → (run u p h').done = false → ∀ T : ℝ, (∀ t ≤ T, (run u p h).e.past t = (run u p h').e.past t) →
      ((∀ x ∈ (run u p h).stages, x.2 ≤ T) ∨ ∀ x ∈ (run u p h').stages, x.2 ≤ T) → (run u p h).stages = (run u p h').stages := by
  refine plan_ind (P := fun u => u.valid → (∀ n, (run (cut u n) p h).e ∈ Good) → (∀ n, (run (cut u n) p h').e ∈ Good) →
    (run u p h).done = false → (run u p h').done = false → ∀ T : ℝ, (∀ t ≤ T, (run u p h).e.past t = (run u p h').e.past t) →
      ((∀ x ∈ (run u p h).stages, x.2 ≤ T) ∨ ∀ x ∈ (run u p h').stages, x.2 ≤ T) → (run u p h).stages = (run u p h').stages)
    (fun θ _ _ _ _ _ _ _ _ => rfl) ?_ u
  intro u P θ ih hv hG hG' hd hd' T hT hor
  obtain ⟨hu, hP, -⟩ := snc_valid.1 hv
  have g1 : ∀ n, (run (cut u n) p h).e ∈ Good := fun n => by rw [cut_min (T := P) (θ := θ) n]; exact hG _
  have g2 : ∀ n, (run (cut u n) p h').e ∈ Good := fun n => by rw [cut_min (T := P) (θ := θ) n]; exact hG' _
  have g3 := g1 u.changes.length
  have g4 := g2 u.changes.length
  have g5 := hG (snc u P θ).changes.length
  have g6 := hG' (snc u P θ).changes.length
  rw [cut_full _ le_rfl] at g3 g4 g5 g6
  rcases snc_cases (p := p) (h := h) (u := u) (θ := θ) hP with ⟨h1, -⟩ | ⟨t, a1, a2, a3, a4⟩
  · exact Bool.noConfusion (h1.symm.trans hd)
  rcases snc_cases (p := p) (h := h') (u := u) (θ := θ) hP with ⟨h1, -⟩ | ⟨t', b1, b2, b3, b4⟩
  · exact Bool.noConfusion (h1.symm.trans hd')
  rw [a3] at g5 hT hor ⊢
  rw [b3] at g6 hT hor ⊢
  rw [N40_3Fin.change_stages, N40_3Fin.change_stages] at hor ⊢
  have hm : min t t' ≤ T := by
    rcases hor with hx | hx
    · exact (min_le_left _ _).trans (hx ((run u p h).angle, t) (by simp))
    · exact (min_le_right _ _).trans (hx ((run u p h').angle, t') (by simp))
  have hq : ∀ s ≤ min t t', (run u p h).e.past s = (run u p h').e.past s := fun s hs => by
    rw [← past_change g3 g5 (hs.trans (min_le_left _ _)), ← past_change g4 g6 (hs.trans (min_le_right _ _))]
    exact hT s (hs.trans hm)
  have hst : (run u p h).stages = (run u p h').stages := by
    refine ih hu g1 g2 a1 b1 _ hq ?_
    rcases le_total t t' with h | h
    · exact Or.inl fun x hx => by rw [min_eq_left h]; exact (a4 x hx).le
    · exact Or.inr fun x hx => by rw [min_eq_right h]; exact (b4 x hx).le
  have ht : t = t' := stop_same hP a2 (by rw [hst]; exact b2) (hq _ le_rfl)
  have hang : (run u p h).angle = (run u p h').angle := by
    rw [((stg (p := p) (h := h) u hu).live a1).2, ((stg (p := p) (h := h') u hu).live b1).2]
  rw [hst, ht, hang]

/-- **The next change of two runs with the same past.** -/
theorem next_det {r : ℝ} (hu : u.valid) (hP : T.valid) (hG : ∀ n, (run (cut u n) p h).e ∈ Good) (hG' : ∀ n, (run (cut u n) p h').e ∈ Good)
    (hd : (run u p h).done = false) (hd' : (run u p h').done = false) (h1 : T (run u p h).stages (run u p h).e = some r)
    (h2 : ∀ t ≤ r, (run u p h).e.past t = (run u p h').e.past t) : T (run u p h').stages (run u p h').e = some r := by
  have hst := stages_det u hu hG hG' hd hd' r h2 (Or.inl fun x hx => (hP.2.1 _ _ _ h1 x hx).le)
  obtain ⟨r', hr', h3⟩ := stop_det hP h1 (h2 r le_rfl)
  rw [← hst, h3, stop_same hP h1 h3 (h2 _ (min_le_left _ _))]

end IGBlueprint.Lib.N40_4Fin
