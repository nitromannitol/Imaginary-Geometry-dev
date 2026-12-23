import IGBlueprint.Lib.N40_4FinMka

/-!
# Node 40.4: the changes and the marks up to a time are known from the past of the ray

`pre_det`: two runs with the same past up to the time `q` have the same changes up to `q`. `marks_det`: they have the same words up to
`q`. `cut_pre`: a run agrees with the run of its first `N` changes before the next change.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.StrictPlan (run)
open IGBlueprint.HeldRay (change)
open IGBlueprint.Lib.N22_1Fin (Good)
open IGBlueprint.Lib.N42_4Fin (snc snc_valid snc_cases plan_ind stg)

variable {p : Seed} {u : StrictPlan} {h h' : PlaneField} {P : PlaneStop} {θ : ℝ} {e e' e'' : PlaneRay} {q : ℝ}

/-- Two rays with the same data up to the time `q`. -/
def Agr (e e' : PlaneRay) (q : ℝ) : Prop := ∀ t ≤ q, e.U t = e'.U t ∧ e.X t = e'.X t ∧ e.η t = e'.η t

theorem Agr.symm (H : Agr e e' q) : Agr e' e q := fun t ht => ⟨(H t ht).1.symm, (H t ht).2.1.symm, (H t ht).2.2.symm⟩
theorem Agr.trans (H : Agr e e' q) (H' : Agr e' e'' q) : Agr e e'' q := fun t ht =>
  ⟨(H t ht).1.trans (H' t ht).1, (H t ht).2.1.trans (H' t ht).2.1, (H t ht).2.2.trans (H' t ht).2.2⟩
theorem Agr.mono (H : Agr e e' q) {r : ℝ} (hr : r ≤ q) : Agr e e' r := fun t ht => H t (ht.trans hr)

theorem Agr.past (H : Agr e e' q) {t : ℝ} (ht : t ≤ q) : e.past t = e'.past t := by
  funext x
  obtain ⟨h1, h2, h3⟩ := H (min x t) ((min_le_right _ _).trans ht)
  show (cis _, _, _) = (cis _, _, _)
  rw [h1, h2, h3]

theorem agr_change {c : HeldRay} {t r : ℝ} (hr : r < t) : Agr (change c p h t θ).e c.e r := fun s hs => by
  have hs' : s < t := hs.trans_lt hr
  exact ⟨ite_eq_left hs', ite_eq_left hs', ite_eq_left hs'⟩

theorem snc_goods (hG : ∀ n, (run (cut (snc u P θ) n) p h).e ∈ Good) :
    (∀ n, (run (cut u n) p h).e ∈ Good) ∧ (run u p h).e ∈ Good ∧ (run (snc u P θ) p h).e ∈ Good := by
  have g1 : ∀ n, (run (cut u n) p h).e ∈ Good := fun n => by rw [cut_min (T := P) (θ := θ) n]; exact hG _
  have g3 := g1 u.changes.length
  have g5 := hG (snc u P θ).changes.length
  rw [cut_full _ le_rfl] at g3 g5
  exact ⟨g1, g3, g5⟩

/-- The same changes up to every time before `q`. -/
def SmTo (c c' : HeldRay) (q : ℝ) : Prop := ∀ s ≤ q, c.stages.filter (fun i => decide (i.2 ≤ s)) = c'.stages.filter fun i => decide (i.2 ≤ s)

theorem SmTo.symm {c c' : HeldRay} (H : SmTo c c' q) : SmTo c' c q := fun s hs => (H s hs).symm

/-- A change of one of two runs with the same past is a change of the other one. -/
theorem snc_det (hv : (snc u P θ).valid) (hG : ∀ n, (run (cut (snc u P θ) n) p h).e ∈ Good) (hG' : ∀ n, (run (cut (snc u P θ) n) p h').e ∈ Good)
    (ih : ∀ T, (∀ t ≤ T, (run u p h).e.past t = (run u p h').e.past t) → SmTo (run u p h) (run u p h') T)
    (hT : ∀ t ≤ q, (run (snc u P θ) p h).e.past t = (run (snc u P θ) p h').e.past t) {t : ℝ} (htq : t ≤ q)
    (hd : (run u p h).done = false) (h1 : P (run u p h).stages (run u p h).e = some t) :
    (run u p h').done = false ∧ P (run u p h').stages (run u p h').e = some t ∧ (run u p h).stages = (run u p h').stages := by
  obtain ⟨hu, hP, -⟩ := snc_valid.1 hv
  obtain ⟨g1, g3, g5⟩ := snc_goods hG
  obtain ⟨g2, g4, g6⟩ := snc_goods hG'
  have c1 : run (snc u P θ) p h = change (run u p h) p h t θ ∧ ∀ x ∈ (run u p h).stages, x.2 < t := by
    rcases snc_cases (p := p) (h := h) (u := u) (θ := θ) hP with ⟨-, -, -, -, h2⟩ | ⟨t₁, -, h3, h4, h5⟩
    · rw [h2 hd] at h1; exact absurd h1 (by simp)
    · obtain rfl : t₁ = t := Option.some.inj (h3.symm.trans h1)
      exact ⟨h4, h5⟩
  rw [c1.1] at g5 hT
  rcases snc_cases (p := p) (h := h') (u := u) (θ := θ) hP with ⟨-, b2, b3, -, b5⟩ | ⟨t', b1, b2, b3, b4⟩
  · exfalso
    have hq : ∀ s ≤ t, (run u p h).e.past s = (run u p h').e.past s := fun s hs => by
      rw [← past_change g3 g5 hs, hT s (hs.trans htq), b3]
    have h2 := ih t hq t le_rfl
    have h3 : (run u p h).stages.filter (fun i => decide (i.2 ≤ t)) = (run u p h).stages :=
      List.filter_eq_self.2 fun x hx => decide_eq_true (c1.2 x hx).le
    rw [h3] at h2
    have hl := ((stg (p := p) (h := h) u hu).live hd).1
    have hl' := (stg (p := p) (h := h') u hu).len
    have h4 : ((run u p h').stages.filter fun i => decide (i.2 ≤ t)) = (run u p h').stages :=
      List.filter_sublist.eq_of_length_le (by rw [← h2, hl]; exact hl')
    rw [h4] at h2
    have hd' := (stg (p := p) (h := h') u hu).alive (by rw [← h2, hl])
    obtain ⟨r, -, h5⟩ := stop_det hP h1 (hq t le_rfl)
    rw [h2, b5 hd'] at h5; exact absurd h5 (by simp)
  · rw [b3] at g6 hT
    have hq : ∀ s ≤ min t t', (run u p h).e.past s = (run u p h').e.past s := fun s hs => by
      rw [← past_change g3 g5 (hs.trans (min_le_left _ _)), ← past_change g4 g6 (hs.trans (min_le_right _ _))]
      exact hT s ((hs.trans (min_le_left _ _)).trans htq)
    have hst : (run u p h).stages = (run u p h').stages := by
      refine stages_det u hu g1 g2 hd b1 _ hq ?_
      rcases le_total t t' with h | h
      · exact Or.inl fun x hx => by rw [min_eq_left h]; exact (c1.2 x hx).le
      · exact Or.inr fun x hx => by rw [min_eq_right h]; exact (b4 x hx).le
    have ht : t = t' := stop_same hP h1 (by rw [hst]; exact b2) (hq _ le_rfl)
    exact ⟨b1, ht ▸ b2, hst⟩

/-- A run with one more change, before a time. -/
theorem snc_low (hP : P.valid) (T : ℝ) : (∃ t ≤ T, (run u p h).done = false ∧ P (run u p h).stages (run u p h).e = some t ∧
      run (snc u P θ) p h = change (run u p h) p h t θ ∧ ∀ x ∈ (run u p h).stages, x.2 < t) ∨
    (Agr (run (snc u P θ) p h).e (run u p h).e T ∧ SmTo (run (snc u P θ) p h) (run u p h) T ∧
      ∀ r ≤ T, (run (snc u P θ) p h).marks r = (run u p h).marks r) := by
  rcases snc_cases (p := p) (h := h) (u := u) (θ := θ) hP with ⟨-, b2, b3, b4, -⟩ | ⟨t, b1, b2, b3, b4⟩
  · right
    refine ⟨fun r _ => by rw [b3]; exact ⟨rfl, rfl, rfl⟩, fun s _ => by rw [b2], fun r _ => by rw [b4]⟩
  · rcases le_or_gt t T with ht | ht
    · exact Or.inl ⟨t, ht, b1, b2, b3, b4⟩
    · right
      rw [b3]
      refine ⟨agr_change ht, fun s hs => ?_, fun r hr => ite_eq_left (hr.trans_lt ht)⟩
      rw [N40_3Fin.change_stages, List.filter_append]
      simp [hs.trans_lt ht]

/-- **The changes up to a time are known from the past.** -/
theorem pre_det (u : StrictPlan) : u.valid → (∀ n, (run (cut u n) p h).e ∈ Good) → (∀ n, (run (cut u n) p h').e ∈ Good) →
    ∀ T : ℝ, (∀ t ≤ T, (run u p h).e.past t = (run u p h').e.past t) → SmTo (run u p h) (run u p h') T := by
  refine plan_ind (P := fun u => u.valid → (∀ n, (run (cut u n) p h).e ∈ Good) → (∀ n, (run (cut u n) p h').e ∈ Good) →
    ∀ T : ℝ, (∀ t ≤ T, (run u p h).e.past t = (run u p h').e.past t) → SmTo (run u p h) (run u p h') T) (fun θ _ _ _ _ _ _ _ => rfl) ?_ u
  intro u P θ ih hv hG hG' T hT
  obtain ⟨hu, hP, -⟩ := snc_valid.1 hv
  have ih' := ih hu (snc_goods hG).1 (snc_goods hG').1
  rcases snc_low (p := p) (h := h) (u := u) (θ := θ) hP T with ⟨t, ht, a1, a2, a3, -⟩ | ⟨a1, a2, -⟩
  · obtain ⟨b1, b2, b3⟩ := snc_det hv hG hG' ih' hT ht a1 a2
    have b4 : run (snc u P θ) p h' = change (run u p h') p h' t θ := by
      rw [N42_4Fin.run_snc]; exact N40_3Fin.step_some b1 b2
    intro s _
    rw [a3, b4, N40_3Fin.change_stages, N40_3Fin.change_stages, b3, ((stg (p := p) (h := h) u hu).live a1).2, ((stg (p := p) (h := h') u hu).live b1).2]
  rcases snc_low (p := p) (h := h') (u := u) (θ := θ) hP T with ⟨t, ht, b1, b2, b3, -⟩ | ⟨b1, b2, -⟩
  · obtain ⟨c1, c2, c3⟩ := snc_det hv hG' hG (fun T h => (ih' T fun t ht => (h t ht).symm).symm) (fun t ht => (hT t ht).symm) ht b1 b2
    have b4 : run (snc u P θ) p h = change (run u p h) p h t θ := by
      rw [N42_4Fin.run_snc]; exact N40_3Fin.step_some c1 c2
    intro s _
    rw [b3, b4, N40_3Fin.change_stages, N40_3Fin.change_stages, c3, ((stg (p := p) (h := h) u hu).live c1).2, ((stg (p := p) (h := h') u hu).live b1).2]
  intro s hs
  rw [a2 s hs, b2 s hs]
  exact ih' T (fun t ht => by rw [← a1.past ht, ← b1.past ht]; exact hT t ht) s hs

end IGBlueprint.Lib.N40_4Fin
