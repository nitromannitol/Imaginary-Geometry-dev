import IGBlueprint.Lib.N42_4FinBsm

/-!
# Node 42.4: the arcs of a plan and of the plan with one more change

`early_iff`, `same_entry`: the parameter of the entry. `snc_line`: the lines agree up to the change. `snc_cuts`: the parameters of
the changes in the gap.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N42_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N29_5Fin (pk lineArc lineArc_mid lineArc_zero lineArc_injOn)
open IGBlueprint.StrictPlan (run)
open IGBlueprint.StrictPlan (line beforeGap)
open IGBlueprint.Lib.N40_4Fin (SameTo Btw)

variable {p : Seed} {u : StrictPlan} {h : PlaneField} {l : Lens} {d : Walls} {S S' S₁ S₁' : ℝ} {T : PlaneStop} {θ : ℝ} {f : ℝ → ℂ}

theorem Crs.entry_time (C : Crs l f S S') : (l.entry = pt (-1) ∧ S = 0) ∨ ∃ s, S = ck s ∧ packed (f s) = l.entry := by
  rcases C.hS.1.eq_or_lt with h | h
  · left
    refine ⟨?_, h.symm⟩
    rw [C.entry, ← h, lineArc_zero]
  · right
    have h1 : S ∈ Ioo (0 : ℝ) 1 := ⟨h, C.lt.trans_le C.hS'.2⟩
    exact ⟨N29_5Fin.lt S, (ck_of h1).symm, by rw [C.entry, lineArc_mid h1]; rfl⟩

theorem packed_ck {f : ℝ → ℂ} (s : ℝ) : packed (f s) = pt (lineArc f (ck s)) := by rw [ck_arc]; rfl

/-- The entry has one parameter. -/
theorem Crs.entry_eq (hf : ProperLine f) (C : Crs l f S S') {V : ℝ} (hV : V ∈ Icc (0 : ℝ) 1) (h : l.entry = pt (lineArc f V)) : V = S :=
  lineArc_injOn hf hV C.hS (OnePoint.coe_injective (h.symm.trans C.entry))

theorem Crs.exit_eq (hf : ProperLine f) (C : Crs l f S S') {V : ℝ} (hV : V ∈ Icc (0 : ℝ) 1) (h : l.exit = pt (lineArc f V)) : V = S' :=
  lineArc_injOn hf hV C.hS' (OnePoint.coe_injective (h.symm.trans C.exit))

theorem early_iff (hf : ProperLine (line (bas u) p h).pos) (C : Crs l (line (bas u) p h).pos S S') :
    NoEarly u p l h ↔ ∀ x ∈ (run u p h).stages, S < ck x.2 := by
  constructor
  · intro hE x hx
    rcases C.entry_time with ⟨-, h1⟩ | ⟨s, h1, h2⟩
    · rw [h1]; exact (ck_mem _).1
    · rw [h1]; exact ck_lt.2 (hE s h2 x hx)
  · intro hE s hs x hx
    have h1 := C.entry_eq hf (Ioo_subset_Icc_self (ck_mem s)) (hs.symm.trans (packed_ck s))
    have h2 := hE x hx
    rw [← h1] at h2
    exact ck_lt.2.lt_iff_lt.1 h2

theorem same_entry (hu : u.valid) (B₀ : Btw (bas u) p d h) (B : Btw u p d h) (C : Crs l (line (bas u) p h).pos S S')
    (C₁ : Crs l (line u p h).pos S₁ S₁') (hE : NoEarly u p l h) : S₁ = S := by
  rcases C.entry_time with ⟨h1, h2⟩ | ⟨s, h1, h2⟩
  · rw [h2]
    exact (C₁.entry_eq B.hb ⟨le_rfl, zero_le_one⟩ (by rw [h1, lineArc_zero])).symm
  · have H : SameTo (run (bas u) p h) (run u p h) s := same_start u hu (hE s h2)
    have h3 : packed ((line u p h).pos s) = l.entry := by rw [line_same B₀ B H]; exact h2
    rw [h1]
    exact (C₁.entry_eq B.hb (Ioo_subset_Icc_self (ck_mem s)) (h3.symm.trans (packed_ck s))).symm

/-- **The lines agree up to the change.** -/
theorem snc_line (hT : T.valid) (B : Btw u p d h) (B' : Btw (snc u T θ) p d h) :
    ((run (snc u T θ) p h).done = true ∧ (run (snc u T θ) p h).stages = (run u p h).stages ∧
      (line (snc u T θ) p h).pos = (line u p h).pos ∧ ((run u p h).done = false → T (run u p h).stages (run u p h).e = none)) ∨
    ∃ t, (run u p h).done = false ∧ T (run u p h).stages (run u p h).e = some t ∧
      (run (snc u T θ) p h).stages = (run u p h).stages ++ [((run u p h).angle, t)] ∧ (∀ x ∈ (run u p h).stages, x.2 < t) ∧
        ∀ V ∈ Icc (0 : ℝ) (ck t), lineArc (line (snc u T θ) p h).pos V = lineArc (line u p h).pos V := by
  rcases snc_cases (p := p) (h := h) (u := u) (θ := θ) hT with ⟨h1, h2, h3, -, h4⟩ | ⟨t, h1, h2, h3, h4⟩
  · exact Or.inl ⟨h1, h2, by rw [B.pos, B'.pos, h3], h4⟩
  · refine Or.inr ⟨t, h1, h2, by rw [h3]; rfl, h4, ?_⟩
    have h5 : EqOn (line (snc u T θ) p h).pos (line u p h).pos (Iio t) := fun s hs => by
      rw [B.pos, B'.pos, h3]; exact N40_3Fin.tipLog_change _ hs
    have h6 : EqOn (line (snc u T θ) p h).pos (line u p h).pos (Iic t) := by
      rw [← closure_Iio]
      exact h5.closure B'.hb.cont B.hb.cont
    intro V hV
    rcases hV.1.eq_or_lt with h | h
    · rw [← h, lineArc_zero, lineArc_zero]
    · have h7 : V ∈ Ioo (0 : ℝ) 1 := ⟨h, hV.2.trans_lt (ck_mem t).2⟩
      have h8 : N29_5Fin.lt V ≤ t := by
        have := N29_5Fin.lt_strictMono.monotoneOn h7 (ck_mem t) hV.2
        rwa [lt_ck] at this
      rw [lineArc_mid h7, lineArc_mid h7, h6 h8]

/-- All changes are in the gap. -/
theorem cuts_all {L : Instructions} (h : ∀ x ∈ L, ck x.2 < S') : cuts L S' = L.map fun x => ck x.2 := by
  unfold cuts
  refine List.filter_eq_self.2 fun t ht => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ht
  exact decide_eq_true (h x hx)

theorem cuts_len {L : Instructions} (h : L.length ≤ (cuts L S').length) : ∀ x ∈ L, ck x.2 < S' := by
  unfold cuts at h
  have h1 := List.filter_eq_self.1 (List.Sublist.eq_of_length_le (List.filter_sublist (l := L.map fun x => ck x.2)
    (p := fun t => decide (t < S'))) (by rw [List.length_map]; exact h))
  exact fun x hx => of_decide_eq_true (h1 _ (List.mem_map.2 ⟨x, hx, rfl⟩))

/-- **The parameters after one more change.** -/
theorem snc_cuts (B : Btw u p d h) (C : Crs l (line u p h).pos S S')
    (C' : Crs l (line (snc u T θ) p h).pos S₁ S₁') {t α : ℝ} (hs : (run (snc u T θ) p h).stages = (run u p h).stages ++ [(α, t)])
    (hlt : ∀ x ∈ (run u p h).stages, x.2 < t) (hall : ∀ x ∈ (run u p h).stages, ck x.2 < S')
    (hL : ∀ V ∈ Icc (0 : ℝ) (ck t), lineArc (line (snc u T θ) p h).pos V = lineArc (line u p h).pos V) :
    (cuts (run (snc u T θ) p h).stages S₁' = cuts (run u p h).stages S' ∨
      cuts (run (snc u T θ) p h).stages S₁' = cuts (run u p h).stages S' ++ [ck t]) ∧
    (ck t < S' → cuts (run (snc u T θ) p h).stages S₁' = cuts (run u p h).stages S' ++ [ck t]) := by
  -- a parameter before the end for `u` and up to the change is before the end for the new plan
  have key : ∀ V ∈ Icc (0 : ℝ) (ck t), V < S' → V < S₁' := fun V hV hV' => by
    by_contra h1
    have h2 : S₁' ∈ Icc (0 : ℝ) (ck t) := ⟨C'.hS'.1, (not_lt.1 h1).trans hV.2⟩
    have h3 := C.exit_eq B.hb C'.hS' (by rw [C'.exit, hL _ h2])
    rw [h3] at h1; exact h1 hV'
  have h1 : ∀ x ∈ (run u p h).stages, ck x.2 < S₁' := fun x hx =>
    key _ ⟨(ck_mem _).1.le, (ck_lt.2 (hlt x hx)).le⟩ (hall x hx)
  have h2 : cuts (run (snc u T θ) p h).stages S₁' = cuts (run u p h).stages S' ++ cuts [(α, t)] S₁' := by
    rw [hs, cuts_all hall]
    have : cuts ((run u p h).stages ++ [(α, t)]) S₁' = cuts (run u p h).stages S₁' ++ cuts [(α, t)] S₁' := by
      unfold cuts; rw [List.map_append, List.filter_append]
    rw [this, cuts_all h1]
  have h3 : ck t < S₁' → cuts [(α, t)] S₁' = [ck t] := fun h => cuts_all fun x hx => by rw [List.mem_singleton.1 hx]; exact h
  rw [h2]
  refine ⟨?_, fun h => by rw [h3 (key _ ⟨(ck_mem _).1.le, le_rfl⟩ h)]⟩
  by_cases h : ck t < S₁'
  · exact Or.inr (by rw [h3 h])
  · refine Or.inl ?_
    have : cuts [(α, t)] S₁' = [] := by
      unfold cuts
      rw [List.filter_eq_nil_iff]
      intro z hz
      rw [List.map_singleton, List.mem_singleton] at hz
      rw [hz]; exact fun hd => h (of_decide_eq_true hd)
    rw [this, List.append_nil]

theorem gam_eq {f f' : ℝ → ℂ} {b : ℝ} (h0 : 0 ≤ S) (hL : ∀ V ∈ Icc (0 : ℝ) b, lineArc f' V = lineArc f V) :
    EqOn (Gam l f) (Gam l f') (Icc S b) := fun V hV => by
  unfold Gam; rw [hL V ⟨h0.trans hV.1, hV.2⟩]

end IGBlueprint.Lib.N42_4Fin
