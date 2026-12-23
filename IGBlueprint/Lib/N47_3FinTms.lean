import IGBlueprint.Lib.N47_3FinLgs

/-!
# Node 47.3, `ContStep`: the path of a plan with the times of its letters

`Prg.legs`: the path of a plan with the times of its letters is a `Legs`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N47_2Fin (runOf)
open IGBlueprint.Lib.N62_8Fin (Sample)

local notation "𝕀" => unitInterval

variable {k : ℝ} {C : Set Sample} {b : Steps} {r : ℝ} {v : BoundaryPlan} {c : Outward} {ω : HField} {j m n N : ℕ} {i : BoundaryTurn}
  {τ τ' : ℝ} {aim : ℕ → Set Sph}

variable (h : Prg k C b r v c ω)
include h

/-- After the end of the run the time is 1. -/
theorem Prg.one_ended (hs : (way k r v c N).Simple) (he : (runOf k v c n).ended v) (hn : n ≤ N) (ht : Time k r v c N n τ) : τ = 1 := by
  have h1 : runOf k v c N = runOf k v c n := atStage_ended hn he
  refine Time.last h hs ⟨ht.mem, ht.eq.trans ?_⟩
  unfold way; rw [h1]

omit h in
theorem done_mono (hmn : m ≤ n) (hd : (runOf k v c m).state.done = true) : (runOf k v c n).state.done = true := by
  have h1 : runOf k v c n = runOf k v c m := atStage_ended hmn (Or.inl hd)
  rw [h1, hd]

omit h in
/-- The index inside a letter. -/
theorem idx_mid (hN : (runOf k v c N).ended v) (hj : j < v.length) (h1 : stg k v c j ≤ n) (h2 : n < stg k v c (j + 1)) :
    (runOf k v c n).index = j ∧ (runOf k v c n).state.done = false := by
  obtain ⟨h3, h4⟩ := stg_lt h2
  refine ⟨le_antisymm (Nat.lt_succ_iff.1 h3) ?_, h4⟩
  rcases stg_spec hN hj.le with h5 | h5
  · exact h5.trans (index_mono h1)
  · rw [done_mono h1 h5] at h4; exact Bool.noConfusion h4

omit h in
/-- The stage just before a letter is used up. -/
theorem idx_last (hN : (runOf k v c N).ended v) (hj : j < v.length) (hd : (runOf k v c (stg k v c (j + 1))).state.done = false) :
    ∃ n, stg k v c (j + 1) = n + 1 ∧ stg k v c j ≤ n ∧ (runOf k v c n).index = j ∧ (runOf k v c n).state.done = false := by
  have h1 := stg_idx hN (Nat.succ_le_of_lt hj) hd
  have h2 : stg k v c (j + 1) ≠ 0 := fun e => by
    rw [e] at h1; exact absurd h1 (by simp [runOf, Outward.atStage, Outward.initial])
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h2
  have h3 := stg_lt (k := k) (v := v) (c := c) (j := j + 1) (n := n) (by omega)
  have h4 : (runOf k v c n).index = j := by
    refine le_antisymm (Nat.lt_succ_iff.1 h3.1) ?_
    rw [hn, Nat.succ_eq_add_one, Run.succ_eq] at h1
    have := (index_step (k := k) (v := v) (x := runOf k v c n)).2
    omega
  exact ⟨n, hn, Nat.sInf_le (Or.inl h4.ge), h4, h3.2⟩

/-- A time of a letter lies in a stage. -/
theorem Prg.mid (hs : (way k r v c N).Simple) (hN : (runOf k v c N).ended v) (hj : j < v.length) (h1 : Time k r v c N (stg k v c j) τ)
    (h2 : Time k r v c N (stg k v c (j + 1)) τ') {t : ℝ} (ht : t ∈ Ico τ τ') :
    ∃ n s s', stg k v c j ≤ n ∧ n < stg k v c (j + 1) ∧ Time k r v c N n s ∧ Time k r v c N (n + 1) s' ∧ t ∈ Ico s s' := by
  by_contra hc
  push Not at hc
  have hM := stg_le hN (Nat.succ_le_of_lt hj)
  have key : ∀ n, stg k v c j ≤ n → n ≤ stg k v c (j + 1) → ∀ s, Time k r v c N n s → s ≤ t := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact fun _ s hs' => (hs'.le h hs h1 le_rfl).trans ht.1
    | succ n hn ih =>
      intro hnM s' hs'
      obtain ⟨s, hs1⟩ := h.exists_time (N := N) ((Nat.le_of_succ_le hnM).trans hM)
      by_contra hlt
      exact hc n s s' hn hnM hs1 hs' ⟨ih (Nat.le_of_succ_le hnM) s hs1, not_le.1 hlt⟩
  exact absurd (key _ (stg_mono hN (Nat.succ_le_of_lt hj) (Nat.le_succ j)) le_rfl _ h2) (not_le.2 ht.2)

/-- **The points of a stage before its end.** -/
theorem Prg.stage_miss (hs : (way k r v c N).Simple) (hA : Aimed k r v c aim) (hd : (runOf k v c n).state.done = false) (hidx : (runOf k v c n).index = j)
    (hj : j < v.length) (h1 : Time k r v c N n τ) (h2 : Time k r v c N (n + 1) τ') {t : ℝ} (ht : t ∈ Ico τ τ') :
    (way k r v c N).run t ∉ aim j := by
  obtain ⟨Z, hZ⟩ := h.piece hA hd hidx hj
  have ht01 : t ∈ 𝕀 := ⟨h1.mem.1.trans ht.1, ht.2.le.trans h2.mem.2⟩
  have hfit := ((h.st n).live hd).1
  have key : ∃ p ∈ Z, (way k r v c N).run t = emb r c ((runOf k v c n).state.chart p) := by
    have h3 : (way k r v c N).run t ∈ emb r c '' (runOf k v c (n + 1)).state.past.trace := by
      rw [← h2.image h]; exact mem_image_of_mem _ ⟨ht01.1, ht.2.le⟩
    rw [hZ.trace, image_union] at h3
    rcases h3 with h3 | ⟨_, ⟨p, hp, rfl⟩, h3⟩
    · rw [← h1.image h] at h3
      obtain ⟨s, hs', h4⟩ := h3
      have h5 : s = t := hs ⟨hs'.1, hs'.2.trans h1.mem.2⟩ ht01 h4
      have h6 : t = τ := le_antisymm (h5 ▸ hs'.2) ht.1
      exact ⟨pt 0, hZ.zero, by rw [h6, h1.run h, ← hfit.geo.tip]⟩
    · exact ⟨p, hp, h3.symm⟩
  obtain ⟨p, hp, h3⟩ := key
  rw [h3]
  rcases hZ.miss p hp with h4 | h4
  · exact h4
  · rw [h4, ← h2.run h] at h3
    exact absurd (hs ht01 h2.mem h3) ht.2.ne

/-- **The path of a plan with the times of its letters.** -/
theorem Prg.legs (hA : Aimed k r v c aim) (hN : (runOf k v c N).ended v) (hne : (runOf k v c N).state.past.Nontrivial) :
    ∃ T : ℕ → ℝ, Legs (way k r v c N) T aim v.length ∧ ∀ j ≤ v.length, Time k r v c N (stg k v c j) (T j) := by
  have hs := h.way_simple (r := r) hne
  have hex : ∀ j, ∃ τ, Time k r v c N (stg k v c (min j v.length)) τ := fun j => h.exists_time (stg_le hN (min_le_right _ _))
  choose T hT using hex
  have hT' : ∀ j ≤ v.length, Time k r v c N (stg k v c j) (T j) := fun j hj => by
    have := hT j; rwa [min_eq_left hj] at this
  refine ⟨T, ⟨hs, ?_, ?_, ?_, fun j => (hT j).mem.2, ?_, ?_, ?_⟩, hT'⟩
  · have h1 := hT' 0 (Nat.zero_le _)
    rw [stg_zero] at h1
    exact h1.first h hs
  · exact h.one_ended hs ((stg_spec hN le_rfl).symm.imp id id) (stg_le hN le_rfl) (hT' _ le_rfl)
  · exact fun a a' haa => (hT a).le h hs (hT a') (stg_mono hN (min_le_right _ _) (min_le_min_right _ haa))
  · intro j hj t ht
    obtain ⟨n, s, s', h1, h2, h3, h4, h5⟩ := h.mid hs hN hj (hT' j hj.le) (hT' (j + 1) hj) ht
    obtain ⟨h6, h7⟩ := idx_mid hN hj h1 h2
    exact h.stage_miss hs hA h7 h6 hj h3 h4 h5
  · intro j hj
    have h1 := hT' (j + 1) hj
    by_cases hd : (runOf k v c (stg k v c (j + 1))).state.done = true
    · have h2 := h.one_ended hs (Or.inl hd) (stg_le hN hj) h1
      refine Or.inr ⟨h2, ?_⟩
      rw [← h2, h1.run h, (h.st _).dead hd, h.emb_pole]
    have hd : (runOf k v c (stg k v c (j + 1))).state.done = false := by simpa using hd
    obtain ⟨n, h2, -, h3, h4⟩ := idx_last hN hj hd
    obtain ⟨Z, hZ⟩ := h.piece hA h4 h3 hj
    left
    rw [h1.run h]
    have h5 := stg_idx hN (Nat.succ_le_of_lt hj) hd
    rw [h2] at h5 hd ⊢
    exact hZ.hit hd (by rw [h3, h5]; exact Nat.lt_succ_self j)
  · intro t ht hp
    obtain ⟨-, h2, h3⟩ := h.way_facts N
    have h4 : (way k r v c N).run t ∈ (way k r v c N).trace := ⟨t, ht, rfl⟩
    rw [h3, hp] at h4
    obtain ⟨p, hp', h5⟩ := h4
    have h6 : p = pole := h.emb_inj (h.inSeen N hp') (Or.inr (Or.inl rfl)) (h5.trans h.emb_pole.symm)
    subst h6
    have hd : (runOf k v c N).state.done = true := by
      by_contra hd
      exact ((h.st N).live (by simpa using hd)).1.geo.fin hp'
    refine hs ht N43_4Fin.mem1 (hp.trans ?_)
    rw [show (way k r v c N).run 1 = (way k r v c N).finish from rfl, h2, (h.st N).dead hd, h.emb_pole]

end IGBlueprint.Lib.N47_3Fin
