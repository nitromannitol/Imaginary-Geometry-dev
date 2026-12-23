import IGBlueprint.Lib.N9_4FinFac
import IGBlueprint.Lib.N7_2FinEnds

/-!
# Node 9.4: profiles with changed ends

`cum_word`: the partial sums of the words of a profile. `pmend`: change some ends of a profile.
`ref_pmend`: the reference law does not change. `dens_pmend`: the density.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N9_4Fin

open IGBlueprint IGBlueprint.Lib.N7_2Fin

/-- **The partial sums of the words of a profile.** -/
theorem cum_word {p : Profile} (hp : p.valid) {s : Side} (h : p.required s) (k : ℝ) (f : ℝ → ℝ) {r : ℝ}
    (hr : 0 ≤ r) : (p.wordFor k f).cum s r = avoid k + f ((p.wall s).val r) := by
  have hW := WP_req h
  obtain ⟨j, hj⟩ := initial (p := fun i => (WP p s).pos i) (WP_valid hp s).1 r
  have h2 : (WP p s).val r = vW (WP p s) j := by
    unfold Wall.val
    have h3 : ∀ i, (if (WP p s).pos i ≤ r then (WP p s).diff i else 0) =
        if i.castSucc < j then jmp (vW (WP p s)) i else 0 := fun i => by
      rw [jmp_vW]; exact if_congr (hj i) rfl rfl
    rw [Finset.sum_congr rfl fun i _ => h3 i, tele, vW_zero]; ring
  have h4 : ∀ j, valP p hp k f s j = avoid k + f (vW (WP p s) j) := fun j => by
    unfold valP gP; rw [ite_eq_left h]
  have h5 : (p.wordFor k f).cum s r = valP p hp k f s j := by
    rw [wordFor_eq hp, Shp.cum_eq _ _ _ hr]
    have h1 : ∀ i : Fin ((shpP p hp).n s), (if |(shpP p hp).x s i| ≤ r then jmp (valP p hp k f s) i else 0) =
        if i.castSucc < (show Fin ((shpP p hp).n s + 1) from j) then jmp (valP p hp k f s) i else 0 := fun i => by
      rw [show |(shpP p hp).x s i| = (WP p s).pos i from abs_xW (WP_valid hp s) s i]
      exact if_congr (hj i) rfl rfl
    rw [Finset.sum_congr rfl fun i _ => h1 i, tele]
    exact add_sub_cancel _ _
  refine h5.trans ((h4 j).trans ?_)
  rw [← h2, hW]

/-- Profiles with the same absolute displacements have the same reference law. -/
theorem ref_congr {k : ℝ} (hk : 0 < k) {p q : Profile} (hp : p.valid) (hq : q.valid) (h1 : p.one = none)
    (h2 : q.one = none) (h : ∀ s r, 0 ≤ r → |(p.wall s).val r| = |(q.wall s).val r|) :
    p.reference k = q.reference k := by
  have ho : ∀ {p : Profile}, p.valid → (p.protectedWord k).ordered := fun {p} hp => by
    unfold Profile.protectedWord; rw [wordFor_eq hp]; exact Shp.ordered _ _
  refine N14_1.chordal_eq_of_cum hk (ho hp) (ho hq) fun s r hr => ?_
  unfold Profile.protectedWord
  rw [cum_word hp (Or.inl h1) k _ hr, cum_word hq (Or.inl h2) k _ hr]
  simp only [h s r hr]

/-! ### The changed walls -/

theorem steps_cut {u : Wall} {a b : ℝ} (h : u.endCuts a b) :
    (∀ m ∈ u.steps, a < m.1) ∧ ∀ m ∈ u.steps, m.1 < b := by
  constructor <;> intro m hm <;> obtain ⟨i, rfl⟩ := List.get_of_mem hm
  · exact (h.2.2 i).1
  · exact (h.2.2 i).2

theorem changeBottom_val {u : Wall} {a : ℝ} (ha : ∀ m ∈ u.steps, a < m.1) (r : ℝ) :
    (u.changeBottom a).val r = if a ≤ r then u.val r else -u.bottom := by
  rw [val_eq, val_eq]
  simp only [Wall.changeBottom, List.map_cons, List.sum_cons]
  split_ifs with h
  · ring
  · rw [List.map_congr_left (g := fun _ => (0 : ℝ)) fun m hm => ite_eq_right
      (not_le.2 ((not_le.1 h).trans (ha m hm)))]
    simp

theorem changeTop_val {u : Wall} {b : ℝ} (hb : ∀ m ∈ u.steps, m.1 < b) (r : ℝ) :
    (u.changeTop b).val r = if b ≤ r then -u.top else u.val r := by
  rw [val_eq, val_eq]
  simp only [Wall.changeTop, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero]
  split_ifs with h
  · rw [List.map_congr_left (g := Prod.snd) fun m hm => ite_eq_left ((hb m hm).le.trans h), top_eq]
    ring
  · ring

theorem low_val {u : Wall} {r : ℝ} (h : ∀ m ∈ u.steps, r < m.1) : u.val r = u.bottom := by
  rw [val_eq, List.map_congr_left (g := fun _ => (0 : ℝ)) fun m hm => ite_eq_right (not_le.2 (h m hm))]
  simp

theorem high_val {u : Wall} {r : ℝ} (h : ∀ m ∈ u.steps, m.1 ≤ r) : u.val r = u.top := by
  rw [val_eq, List.map_congr_left (g := Prod.snd) fun m hm => ite_eq_left (h m hm), top_eq]

theorem changeBottom_abs {u : Wall} {a : ℝ} (ha : ∀ m ∈ u.steps, a < m.1) (r : ℝ) :
    |(u.changeBottom a).val r| = |u.val r| := by
  rw [changeBottom_val ha]
  split_ifs with h
  · rfl
  · rw [low_val fun m hm => (not_le.1 h).trans (ha m hm), abs_neg]

theorem changeTop_abs {u : Wall} {b : ℝ} (hb : ∀ m ∈ u.steps, m.1 < b) (r : ℝ) :
    |(u.changeTop b).val r| = |u.val r| := by
  rw [changeTop_val hb]
  split_ifs with h
  · rw [high_val fun m hm => (hb m hm).le.trans h, abs_neg]
  · rfl

theorem cb_steps {u : Wall} {a b : ℝ} (hab : a < b) (hb : ∀ m ∈ u.steps, m.1 < b) :
    ∀ m ∈ (u.changeBottom a).steps, m.1 < b := fun m hm => by
  rcases List.mem_cons.1 hm with rfl | h
  · exact hab
  · exact hb m h

theorem changeBottom_valid {u : Wall} (hu : u.valid) {a : ℝ} (h0 : 0 < a) (ha : ∀ m ∈ u.steps, a < m.1) :
    (u.changeBottom a).valid := by
  rw [N7_3Fin.valid_iff] at hu ⊢
  refine ⟨List.pairwise_cons.2 ⟨fun m hm => ha m hm, hu.1⟩, fun m hm => ?_⟩
  rcases List.mem_cons.1 hm with rfl | hm
  · exact h0
  · exact hu.2 m hm

theorem changeTop_valid {u : Wall} (hu : u.valid) {b : ℝ} (h0 : 0 < b) (hb : ∀ m ∈ u.steps, m.1 < b) :
    (u.changeTop b).valid := by
  rw [N7_3Fin.valid_iff] at hu ⊢
  refine ⟨List.pairwise_append.2 ⟨hu.1, List.pairwise_singleton _ _, fun m hm x hx => ?_⟩, fun m hm => ?_⟩
  · rw [List.mem_singleton.1 hx]; exact hb m hm
  · rcases List.mem_append.1 hm with hm | hm
    · exact hu.2 m hm
    · rw [List.mem_singleton.1 hm]; exact h0

theorem mend_facts {u : Wall} (hu : u.valid) {a b : ℝ} (h : u.endCuts a b) (fb ft : Bool) :
    (mend fb ft a b u).valid ∧ (∀ r, |(mend fb ft a b u).val r| = |u.val r|) ∧
      (mend fb ft a b u).steps.length ≤ u.steps.length + 2 := by
  obtain ⟨ha, hb⟩ := steps_cut h
  have hb' := cb_steps h.2.1 hb
  cases fb <;> cases ft <;> simp only [mend, ite_true, ite_false, Bool.false_eq_true]
  · exact ⟨hu, fun _ => trivial, by omega⟩
  · exact ⟨changeTop_valid hu (h.1.trans h.2.1) hb, changeTop_abs hb, by simp [Wall.changeTop]⟩
  · exact ⟨changeBottom_valid hu h.1 ha, changeBottom_abs ha, by simp [Wall.changeBottom]⟩
  · refine ⟨changeTop_valid (changeBottom_valid hu h.1 ha) (h.1.trans h.2.1) hb',
      fun r => (changeTop_abs hb' r).trans (changeBottom_abs ha r), by simp [Wall.changeTop, Wall.changeBottom]⟩

/-! ### The changed profiles -/

/-- Change some ends of a profile. -/
def pmend (p : Profile) (fb ft : Side → Bool) (a b : Side → ℝ) : Profile :=
  ⟨fun s => mend (fb s) (ft s) (a s) (b s) (p.wall s), p.one, p.r⟩

theorem cutoff_eq (p : Profile) (a b : Side → ℝ) : p.cutoff a b =
    pmend p (fun s => decide ((p.wall s).bottom < 0)) (fun s => decide ((p.wall s).top < 0)) a b := by
  unfold Profile.cutoff pmend
  simp only [repair_eq]

variable {p : Profile} {fb ft : Side → Bool} {a b : Side → ℝ}

theorem pmend_valid (hp : p.valid) (h : ∀ s, (p.wall s).endCuts (a s) (b s)) : (pmend p fb ft a b).valid :=
  ⟨fun s => (mend_facts (hp.1 s) (h s) _ _).1, hp.2⟩

theorem ref_pmend {k : ℝ} (hk : 0 < k) (hp : p.valid) (h1 : p.one = none)
    (h : ∀ s, (p.wall s).endCuts (a s) (b s)) : (pmend p fb ft a b).reference k = p.reference k :=
  ref_congr hk (pmend_valid hp h) hp h1 h1 fun s r _ => (mend_facts (hp.1 s) (h s) _ _).2.1 r

theorem pmend_bounded {n : ℕ} {B : ℝ} (hp : p.valid) (hb : p.bounded n B)
    (h : ∀ s, (p.wall s).endCuts (a s) (b s)) : (pmend p fb ft a b).bounded (n + 2) B := fun s => by
  obtain ⟨-, h2, h3⟩ := mend_facts (hp.1 s) (h s) (fb s) (ft s)
  exact ⟨h3.trans (by have := (hb s).1; omega), fun r hr => by
    show |(mend _ _ _ _ _).val r| ≤ B
    rw [h2]; exact (hb s).2 r hr⟩

theorem exists_bounded (p : Profile) : ∃ (n : ℕ) (B : ℝ), 0 ≤ B ∧ p.bounded n B := by
  have hw : ∀ (u : Wall) (r : ℝ), |u.val r| ≤ |u.bottom| + ∑ i, |u.diff i| := fun u r => by
    unfold Wall.val
    refine (abs_add_le _ _).trans (add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => ?_)))
    split_ifs
    · exact le_rfl
    · simp
  refine ⟨max (p.wall .left).steps.length (p.wall .right).steps.length,
    max (|(p.wall .left).bottom| + ∑ i, |(p.wall .left).diff i|)
      (|(p.wall .right).bottom| + ∑ i, |(p.wall .right).diff i|),
    le_max_of_le_left (by positivity), fun s => ?_⟩
  cases s
  · exact ⟨le_max_left _ _, fun r _ => (hw _ r).trans (le_max_left _ _)⟩
  · exact ⟨le_max_right _ _, fun r _ => (hw _ r).trans (le_max_right _ _)⟩

/-- **The density of a profile with changed ends.** -/
theorem dens_pmend (h1 : p.one = none) (h : ∀ s, (p.wall s).endCuts (a s) (b s)) (k : ℝ) (c : Curve) :
    (pmend p fb ft a b).density k c = p.density k c *
      (eW k (fb .left) (ft .left) (a .left) (b .left) .left (p.wall .left) c *
        eW k (fb .right) (ft .right) (a .right) (b .right) .right (p.wall .right) c) *
      (eB k (fb .left) (ft .left) (a .left) (b .left) .left (p.wall .left) c *
        eB k (fb .right) (ft .right) (a .right) (b .right) .right (p.wall .right) c) := by
  unfold Profile.density
  rw [factor_wf (p := pmend p fb ft a b) h1, factor_wf (p := pmend p fb ft a b) h1, factor_wf h1, factor_wf h1]
  have e : ∀ s, wf k s ((pmend p fb ft a b).wall s) c = wf k s (p.wall s) c *
      eW k (fb s) (ft s) (a s) (b s) s (p.wall s) c * eB k (fb s) (ft s) (a s) (b s) s (p.wall s) c :=
    fun s => wf_mend k s (h s).2.1 (steps_cut (h s)).1 (steps_cut (h s)).2 _ _ c
  rw [e, e]; ring

end IGBlueprint.Lib.N9_4Fin
