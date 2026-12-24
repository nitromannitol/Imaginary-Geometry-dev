import IGBlueprint.Lib.N77_2FinCor

/-!
# Node 78.1, `cx_mass`, `HeldPart`: translates of the held line in the plane

`f` is the lift of the held path, `g` the lift of the moving path between `f` and `f + 2πi`. `no_arc`: `f` has no common arc with another translate of itself. `near_zero`, `far_one`: a point of `f + 2πi m`
off the translates of `g`, which is a limit of points between `f` and `g` (between `g` and `f + 2πi`), has `m = 0` (`m = 1`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Mzc
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin
open IGBlueprint.Lib.N77_2Fin (Core proper_deck deck_comp below_trans)

variable {f g : ℝ → ℂ}

/-- Two translates of the held line have no common arc. -/
theorem arc_up (h : Core f g) {m : ℤ} (hm : 1 ≤ m) {s t : ℝ} (hst : s < t) : ¬ f '' Icc s t ⊆ range (deck m ∘ f) := by
  intro hs
  refine h.n1 s t hst ?_
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨v, hv⟩ := hs ⟨u, hu, rfl⟩
  have h1 := h.lo.down h.lf u
  have h2 := (h.hi.trans (below_deck h.lf (h.lo.trans h.hi) hm)).up (proper_deck h.lf m) v
  rw [hv] at h2
  by_contra hn
  have h3 : f u ∈ upSet g ∪ downSet g := by rw [h.lg.sides.2.2.2.1]; exact hn
  exact h3.elim h1 h2

/-- **No common arc, for two times.** -/
theorem no_arc (h : Core f g) {m : ℤ} {α β : ℝ → ℝ} {s t : ℝ} (hst : s < t) (ha : ContinuousOn α (Ioo s t)) (hb : ContinuousOn β (Ioo s t)) (hi : InjOn α (Ioo s t))
    (he : ∀ x ∈ Ioo s t, f (α x) = deck m (f (β x))) : m = 0 := by
  obtain ⟨x, hx1, hx2⟩ := exists_between hst
  obtain ⟨y, hy1, hy2⟩ := exists_between hx2
  have hx : x ∈ Ioo s t := ⟨hx1, hx2⟩
  have hy : y ∈ Ioo s t := ⟨hx1.trans hy1, hy2⟩
  have hsub : uIcc x y ⊆ Ioo s t := by
    rw [uIcc_of_le hy1.le]; exact fun z hz => ⟨hx1.trans_le hz.1, hz.2.trans_lt hy2⟩
  have key : ∀ {α β : ℝ → ℝ} {m : ℤ}, ContinuousOn α (Ioo s t) → α x ≠ α y → (∀ x ∈ Ioo s t, f (α x) = deck m (f (β x))) → ¬ 1 ≤ m := by
    intro α β m ha hne he hm
    refine arc_up h hm (min_lt_max.2 hne) ?_
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨z, hz, rfl⟩ := intermediate_value_uIcc (ha.mono hsub) (show u ∈ uIcc (α x) (α y) from hu)
    exact ⟨β z, (he z (hsub hz)).symm⟩
  have h1 := key ha (fun e => hy1.ne (hi hx hy e)) he
  have h2 : ¬ 1 ≤ -m := by
    refine key (α := β) (β := α) hb (fun e => hy1.ne (hi hx hy (h.lf.inj ?_))) fun x hx => ?_
    · rw [he x hx, he y hy, e]
    · rw [he x hx]; simp only [deck]; push_cast; ring
  omega

/-- The strip of the index `m` between two translates of `g`. -/
def strip (g : ℝ → ℂ) (m : ℤ) : Set ℂ := upSet (deck (m - 1) ∘ g) ∩ downSet (deck m ∘ g)

theorem strip_one (h : Core f g) {m n : ℤ} {z : ℂ} (hm : z ∈ strip g m) (hn : z ∈ strip g n) : m = n := by
  have hg1 : Below g (deck 1 ∘ g) := h.hi.trans (below_trans h.lf h.lg h.lo 1)
  have key : ∀ {m n : ℤ}, z ∈ strip g m → z ∈ strip g n → ¬ m < n := fun {m n} hm hn hlt => by
    have h1 := (below_deck h.lg hg1 (show m ≤ n - 1 by omega)).1 hm.2
    exact disjoint_left.1 (proper_deck h.lg (n - 1)).sides.2.2.1 hn.1 h1
  exact le_antisymm (not_lt.1 (key hn hm)) (not_lt.1 (key hm hn))

/-- A point off the translates of `g`: on one of the two sides. -/
theorem side_of (hg : ProperLine g) {z : ℂ} {k : ℤ} (hz : z ∉ range (deck k ∘ g)) : z ∈ upSet (deck k ∘ g) ∨ z ∈ downSet (deck k ∘ g) := by
  have h3 : z ∈ upSet (deck k ∘ g) ∪ downSet (deck k ∘ g) := by rw [(proper_deck hg k).sides.2.2.2.1]; exact hz
  exact h3

theorem mem_strip (h : Core f g) {m : ℤ} {r : ℝ} (hz : ∀ k : ℤ, deck m (f r) ∉ range (deck k ∘ g)) : deck m (f r) ∈ strip g m := by
  have h2 := below_trans h.lg (proper_deck h.lf 1) h.hi (m - 1)
  rw [deck_comp, sub_add_cancel] at h2
  exact ⟨(side_of h.lg (hz _)).resolve_right (h2.up (proper_deck h.lf m) r),
    (side_of h.lg (hz _)).resolve_left ((below_trans h.lf h.lg h.lo m).down (proper_deck h.lf m) r)⟩

/-- **The limit from the side between `f` and `g` is on `f`.** -/
theorem near_zero (h : Core f g) {m : ℤ} {r : ℝ} (hz : ∀ k : ℤ, deck m (f r) ∉ range (deck k ∘ g)) (h1 : deck m (f r) ∈ closure (upSet f ∩ downSet g)) : m = 0 := by
  refine strip_one h (mem_strip h hz) ⟨(side_of h.lg (hz _)).resolve_right fun hd => ?_, (side_of h.lg (hz _)).resolve_left fun hu => ?_⟩
  · have h2 := below_trans h.lg (proper_deck h.lf 1) h.hi (-1)
    rw [deck_comp, neg_add_cancel, deck_zero_comp] at h2
    exact (mem_closure_upSet h.lf).1 (closure_mono inter_subset_left h1) (h2.1 (by simpa using hd))
  · rw [deck_zero_comp] at hu
    exact (mem_closure_downSet h.lg).1 (closure_mono inter_subset_right h1) hu

/-- **The limit from the side between `g` and `f + 2πi` is on `f + 2πi`.** -/
theorem far_one (h : Core f g) {m : ℤ} {r : ℝ} (hz : ∀ k : ℤ, deck m (f r) ∉ range (deck k ∘ g)) (h1 : deck m (f r) ∈ closure (upSet g ∩ downSet (deck 1 ∘ f))) : m = 1 := by
  refine strip_one h (mem_strip h hz) ⟨(side_of h.lg (hz _)).resolve_right fun hd => ?_, (side_of h.lg (hz _)).resolve_left fun hu => ?_⟩
  · rw [sub_self, deck_zero_comp] at hd
    exact (mem_closure_upSet h.lg).1 (closure_mono inter_subset_left h1) hd
  · exact (mem_closure_downSet (proper_deck h.lf 1)).1 (closure_mono inter_subset_right h1) ((below_trans h.lf h.lg h.lo 1).2 hu)

end IGBlueprint.Lib.N78_Mzc
