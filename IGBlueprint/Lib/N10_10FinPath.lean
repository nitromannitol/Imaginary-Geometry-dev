import IGBlueprint.S10CutsData

/-!
# Node 10.10: paths in the lattice of sites

A path to the site `y` is read backwards as a word in four letters: `0` is a unit step up at a bad site, the letters `1, 2, 3` are the steps down.
`Ok b y w`: the word `w` is a path from height zero to `y` for the mask `b`. `exists_word`: a reachable site has a path without repeated
sites. `cut_long`, `limit_long`: a high cut, or a cut which is not seen in a window, has a long path.
-/

set_option autoImplicit false
noncomputable section

open Set
open scoped Classical

namespace IGBlueprint.Lib.N10_10Fin

open IGBlueprint

/-- The site before `y`. -/
def back : Fin 4 → Site → Site
  | 0, y => (y.1, y.2 - 1)
  | 1, y => (y.1 - 1, y.2 + 1)
  | 2, y => (y.1, y.2 + 1)
  | 3, y => (y.1 + 1, y.2 + 1)

/-- The word is a path from height zero to the site. -/
def Ok (b : BadMask) : Site → List (Fin 4) → Prop
  | y, [] => y.2 = 0
  | y, a :: w => (a = 0 → 1 ≤ y.2 ∧ b (back 0 y) = true) ∧ Ok b (back a y) w

/-- The sites of the path. -/
def verts : Site → List (Fin 4) → List Site
  | y, [] => [y]
  | y, a :: w => y :: verts (back a y) w

/-- The bad sites used by the path. -/
def bads : Site → List (Fin 4) → List Site
  | _, [] => []
  | y, a :: w => if a = 0 then back 0 y :: bads (back a y) w else bads (back a y) w

theorem back_move {b : BadMask} {x y : Site} (h : b.move x y) :
    ∃ a, back a y = x ∧ (a = 0 → 1 ≤ y.2 ∧ b (back 0 y) = true) := by
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
    exact ⟨0, rfl, fun _ => ⟨by simp, h1⟩⟩
  · simp only at h1 h2
    subst h1
    rw [abs_le] at h2
    obtain h | h | h : x1 = y1 - 1 ∨ x1 = y1 ∨ x1 = y1 + 1 := by omega
    · exact ⟨1, by rw [h]; rfl, fun h => absurd h (by decide)⟩
    · exact ⟨2, by rw [h]; rfl, fun h => absurd h (by decide)⟩
    · exact ⟨3, by rw [h]; rfl, fun h => absurd h (by decide)⟩

theorem move_back {b : BadMask} {y : Site} {a : Fin 4} (h : a = 0 → 1 ≤ y.2 ∧ b (back 0 y) = true) :
    b.move (back a y) y := by
  obtain ⟨y1, y2⟩ := y
  fin_cases a
  · obtain ⟨h1, h2⟩ := h rfl
    refine Or.inl ⟨h2, ?_⟩
    show (y1, y2) = (y1, y2 - 1 + 1)
    rw [Nat.sub_add_cancel h1]
  · exact Or.inr ⟨rfl, by show |y1 - 1 - y1| ≤ 1; rw [abs_le]; omega⟩
  · exact Or.inr ⟨rfl, by show |y1 - y1| ≤ 1; simp⟩
  · exact Or.inr ⟨rfl, by show |y1 + 1 - y1| ≤ 1; rw [abs_le]; omega⟩

theorem reachable_of_ok {b : BadMask} : ∀ {w : List (Fin 4)} {y : Site}, Ok b y w → b.reachable y
  | [], y, h => ⟨y.1, by rw [show ((y.1, 0) : Site) = y from Prod.ext rfl (Eq.symm h)]⟩
  | a :: _, _, h => by
    obtain ⟨i, hi⟩ := reachable_of_ok h.2
    exact ⟨i, hi.tail (move_back h.1)⟩

theorem ok_of_reachable {b : BadMask} {y : Site} (h : b.reachable y) : ∃ w, Ok b y w := by
  obtain ⟨i, hi⟩ := h
  induction hi with
  | refl => exact ⟨[], rfl⟩
  | tail _ hm ih =>
    obtain ⟨w, hw⟩ := ih
    obtain ⟨a, rfl, ha⟩ := back_move hm
    exact ⟨a :: w, ha, hw⟩

theorem reachable_iff {b : BadMask} {y : Site} : b.reachable y ↔ ∃ w, Ok b y w :=
  ⟨ok_of_reachable, fun ⟨_, h⟩ => reachable_of_ok h⟩

theorem ok_tail {b : BadMask} {y : Site} : ∀ {w : List (Fin 4)} {z : Site}, Ok b z w → y ∈ verts z w →
    ∃ w', Ok b y w' ∧ w'.length ≤ w.length
  | [], z, h, hy => by
    obtain rfl : y = z := by simpa [verts] using hy
    exact ⟨[], h, le_rfl⟩
  | a :: w, z, h, hy => by
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨a :: w, h, le_rfl⟩
    · obtain ⟨w', h1, h2⟩ := ok_tail h.2 hy
      exact ⟨w', h1, h2.trans (by simp)⟩

/-- A shortest path has no repeated site. -/
theorem nodup_of_min {b : BadMask} : ∀ {w : List (Fin 4)} {y : Site}, Ok b y w →
    (∀ w', Ok b y w' → w.length ≤ w'.length) → (verts y w).Nodup
  | [], _, _, _ => by simp [verts]
  | a :: w, y, h, hm => by
    refine List.nodup_cons.2 ⟨fun hy => ?_, nodup_of_min h.2 fun w' hw' => ?_⟩
    · obtain ⟨w', h1, h2⟩ := ok_tail h.2 hy
      have := hm w' h1
      simp only [List.length_cons] at this
      omega
    · have := hm (a :: w') ⟨h.1, hw'⟩
      simpa using this

/-- **Loops are erased.** -/
theorem exists_word {b : BadMask} {y : Site} (h : b.reachable y) : ∃ w, Ok b y w ∧ (verts y w).Nodup := by
  have hex : ∃ n, ∃ w, Ok b y w ∧ w.length = n := by
    obtain ⟨w, hw⟩ := ok_of_reachable h
    exact ⟨_, w, hw, rfl⟩
  obtain ⟨w, hw, hn⟩ := Nat.find_spec hex
  exact ⟨w, hw, nodup_of_min hw fun w' hw' => hn ▸ Nat.find_min' hex ⟨w', hw', rfl⟩⟩

theorem bads_sub : ∀ {w : List (Fin 4)} {y s : Site}, s ∈ bads y w → s ∈ (verts y w).tail
  | [], _, _, h => by simp [bads] at h
  | a :: w, y, s, h => by
    show s ∈ verts (back a y) w
    have hh : ∀ (z : Site) (w : List (Fin 4)), z ∈ verts z w := fun z w => by cases w <;> simp [verts]
    unfold bads at h
    split_ifs at h with ha
    · rcases List.mem_cons.1 h with rfl | h
      · rw [ha]; exact hh _ _
      · exact List.mem_of_mem_tail (bads_sub h)
    · exact List.mem_of_mem_tail (bads_sub h)

theorem bads_nodup : ∀ {w : List (Fin 4)} {y : Site}, (verts y w).Nodup → (bads y w).Nodup
  | [], _, _ => by simp [bads]
  | a :: w, y, h => by
    have h2 := (List.nodup_cons.1 h).2
    unfold bads
    split_ifs with ha
    · refine List.nodup_cons.2 ⟨fun hs => ?_, bads_nodup h2⟩
      have h3 := bads_sub hs
      rw [ha] at h3 h2
      cases w with
      | nil => simp [verts] at h3
      | cons a' w => exact (List.nodup_cons.1 h2).1 h3
    · exact bads_nodup h2

theorem ok_bads {b : BadMask} : ∀ {w : List (Fin 4)} {y : Site}, Ok b y w → ∀ s ∈ bads y w, b s = true
  | [], _, _, s, h => by simp [bads] at h
  | a :: w, y, h, s, hs => by
    unfold bads at hs
    split_ifs at hs with ha
    · rcases List.mem_cons.1 hs with rfl | hs
      · exact (h.1 ha).2
      · exact ok_bads h.2 s hs
    · exact ok_bads h.2 s hs

/-- At least half of the steps are at bad sites. -/
theorem ok_count {b : BadMask} : ∀ {w : List (Fin 4)} {y : Site}, Ok b y w →
    y.2 + w.length = 2 * (bads y w).length
  | [], y, h => by simp [bads, show y.2 = 0 from h]
  | a :: w, y, h => by
    have ih := ok_count h.2
    unfold bads
    split_ifs with ha
    · have h1 := (h.1 ha).1
      subst ha
      have e : (back 0 y).2 = y.2 - 1 := rfl
      rw [e] at ih
      simp only [List.length_cons]
      omega
    · have e : (back a y).2 = y.2 + 1 := by fin_cases a <;> first | exact absurd rfl ha | rfl
      rw [e] at ih
      simp only [List.length_cons]
      omega

theorem bads_le : ∀ {w : List (Fin 4)} {y : Site}, (bads y w).length ≤ w.length
  | [], _ => by simp [bads]
  | a :: w, y => by
    have := bads_le (w := w) (y := back a y)
    unfold bads
    split_ifs <;> simp only [List.length_cons] <;> omega

theorem ok_height {b : BadMask} {w : List (Fin 4)} {y : Site} (h : Ok b y w) : y.2 ≤ w.length := by
  have := ok_count h
  have := bads_le (w := w) (y := y)
  omega

/-- A path of length at most `m` sees only the sites in the window. -/
theorem ok_window {b b' : BadMask} {j : ℤ} {m : ℕ} (hb : ∀ s : Site, |s.1 - j| ≤ m → s.2 ≤ m → b s = true → b' s = true) :
    ∀ {w : List (Fin 4)} {y : Site}, Ok b y w → |y.1 - j| + w.length ≤ m → Ok b' y w
  | [], _, h, _ => h
  | a :: w, y, h, hm => by
    have hh := ok_height h.2
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hm
    have hw : (0 : ℤ) ≤ w.length := Int.natCast_nonneg _
    have h0 := abs_nonneg (y.1 - j)
    refine ⟨fun ha => ⟨(h.1 ha).1, hb _ ?_ ?_ (h.1 ha).2⟩, ok_window hb h.2 ?_⟩
    · show |y.1 - j| ≤ m
      omega
    · subst ha
      omega
    · have : |(back a y).1 - j| ≤ |y.1 - j| + 1 := by
        fin_cases a
        · show |y.1 - j| ≤ _; omega
        · show |y.1 - 1 - j| ≤ _
          rw [show y.1 - 1 - j = (y.1 - j) - 1 by ring]
          exact (abs_sub _ _).trans (by simp)
        · show |y.1 - j| ≤ _; omega
        · show |y.1 + 1 - j| ≤ _
          rw [show y.1 + 1 - j = (y.1 - j) + 1 by ring]
          exact (abs_add_le _ _).trans (by simp)
      omega

theorem ok_mono {b b' : BadMask} (hb : ∀ s, b s = true → b' s = true) : ∀ {w : List (Fin 4)} {y : Site}, Ok b y w → Ok b' y w
  | [], _, h => h
  | _ :: _, _, h => ⟨fun ha => ⟨(h.1 ha).1, hb _ (h.1 ha).2⟩, ok_mono hb h.2⟩

/-- There is a path of length at least `m`, without repeated sites, to the column `j`. -/
def Long (b : BadMask) (j : ℤ) (m : ℕ) : Prop :=
  ∃ (h : ℕ) (w : List (Fin 4)), m ≤ w.length ∧ Ok b (j, h) w ∧ (verts (j, h) w).Nodup

theorem Long.mono {b b' : BadMask} (hb : ∀ s, b s = true → b' s = true) {j : ℤ} {m : ℕ} (h : Long b j m) : Long b' j m := by
  obtain ⟨h, w, h1, h2, h3⟩ := h
  exact ⟨h, w, h1, ok_mono hb h2, h3⟩

theorem Long.anti {b : BadMask} {j : ℤ} {m m' : ℕ} (hm : m ≤ m') (h : Long b j m') : Long b j m := by
  obtain ⟨h, w, h1, h2, h3⟩ := h
  exact ⟨h, w, hm.trans h1, h2, h3⟩

theorem reach_zero (b : BadMask) (j : ℤ) : b.reachable (j, 0) := ⟨j, .refl⟩

theorem long_of_reach {b : BadMask} {j : ℤ} {h : ℕ} (hr : b.reachable (j, h)) : Long b j h := by
  obtain ⟨w, h1, h2⟩ := exists_word hr
  exact ⟨h, w, ok_height h1, h1, h2⟩

/-- The heights which can be reached are bounded. -/
def Fin' (b : BadMask) (j : ℤ) : Prop := BddAbove {i : ℕ | b.reachable (j, i)}

theorem fin_of_long {b : BadMask} {j : ℤ} {m : ℕ} (h : ¬ Long b j m) : Fin' b j := by
  refine ⟨m, fun i hi => ?_⟩
  by_contra hn
  obtain ⟨h', w, h1, h2⟩ := long_of_reach hi
  exact h ⟨h', w, (not_le.1 hn).le.trans h1, h2⟩

theorem cut_reach {b : BadMask} {j : ℤ} (h : Fin' b j) : b.reachable (j, b.cut j) :=
  Nat.sSup_mem ⟨0, reach_zero b j⟩ h

theorem le_cut {b : BadMask} {j : ℤ} (h : Fin' b j) {i : ℕ} (hi : b.reachable (j, i)) : i ≤ b.cut j :=
  le_csSup h hi

theorem cut_long {b : BadMask} {j : ℤ} {m : ℕ} (h : m ≤ b.cut j) : Long b j m := by
  by_contra hn
  obtain ⟨h', w, h1, h2⟩ := long_of_reach (cut_reach (fin_of_long hn))
  exact hn ⟨h', w, h.trans h1, h2⟩

/-- **The cut is seen in the window if there is no long path.** -/
theorem limit_long {b : BadMask} {j : ℤ} {m : ℕ} (h : (b.limitTo j m).cut j ≠ b.cut j) : Long b j m := by
  by_contra hn
  have hf := fin_of_long hn
  have hsub : ∀ s, b.limitTo j m s = true → b s = true := fun s hs => by
    unfold BadMask.limitTo at hs
    split_ifs at hs
    exact hs
  have hre : ∀ {y}, (b.limitTo j m).reachable y → b.reachable y := fun hy => by
    obtain ⟨w, hw⟩ := ok_of_reachable hy
    exact reachable_of_ok (ok_mono hsub hw)
  have hf' : Fin' (b.limitTo j m) j := hf.mono fun i hi => hre hi
  obtain ⟨w, h1, h2⟩ := exists_word (cut_reach hf)
  have h3 : w.length < m := by
    by_contra h4
    exact hn ⟨_, w, not_lt.1 h4, h1, h2⟩
  refine h (le_antisymm (le_cut hf (hre (cut_reach hf'))) (le_cut hf' (reachable_of_ok (ok_window (j := j) (m := m) ?_ h1 ?_))))
  · intro s hs1 hs2 hs
    unfold BadMask.limitTo
    rw [ite_eq_left ⟨hs1, hs2⟩]
    exact hs
  · show |j - j| + (w.length : ℤ) ≤ m
    simp only [sub_self, abs_zero, zero_add]
    exact_mod_cast h3.le

/-- **Finite cuts are good and move slowly.** -/
theorem safe_of_fin {b : BadMask} (h : ∀ j, Fin' b j) : b.safe := fun j => by
  have hstep : ∀ {i i' : ℤ}, |i - i'| ≤ 1 → b.cut i ≤ b.cut i' + 1 := fun {i i'} hi => by
    rcases Nat.eq_zero_or_pos (b.cut i) with h0 | h0
    · omega
    · obtain ⟨a, ha⟩ := cut_reach (h i)
      have h1 := le_cut (h i') (i := b.cut i - 1) ⟨a, ha.tail (Or.inr ⟨by show b.cut i = b.cut i - 1 + 1; omega, hi⟩)⟩
      omega
  refine ⟨?_, hstep (by simp), hstep (by simp)⟩
  by_contra hn
  obtain ⟨a, ha⟩ := cut_reach (h j)
  have := le_cut (h j) (i := b.cut j + 1) ⟨a, ha.tail (Or.inl ⟨by simpa using hn, rfl⟩)⟩
  omega

end IGBlueprint.Lib.N10_10Fin
