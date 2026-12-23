import IGBlueprint.Lib.N56_4FinDefs
import IGBlueprint.Lib.N56_2FinWal
import IGBlueprint.Lib.N56_1FinCol

/-!
# Node 56.4: the last old wall at a contact

`Sd`: one wall `g` through `u` which is traced before the cut `0`, its side `S`, and the later sheets, which are on that side and visited after the
cut. `exists_sd`: at a contact of several sheets which is visited before and after the cut there is such a wall; the points of `g` with `j` later
sheets are the contacts with the wall `j` turns further.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N56_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (upSet downSet ProperLine SidePair)
open IGBlueprint.Lib.N55_1Fin (Bd Wl low_mono upp_anti side1 two_sheets a_band c_band wl_band)
open IGBlueprint.Lib.N56_2Fin (Sh deck_neg_iff two_at side_img)

variable {K ρ : ℝ} {a c : Passage} {d : InwardLift} {w : ℝ → ℝ} {u : ℂ}

/-- **The last old wall.** -/
structure Sd (a c : Passage) (d : InwardLift) (u : ℂ) (g : ℝ → ℂ) (S B : Set ℂ) (later : ℤ → Prop) (j : ℕ) : Prop where
  line : ProperLine g
  side : ∃ S', SidePair g S S'
  on : u ∈ range g
  vis : ∃ i, ¬ later i ∧ ∀ v ∈ range g, deck (-i) v ∈ Wl a c
  out : ∀ k v, v ∈ S → deck (-k) v ∈ Bd a c → later k
  inn : ∀ k v, later k → deck (-k) v ∈ upSet a.pos ∩ downSet c.pos → v ∈ S
  new : ∀ k ∈ Sh a c u, later k → deck (-k) u ∉ d.L '' Iic 0
  pre : ∀ k ∈ Sh a c u, ¬ later k → deck (-k) u ∉ d.L '' Ici 0
  many : ∀ v ∈ range g, ∀ F : Finset ℤ, F.card = j → (∀ k ∈ F, k ∈ Sh a c v ∧ later k) → v ∈ B
  less : ∀ v ∈ range g, v ∈ B → ∃ F : Finset ℤ, F.card = j ∧ ∀ k ∈ F, later k ∧ deck (-k) v ∈ Wl a c

theorem sh_conn (S : N48_4Fin.Str a c) (v : ℂ) : OrdConnected (Sh a c v) := by
  obtain ⟨n₀, n₁, hn⟩ := N55_1Fin.exists_sheets S v
  refine ⟨fun i hi j hj k hk => ?_⟩
  have h1 := Finset.mem_Icc.1 ((hn (-i)).1 hi)
  have h2 := Finset.mem_Icc.1 ((hn (-j)).1 hj)
  exact (hn (-k)).2 (Finset.mem_Icc.2 ⟨by linarith [hk.2], by linarith [hk.1]⟩)

/-- With two sheets, each sheet is on a wall. -/
theorem sh_wall (S : N48_4Fin.Str a c) {v : ℂ} (h : (Sh a c v).Nontrivial) {k : ℤ} (hk : k ∈ Sh a c v) : deck (-k) v ∈ Wl a c := by
  obtain ⟨F, hF⟩ := N55_1Fin.finset_of S v
  refine N55_1Fin.wall_of_two S v hF ?_ ((hF _).2 hk)
  obtain ⟨i, hi, j, hj, hij⟩ := h
  exact Finset.one_lt_card.2 ⟨-i, (hF _).2 hi, -j, (hF _).2 hj, fun h => hij (neg_injective h)⟩

theorem step_exists {Q : Set ℤ} (hQ : OrdConnected Q) {p : ℤ → Prop} {m n : ℤ} (hm : m ∈ Q) (hn : n ∈ Q) (hmn : m < n) (h1 : p m) (h2 : ¬ p n) :
    ∃ i, i ∈ Q ∧ i + 1 ∈ Q ∧ p i ∧ ¬ p (i + 1) := by
  by_contra hc
  push Not at hc
  have : ∀ k, m ≤ k → k ≤ n → p k := fun k hk => by
    induction k, hk using Int.leInduction with
    | base => exact fun _ => h1
    | succ k hk ih => exact fun h => hc k (hQ.out hm hn ⟨hk, by omega⟩) (hQ.out hm hn ⟨by omega, h⟩) (ih (by omega))
  exact h2 (this n hmn.le le_rfl)

theorem many_ge {F : Finset ℤ} {i : ℤ} {j : ℕ} (hj : 1 ≤ j) (hF : F.card = j) (h : ∀ k ∈ F, i < k) : ∃ k ∈ F, i + j ≤ k := by
  by_contra hc
  push Not at hc
  have h1 : F ⊆ Finset.Ioo i (i + j) := fun k hk => Finset.mem_Ioo.2 ⟨h k hk, hc k hk⟩
  have h2 := Finset.card_le_card h1
  rw [Int.card_Ioo, hF] at h2; omega

theorem mem_deck {f : ℝ → ℂ} {i : ℤ} {v : ℂ} : v ∈ range (deck i ∘ f) ↔ deck (-i) v ∈ range f := by
  rw [range_comp]; exact deck_neg_iff

theorem mem_up {f : ℝ → ℂ} (hf : ProperLine f) {i : ℤ} {v : ℂ} : v ∈ upSet (deck i ∘ f) ↔ deck (-i) v ∈ upSet f := by
  rw [← (side_img hf i).1]; exact deck_neg_iff

theorem mem_dn {f : ℝ → ℂ} (hf : ProperLine f) {i : ℤ} {v : ℂ} : v ∈ downSet (deck i ∘ f) ↔ deck (-i) v ∈ downSet f := by
  rw [← (side_img hf i).2]; exact deck_neg_iff

/-- The wall below the later sheets. -/
theorem sd_up (H : Lf K ρ a c d) {j : ℕ} (hj : 1 ≤ j) {i : ℤ} (h1 : i ∈ Sh a c u) (h2 : i + 1 ∈ Sh a c u)
    (hn : ∀ k ∈ Sh a c u, i < k → deck (-k) u ∉ d.L '' Iic 0) (hp : ∀ k ∈ Sh a c u, ¬ i < k → deck (-k) u ∉ d.L '' Ici 0) :
    Sd a c d u (deck i ∘ c.pos) (upSet (deck i ∘ c.pos)) (range (deck (i + j) ∘ a.pos)) (fun k => i < k) j := by
  have S := H.str
  obtain ⟨-, s, q⟩ := two_at S h1 h2
  have key : ∀ v ∈ range (deck i ∘ c.pos), i + j ∈ Sh a c v → (Sh a c v).Nontrivial ∧ ∀ k ∈ Ioc i (i + j), k ∈ Sh a c v := fun v hv h => by
    have h3 : i ∈ Sh a c v := c_band S v (mem_deck.1 hv)
    exact ⟨⟨i, h3, _, h, by omega⟩, fun k hk => (sh_conn S v).out h3 h ⟨hk.1.le, hk.2⟩⟩
  refine ⟨N77_2Fin.proper_deck S.lc i, ⟨_, .inl ⟨rfl, rfl⟩⟩, mem_deck.2 ⟨s, q⟩, ⟨i, lt_irrefl i, fun v hv => .inr (mem_deck.1 hv)⟩,
    fun k v h4 h5 => ?_, fun k v h4 h5 => ?_, hn, hp, fun v hv F hF h => ?_, fun v hv h => ?_⟩
  · by_contra h6
    exact upp_anti S v (show -i ≤ -k by omega) h5.2 ((mem_up S.lc).1 h4)
  · refine (mem_up S.lc).2 ?_
    by_contra h6
    exact upp_anti S v (show -k + 1 ≤ -i by omega) h6 (S.h2.2 ((side1 S.la (-k) v).1.2 h5.1))
  · obtain ⟨k, hk, h3⟩ := many_ge hj hF fun k hk => (h k hk).2
    have h4 : i ∈ Sh a c v := c_band S v (mem_deck.1 hv)
    have h5 : i + j ∈ Sh a c v := (sh_conn S v).out h4 (h k hk).1 ⟨by omega, h3⟩
    have h6 : i + j - 1 ∈ Sh a c v := (sh_conn S v).out h4 (h k hk).1 ⟨by omega, by omega⟩
    refine mem_deck.2 (two_sheets S v h5.1 ?_).1
    rw [show -(i + (j:ℤ)) + 1 = -(i + j - 1) by ring]; exact h6.2
  · obtain ⟨h3, h4⟩ := key v hv (a_band S v (mem_deck.1 h))
    exact ⟨Finset.Ioc i (i + j), by rw [Int.card_Ioc]; omega, fun k hk => ⟨(Finset.mem_Ioc.1 hk).1, sh_wall S h3 (h4 k (Finset.mem_Ioc.1 hk))⟩⟩

/-- The wall above the later sheets. -/
theorem sd_dn (H : Lf K ρ a c d) {j : ℕ} (hj : 1 ≤ j) {i : ℤ} (h1 : i ∈ Sh a c u) (h2 : i + 1 ∈ Sh a c u)
    (hn : ∀ k ∈ Sh a c u, k < i + 1 → deck (-k) u ∉ d.L '' Iic 0) (hp : ∀ k ∈ Sh a c u, ¬ k < i + 1 → deck (-k) u ∉ d.L '' Ici 0) :
    Sd a c d u (deck (i + 1) ∘ a.pos) (downSet (deck (i + 1) ∘ a.pos)) (range (deck (i + 1 - j) ∘ c.pos)) (fun k => k < i + 1) j := by
  have S := H.str
  obtain ⟨⟨s, q⟩, -⟩ := two_at S h1 h2
  have key : ∀ v ∈ range (deck (i + 1) ∘ a.pos), i + 1 - j ∈ Sh a c v → (Sh a c v).Nontrivial ∧ ∀ k ∈ Ico (i + 1 - j : ℤ) (i + 1), k ∈ Sh a c v :=
    fun v hv h => by
      have h3 : i + 1 ∈ Sh a c v := a_band S v (mem_deck.1 hv)
      exact ⟨⟨i + 1, h3, _, h, by omega⟩, fun k hk => (sh_conn S v).out h h3 ⟨hk.1, hk.2.le⟩⟩
  refine ⟨N77_2Fin.proper_deck S.la (i + 1), ⟨_, .inr ⟨rfl, rfl⟩⟩, mem_deck.2 ⟨s, q⟩, ⟨i + 1, lt_irrefl _, fun v hv => .inl (mem_deck.1 hv)⟩,
    fun k v h4 h5 => ?_, fun k v h4 h5 => ?_, hn, hp, fun v hv F hF h => ?_, fun v hv h => ?_⟩
  · by_contra h6
    exact low_mono S v (show -k ≤ -(i + 1) by omega) h5.1 ((mem_dn S.la).1 h4)
  · refine (mem_dn S.la).2 ?_
    by_contra h6
    refine low_mono S v (show -(i + 1) ≤ -k - 1 by omega) h6 ((side1 S.la (-k - 1) v).2.1 ?_)
    rw [sub_add_cancel]; exact S.h2.1 h5.2
  · obtain ⟨k, hk, h3⟩ := many_ge (F := F.image fun k => -k) (i := -(i + 1)) hj
      (by rw [Finset.card_image_of_injective _ neg_injective, hF]) fun k hk => by
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hk
        have := (h m hm).2; omega
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hk
    have h4 : i + 1 ∈ Sh a c v := a_band S v (mem_deck.1 hv)
    have h5 : i + 1 - j ∈ Sh a c v := (sh_conn S v).out (h m hm).1 h4 ⟨by omega, by omega⟩
    have h6 : i + 1 - j + 1 ∈ Sh a c v := (sh_conn S v).out (h m hm).1 h4 ⟨by omega, by omega⟩
    exact mem_deck.2 (two_at S h5 h6).2
  · obtain ⟨h3, h4⟩ := key v hv (c_band S v (mem_deck.1 h))
    exact ⟨Finset.Ico (i + 1 - j) (i + 1), by rw [Int.card_Ico]; omega,
      fun k hk => ⟨(Finset.mem_Ico.1 hk).2, sh_wall S h3 (h4 k (Finset.mem_Ico.1 hk))⟩⟩

/-- **The last old wall at a contact which is visited before and after the cut.** -/
theorem exists_sd (H : Lf K ρ a c d) {j : ℕ} (hj : 1 ≤ j) (hJ : j < bankJ K ρ) (hu : (Sh a c u).Nontrivial)
    {k l : ℤ} (hk : k ∈ Sh a c u) (hl : l ∈ Sh a c u) {s t : ℝ} (hs : s < 0) (ht : 0 < t) (es : d.L s = deck (-k) u) (et : d.L t = deck (-l) u)
    (h0 : ∀ m, d.L 0 ≠ deck m u) :
    ∃ (g b : ℝ → ℂ) (S : Set ℂ) (later : ℤ → Prop), Sd a c d u g S (range b) later j ∧ Cl (circleDimension K ρ j) g S b := by
  have hv : ∀ m, ∃ r, m ∈ Sh a c u → d.L r = deck (-m) u := fun m => by
    by_cases hm : m ∈ Sh a c u
    · obtain ⟨r, hr⟩ := H.wall _ (sh_wall H.str hu hm); exact ⟨r, fun _ => hr⟩
    · exact ⟨0, fun h => absurd h hm⟩
  choose T hT using hv
  have hne : ∀ m ∈ Sh a c u, T m ≠ 0 := fun m hm e => h0 (-m) (by rw [← hT m hm, e])
  have hk' : T k = s := H.once u hu k hk _ _ (hT k hk) es
  have hl' : T l = t := H.once u hu l hl _ _ (hT l hl) et
  have hiff : ∀ m ∈ Sh a c u, (deck (-m) u ∉ d.L '' Iic 0 ↔ 0 < T m) ∧ (deck (-m) u ∉ d.L '' Ici 0 ↔ T m < 0) := fun m hm => by
    constructor
    · constructor
      · intro h; by_contra hc; exact h ⟨T m, not_lt.1 hc, hT m hm⟩
      · rintro h ⟨r, hr, e⟩
        rw [H.once u hu m hm _ _ (hT m hm) e] at h; exact absurd h (not_lt.2 hr)
    · constructor
      · intro h; by_contra hc; exact h ⟨T m, not_lt.1 hc, hT m hm⟩
      · rintro h ⟨r, hr, e⟩
        rw [H.once u hu m hm _ _ (hT m hm) e] at h; exact absurd h (not_lt.2 hr)
  have hkl : k ≠ l := fun e => by rw [e] at hk'; rw [hl'] at hk'; linarith
  rcases H.mono u hu with hm | hm
  · have h1 : k < l := lt_of_le_of_ne (not_lt.1 fun h => by have := hm l k t s h et es; linarith) hkl
    obtain ⟨i, h2, h3, h4, h5⟩ := step_exists (sh_conn H.str u) (p := fun m => T m < 0) hk hl h1 (by rw [hk']; exact hs) (by rw [hl']; linarith)
    have h5' : 0 < T (i + 1) := lt_of_le_of_ne (not_lt.1 h5) (hne _ h3).symm
    refine ⟨_, _, _, _, sd_up H hj h2 h3 (fun m h6 h7 => (hiff m h6).1.2 ?_) (fun m h6 h7 => (hiff m h6).2.2 ?_), H.up i j hj hJ⟩
    · rcases eq_or_lt_of_le (show i + 1 ≤ m by omega) with e | h8
      · exact e ▸ h5'
      · exact h5'.trans (hm _ _ _ _ h8 (hT _ h3) (hT _ h6))
    · rcases eq_or_lt_of_le (show m ≤ i by omega) with e | h8
      · exact e ▸ h4
      · exact (hm _ _ _ _ h8 (hT _ h6) (hT _ h2)).trans h4
  · have h1 : l < k := lt_of_le_of_ne (not_lt.1 fun h => by have := hm k l s t h es et; linarith) hkl.symm
    obtain ⟨i, h2, h3, h4, h5⟩ := step_exists (sh_conn H.str u) (p := fun m => 0 < T m) hl hk h1 (by rw [hl']; exact ht) (by rw [hk']; linarith)
    have h5' : T (i + 1) < 0 := lt_of_le_of_ne (not_lt.1 h5) (hne _ h3)
    refine ⟨_, _, _, _, sd_dn H hj h2 h3 (fun m h6 h7 => (hiff m h6).1.2 ?_) (fun m h6 h7 => (hiff m h6).2.2 ?_), H.dn (i + 1) j hj hJ⟩
    · rcases eq_or_lt_of_le (show m ≤ i by omega) with e | h8
      · exact e ▸ h4
      · exact h4.trans (hm _ _ _ _ h8 (hT _ h6) (hT _ h2))
    · rcases eq_or_lt_of_le (show i + 1 ≤ m by omega) with e | h8
      · exact e ▸ h5'
      · exact (hm _ _ _ _ h8 (hT _ h3) (hT _ h6)).trans h5'

end IGBlueprint.Lib.N56_4Fin
