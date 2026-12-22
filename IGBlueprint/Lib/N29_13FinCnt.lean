import IGBlueprint.Lib.N29_13FinDefs
import IGBlueprint.Lib.N29_13FinUpw
import IGBlueprint.Lib.N29_13FinExt

/-!
# Node 29.13: the count of the crossings of a path with its translates

`one_deck`: a path crosses each of its translates at most once. `countStep`: the number of the translates which can be crossed
bounds the number of the crossings.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N29_13Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
  IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet SidePair)

variable {k r : ℝ} {T : Set ℝ} {l : ℝ → ℝ → ℂ} {u₀ : ℂ} {z : ℝ → ℂ}

theorem deck_neg {i : ℤ} {x y : ℂ} (h : x = deck i y) : y = deck (-i) x := by
  rw [h, deck_eq, deck_eq]; push_cast; ring

/-- A line between the path and its translate prevents crossings. -/
theorem no_deck {f : ℝ → ℂ} (hf : ProperLine f) {S S' : Set ℂ} (hS : SidePair f S S') (hz : Continuous z) {i : ℤ}
    (h1 : ∀ t, z t ∈ closure S') (h2 : ∀ t, deck i (z t) ∈ closure S) {s t : ℝ} (hst : z s = deck i (z t)) :
    ¬ XP (ex z) (ex z) s t :=
  (no_early (τ := s + 1) hf hS hz (fun r _ => h1 r) h2 hst (by linarith)).1

/-- The crossings of the path with one translate, in both orders. -/
def Dk (z : ℝ → ℂ) (i : ℤ) : Set (ℝ × ℝ) := {q | z q.1 = deck i (z q.2) ∧ XP (ex z) (ex z) q.1 q.2}

/-- Beyond an exit line for the positive or the negative translates. -/
theorem one_exit (h : Scn k r T l u₀ z) {t : ℝ} (ht : t ∈ T) {S S' : Set ℂ} (hS : SidePair (l t) S S')
    (h0 : u₀ ∈ S') (hex : ∃ s, z s ∈ S) {i : ℤ} (hi0 : i ≠ 0) (hir : |(i : ℝ)| * r < period k)
    (hi : ∀ s, deck i (z s) ∈ closure S) : (Dk z i).Subsingleton ∧ (Dk z (-i)).Subsingleton := by
  have hl := h.grid.line t ht
  obtain ⟨D, hD⟩ := h.line t ht
  obtain ⟨-, hS'o, -, -⟩ := hS.props hl
  obtain ⟨τ, h1, h2, h3⟩ := exists_last hl h.cont hS
    (fun _ _ _ a b c d e => no_return hl h.cont h.arc hD hS a b c d e) (h.bot.eventually (hS'o.mem_nhds h0)) hex
  obtain ⟨D', hD'⟩ := h.self i hi0 hir
  have key := one_tail hl hS h.cont h.arc h1 h2 h3 h.loop h.unb hi hD'
  constructor
  · intro q hq q' hq'
    exact key ⟨hq.1, Or.inl hq.2⟩ ⟨hq'.1, Or.inl hq'.2⟩
  · rintro ⟨s, t⟩ hq ⟨s', t'⟩ hq'
    have e1 : z t = deck i (z s) := by simpa using deck_neg hq.1
    have e2 : z t' = deck i (z s') := by simpa using deck_neg hq'.1
    have h4 := key (show (t, s) ∈ _ from ⟨e1, Or.inr hq.2⟩) (show (t', s') ∈ _ from ⟨e2, Or.inr hq'.2⟩)
    obtain ⟨h5, h6⟩ := Prod.mk.inj h4
    rw [h5, h6]

/-- **One crossing with each translate.** -/
theorem one_deck (h : Scn k r T l u₀ z) {i : ℤ} (hi0 : i ≠ 0) (hir : |(i : ℝ)| * r < period k) :
    (Dk z i).Subsingleton := by
  obtain ⟨t₁, a1, t₂, a2, h12, hgap, hU, hD⟩ := exists_strip h.grid h.dense h.start
  have l1 := h.grid.line t₁ a1
  have l2 := h.grid.line t₂ a2
  have hup := h.grid.up a1 a2 h12.le
  have hdn := h.grid.mono t₁ a1 t₂ a2 h12.le
  obtain ⟨o1, -, d1, -⟩ := l1.sides
  obtain ⟨-, o2, d2, -⟩ := l2.sides
  have s1 : SidePair (l t₁) (downSet (l t₁)) (upSet (l t₁)) := Or.inr ⟨rfl, rfl⟩
  have s2 : SidePair (l t₂) (upSet (l t₂)) (downSet (l t₂)) := Or.inl ⟨rfl, rfl⟩
  obtain ⟨D₁, hD₁⟩ := h.line t₁ a1
  obtain ⟨D₂, hD₂⟩ := h.line t₂ a2
  have b1 : ∀ᶠ s in atBot, z s ∈ upSet (l t₁) := h.bot.eventually (o1.mem_nhds hU)
  have b2 : ∀ᶠ s in atBot, z s ∈ downSet (l t₂) := h.bot.eventually (o2.mem_nhds hD)
  have n1 := fun x y w a b => no_return (r₁ := x) (r₂ := y) (r₃ := w) l1 h.cont h.arc hD₁ s1 a b
  have n2 := fun x y w a b => no_return (r₁ := x) (r₂ := y) (r₃ := w) l2 h.cont h.arc hD₂ s2 a b
  -- the path does not leave through both lines
  have hboth : (∃ s, z s ∈ upSet (l t₂)) → ∀ s, z s ∉ downSet (l t₁) := by
    rintro ⟨s, hs⟩ s' hs'
    obtain ⟨q, ⟨⟨c1, c2⟩, c3⟩, c4⟩ :=
      (((b1.and b2).and (eventually_lt_atBot s)).and (eventually_lt_atBot s')).exists
    rcases lt_trichotomy s s' with e | e | e
    · exact n2 q s s' c3 e c2 hs (hdn hs')
    · subst e; exact Set.disjoint_left.1 d2 hs (hdn hs')
    · exact n1 q s' s c4 e c1 hs' (hup hs)
  have hneg : |((-i : ℤ) : ℝ)| * r < period k := by push_cast; rwa [abs_neg]
  have hdk := fun (j : ℤ) x => deck_side (i := j) (x := x) h.grid a1 a2 hgap
  by_cases e2 : ∃ s, z s ∈ upSet (l t₂)
  · have c1 : ∀ s, z s ∈ closure (upSet (l t₁)) := fun s => other_side l1 (side_symm s1) (hboth e2 s)
    rcases lt_or_gt_of_ne hi0 with hi | hi
    · have := (one_exit h a2 s2 hD e2 (neg_ne_zero.2 hi0) hneg fun s => (hdk _ (z s)).1 (by omega) (c1 s)).2
      rwa [neg_neg] at this
    · exact (one_exit h a2 s2 hD e2 hi0 hir fun s => (hdk _ (z s)).1 hi (c1 s)).1
  · have c2 : ∀ s, z s ∈ closure (downSet (l t₂)) := fun s =>
      other_side l2 (side_symm s2) fun h => e2 ⟨s, h⟩
    by_cases e1 : ∃ s, z s ∈ downSet (l t₁)
    · rcases lt_or_gt_of_ne hi0 with hi | hi
      · exact (one_exit h a1 s1 hU e1 hi0 hir fun s => (hdk _ (z s)).2 hi (c2 s)).1
      · have := (one_exit h a1 s1 hU e1 (neg_ne_zero.2 hi0) hneg fun s => (hdk _ (z s)).2 (by omega) (c2 s)).2
        rwa [neg_neg] at this
    · have c1 : ∀ s, z s ∈ closure (upSet (l t₁)) := fun s =>
        other_side l1 (side_symm s1) fun h => e1 ⟨s, h⟩
      intro q hq
      rcases lt_or_gt_of_ne hi0 with hi | hi
      · exact absurd hq.2 (no_deck l1 s1 h.cont c1 (fun s => (hdk _ (z s)).2 hi (c2 s)) hq.1)
      · exact absurd hq.2 (no_deck l2 s2 h.cont c2 (fun s => (hdk _ (z s)).1 hi (c1 s)) hq.1)

/-- The number of the translates. -/
theorem ncard_deck (hr : 0 < r) (hP : 0 < period k) :
    {i : ℤ | i ≠ 0 ∧ |(i : ℝ)| * r < period k}.encard ≤ ((2 * (⌈period k / r⌉₊ - 1) : ℕ) : ℕ∞) := by
  set N := ⌈period k / r⌉₊
  have hN : 0 < N := Nat.ceil_pos.2 (div_pos hP hr)
  have h1 : {i : ℤ | i ≠ 0 ∧ |(i : ℝ)| * r < period k} ⊆
      ((Finset.Icc (-((N : ℤ) - 1)) ((N : ℤ) - 1)).erase 0 : Finset ℤ) := by
    rintro i ⟨h0, h2⟩
    have h3 : |(i : ℝ)| < N := ((lt_div_iff₀ hr).2 h2).trans_le (Nat.le_ceil _)
    have h4 : |i| < (N : ℤ) := by exact_mod_cast h3
    rw [abs_lt] at h4
    simp only [Finset.coe_erase, Finset.coe_Icc, Set.mem_sdiff, mem_Icc, mem_singleton_iff]
    exact ⟨⟨by omega, by omega⟩, h0⟩
  refine (encard_le_encard h1).trans ?_
  rw [encard_coe_eq_coe_finsetCard, Finset.card_erase_of_mem (Finset.mem_Icc.2 ⟨by omega, by omega⟩), Int.card_Icc]
  exact le_of_eq (by congr 1; omega)

/-- **The count.** -/
theorem countStep : CountStep := by
  intro k r T l u₀ z hP h
  classical
  let g : ℝ × ℝ → ℤ := fun q => if h' : XP (ex z) (ex z) q.1 q.2 then (h.allowed q.1 q.2 h').choose else 0
  have hg : ∀ q, XP (ex z) (ex z) q.1 q.2 → g q ≠ 0 ∧ z q.1 = deck (g q) (z q.2) ∧ |(g q : ℝ)| * r < period k :=
    fun q h' => by
      have h1 : g q = (h.allowed q.1 q.2 h').choose := dite_eq_left h'
      rw [h1]; exact (h.allowed q.1 q.2 h').choose_spec
  have hinj : InjOn g {q : ℝ × ℝ | q.1 < q.2 ∧ XP (ex z) (ex z) q.1 q.2} := fun q hq q' hq' he => by
    have h1 := hg q hq.2
    refine one_deck h h1.1 h1.2.2 ⟨h1.2.1, hq.2⟩ ⟨?_, hq'.2⟩
    rw [he]; exact (hg q' hq'.2).2.1
  exact (encard_le_encard_of_injOn (t := {i : ℤ | i ≠ 0 ∧ |(i : ℝ)| * r < period k}) (fun q hq => ⟨(hg q hq.2).1, (hg q hq.2).2.2⟩) hinj).trans
    (ncard_deck h.grid.pos hP)

end IGBlueprint.Lib.N29_13Fin
