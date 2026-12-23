import IGBlueprint.Lib.N29_5FinExp
import IGBlueprint.Lib.N29_5FinDisk
import IGBlueprint.Lib.N29_1Z
import IGBlueprint.Lib.N28_4FinBase

/-!
# Node 77.2: the free side of a proper line at a later point

`Cuts f`: `f` is a proper line below its translate by one turn, and it is off its other translates at a dense set of times.
`γ = exp ∘ f`, `seg γ s` is the path up to time `s` with its starting point.

* `order_pos`, `order_neg`: the earlier visits of a point of `f` by its translates all have indices of one sign.
* `free_side`: near `f t`, one side of `f` has no point of the translates of `f(-∞, s]`, `s ≤ t`.
* `acc0`: the points of `γ` near time `t` off the past lie in one small connected set off the past.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N77_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin

structure Cuts (f : ℝ → ℂ) : Prop where
  line : ProperLine f
  below : Below f (deck 1 ∘ f)
  thin : ∀ a b : ℝ, a < b → ∃ t ∈ Ioo a b, ∀ n : ℤ, n ≠ 0 → f t ∉ range (deck n ∘ f)

/-- The path up to time `s`, with its starting point. -/
def seg (γ : ℝ → ℂ) (s : ℝ) : Set ℂ := insert 0 (γ '' Iic s)

/-- Contacts of two ordered lines are in the same order on both. -/
theorem contact_order {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) (h : Below f g) {x y x' y' : ℝ}
    (h1 : f x = g x') (h2 : f y = g y') (hxy : x < y) : x' < y' := by
  obtain ⟨s, hs, rfl⟩ := N29_5Fin.exists_lt x
  obtain ⟨t, ht, rfl⟩ := N29_5Fin.exists_lt y
  obtain ⟨s', hs', rfl⟩ := N29_5Fin.exists_lt x'
  obtain ⟨t', ht', rfl⟩ := N29_5Fin.exists_lt y'
  have hI : ∀ {a : ℝ}, a ∈ Ioo (0 : ℝ) 1 → a ∈ Icc (0 : ℝ) 1 := fun ha => ⟨ha.1.le, ha.2.le⟩
  refine lt_strictMono hs' ht' (contact_lt hf hg h (hI hs) (hI hs') (hI ht) (hI ht') ?_ ?_ ?_)
  · rw [lineArc_mid hs, lineArc_mid hs', h1]
  · rw [lineArc_mid ht, lineArc_mid ht', h2]
  · by_contra hn
    exact absurd hxy (not_lt.2 (lt_strictMono.monotoneOn ht hs (not_lt.1 hn)))

theorem proper_deck {f : ℝ → ℂ} (hf : ProperLine f) (n : ℤ) : ProperLine (deck n ∘ f) := by
  have hre : Complex.re ∘ (deck n ∘ f) = Complex.re ∘ f := by
    funext t; simp [deck, fullTurn]
  refine ⟨?_, fun a b h => hf.inj ?_, by rw [hre]; exact hf.lo, by rw [hre]; exact hf.hi⟩
  · have := hf.cont; unfold deck; fun_prop
  · simpa [deck] using h

theorem deck_cancel (n : ℤ) (z : ℂ) : deck (-n) (deck n z) = z := by
  rw [deck_add]; simp [deck]

namespace Cuts

variable {f : ℝ → ℂ} (h : Cuts f)
include h

theorem le {m n : ℤ} (hmn : m ≤ n) : Below (deck m ∘ f) (deck n ∘ f) := below_deck h.line h.below hmn

theorem le0 {n : ℤ} (hn : 0 ≤ n) : Below f (deck n ∘ f) := by
  have := h.le hn
  rwa [deck_zero_comp] at this

/-- A common point of `f` and a higher translate is on the next translate. -/
theorem next {n : ℤ} (hn : 1 ≤ n) {t u : ℝ} (e : f t = deck n (f u)) : ∃ u₁, f t = deck 1 (f u₁) := by
  have h1 : f t ∉ upSet (deck 1 ∘ f) := h.below.down h.line t
  have h2 : f t ∉ downSet (deck 1 ∘ f) := by
    rw [e]; exact (h.le hn).up (proper_deck h.line n) u
  obtain ⟨u₁, hu⟩ := mem_range_of_notMem (proper_deck h.line 1) h1 h2
  exact ⟨u₁, hu.symm⟩

theorem next_lt : ∀ (n : ℕ) {t u : ℝ}, f t = deck (n + 1 : ℕ) (f u) → u < t →
    ∃ u₁ < t, f t = deck 1 (f u₁) := by
  intro n
  induction n with
  | zero => intro t u e hu; exact ⟨u, hu, by simpa using e⟩
  | succ n ih =>
    intro t u e hu
    obtain ⟨u₁, e₁⟩ := h.next (n := ((n + 1 + 1 : ℕ) : ℤ)) (by push_cast; omega) e
    rcases lt_trichotomy u₁ t with h1 | h1 | h1
    · exact ⟨u₁, h1, e₁⟩
    · subst h1
      exact absurd (by rw [deck_zero_comp] ; exact e₁ : (deck 0 ∘ f) u₁ = deck 1 (f u₁))
        (deck_ne (by norm_num) _)
    · have e₂ : f u₁ = deck (n + 1 : ℕ) (f u) := by
        have := e₁.symm.trans e
        have h2 := congrArg (deck (-1)) this
        rw [deck_cancel, deck_add] at h2
        rw [h2]; congr 1; push_cast; ring
      obtain ⟨u₂, h3, e₃⟩ := ih e₂ (hu.trans h1)
      exact absurd (contact_order h.line (proper_deck h.line 1) h.below (x := t) (y := u₁) (x' := u₁) (y' := u₂)
        e₁ e₃ h1) (not_lt.2 h3.le)

/-- Earlier visits by a higher and by a lower translate do not occur at the same point. -/
theorem order {n m : ℤ} (hn : 0 < n) (hm : 0 < m) {t u v : ℝ} (hu : u ≤ t) (hv : v ≤ t)
    (e : f t = deck n (f u)) (e' : f t = deck (-m) (f v)) : False := by
  have hne : ∀ {k : ℤ} {w : ℝ}, k ≠ 0 → f t = deck k (f w) → w ≠ t := fun {k w} hk e hw => by
    subst hw
    exact deck_ne hk.symm (f w) (by rw [← e]; simp [deck])
  have hu' := lt_of_le_of_ne hu (hne hn.ne' e)
  have hv' := lt_of_le_of_ne hv (hne (neg_ne_zero.2 hm.ne') e')
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = (k + 1 : ℕ) := ⟨(n - 1).toNat, by push_cast; omega⟩
  obtain ⟨u₁, hu₁, e₁⟩ := h.next_lt k e hu'
  have e₂ : f v = deck m (f t) := by
    rw [e', deck_add]; simp [deck]
  -- the contact seen from `v`
  obtain ⟨v₁, hv₁, e₃⟩ : ∃ v₁ < t, f v₁ = deck 1 (f t) := by
    clear e e₁ hu hu' hu₁
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, m = (j + 1 : ℕ) := ⟨(m - 1).toNat, by push_cast; omega⟩
    clear hm e' hne hv
    induction j generalizing v with
    | zero => exact ⟨v, hv', by simpa using e₂⟩
    | succ j ih =>
      obtain ⟨w, ew⟩ := h.next (n := ((j + 1 + 1 : ℕ) : ℤ)) (by push_cast; omega) e₂
      have ew' : f w = deck (j + 1 : ℕ) (f t) := by
        have h2 := congrArg (deck (-1)) (ew.symm.trans e₂)
        rw [deck_cancel, deck_add] at h2
        rw [h2]; congr 1; push_cast; ring
      rcases lt_trichotomy w t with h1 | h1 | h1
      · exact ih h1 ew'
      · subst h1
        exact absurd (by rw [deck_zero_comp]; exact ew' : (deck 0 ∘ f) w = deck (j + 1 : ℕ) (f w))
          (deck_ne (by push_cast; omega) _)
      · obtain ⟨w', ew2⟩ := h.next (n := ((j + 1 : ℕ) : ℤ)) (by push_cast; omega) ew'
        have h3 := contact_order h.line (proper_deck h.line 1) h.below (x := v) (y := w) (x' := w) (y' := w')
          ew ew2 (hv'.trans h1)
        -- continue upwards: the times increase, but the last one is `t < w`
        exfalso
        have key : ∀ (i : ℕ) (a : ℝ), t < a → f a = deck (i + 1 : ℕ) (f t) →
            (∃ b, a < b ∧ f a = deck 1 (f b)) → False := by
          intro i
          induction i with
          | zero =>
            rintro a ha ea ⟨b, hb, eb⟩
            have : f b = f t := by
              have h5 := congrArg (deck (-1)) (eb.symm.trans ea)
              rw [deck_cancel] at h5
              simpa [deck_cancel] using h5
            exact absurd (h.line.inj this) (ha.trans hb).ne'
          | succ i ih2 =>
            rintro a ha ea ⟨b, hb, eb⟩
            have eb' : f b = deck (i + 1 : ℕ) (f t) := by
              have h5 := congrArg (deck (-1)) (eb.symm.trans ea)
              rw [deck_cancel, deck_add] at h5
              rw [h5]; congr 1; push_cast; ring
            obtain ⟨c, ec⟩ := h.next (n := ((i + 1 : ℕ) : ℤ)) (by push_cast; omega) eb'
            exact ih2 b (ha.trans hb) eb' ⟨c, contact_order h.line (proper_deck h.line 1) h.below
              (x := a) (y := b) (x' := b) (y' := c) eb ec hb, ec⟩
        exact key j w h1 ew' ⟨w', h3, ew2⟩
  exact absurd (contact_order h.line (proper_deck h.line 1) h.below (x := v₁) (y := t) (x' := t) (y' := u₁)
    e₃ e₁ hv₁) (not_lt.2 hu₁.le)

end Cuts

end IGBlueprint.Lib.N77_2Fin
