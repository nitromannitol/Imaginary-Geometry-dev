import IGBlueprint.Lib.N37_4FinBnl
import IGBlueprint.Lib.N37_4FinLawMeaC

/-!
# Node 37.4, heights at a tip: double points of a ray before the last contact

`contact_le`, `double_le`: a double point of a ray up to `T` belongs to a contact which is not after the last contact. `Lst.low`,
`Lst.fresh`: a time after the last contact is fresh and has the same last contact. `no_pass`: a path which runs back along the ray from the
tip does not run along the other bank after the last contact.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin

variable {e : PlaneRay} {T s₀ t₀ : ℝ}

/-- **A contact is not after the last contact.** -/
theorem contact_le (L : Lst e T s₀ t₀) {u v : ℝ} (hu : u ≤ T) (hv : v ≤ T) (h : e.tipLog u = deck 1 (e.tipLog v)) :
    0 < s₀ ∧ 0 < t₀ ∧ u ≤ lt s₀ ∧ v ≤ lt t₀ := by
  obtain ⟨s, hs, rfl⟩ := N29_5Fin.exists_lt u
  obtain ⟨t, ht, rfl⟩ := N29_5Fin.exists_lt v
  obtain ⟨h1, h2⟩ := L.max s hs t ht hu hv (by rw [lineArc_mid hs, lineArc_mid ht, h]; rfl)
  have h3 : 0 < s₀ := hs.1.trans_le h1
  have h4 : 0 < t₀ := ht.1.trans_le h2
  exact ⟨h3, h4, (lt_le_iff hs ⟨h3, L.s0.2⟩).2 h1, (lt_le_iff ht ⟨h4, L.t0.2⟩).2 h2⟩

theorem asc (h : Ln e) : ∀ (n : ℕ) (u w v : ℝ), e.tipLog w = deck ((n + 1 : ℕ) : ℤ) (e.tipLog v) → e.tipLog u = deck 1 (e.tipLog w) → u < w → w < v := by
  intro n
  induction n with
  | zero => intro u w v h1 h2 h3; exact (h.order h2 (by simpa using h1)).1 h3
  | succ n ih =>
    intro u w v h1 h2 h3
    obtain ⟨w', hw⟩ := h.mid (i := 1) zero_le_one (by push_cast; omega) h1
    have h4 := (h.order h2 hw).1 h3
    refine h4.trans (ih w w' v (deck_cancel (n := 1) ?_) hw h4)
    rw [← hw, h1, deck_add]; congr 1; push_cast; ring

theorem contact_all (h : Ln e) (L : Lst e T s₀ t₀) : ∀ (n : ℕ) (u v : ℝ), u ≤ T → v ≤ T → e.tipLog u = deck ((n + 1 : ℕ) : ℤ) (e.tipLog v) →
    0 < s₀ ∧ 0 < t₀ ∧ u ≤ lt s₀ ∧ v ≤ lt t₀ := by
  intro n
  induction n with
  | zero => intro u v hu hv h1; exact contact_le L hu hv (by simpa using h1)
  | succ n ih =>
    intro u v hu hv h1
    obtain ⟨w, hw⟩ := h.mid (i := 1) zero_le_one (by push_cast; omega) h1
    have h2 : e.tipLog w = deck ((n + 1 : ℕ) : ℤ) (e.tipLog v) := by
      refine deck_cancel (n := 1) ?_
      rw [← hw, h1, deck_add]; congr 1; push_cast; ring
    rcases le_or_gt w T with h3 | h3
    · obtain ⟨a1, a2, a3, -⟩ := contact_le L hu h3 hw
      exact ⟨a1, a2, a3, (ih w v h3 hv h2).2.2.2⟩
    · exact absurd (asc h n u w v h2 hw (hu.trans_lt h3)) (not_lt.2 (hv.trans h3.le))

/-- **A double point is not after the last contact.** -/
theorem double_le (h : Ln e) (L : Lst e T s₀ t₀) {u v : ℝ} (hu : u ≤ T) (hv : v ≤ T) (hne : u ≠ v) (he : e.η u = e.η v) :
    (0 < s₀ ∧ 0 < t₀) ∧ ((u ≤ lt s₀ ∧ v ≤ lt t₀) ∨ (v ≤ lt s₀ ∧ u ≤ lt t₀)) := by
  rw [← h.fine.exp, ← h.fine.exp] at he
  obtain ⟨n, hn⟩ := exp_eq_deck he
  rcases lt_trichotomy n 0 with h0 | rfl | h0
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -((k + 1 : ℕ) : ℤ) := ⟨(-n - 1).toNat, by push_cast; omega⟩
    have hn' : e.tipLog v = deck ((k + 1 : ℕ) : ℤ) (e.tipLog u) := by rw [hn, deck_add]; simp [deck]
    obtain ⟨a1, a2, a3, a4⟩ := contact_all h L k v u hv hu hn'
    exact ⟨⟨a1, a2⟩, Or.inr ⟨a3, a4⟩⟩
  · exact absurd (h.fine.line.inj (by rw [hn]; simp [deck])) hne
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = ((k + 1 : ℕ) : ℤ) := ⟨(n - 1).toNat, by push_cast; omega⟩
    obtain ⟨a1, a2, a3, a4⟩ := contact_all h L k u v hu hv hn
    exact ⟨⟨a1, a2⟩, Or.inl ⟨a3, a4⟩⟩

/-- After the last contact. -/
def Aft (s₀ t₀ s : ℝ) : Prop := (0 < s₀ → lt s₀ < s) ∧ (0 < t₀ → lt t₀ < s)

theorem Lst.low (L : Lst e T s₀ t₀) {s : ℝ} (hs : s ≤ T) (ha : Aft s₀ t₀ s) : Lst e s s₀ t₀ :=
  ⟨L.s0, L.t0, fun h => (ha.1 h).le, fun h => (ha.2 h).le, L.hit, fun a h1 b h2 h3 h4 h5 => L.max a h1 b h2 (h3.trans hs) (h4.trans hs) h5⟩

/-- **A time after the last contact is fresh.** -/
theorem Lst.fresh (L : Lst e T s₀ t₀) (h : Ln e) {s : ℝ} (hs : s ≤ T) (ha : Aft s₀ t₀ s) : ∀ u < s, e.η u ≠ e.η s := fun u hu he => by
  obtain ⟨⟨a1, a2⟩, h1 | h1⟩ := double_le h L (hu.le.trans hs) hs hu.ne he
  · exact absurd (ha.2 a2) (not_lt.2 h1.2)
  · exact absurd (ha.1 a1) (not_lt.2 h1.1)

/-- **No passage to the other bank.** Here `a`, `b` are the times of the last contact, in one of the two orders. -/
theorem no_pass (h : Ln e) (L : Lst e T s₀ t₀) {a b κ ρ : ℝ} (hab : (a = lt s₀ ∧ b = lt t₀) ∨ (a = lt t₀ ∧ b = lt s₀)) (haT : a ≤ T)
    (hne : a ≠ b) (hζ : e.η a = e.η b) (hb : b < κ) (hκ : κ ≤ T) (hl : ∀ r, κ < r → r ≤ T → e.η r ≠ e.η κ) (hκa : κ ≠ a)
    (hρ : ρ ≤ T) (he : e.η ρ = e.η κ) (h1 : e.η a ∈ e.η '' Icc ρ T) (h2 : e.η '' Icc ρ T ⊆ e.η '' Icc a T ∪ e.η '' Ioc b κ) : False := by
  have D : ∀ {u v : ℝ}, u ≤ T → v ≤ T → u ≠ v → e.η u = e.η v → (u ≤ a ∧ v ≤ b) ∨ (v ≤ a ∧ u ≤ b) := fun {u v} hu hv hn he => by
    obtain ⟨-, h3⟩ := double_le h L hu hv hn he
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h3
    · exact h3.elim (fun h => Or.inr ⟨h.2, h.1⟩) fun h => Or.inl ⟨h.2, h.1⟩
  have hρκ : ρ ≤ κ := by by_contra! h3; exact hl ρ h3 hρ he
  -- the case of a late time of the near bank
  have late : κ < a → False := fun h3 => by
    obtain ⟨τ, h4, h5⟩ := exists_between h3
    rcases h2 ⟨τ, ⟨hρκ.trans h4.le, h5.le.trans haT⟩, rfl⟩ with ⟨τ', h6, h7⟩ | ⟨τ', h6, h7⟩
    · rcases D h6.2 (h5.le.trans haT) (h5.trans_le h6.1).ne' h7 with h8 | h8
      · exact absurd h8.2 (not_le.2 (hb.trans h4))
      · exact absurd (h6.1.trans h8.2) (not_le.2 (hb.trans h3))
    · rcases D (h6.2.trans hκ) (h5.le.trans haT) (h6.2.trans_lt h4).ne h7 with h8 | h8
      · exact absurd h8.2 (not_le.2 (hb.trans h4))
      · exact absurd h8.2 (not_le.2 h6.1)
  rcases lt_or_gt_of_ne hκa with h3 | h3
  · exact late h3
  rcases hρκ.eq_or_lt with h4 | h4
  · subst h4
    obtain ⟨τ, h6, h7⟩ := h1
    rcases D h6.2 haT (h3.trans_le h6.1).ne' h7 with h8 | h8
    · exact absurd (h6.1.trans h8.1) (not_le.2 h3)
    · exact absurd (h6.1.trans h8.2) (not_le.2 hb)
  · rcases D hρ hκ h4.ne he with h8 | h8
    · exact absurd h8.2 (not_le.2 hb)
    · exact absurd h8.1 (not_le.2 h3)

end IGBlueprint.Lib.N37_4Fin
