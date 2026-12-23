import IGBlueprint.Lib.N51_2FinLev
import IGBlueprint.Lib.N51_2FinTrp
import IGBlueprint.Lib.N51_2FinChl

/-!
# Node 51.2: between two levels a branch stays on one side of its target

`side`: a branch which reaches level `k + 1` does not meet both neighbours of its target between the two levels.
`no_level`: a curve reaches finitely many levels, uniformly in the family.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N51_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N16_1Fin (Mob)


local notation "I" => unitInterval

variable {α : Type} [Finite α] {F : Set Sph} {Q : α → Set Sph}

theorem side {χ : SphereMap} (hχ : Mob χ) {R : ℝ} {T : Curve} {v : Sph} (hT : N51_1Fin.Tre.Runs T v) (hTh : T.trace ⊆ closure half) {x y z : ℝ}
    (hv : χ v = realPt x) (hvF : v ∉ exitSet χ R) (hQ : ∀ a, IsClosed (Q a)) (hd : ∀ a, Disjoint (Q a) (exitSet χ R)) {a b : α}
    (ha : Q a ⊆ χ ⁻¹' (realPt '' Icc y x)) (hb : Q b ⊆ χ ⁻¹' (realPt '' Icc x z)) {k : ℕ} (hr : reach (exitSet χ R) Q (k + 1) T)
    (hma : Disjoint (cut (exitSet χ R) Q k T).trace (Q a)) (hmb : Disjoint (cut (exitSet χ R) Q k T).trace (Q b)) :
    Disjoint (cut (exitSet χ R) Q (k + 1) T).trace (Q a) ∨ Disjoint (cut (exitSet χ R) Q (k + 1) T).trace (Q b) := by
  have hF : IsClosed (exitSet χ R) := isClosed_exit hχ.cont R
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  rw [← mis_iff] at hma hmb h1 h2
  unfold Mis at h1 h2
  push Not at h1 h2
  obtain ⟨s₀, hs₀, e0⟩ := h1
  obtain ⟨s₁, hs₁, e1⟩ := h2
  have hτ := lev_mem (F := exitSet χ R) (Q := Q) (k + 1) T
  have hτF := lev_F hF hQ hr
  set τ := lev (exitSet χ R) Q (k + 1) T with hτdef
  have hs₀I : s₀ ∈ I := ⟨hs₀.1, hs₀.2.trans hτ.2⟩
  have hs₁I : s₁ ∈ I := ⟨hs₁.1, hs₁.2.trans hτ.2⟩
  obtain ⟨y₀, hy₀, e0'⟩ := ha e0
  obtain ⟨y₁, hy₁, e1'⟩ := hb e1
  -- the target is not met yet
  have hne : ∀ s ∈ Icc 0 τ, T.run s = v → False := fun s hs h => by
    have h3 := hT.1.2 s ⟨hs.1, hs.2.trans hτ.2⟩ h
    have h4 : τ = s := le_antisymm (by rw [h3]; exact hτ.2) hs.2
    rw [h4, h] at hτF
    exact hvF hτF
  have hvq : ∀ q, χ q = realPt x → q = v := fun q h => hχ.bij.1 (h.trans hv.symm)
  have hy₀' : y₀ < x := lt_of_le_of_ne hy₀.2 fun h => hne s₀ hs₀ (hvq _ (by rw [← e0', h]))
  have hy₁' : x < y₁ := lt_of_le_of_ne hy₁.1 fun h => hne s₁ hs₁ (hvq _ (by rw [← e1', h]))
  -- no exit between the two visits
  have hball : ∀ s ∈ uIcc s₀ s₁, T.run s ∉ exitSet χ R := by
    intro s hs hsF
    have key : ∀ {c d : α} {u u' : ℝ}, u ∈ Icc 0 τ → u' ∈ Icc 0 τ → T.run u ∈ Q c → T.run u' ∈ Q d →
        Mis Q T (lev (exitSet χ R) Q k T) c → s ∈ Icc u u' → False := by
      intro c d u u' hu hu' h3 h4 h5 h6
      have h7 : s ∈ after (Q c) (exitSet χ R) T :=
        ⟨⟨hu.1.trans h6.1, h6.2.trans (hu'.2.trans hτ.2)⟩, hsF, u, ⟨hu.1, h6.1⟩, h3⟩
      have h8 : τ ≤ s := lev_le h5 h7
      have h9 : s = u' := le_antisymm h6.2 (hu'.2.trans h8)
      rw [h9] at hsF
      exact disjoint_left.1 (hd d) h4 hsF
    rcases le_total s₀ s₁ with h | h
    · rw [uIcc_of_le h] at hs
      exact key hs₀ hs₁ e0 e1 hma hs
    · rw [uIcc_of_ge h] at hs
      exact key hs₁ hs₀ e1 e0 hmb hs
  have hball' : ∀ s ∈ uIcc s₀ s₁, χ (T.run s) ∈ pt '' Metric.ball (0 : ℂ) R := fun s hs => not_not.1 (hball s hs)
  have hx : ∀ s ∈ uIcc s₀ s₁, T.run s ≠ v := fun s hs h => hne s
    ⟨(le_min hs₀.1 hs₁.1).trans hs.1, hs.2.trans (max_le hs₀.2 hs₁.2)⟩ h
  have hm1 : max s₀ s₁ < 1 := by
    have h3 : ∀ s ∈ Icc 0 τ, s < 1 := fun s hs => lt_of_le_of_ne (hs.2.trans hτ.2) fun h => hne s hs (by rw [h]; exact hT.1.1)
    exact max_lt (h3 _ hs₀) (h3 _ hs₁)
  have := trap_curve hT.2 hTh hχ hv hy₀' hy₁' (m := max s₀ s₁) (t := τ) ⟨hs₀.1, le_max_left _ _⟩ ⟨hs₁.1, le_max_right _ _⟩
    ⟨hs₀.1.trans (le_max_left _ _), hm1⟩ ⟨max_le hs₀.2 hs₁.2, hτ.2⟩ e0'.symm e1'.symm hball' hx
  exact hτF this

omit [Finite α] in
theorem no_level {P F : Set Sph} (hP : IsClosed P) (hF : IsClosed F) (hd : Disjoint P F) (c : Curve) :
    ∃ m : ℕ, ∀ (α : Type) (_ : Finite α) (Q : α → Set Sph), (∀ a, IsClosed (Q a)) → (∀ a, Q a ⊆ P) → ¬ reach F Q m c := by
  have hc := N17_2Window.continuous_run c
  have hδ : ∃ δ > 0, ∀ s ∈ I, ∀ t ∈ I, c.run s ∈ P → c.run t ∈ F → δ ≤ |t - s| := by
    have hK : IsCompact ((I ×ˢ I) ∩ {x : ℝ × ℝ | c.run x.1 ∈ P ∧ c.run x.2 ∈ F}) := by
      refine (isCompact_Icc.prod isCompact_Icc).inter_right ?_
      exact (hP.preimage (hc.comp continuous_fst)).inter (hF.preimage (hc.comp continuous_snd))
    rcases eq_empty_or_nonempty ((I ×ˢ I) ∩ {x : ℝ × ℝ | c.run x.1 ∈ P ∧ c.run x.2 ∈ F}) with h | h
    · refine ⟨1, one_pos, fun s hs t ht h1 h2 => ?_⟩
      have : (s, t) ∈ (∅ : Set (ℝ × ℝ)) := h ▸ ⟨⟨hs, ht⟩, h1, h2⟩
      exact this.elim
    · obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn h ((continuous_snd.sub continuous_fst).abs.continuousOn (s := _))
      refine ⟨|x.2 - x.1|, abs_pos.2 fun h1 => ?_, fun s hs t ht h1 h2 => hmin (a := (s, t)) ⟨⟨hs, ht⟩, h1, h2⟩⟩
      have h2 : x.2 = x.1 := by linarith
      have h3 := hx.2.2
      rw [h2] at h3
      exact disjoint_left.1 hd hx.2.1 h3
  obtain ⟨δ, hδ0, hδ⟩ := hδ
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
  refine ⟨m, fun α _ Q hQ hQP hr => ?_⟩
  have key : ∀ k : ℕ, reach F Q k c → (k : ℝ) * δ ≤ lev F Q k c := by
    intro k
    induction k with
    | zero => intro _; simp [lev]
    | succ k ih =>
      intro hk
      obtain ⟨a, h1, h2, h3, s, hs, h4⟩ := lev_spec hF hQ hk
      have h5 : lev F Q k c < s := not_le.1 fun h6 => h1 s ⟨hs.1, h6⟩ h4
      have h6 := hδ s ⟨hs.1, hs.2.trans h2.2⟩ _ h2 (hQP a h4) h3
      rw [abs_of_nonneg (by linarith [hs.2])] at h6
      push_cast
      linarith [ih hk.1]
  have h1 := (key m hr).trans (lev_mem m c).2
  rw [div_lt_iff₀ hδ0] at hm
  linarith

end IGBlueprint.Lib.N51_2Fin
