import IGBlueprint.Lib.N56_2FinDat
import IGBlueprint.Lib.N77_2FinCuts

/-!
# Node 56.2: step 4: the order of the visits

`bk_iff`: the path visits the points of a wall backwards. `dir`: the directions of two successive steps between sheets are the same. `orderStep`: step 4.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N56_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (upSet downSet ProperLine)
open IGBlueprint.Lib.N29_5Fin (lineArc pk exp_eq_deck deck_ne)
open IGBlueprint.Lib.N48_4Fin (sig_mem arc_sig)
open IGBlueprint.Lib.N55_1Fin (Bd packed_inj deck_deck two_sheets)

variable {a c e : Passage} {X : Curve} {z : ℂ}

/-- **The points of a wall are visited backwards.** -/
theorem bk_iff (he : ProperLine e.pos) (hb : BackwardsOn X e.packedLine) (x y : ℝ) :
    X.firstTime {packed (e.pos x)} < X.firstTime {packed (e.pos y)} ↔ y < x := by
  have hp : ∀ x, packed (e.pos x) = pt (lineArc e.pos (Real.sigmoid x)) := fun x => by rw [arc_sig]; rfl
  have hm : ∀ x, packed (e.pos x) ∈ e.packedLine.trace := fun x => N55_1Fin.line_on he ⟨x, rfl⟩
  have key : ∀ {x y : ℝ}, y < x → X.firstTime {packed (e.pos x)} < X.firstTime {packed (e.pos y)} := fun {x y} h => by
    have h1 : e.packedLine.precedes (packed (e.pos y)) (packed (e.pos x)) := by
      rw [hp, hp, N29_5Fin.precedes_iff he (Ioo_subset_Icc_self (sig_mem y)) (Ioo_subset_Icc_self (sig_mem x))]
      exact Real.sigmoid_monotone h.le
    refine lt_of_le_of_ne ((hb.2 _ (hm y) _ (hm x)).1 h1).2.2 fun h2 => ?_
    have h3 := N47_2Fin.first_run (hb.1 (hm x))
    rw [h2, N47_2Fin.first_run (hb.1 (hm y))] at h3
    exact h.ne (he.inj (packed_inj h3))
  refine ⟨fun h => ?_, key⟩
  rcases lt_trichotomy y x with h1 | rfl | h1
  · exact h1
  · exact absurd h (lt_irrefl _)
  · exact absurd h (key h1).not_gt

/-- Two successive sheets. -/
theorem two_at (S : N48_4Fin.Str a c) {i : ℤ} (h1 : i ∈ Sh a c z) (h2 : i + 1 ∈ Sh a c z) :
    (∃ s, a.pos s = deck (-(i + 1)) z) ∧ ∃ t, c.pos t = deck (-i) z := by
  have e : -(i + 1) + 1 = -i := by ring
  have := two_sheets S z (n := -(i + 1)) h2.1 (by rw [e]; exact h1.2)
  rwa [e] at this

/-- **Two successive steps have the same direction.** -/
theorem dir (D : Dat a c X) {i : ℤ} (h0 : i ∈ Sh a c z) (h1 : i + 1 ∈ Sh a c z) (h2 : i + 1 + 1 ∈ Sh a c z) :
    Tm X z i < Tm X z (i + 1) ↔ Tm X z (i + 1) < Tm X z (i + 1 + 1) := by
  obtain ⟨⟨s₁, p1⟩, t₁, q1⟩ := two_at D.str h0 h1
  obtain ⟨⟨s₂, p2⟩, t₂, q2⟩ := two_at D.str h1 h2
  unfold Tm
  rw [← q1, ← q2, bk_iff D.str.lc D.bkc, q2, ← p1, ← p2, bk_iff D.str.la D.bka]
  have e1 : c.pos t₁ = (deck 1 ∘ a.pos) s₁ := by rw [q1, Function.comp_apply, p1, deck_deck]; congr 1; ring
  have e2 : c.pos t₂ = (deck 1 ∘ a.pos) s₂ := by rw [q2, Function.comp_apply, p2, deck_deck]; congr 1; ring
  have hd := N77_2Fin.proper_deck D.str.la 1
  have key := fun {x y x' y' : ℝ} => N77_2Fin.contact_order D.str.lc hd D.str.h2 (x := x) (y := y) (x' := x') (y' := y')
  refine ⟨key e2 e1, fun h => ?_⟩
  rcases lt_trichotomy t₂ t₁ with h3 | h3 | h3
  · exact h3
  · exact absurd (hd.inj (e2.symm.trans ((congrArg c.pos h3).trans e1))) h.ne
  · exact absurd h (key e1 e2 h3).not_gt

/-- **Step 4.** -/
theorem orderStep : OrderStep := by
  intro a c X z D hI
  obtain ⟨n₀, n₁, hn⟩ := N55_1Fin.exists_sheets D.str z
  have hmem : ∀ i, i ∈ Sh a c z ↔ -i ∈ Finset.Icc n₀ n₁ := fun i => hn (-i)
  have hcon : OrdConnected (Sh a c z) := ⟨fun i hi j hj k hk => by
    rw [hmem, Finset.mem_Icc] at *; constructor <;> linarith [hk.1, hk.2, hi.1, hi.2, hj.1, hj.2]⟩
  have hcard : 2 ≤ (Finset.Icc n₀ n₁).card := by
    obtain ⟨i, hi, j, hj, hij⟩ := hI
    exact Finset.one_lt_card.2 ⟨-i, (hmem i).1 hi, -j, (hmem j).1 hj, fun h => hij (neg_injective h)⟩
  have hone : ∀ i ∈ Sh a c z, X.times (packed (deck (-i) z)) = {Tm X z i} := fun i hi => by
    have h1 := D.once z _ (fun n => (hn n).symm) hcard _ ((hmem i).1 hi)
    obtain ⟨q, hq⟩ := encard_eq_one.1 h1
    have h2 : q ∈ X.times (packed (deck (-i) z)) := hq ▸ rfl
    rw [hq]
    exact congrArg _ (N47_2Fin.once_first h1 h2.1 h2.2).symm
  have hrun : ∀ i ∈ Sh a c z, X.run (Tm X z i) = packed (deck (-i) z) ∧ Tm X z i ∈ unitInterval := fun i hi => by
    have : Tm X z i ∈ X.times (packed (deck (-i) z)) := hone i hi ▸ rfl
    exact ⟨this.2, this.1⟩
  have hne : ∀ i ∈ Sh a c z, ∀ j ∈ Sh a c z, i ≠ j → Tm X z i ≠ Tm X z j := fun i hi j hj hij h =>
    deck_ne (fun h => hij (neg_injective h)) z (packed_inj ((hrun i hi).1.symm.trans (h ▸ (hrun j hj).1)))
  refine ⟨(((Finset.Icc n₀ n₁).finite_toSet.image fun n => -n).subset fun i hi => ⟨-i, (hmem i).1 hi, neg_neg i⟩), hcon, hone, ?_, ?_⟩
  · ext q
    constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨(hrun i hi).2, ?_⟩
      show expPacked (X.run _) = _
      rw [(hrun i hi).1]
      exact (N34_5FinPrj.expPacked_pk _).trans (congrArg pt (N29_5Fin.exp_deck _ _))
    · rintro ⟨hq, h⟩
      have hq' : q ∈ Ioo (0:ℝ) 1 := by
        rcases N29_5Fin.Icc_cases hq with rfl | rfl | h'
        · rw [yp_zero D.ends] at h; exact absurd h.symm (OnePoint.coe_ne_infty _)
        · rw [yp_one D.ends] at h; exact absurd (OnePoint.coe_injective h).symm (Complex.exp_ne_zero _)
        · exact h'
      obtain ⟨w, hw⟩ := D.ends.inner q hq'
      have h1 : expPacked (X.run q) = _ := h
      rw [hw] at h1
      obtain ⟨n, rfl⟩ := exp_eq_deck (OnePoint.coe_injective ((N34_5FinPrj.expPacked_pk _).symm.trans h1))
      have hi : -n ∈ Sh a c z := by show deck (- -n) z ∈ Bd a c; rw [neg_neg]; exact D.band q hq' _ hw
      refine ⟨-n, hi, ?_⟩
      have h2 : q ∈ X.times (packed (deck (- -n) z)) := ⟨hq, by rw [neg_neg]; exact hw⟩
      rw [hone _ hi] at h2
      exact h2.symm
  · -- all steps have the direction of the first one
    have hall : ∀ k l : ℤ, k ≤ l → k ∈ Sh a c z → l + 1 ∈ Sh a c z → (Tm X z k < Tm X z (k + 1) ↔ Tm X z l < Tm X z (l + 1)) := by
      intro k l hkl
      induction l, hkl using Int.leInduction with
      | base => exact fun _ _ => Iff.rfl
      | succ l hkl ih =>
        intro h1 h2
        have h3 : l + 1 ∈ Sh a c z := hcon.out h1 h2 ⟨by omega, by omega⟩
        have h4 : l ∈ Sh a c z := hcon.out h1 h2 ⟨by omega, by omega⟩
        exact (ih h1 h3).trans (dir D h4 h3 h2)
    have hany : ∀ k l : ℤ, k ∈ Sh a c z → k + 1 ∈ Sh a c z → l ∈ Sh a c z → l + 1 ∈ Sh a c z →
        (Tm X z k < Tm X z (k + 1) ↔ Tm X z l < Tm X z (l + 1)) := fun k l h1 h2 h3 h4 => by
      rcases le_total k l with h | h
      · exact hall k l h h1 h4
      · exact (hall l k h h3 h2).symm
    by_cases h : ∃ k, k ∈ Sh a c z ∧ k + 1 ∈ Sh a c z ∧ Tm X z k < Tm X z (k + 1)
    · obtain ⟨k, h1, h2, h3⟩ := h
      exact .inl (strictMonoOn_of_lt_add_one hcon fun l _ h4 h5 => (hany k l h1 h2 h4 h5).1 h3)
    · push Not at h
      exact .inr (strictAntiOn_of_add_one_lt hcon fun l _ h4 h5 => lt_of_le_of_ne (h l h4 h5) (hne _ h5 _ h4 (by omega)))

end IGBlueprint.Lib.N56_2Fin
