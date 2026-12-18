import IGBlueprint.Lib.N29_1DirectedStationarity
import IGBlueprint.Lib.N29_1RelativePointwise
import IGBlueprint.Lib.N29_2CanonicalDrift

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N29_1
open IGBlueprint N29_2

/-- The oriented transition event counts a passage across any translate of
the reference line during an open time interval. -/
def DeckTransition (e : Side) (f b : ℝ → ℂ) (s t : ℝ) : Prop :=
  ∃ i : ℤ, ∃ u v : ℝ, s < u ∧ u < v ∧ v < t ∧
    b u ∈ e.select (upSet (deck i ∘ f)) (downSet (deck i ∘ f)) ∧
    b v ∈ e.opp.select (upSet (deck i ∘ f)) (downSet (deck i ∘ f))

/-- An interval has a strict deck transition in either of the two directions. -/
def AnyDeckTransition (f b : ℝ → ℂ) (s t : ℝ) : Prop :=
  ∃ e : Side, DeckTransition e f b s t

/-- Any strict reversal of the forbidden type would create a forbidden
local switch, since the second line never follows a deck on an interval. -/
theorem no_reverse_visits {f b : ℝ → ℂ} (hf : ProperLine f) (hb : Continuous b)
    (harc : ∀ u v, u < v → ¬ b '' Icc u v ⊆ range f) (e : Side)
    (hno : ∀ t, ¬ Switches b (e.opp.select (upSet f) (downSet f))
      (e.select (upSet f) (downSet f)) t) :
    ∀ u v, u < v → b u ∈ e.opp.select (upSet f) (downSet f) →
      b v ∈ e.select (upSet f) (downSet f) → False := by
  intro u v huv hu hv
  have hside : SidePair f (e.opp.select (upSet f) (downSet f))
      (e.select (upSet f) (downSet f)) := by
    cases e
    · exact Or.inr ⟨rfl,rfl⟩
    · exact Or.inl ⟨rfl,rfl⟩
  obtain ⟨t,-,-,ht⟩ := exists_switch hf hb harc hside huv hu hv
  exact hno t ht

/-- If a point lies above the whole vertical cross-section of a proper line,
then it is in its global upper side, with the analogous lower statement. -/
theorem deck_extreme_sides {f : ℝ → ℂ} (hf : ProperLine f) {z : ℂ} {K : ℕ}
    (hK : ∀ t, (f t).re = z.re → |(f t).im-z.im| ≤ fullTurn*K) :
    (∀ i : ℤ, (i : ℝ) < -K → z ∈ upSet (deck i ∘ f)) ∧
    (∀ i : ℤ, (K : ℝ) < i → z ∈ downSet (deck i ∘ f)) := by
  have hP : 0 < fullTurn := by unfold fullTurn; positivity
  constructor
  · intro i hi
    apply (properLine_deck hf i).mem_upSet_of_ray
    rintro u hu ⟨t,ht⟩
    have hre := congrArg Complex.re ht
    have him := congrArg Complex.im ht
    simp [deck,Complex.mul_im] at hre him
    have h := abs_le.1 (hK t hre)
    nlinarith [mul_lt_mul_of_pos_left hi hP, h.2, hu]
  · intro i hi
    apply (properLine_deck hf i).mem_downSet_of_ray
    rintro u hu ⟨t,ht⟩
    have hre := congrArg Complex.re ht
    have him := congrArg Complex.im ht
    simp [deck,Complex.mul_im] at hre him
    have h := abs_le.1 (hK t hre)
    nlinarith [mul_lt_mul_of_pos_left hi hP, h.1, hu]

/-- A sequence of disjoint blocks with at least one strict allowed crossing
in each active block is bounded by the number of possible deck indices at the
two extreme endpoints. -/
theorem deck_cross_count_le {f b : ℝ → ℂ} {c : ℝ} (hc : 0 < c)
    (N : ℕ) (hno : ∀ i : ℤ, ∃ e : Side, ∀ u v, u < v →
      b u ∈ e.opp.select (upSet (deck i ∘ f)) (downSet (deck i ∘ f)) →
      b v ∈ e.select (upSet (deck i ∘ f)) (downSet (deck i ∘ f)) → False)
    {K : ℕ}
    (hlo : ∀ i : ℤ, i < -(K : ℤ) →
      b 0 ∈ upSet (deck i ∘ f) ∧ b (N*c) ∈ upSet (deck i ∘ f))
    (hhi : ∀ i : ℤ, (K : ℤ) < i →
      b 0 ∈ downSet (deck i ∘ f) ∧ b (N*c) ∈ downSet (deck i ∘ f)) :
    (letI := Classical.propDecidable
     ((Finset.range N).filter fun j : ℕ => AnyDeckTransition f b ((j:ℝ)*c) (((j:ℝ)+1)*c)).card) ≤ 2*K+1 := by
  classical
  let J : Finset ℕ := (Finset.range N).filter fun j : ℕ => AnyDeckTransition f b ((j:ℝ)*c) (((j:ℝ)+1)*c)
  have hex (j : ℕ) (hj : j ∈ J) := (Finset.mem_filter.1 hj).2
  choose e i u v hu1 hu2 hv1 hs ht using fun j : J => hex j j.2
  choose E hE using hno
  have he (j : J) : e j = E (i j) := by
    by_contra hn
    have h := hE (i j) (u j) (v j) (hu2 j)
    cases he' : e j <;> cases hE' : E (i j)
    · exact hn (he'.trans hE'.symm)
    · exact h (by simpa [he',hE',Side.select,Side.opp] using hs j) (by simpa [he',hE',Side.select,Side.opp] using ht j)
    · exact h (by simpa [he',hE',Side.select,Side.opp] using hs j) (by simpa [he',hE',Side.select,Side.opp] using ht j)
    · exact hn (he'.trans hE'.symm)
  have hs' (j : J) := hs j
  have ht' (j : J) := ht j
  simp only [he] at hs' ht'
  have hmem (j : J) : i j ∈ Finset.Icc (-(K : ℤ)) K := by
    have hj := Finset.mem_range.1 (Finset.mem_filter.1 j.2).1
    have h0 : 0 < u j := by
      refine lt_of_le_of_lt ?_ (hu1 j)
      positivity
    have hN : v j < (N : ℝ)*c := (hv1 j).trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_iff.2 hj) hc.le)
    apply Finset.mem_Icc.2
    constructor
    · by_contra hn
      have h := hlo (i j) (lt_of_not_ge hn)
      have hh := ht' j
      have hh' := hs' j
      cases hside : E (i j) with
      | left => exact hE (i j) (v j) (N*c) hN (by simpa [hside,Side.select,Side.opp] using hh) (by simpa [hside,Side.select,Side.opp] using h.2)
      | right => exact hE (i j) 0 (u j) h0 (by simpa [hside,Side.select,Side.opp] using h.1) (by simpa [hside,Side.select,Side.opp] using hh')
    · by_contra hn
      have h := hhi (i j) (lt_of_not_ge hn)
      have hh := ht' j
      have hh' := hs' j
      cases hside : E (i j) with
      | left => exact hE (i j) 0 (u j) h0 (by simpa [hside,Side.select,Side.opp] using h.1) (by simpa [hside,Side.select,Side.opp] using hh')
      | right => exact hE (i j) (v j) (N*c) hN (by simpa [hside,Side.select,Side.opp] using hh) (by simpa [hside,Side.select,Side.opp] using h.2)
  have hinj : Function.Injective i := by
    intro j k h
    by_contra hn
    have hval : j.val ≠ k.val := fun he => hn (Subtype.ext he)
    rcases lt_or_gt_of_ne hval with hlt|hgt
    · have hle : ((j.val : ℝ)+1)*c ≤ (k.val : ℝ)*c :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_iff.2 hlt) hc.le
      exact hE (i j) (v j) (u k) ((hv1 j).trans_le hle |>.trans (hu1 k)) (ht' j) (by simpa only [h] using hs' k)
    · have hle : ((k.val : ℝ)+1)*c ≤ (j.val : ℝ)*c :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_iff.2 hgt) hc.le
      exact hE (i k) (v k) (u j) ((hv1 k).trans_le hle |>.trans (hu1 j)) (ht' k) (by simpa only [← h] using hs' j)
  let I := Finset.Icc (-(K : ℤ)) (K : ℤ)
  let F : J → I := fun j => ⟨i j,hmem j⟩
  have hcard := Fintype.card_le_of_injective F (fun j k h => hinj (congrArg Subtype.val h))
  have hIc : I.card = 2*K+1 := by
    dsimp [I]
    rw [Int.card_Icc]
    omega
  simpa [J,hIc] using hcard

end IGBlueprint.Lib.N29_1
