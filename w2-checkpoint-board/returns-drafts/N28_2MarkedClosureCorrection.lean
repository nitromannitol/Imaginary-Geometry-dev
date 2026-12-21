import IGBlueprint.Lib.N28_2ClosureSectorPeriod
import IGBlueprint.Lib.N29_1Deck

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex

namespace IGBlueprint.Lib.N28_2
open N29_1

/-- The marked physical sector and the two absolute lifted visits
have one common deck at the contact. Injectivity of the deck
translation forces the accumulated early and late deck integers
to be exactly equal. -/
theorem common_sector_deck {z : ℂ} {i j : ℤ} (h : deck i z=deck j z) : i=j := by
  have he := congrArg Complex.im h
  simp [deck,Complex.mul_im] at he
  have hTurn : fullTurn≠0 := by unfold fullTurn;positivity
  have hEq : (i:ℝ)=(j:ℝ) := mul_left_cancel₀ hTurn (by linarith)
  exact_mod_cast hEq

/-- Exact real equality of the two projected secant corrections.
All absolute early/late logarithmic decks are included. The
common integer of the old-circle normalized secant lift and the
common marked sector deck both cancel. -/
theorem marked_closure_sector_correction
    {z₀ z₁ w₀ w₁ : ℂ} {a b C D β : ℝ} {j i k : ℤ}
    (hA : a=β+C+j*fullTurn) (hB : b=β+D+j*fullTurn)
    (hDeck : i=k) :
    a+expTurn (deck i z₀) (deck i z₁)-(-(Real.pi/2)+C+expTurn z₀ z₁)=
      b+expTurn (deck k w₀) (deck k w₁)-(-(Real.pi/2)+D+expTurn w₀ w₁) := by
  subst k
  rw [hA,hB,expTurn_deck,expTurn_deck]
  ring

/-- Once the old full-loop logarithm has one common deck, its
marked early and late local expressions differ only by the
known old-circle angular deck translation. A single actual
contact equality then identifies the two local marked decks. -/
theorem marked_closure_deck_read {ell P : ℝ→ℂ} {u s : ℝ} {x y : ℝ→ℝ}
    {i j n k : ℤ}
    {J₁ J₂ : Set ℝ} (hu : u∈J₁) (hs : s∈J₂)
    (hx : x u=0) (hy : y s=0)
    (hA : ∀ v∈J₁,ell v=deck n (P (x v)))
    (hB : ∀ v∈J₂,ell v=deck (k+n) (P (y v)))
    (hMarked : deck i (ell u)=deck j (ell s)) :
    n+i=k+n+j ∧
      (∀ v∈J₁,deck i (ell v)=deck (n+i) (P (x v))) ∧
      (∀ v∈J₂,deck j (ell v)=deck (n+i) (P (y v))) := by
  have hI : n+i=k+n+j := by
    rw [hA u hu,hB s hs,hx,hy,deck_deck,deck_deck] at hMarked
    exact common_sector_deck hMarked
  refine ⟨hI,fun v hv=>?_,fun v hv=>?_⟩
  · rw [hA v hv,deck_deck]
  · rw [hB v hv,deck_deck,←hI]

end IGBlueprint.Lib.N28_2
