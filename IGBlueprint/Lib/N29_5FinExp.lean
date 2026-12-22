import IGBlueprint.Lib.N29_5FinCross
import IGBlueprint.Lib.N29_1DeckCrossCount
import IGBlueprint.Lib.N29_1SideTranslate

/-!
# Node 29.5: the gap between consecutive translates projects bijectively onto the slit plane

`bijOn_gap`: for a proper line lying below its translate by `2πi`, the exponential maps the open gap
between the two bijectively onto the complement of the origin and the projected line.
`exp_comp`: components of the gap go to components of the slit plane.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N29_5Fin

open IGBlueprint N29_1 N29_2

variable {f : ℝ → ℂ}

theorem deck_zero_comp (f : ℝ → ℂ) : deck 0 ∘ f = f := by
  funext t; simp [deck]

theorem exp_deck (n : ℤ) (z : ℂ) : Complex.exp (deck n z) = Complex.exp z := by
  have : deck n z = z + n * (2 * Real.pi * Complex.I) := by
    simp only [deck, fullTurn]; push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem exp_eq_deck {z w : ℂ} (h : Complex.exp z = Complex.exp w) : ∃ n : ℤ, z = deck n w := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨n, ?_⟩
  rw [hn]; simp only [deck, fullTurn]; push_cast; ring

/-- Translating a point and a line together does not change the side. -/
theorem side_deck (hf : ProperLine f) (m n : ℤ) (z : ℂ) :
    (deck n z ∈ upSet (deck (m + n) ∘ f) ↔ z ∈ upSet (deck m ∘ f)) ∧
    (deck n z ∈ downSet (deck (m + n) ∘ f) ↔ z ∈ downSet (deck m ∘ f)) := by
  refine sides_translate (properLine_deck hf m) (properLine_deck hf (m + n))
    (w := fullTurn * n * Complex.I) ?_ z
  rw [← range_comp]
  congr 1
  funext t
  show deck (m + n) (f t) = deck m (f t) + _
  simp only [deck]; push_cast; ring

/-- The translates are ordered. -/
theorem below_deck_succ (hf : ProperLine f) (h : Below f (deck 1 ∘ f)) (n : ℤ) :
    Below (deck n ∘ f) (deck (n + 1) ∘ f) := by
  have e : ∀ z, deck n (deck (-n) z) = z := fun z => by simp only [deck]; push_cast; ring
  have h0 : Below (deck 0 ∘ f) (deck 1 ∘ f) := by rwa [deck_zero_comp]
  constructor
  · intro z hz
    have h1 := (side_deck hf 0 n (deck (-n) z)).2
    have h2 := (side_deck hf 1 n (deck (-n) z)).2
    rw [e, zero_add] at h1
    rw [e, add_comm] at h2
    exact h2.2 (h0.1 (h1.1 hz))
  · intro z hz
    have h1 := (side_deck hf 0 n (deck (-n) z)).1
    have h2 := (side_deck hf 1 n (deck (-n) z)).1
    rw [e, zero_add] at h1
    rw [e, add_comm] at h2
    exact h1.2 (h0.2 (h2.1 hz))

theorem below_deck (hf : ProperLine f) (h : Below f (deck 1 ∘ f)) {m n : ℤ} (hmn : m ≤ n) :
    Below (deck m ∘ f) (deck n ∘ f) := by
  induction n, hmn using Int.leInduction with
  | base => exact Below.refl _
  | succ n _ ih => exact ih.trans (below_deck_succ hf h n)

/-- The complement of the origin and the projected line. -/
def Slit (f : ℝ → ℂ) : Set ℂ := (insert 0 (Complex.exp '' range f))ᶜ

theorem disj (hf : ProperLine f) : Disjoint (upSet f) (downSet f) := hf.sides'.2.2.1

/-- **The gap projects bijectively onto the slit plane.** -/
theorem bijOn_gap (hf : ProperLine f) (h : Below f (deck 1 ∘ f)) :
    BijOn Complex.exp (Gap f (deck 1 ∘ f)) (Slit f) := by
  have h0 : ∀ {n : ℤ}, 0 ≤ n → Below f (deck n ∘ f) := fun hn => by
    have := below_deck hf h hn; rwa [deck_zero_comp] at this
  have h0' : ∀ {n : ℤ}, n ≤ 0 → Below (deck n ∘ f) f := fun hn => by
    have := below_deck hf h hn; rwa [deck_zero_comp] at this
  have side0 : ∀ (n : ℤ) (z : ℂ), (deck n z ∈ upSet (deck n ∘ f) ↔ z ∈ upSet f) := fun n z => by
    have := (side_deck hf 0 n z).1; rwa [zero_add, deck_zero_comp] at this
  have key : ∀ z ∈ Gap f (deck 1 ∘ f), ∀ n : ℤ, 1 ≤ n → deck n z ∉ Gap f (deck 1 ∘ f) := by
    intro z hz n hn hz'
    have h1 := (below_deck hf h hn).2 ((side0 n z).2 hz.1)
    exact Set.disjoint_left.1 (disj (properLine_deck hf 1)) h1 hz'.2
  refine ⟨fun z hz hmem => ?_, fun z hz w hw he => ?_, fun w hw => ?_⟩
  · rcases hmem with hmem | ⟨_, ⟨t, rfl⟩, he⟩
    · exact Complex.exp_ne_zero z hmem
    · obtain ⟨n, hn⟩ := exp_eq_deck he.symm
      rcases le_or_gt n 0 with h1 | h1
      · exact (h0' h1).down (properLine_deck hf n) t (by rw [Function.comp_apply, ← hn]; exact hz.1)
      · exact (below_deck hf h (show (1 : ℤ) ≤ n from h1)).up (properLine_deck hf n) t
          (by rw [Function.comp_apply, ← hn]; exact hz.2)
  · obtain ⟨n, hn⟩ := exp_eq_deck he
    rcases lt_trichotomy n 0 with h1 | h1 | h1
    · have : w = deck (-n) z := by rw [hn]; simp only [deck]; push_cast; ring
      exact absurd (this ▸ hw) (key z hz (-n) (by omega))
    · rw [hn, h1]; simp [deck]
    · exact absurd (hn ▸ hz) (key w hw n h1)
  · have hw0 : w ≠ 0 := fun e => hw (Or.inl e)
    set z := Complex.log w with hz
    have hez : Complex.exp z = w := Complex.exp_log hw0
    have hoff : ∀ n : ℤ, z ∉ range (deck n ∘ f) := by
      rintro n ⟨t, ht⟩
      apply hw
      right
      refine ⟨_, ⟨t, rfl⟩, ?_⟩
      rw [← hez, ← ht, Function.comp_apply, exp_deck]
    obtain ⟨H, hH⟩ := hf.exists_im_bound z.re z.re
    have hP : 0 < fullTurn := by unfold fullTurn; positivity
    obtain ⟨K, hK⟩ := exists_nat_ge ((H + |z.im|) / fullTurn)
    have hK' : H + |z.im| ≤ fullTurn * K := by
      rw [div_le_iff₀ hP] at hK; linarith
    obtain ⟨e1, e2⟩ := deck_extreme_sides hf (z := z) (K := K) fun t ht => by
      have := hH t (by rw [ht]; exact ⟨le_rfl, le_rfl⟩)
      have h3 := abs_sub (f t).im z.im
      linarith
    -- the last translate below the point
    have hex : ∃ n : ℕ, z ∈ downSet (deck ((n : ℤ) - (K + 1)) ∘ f) :=
      ⟨2 * K + 2, e2 _ (by push_cast; linarith)⟩
    classical
    set N := Nat.find hex with hN
    have hN1 : z ∈ downSet (deck ((N : ℤ) - (K + 1)) ∘ f) := Nat.find_spec hex
    have hN0 : N ≠ 0 := by
      intro h1
      rw [h1] at hN1
      have h2 := e1 (((0 : ℕ) : ℤ) - (K + 1)) (by push_cast; linarith)
      exact Set.disjoint_left.1 (disj (properLine_deck hf _)) h2 hN1
    have hN2 : z ∉ downSet (deck (((N - 1 : ℕ) : ℤ) - (K + 1)) ∘ f) :=
      Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hN0) one_pos)
    set m : ℤ := ((N - 1 : ℕ) : ℤ) - (K + 1) with hm
    have hm1 : ((N : ℤ) - (K + 1)) = 1 + m := by omega
    rw [hm1] at hN1
    have hup : z ∈ upSet (deck m ∘ f) := by
      by_contra hn
      exact hoff m (mem_range_of_notMem (properLine_deck hf m) hn hN2)
    have e : deck m (deck (-m) z) = z := by simp only [deck]; push_cast; ring
    refine ⟨deck (-m) z, ⟨?_, ?_⟩, by rw [exp_deck, hez]⟩
    · rw [← side0 m, e]; exact hup
    · rw [← (side_deck hf 1 m _).2, e]; exact hN1

theorem isOpen_Gap {g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) : IsOpen (Gap f g) :=
  hf.sides'.1.inter hg.sides'.2.1

/-- An injective continuous open map carries components to components. -/
theorem image_component {E : ℂ → ℂ} {G S : Set ℂ} (hE : Continuous E) (ho : IsOpenMap E)
    (hG : IsOpen G) (hb : BijOn E G S) {z : ℂ} (hz : z ∈ G) :
    E '' connectedComponentIn G z = connectedComponentIn S (E z) := by
  refine Subset.antisymm ?_ fun w hw => ?_
  · exact (isPreconnected_connectedComponentIn.image _ hE.continuousOn).subset_connectedComponentIn
      ⟨z, mem_connectedComponentIn hz, rfl⟩
      ((image_mono (connectedComponentIn_subset _ _)).trans hb.image_eq.subset)
  · set e : G → ℂ := fun x => E x with he
    have hei : Function.Injective e := fun x y h => Subtype.ext (hb.injOn x.2 y.2 h)
    have heo : IsOpenMap e := ho.comp hG.isOpenMap_subtype_val
    have hr : connectedComponentIn S (E z) ⊆ range e := fun y hy => by
      obtain ⟨x, hx, rfl⟩ := hb.surjOn (connectedComponentIn_subset _ _ hy)
      exact ⟨⟨x, hx⟩, rfl⟩
    have h1 : IsPreconnected (e ⁻¹' connectedComponentIn S (E z)) :=
      isPreconnected_connectedComponentIn.preimage_of_isOpenMap hei heo hr
    have h2 := h1.image _ (continuous_subtype_val (p := (· ∈ G))).continuousOn
    obtain ⟨x, rfl⟩ := hr hw
    refine ⟨x, ?_, rfl⟩
    refine h2.subset_connectedComponentIn (x := z) ⟨⟨z, hz⟩, ?_, rfl⟩ ?_ ⟨x, hw, rfl⟩
    · exact mem_connectedComponentIn (hb.mapsTo hz)
    · rintro _ ⟨y, -, rfl⟩; exact y.2

/-- **Components of the gap project onto components of the slit plane.** -/
theorem exp_comp (hf : ProperLine f) (h : Below f (deck 1 ∘ f)) {U : Set ℂ}
    (hU : IsComp (Gap f (deck 1 ∘ f)) U) : IsComp (Slit f) (Complex.exp '' U) := by
  obtain ⟨z, hz, rfl⟩ := hU
  have hb := bijOn_gap hf h
  exact ⟨_, hb.mapsTo hz, image_component Complex.continuous_exp Complex.isOpenMap_exp
    (isOpen_Gap hf (properLine_deck hf 1)) hb hz⟩

end IGBlueprint.Lib.N29_5Fin
