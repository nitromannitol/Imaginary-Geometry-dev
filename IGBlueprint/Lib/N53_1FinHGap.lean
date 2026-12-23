import IGBlueprint.Lib.N53_1FinHEqm
import IGBlueprint.Lib.N53_1FinHRai
import IGBlueprint.Lib.N40_4FinVis
import IGBlueprint.Lib.N48_4FinSel
import IGBlueprint.Lib.N29_12FinStrip

/-!
# Node 53.1, `HitStep`: the gaps between the lines

`find_gap`: a point off a sequence of ordered lines, which grow at least like the sheets, is between two consecutive lines. `Tl.move`: arms with
equal samples have the same end. `all_raise`: a property of all sections holds in all sections of the raised field.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below below_deck)
open IGBlueprint.Lib.N46_2Fin (Arcy)

/-- Every point is above a lower sheet and below an upper sheet of a line. -/
theorem escape_deck {f : ℝ → ℂ} (hf : ProperLine f) (h : Below f (deck 1 ∘ f)) (z : ℂ) :
    ∃ k : ℕ, z ∈ upSet (deck (-k : ℤ) ∘ f) ∧ z ∈ downSet (deck (k : ℤ) ∘ f) := by
  have G : N29_12Fin.Grid 1 (range ((↑) : ℤ → ℝ)) fun t => deck ⌊t⌋ ∘ f := by
    refine ⟨one_pos, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩; exact N29_2.properLine_deck hf _
    · rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩ hnm
      exact (below_deck hf h (Int.floor_mono hnm)).1
    · rintro _ ⟨n, rfl⟩ m
      exact ⟨n + m, by push_cast; ring⟩
    · rintro _ ⟨n, rfl⟩ m s
      show deck _ (f s) = deck m (deck _ (f s))
      rw [show (n : ℝ) + m * 1 = ((n + m : ℤ) : ℝ) by push_cast; ring, Int.floor_intCast, Int.floor_intCast]
      simp only [deck]; push_cast; ring
  obtain ⟨M, hM⟩ := G.escape (t := 0) ⟨0, by simp⟩ z
  refine ⟨M.toNat, ?_, ?_⟩
  · have := (hM (-(M.toNat : ℤ))).1 (by have := Int.self_le_toNat M; linarith)
    rwa [zero_add, mul_one, Int.floor_intCast] at this
  · have := (hM (M.toNat : ℤ)).2 (Int.self_le_toNat M)
    rwa [zero_add, mul_one, Int.floor_intCast] at this

/-- **A point off all lines is between two consecutive lines.** -/
theorem find_gap {M : ℤ → ℝ → ℂ} (hM : ∀ i, ProperLine (M i)) {N : ℕ} (h2 : ∀ i, Below (deck 1 ∘ M i) (M (i + N)))
    (h3 : Below (M 0) (deck 1 ∘ M 0)) {z : ℂ} (hz : ∀ i, z ∉ range (M i)) : ∃ i, z ∈ upSet (M i) ∧ z ∈ downSet (M (i + 1)) := by
  have h4 : ∀ k : ℕ, ∀ i : ℤ, Below (deck (k : ℤ) ∘ M i) (M (i + k * N)) := by
    intro k
    induction k with
    | zero => intro i; simpa [N29_5Fin.deck_zero_comp] using Below.refl (M i)
    | succ k ih =>
      intro i
      have h5 := N40_4Fin.below_shift (N29_2.properLine_deck (hM i) k) (hM _) (ih i) 1
      have h6 := h5.trans (h2 _)
      have e1 : deck 1 ∘ (deck (k : ℤ) ∘ M i) = deck ((k + 1 : ℕ) : ℤ) ∘ M i := by
        funext s; simp only [deck, Function.comp]; push_cast; ring
      have e2 : i + k * N + (N : ℤ) = i + ((k + 1 : ℕ) : ℤ) * N := by push_cast; ring
      rwa [e1, e2] at h6
  obtain ⟨k, a1, a2⟩ := escape_deck (hM 0) h3 z
  have b2 := (h4 k 0).1 a2
  have b1 : z ∈ upSet (M (-(k * N))) := by
    have h5 := N40_4Fin.below_shift (N29_2.properLine_deck (hM _) k) (hM _) (h4 k (-(k * N))) (-k)
    have e1 : deck (-k : ℤ) ∘ (deck (k : ℤ) ∘ M (-(k * N))) = M (-(k * N)) := by
      funext s; simp only [deck, Function.comp]; push_cast; ring
    rw [e1, neg_add_cancel] at h5
    exact h5.2 a1
  by_contra hcon
  push Not at hcon
  have h5 : ∀ i : ℤ, -(k * N : ℤ) ≤ i → z ∈ upSet (M i) := fun i hi => by
    induction i, hi using Int.leInduction with
    | base => exact b1
    | succ i _ ih => exact ((N48_4Fin.tri (hM (i + 1)) z).resolve_left (hcon i ih)).resolve_left (hz _)
  have h6 := h5 (0 + k * N) (by have : (0 : ℤ) ≤ k * N := by positivity
                                linarith)
  exact Set.disjoint_left.1 (N29_5Fin.disj (hM _)) h6 b2

/-- **Arms with equal samples have the same end.** -/
theorem Tl.move {a b : OffRay} (ha : Arcy a) (hb : Arcy b) (hs : a.sample = b.sample) {f : ℝ → ℂ} {t : ℝ} {σ : ℝ → ℝ} (T : Tl b.u f t σ) :
    ∃ t' ≥ 0, ∃ σ', Tl a.u f t' σ' := by
  obtain ⟨φ, -, h1, h2, h3, h4⟩ := same_path ha hb hs
  obtain ⟨s₀, h5⟩ := (h3.eventually_ge_atTop t).exists_forall_of_atTop
  have hm : MapsTo φ (Ici (max 0 s₀)) (Ici t) := fun s hs => h5 s ((le_max_right _ _).trans hs)
  have hI : Ici (max 0 s₀) ⊆ Ici (0 : ℝ) := Ici_subset_Ici.2 (le_max_left _ _)
  refine ⟨_, le_max_left 0 s₀, σ ∘ φ, T.cont.comp (h1.mono hI) hm, fun s hs r hr hsr => T.mono (hm hs) (hm hr) (h2 (hI hs) (hI hr) hsr),
    T.top.comp h3, fun s hs => ?_⟩
  rw [h4 s ((le_max_left _ _).trans hs), T.eq _ (hm hs)]
  rfl

/-- **A property of all sections holds in all sections of the raised field.** -/
theorem all_raise {p : Seed} (hp : p.good) {Q : PlaneField → Prop} (h : ∀ᵐ x ∂wpField p.r, ∀ n : ℤ, Q (shift x.rep (n * p.r))) (c : ℝ) :
    ∀ᵐ x ∂wpField p.r, ∀ n : ℤ, Q (shift (shift x.rep (n * p.r)) c) := by
  have hr := N21_2.seed_r_pos hp
  rw [← N29_1.wpField_map_raise hp c] at h
  filter_upwards [ae_of_ae_map (N29_1.measurable_modField_raise hr c).aemeasurable h] with x a1 n
  obtain ⟨m₀, hm⟩ : ∃ m : ℤ, shift x.rep c = shift (x.raise c).rep (m * p.r) :=
    N21_2.reduce_eq_iff.1 (N21_2.reduce_rep hr (x.raise c))
  have e1 : shift (shift x.rep (n * p.r)) c = shift (x.raise c).rep ((m₀ + n : ℤ) * p.r) := by
    have : shift (shift x.rep (n * p.r)) c = shift (shift x.rep c) (n * p.r) := by
      rw [N25_2Pin.shift_shift, N25_2Pin.shift_shift, add_comm]
    rw [this, hm, N25_2Pin.shift_shift]
    congr 1; push_cast; ring
  rw [e1]
  exact a1 _

end IGBlueprint.Lib.N53_1Fin
