import IGBlueprint.Lib.N55_1FinDefs
import IGBlueprint.Lib.N55_1FinBnd
import IGBlueprint.Lib.N48_6FinRea
import IGBlueprint.Lib.N52_1FinHeiTop
import IGBlueprint.Lib.N54_2Fin

/-!
# Node 55.1: the contacts of the walls of different sheets

`contactStep`: the step 4. The height gap of the upper wall and the lower wall `j` turns above it is `j r - P/2`. `none`, `dim` are 52.1. For
`j r < B` the upper wall meets its own translate by `j` turns (54.2), so it meets the lower wall between them. If `j r` is at least `B`, then
`j` is the number of 54.3 (for `r < B`), or `j = 1` and the two walls are read as rays whose angles differ by less than a period.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N55_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N29_5Fin (Below below_deck)
open IGBlueprint.Lib.N40_3Fin (wl sigma_facts of_plaw)
open IGBlueprint.Lib.N40_4Fin (ae_two ae_next ae_fine_origin ae_origin_of_ray two_walls fibre_far mem_Rd wl_eq)
open IGBlueprint.Lib.N29_12Fin (lf lf_deck)
open IGBlueprint.Lib.N54_2Fin (Folds Meet)

variable {K : ℝ} {p : Seed}

theorem half_period (p : Seed) : period p.q / 2 = π * p.σ := by show 2 * π * chi p.q / 2 = π * chi p.q; ring

theorem sheet_ct (S : ℝ → PlaneField → Ray) (h : PlaneField) (a c : Passage) (ha : a.pos = lf p S h (π/2) 0) (hc : c.pos = lf p S h (3*π/2) 0)
    (j : ℕ) : Ct a c j = range (sheets p (3*π/2) (S (3*π/2) h) 0).pos ∩ range (sheets p (π/2) (S (π/2) h) j).pos := by
  unfold Ct
  rw [hc, ha]
  congr 2
  funext u
  show deck j (lf p S h (π/2) 0 u) = lf p S h (π/2) j u
  rw [← lf_deck, zero_add]

/-- **The clauses from 52.1.** -/
theorem dims (hp : p.sector K) (hr : period p.q / 2 < p.r) : ∀ᵐ x ∂wpField p.r, ∀ j : ℕ, 1 ≤ j →
    (2 * lp p.q ≤ j * p.r - period p.q / 2 → Ct (wa p x.rep) (wc p x.rep) j = ∅) ∧
    (j * p.r - period p.q / 2 < 2 * lp p.q → (Ct (wa p x.rep) (wc p x.rep) j).Nonempty →
      dimH (Complex.exp '' Ct (wa p x.rep) (wc p x.rep) j) = ENNReal.ofReal (contactDimension p.q (j * p.r - period p.q / 2))) := by
  have hg := hp.2.2.1
  have hk := N40_2Rep.sector_q_lt hp
  have hr0 := N21_2.seed_r_pos hg
  obtain ⟨Φ, S, F, hW⟩ := N54_3Fin.walls_step hg hk
  have := isProb_plaw hg
  filter_upwards [of_plaw hg (N52_1Fin.n52_1 p (plaw p) _ _ _ hg hk (N54_2Fin.frame_pair hg F (3*π/2) (π/2))), hW] with x h1 ⟨e1, e2⟩ j hj
  have hj' : p.r ≤ j * p.r := le_mul_of_one_le_left hr0.le (by exact_mod_cast hj)
  have h2 := h1 0 j (by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, Int.cast_natCast]
    rw [half_period] at hr
    linarith)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2
  have ha : (wa p x.rep).pos = lf p S x.rep (π/2) 0 := by unfold lf; rw [e1]; rfl
  have hc : (wc p x.rep).pos = lf p S x.rep (3*π/2) 0 := by unfold lf; rw [e2]; rfl
  have hΔ : (sheets p (3*π/2) (S (3*π/2) x.rep) 0).offset - (sheets p (π/2) (S (π/2) x.rep) j).offset = j * p.r - period p.q / 2 := by
    rw [half_period]
    show -(3*π/2) * p.σ - ((0:ℤ):ℝ) * p.r - (-(π/2) * p.σ - ((j:ℤ):ℝ) * p.r) = _
    push_cast; ring
  obtain ⟨-, -, h3, h4⟩ := h2
  rw [hΔ] at h3 h4
  rw [sheet_ct S x.rep _ _ ha hc j]
  refine ⟨h3, fun hlt hne => ?_⟩
  have := h4 hlt univ univ isOpen_univ isOpen_univ (by simpa only [image_univ] using hne)
  simpa only [image_univ] using this

theorem folds_add {e : PlaneRay} {j m : ℤ} (h : Folds e m) : Folds (e.addIndex j) m := by
  obtain ⟨s, t, h⟩ := h
  refine ⟨s, t, ?_⟩
  show (e.addIndex j).tipLog s = deck m ((e.addIndex j).tipLog t)
  have e1 : ∀ r, (e.addIndex j).tipLog r = deck j (e.tipLog r) := fun r => N29_1.tipLog_addIndex j r
  rw [e1, e1]
  rw [h]
  show deck j (deck m (e.tipLog t)) = _
  rw [deck_deck, deck_deck, add_comm]

/-- **The contacts below the first bound**, from 54.2. -/
theorem some_low (hp : p.sector K) : ∀ᵐ x ∂wpField p.r, ∀ j : ℕ, 1 ≤ j → j * p.r < 2 * lp p.q → (Ct (wa p x.rep) (wc p x.rep) j).Nonempty := by
  have hg := hp.2.2.1
  have hk := N40_2Rep.sector_q_lt hp
  have hr0 := N21_2.seed_r_pos hg
  have key : ∀ m : ℕ, ((m : ℝ) + 1) * p.r < 2 * lp p.q → ∀ᵐ x ∂wpField p.r, Folds (originRay p (3*π/2) x.rep) (m + 1) := fun m hm => by
    have h1 : p.r < 2 * lp p.q := by nlinarith [m.cast_nonneg (α := ℝ)]
    exact ae_origin_of_ray hp (N54_2Fin.folds_all hg hk (N54_2Fin.first_step hg hk h1) (N54_2Fin.zero_one_step hg hk)
      (N54_2Fin.over_step hg hk) (N54_2Fin.under_step hg hk) m hm) (fun e j h => folds_add h) _
  have key' : ∀ᵐ x ∂wpField p.r, ∀ m : ℕ, ((m : ℝ) + 1) * p.r < 2 * lp p.q → Folds (originRay p (3*π/2) x.rep) (m + 1) :=
    ae_all_iff.2 fun m => by
      by_cases hm : ((m : ℝ) + 1) * p.r < 2 * lp p.q
      · exact (key m hm).mono fun _ h _ => h
      · exact ae_of_all _ fun _ h => absurd h hm
  filter_upwards [key', ae_two hp, ae_fine_origin hp (3*π/2)] with x h1 h2 h3 j hj hlt
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  obtain ⟨s, t, e⟩ := h1 m (by push_cast at hlt; exact hlt)
  rw [← wl_eq h3] at e
  set a := wl p (π/2) x.rep
  set c := wl p (3*π/2) x.rep
  have hla : ProperLine a := h2.lo
  have hlc : ProperLine c := h2.up
  have haa : Below a (deck 1 ∘ a) := h2.le.trans h2.next
  have b1 : Below c (deck (m + 1 : ℤ) ∘ a) := h2.next.trans (below_deck hla haa (by omega))
  have b2 : Below (deck (m + 1 : ℤ) ∘ a) (deck (m + 1 : ℤ) ∘ c) := N29_9Fin.below_shift hla hlc h2.le _
  have h4 := N48_6Fin.on_mid hlc (N29_2.properLine_deck hla _) (N29_2.properLine_deck hlc _) b1 b2 (z := c s) ⟨s, rfl⟩ ⟨t, e.symm⟩
  refine ⟨c s, ⟨s, rfl⟩, ?_⟩
  push_cast
  exact h4

/-- **The first contact above a wide sector**, from the rays of the angles `3π/2` and `π/2 + r/σ`. -/
theorem some_one (hp : p.sector K) (hr : period p.q / 2 < p.r) (hlt : p.r - period p.q / 2 < 2 * lp p.q) :
    ∀ᵐ x ∂wpField p.r, (Ct (wa p x.rep) (wc p x.rep) 1).Nonempty := by
  have hg := hp.2.2.1
  have hk := N40_2Rep.sector_q_lt hp
  have hσ := (sigma_facts hp).1
  have hl : 0 < lam p.q := N29_8Fib.lam_pos hg
  rw [half_period] at hr hlt
  have hπ := Real.pi_pos
  have h1 : π < p.r / p.σ := (lt_div_iff₀ hσ).2 hr
  have hd : π/2 + p.r / p.σ - 3*π/2 ∈ Ioo 0 (p.r / p.σ) := ⟨by linarith, by linarith⟩
  have h2lp : 2 * lp p.q = lam p.q * (p.q / 2) := by
    have h0 := hg.1
    have hs := Real.sqrt_pos.2 h0
    show 2 * (π / Real.sqrt (16 / p.q)) = π / Real.sqrt p.q * (p.q / 2)
    rw [Real.sqrt_div (by norm_num), show (16:ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    field_simp
    nlinarith [Real.sq_sqrt h0.le]
  have hs : (π/2 + p.r / p.σ - 3*π/2) * p.σ / lam p.q - 2 < avoid p.q := by
    have e : (π/2 + p.r / p.σ - 3*π/2) * p.σ = p.r - π * p.σ := by field_simp; ring
    unfold avoid
    rw [e, sub_lt_sub_iff_right, div_lt_iff₀ hl]
    rw [h2lp] at hlt; linarith
  have h2 := two_walls hg hk hd (A := fun _ => True) (ψ := fun _ => 0) continuous_const (fun _ _ => rfl) True
    (fun a κ _ F => by
      filter_upwards [fibre_far hg hk hσ hd F hs, F.pair] with y h2 h3
      rw [mem_Rd continuous_const h3.old h3.new]
      obtain ⟨s, u, h4, -⟩ := (h2 0).1
      exact ⟨fun _ => ⟨s, u, h4, le_rfl⟩, fun _ => trivial⟩)
    (ae_of_all _ fun _ _ _ _ => trivial)
  filter_upwards [h2, ae_next hp] with x h3 h4
  obtain ⟨s, u, h5, -⟩ := h3.1 trivial
  rw [h4] at h5
  exact ⟨_, ⟨s, rfl⟩, ⟨u, h5⟩⟩

/-- **Step 4.** -/
theorem contactStep : ContactStep := by
  intro K p hp hr
  have hg := hp.2.2.1
  have hk := N40_2Rep.sector_q_lt hp
  have hr0 := N21_2.seed_r_pos hg
  have h3 : ∀ᵐ x ∂wpField p.r, ∀ j : ℕ, 1 ≤ j → j * p.r - period p.q / 2 < 2 * lp p.q → 2 * lp p.q ≤ j * p.r →
      (Ct (wa p x.rep) (wc p x.rep) j).Nonempty := by
    rcases lt_or_ge p.r (2 * lp p.q) with hB | hB
    · have hM : ∀ j : ℕ, 1 ≤ j → j * p.r - period p.q / 2 < 2 * lp p.q → 2 * lp p.q ≤ j * p.r → j = sourceMax p.q p.r := fun j hj h1 h2 => by
        refine le_antisymm ?_ (Nat.ceil_le.2 ((div_le_iff₀ hr0).2 h2))
        obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
        refine Nat.lt_ceil.2 ((lt_div_iff₀ hr0).2 ?_)
        push_cast at h1; linarith
      by_cases hm : sourceMax p.q p.r * p.r - period p.q / 2 < 2 * lp p.q
      · filter_upwards [N54_3Fin.n54_3 p ⟨hg.1, hk⟩ hg ⟨hr, hB⟩ hm] with x hx j hj h1 h2
        obtain ⟨z, hz, _, ⟨t, rfl⟩, e⟩ := hx
        rw [hM j hj h1 h2]
        exact ⟨z, hz, t, e⟩
      · exact ae_of_all _ fun x j hj h1 h2 => absurd (hM j hj h1 h2 ▸ h1) hm
    · by_cases h1 : p.r - period p.q / 2 < 2 * lp p.q
      · filter_upwards [some_one hp hr h1] with x hx j hj h2 h3
        have : j = 1 := by
          by_contra hne
          have h4 : (2:ℝ) ≤ j := by exact_mod_cast (show 2 ≤ j by omega)
          nlinarith
        rw [this]; exact hx
      · refine ae_of_all _ fun x j hj h2 _ => absurd (lt_of_le_of_lt ?_ h2) h1
        have : p.r ≤ j * p.r := le_mul_of_one_le_left hr0.le (by exact_mod_cast hj)
        linarith
  filter_upwards [dims hp hr, some_low hp, h3] with x a1 a2 a3
  have hs : ∀ j : ℕ, 1 ≤ j → j * p.r - period p.q / 2 < 2 * lp p.q → (Ct (wa p x.rep) (wc p x.rep) j).Nonempty := fun j hj h =>
    (lt_or_ge (j * p.r) (2 * lp p.q)).elim (a2 j hj) (a3 j hj h)
  exact ⟨fun j hj => (a1 j hj).1, hs, fun j hj h => (a1 j hj).2 h (hs j hj h)⟩

end IGBlueprint.Lib.N55_1Fin
