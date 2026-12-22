import IGBlueprint.Lib.ExtMillerWuBi
import IGBlueprint.Lib.ExtMillerWuImg
import IGBlueprint.Lib.ExtMillerWuWinC
import IGBlueprint.Lib.ExtMillerWuCov

/-!
# Miller–Wu, intersection dimension: reflected families, and the dimension from rich families
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

section
variable {α η x₀ x₁ c₀ L₀ ε c C δ₀ M c₀' : ℝ} {S S' : Finset ℕ} {l r w : ℕ → ℝ} {e : ℕ → ℕ → ℝ} {g : ℝ → ℝ}

/-- **The reflected image of a part of a family of intervals of equal length.** -/
theorem Fam.flip (h : Fam α η x₀ x₁ c₀ L₀ ε S l r w e) (hS : S' ⊆ S) (hg : BiL c C g) (hc : 0 < c)
    (hα : 0 < α) (hη : 0 < η) (heq : ∀ i ∈ S', ∀ j ∈ S', r i - l i = r j - l j) (hm : c₀' ≤ ∑ i ∈ S', w i)
    (h1 : ∀ i ∈ S', -M ≤ g (l i)) (h2 : ∀ i ∈ S', g (r i) ≤ -δ₀) (h3 : ∀ i ∈ S', C * (r i - l i) ≤ δ₀ / 8) :
    Fam α η δ₀ M c₀' (c ^ (-(α + η)) * L₀) (c ^ (-α) * ε) S' (fun i => -g (r i)) (fun i => -g (l i)) w e := by
  have hgs := hg.strictMono hc
  have hd : ∀ i ∈ S', 0 < r i - l i := fun i hi => sub_pos.2 (h.lr i (hS hi))
  refine ⟨fun i hi => by linarith [h2 i hi], fun i hi => neg_lt_neg (hgs (h.lr i (hS hi))),
    fun i hi => by linarith [h1 i hi], fun i hi => ?_, fun i hi j hj hij => ?_, fun i hi => h.w0 i (hS hi), h.e1, hm, ?_, ?_⟩
  · have a1 := (hg _ _ (h.lr i (hS hi)).le).2
    have a2 := h3 i hi
    have a3 := h2 i hi
    have a4 := hgs (h.lr i (hS hi))
    linarith
  · rcases h.dis i (hS hi) j (hS hj) hij with h4 | h4
    · exact Or.inr (neg_le_neg (hgs.monotone h4))
    · exact Or.inl (neg_le_neg (hgs.monotone h4))
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left h.en (Real.rpow_nonneg hc.le _))
    have hnn : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ (if i = j then 0 else w i * w j * e i j * |r i - r j| ^ (-(α + η))) := fun i hi j hj => by
      have := h.w0 i hi
      have := h.w0 j hj
      have := zero_le_one.trans (h.e1 i j)
      split_ifs <;> positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_trans (Finset.sum_le_sum fun i hi =>
      Finset.sum_le_sum_of_subset_of_nonneg hS fun j hj _ => hnn i (hS hi) j hj)
      (Finset.sum_le_sum_of_subset_of_nonneg hS fun i hi _ => Finset.sum_nonneg fun j hj => hnn i hi j hj))
      (Real.rpow_nonneg hc.le _))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    by_cases hij : i = j
    · simp [hij]
    simp only [hij, ↓reduceIte]
    have hA : 0 ≤ w i * w j * e i j := mul_nonneg (mul_nonneg (h.w0 i (hS hi)) (h.w0 j (hS hj)))
      (zero_le_one.trans (h.e1 i j))
    have hq := heq i hi j hj
    have hB : |(-g (l i)) - (-g (l j))| ^ (-(α + η)) ≤ c ^ (-(α + η)) * |r i - r j| ^ (-(α + η)) := by
      have hab : c * |r i - r j| ≤ |(-g (l i)) - (-g (l j))| ∧ 0 < |r i - r j| := by
        rcases h.dis i (hS hi) j (hS hj) hij with k1 | k1
        · have k2 := hd j hj
          have k3 := (hg (l i) (l j) (by linarith [h.lr i (hS hi)])).1
          rw [show r i - r j = -(l j - l i) by linarith, abs_neg, abs_of_pos (by linarith [h.lr i (hS hi)] : 0 < l j - l i)]
          exact ⟨(k3.trans (le_abs_self _)).trans (le_of_eq (by congr 1; ring)), by linarith [h.lr i (hS hi)]⟩
        · have k2 := hd i hi
          have k3 := (hg (l j) (l i) (by linarith [h.lr j (hS hj)])).1
          rw [show r i - r j = l i - l j by linarith, abs_of_pos (by linarith [h.lr j (hS hj)] : 0 < l i - l j), abs_sub_comm]
          exact ⟨(k3.trans (le_abs_self _)).trans (le_of_eq (by congr 1; ring)), by linarith [h.lr j (hS hj)]⟩
      rw [← Real.mul_rpow hc.le hab.2.le]
      exact Real.rpow_le_rpow_of_nonpos (mul_pos hc hab.2) hab.1 (by linarith)
    exact (mul_le_mul_of_nonneg_left hB hA).trans (le_of_eq (by ring))
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left h.dg (Real.rpow_nonneg hc.le _))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hS fun i hi _ =>
      mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (sub_pos.2 (h.lr i hi)).le _)) (Real.rpow_nonneg hc.le _))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have k1 := (hg _ _ (h.lr i (hS hi)).le).1
    have k2 : (-g (l i) - -g (r i)) ^ (-α) ≤ c ^ (-α) * (r i - l i) ^ (-α) := by
      rw [← Real.mul_rpow hc.le (hd i hi).le]
      exact Real.rpow_le_rpow_of_nonpos (mul_pos hc (hd i hi)) (by linarith) (by linarith)
    exact (mul_le_mul_of_nonneg_left k2 (sq_nonneg _)).trans (le_of_eq (by ring))
end

/-- **The dimension from rich families at arbitrarily small scales.** -/
theorem dim_of_rich {a α c L : ℝ} (ha : 0 < a) (hc : 0 < c) (hL : 0 ≤ L) {h : ℂ → ℂ} {φ : ℝ → ℂ} {K : Set ℂ}
    (hK : IsCompact K) (hinj : InjOn h QuantumZipper.H)
    (hclose : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Icc (4 : ℝ) 5, ∀ x' ∈ Icc (4 : ℝ) 5, ∀ y : ℝ, 0 < y → y < δ → |x - x'| < δ →
      dist (h (zp x y)) (φ x') < ε) {εs : ℕ → ℝ} (hε : Tendsto εs atTop (𝓝 0))
    (hR : ∃ᶠ n : ℕ in atTop, ∃ (y : ℝ) (S : Finset ℕ) (l r l' r' w : ℕ → ℝ) (A : Set ℝ), 0 < y ∧ y ≤ 1 / ((n : ℝ) + 1) ∧
      (∀ i ∈ S, 4 ≤ l i ∧ r i ≤ 5 ∧ r i - l i ≤ 1 / ((n : ℝ) + 1)) ∧ InjOn l S ∧ (∀ i ∈ S, 0 ≤ w i ∧ l' i < r' i) ∧
      Rich α c L (εs n) S l' r' w (fun i j => ek a (h (zp (l i) y)) (h (zp (l j) y))) A ∧
      ∀ i ∈ S, (A ∩ Icc (l' i) (r' i)).Nonempty → ∃ x ∈ Icc (l i) (r i), φ x ∈ K) :
    ENNReal.ofReal a ≤ dimH K := by
  classical
  refine dimH_ge_of_mass hK ha hc hL fun ε hε0 => ?_
  obtain ⟨δ, hδ, hcl⟩ := hclose ε hε0
  have h1 : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < δ := (tendsto_one_div_add_atTop_nhds_zero_nat).eventually_lt_const hδ
  have h2 : ∀ᶠ n : ℕ in atTop, L * εs n < ε := by
    have := hε.const_mul L
    rw [mul_zero] at this
    exact this.eventually_lt_const hε0
  obtain ⟨n, ⟨y, S, l, r, l', r', w, A, hy, hyn, hS, hlinj, hw, ⟨S', hS', hhit, hmass, hen, hdg⟩, hA⟩, hn1, hn2⟩ :=
    (hR.and_eventually (h1.and h2)).exists
  have hv : ∀ i ∈ S', 0 ≤ vv α l' r' w i := fun i hi =>
    mul_nonneg (hw i (hS' hi)).1 (Real.rpow_nonneg (sub_pos.2 (hw i (hS' hi)).2).le _)
  set T := S'.filter fun i => vv α l' r' w i ≠ 0 with hT
  have hTS : T ⊆ S' := Finset.filter_subset _ _
  refine ⟨T, fun i => h (zp (l i) y), vv α l' r' w, fun i hi => lt_of_le_of_ne (hv i (hTS hi)) (Finset.mem_filter.1 hi).2.symm,
    fun i hi => ?_, fun i hi j hj hij he => hij ?_, ?_, ?_, ?_⟩
  · obtain ⟨x, hx, hxK⟩ := hA i (hS' (hTS hi)) (hhit i (hTS hi))
    obtain ⟨h4, h5, h6⟩ := hS i (hS' (hTS hi))
    refine ⟨φ x, hxK, hcl _ ⟨h4, by linarith [hx.1, hx.2]⟩ _ ⟨h4.trans hx.1, hx.2.trans h5⟩ y hy (by linarith) ?_⟩
    rw [abs_sub_comm, abs_of_nonneg (by linarith [hx.1])]
    linarith [hx.2]
  · have h3 := hinj (show zp (l i) y ∈ QuantumZipper.H from hy) (show zp (l j) y ∈ QuantumZipper.H from hy) he
    exact hlinj (hS' (hTS hi)) (hS' (hTS hj)) (congrArg Complex.re h3)
  · refine hmass.trans (le_of_eq ?_)
    rw [hT, Finset.sum_filter_ne_zero]
  · refine le_trans ?_ hen
    have hnn : ∀ i ∈ S', ∀ j ∈ S', 0 ≤ (if i = j then 0 else vv α l' r' w i * vv α l' r' w j *
        ek a (h (zp (l i) y)) (h (zp (l j) y))) := fun i hi j hj => by
      have := hv i hi
      have := hv j hj
      have := zero_le_one.trans (one_le_ek a (h (zp (l i) y)) (h (zp (l j) y)))
      split_ifs <;> positivity
    refine le_trans (Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_)
      ((Finset.sum_le_sum fun i hi => Finset.sum_le_sum_of_subset_of_nonneg hTS fun j hj _ => hnn i (hTS hi) j hj).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hTS fun i hi _ => Finset.sum_nonneg fun j hj => hnn i hi j hj))
    split_ifs with hij
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_left (le_max_right _ _) (mul_nonneg (hv i (hTS hi)) (hv j (hTS hj)))
  · exact (Finset.sum_le_sum_of_subset_of_nonneg hTS fun i _ _ => sq_nonneg _).trans (hdg.trans hn2.le)

end IGBlueprint.Lib.ExtMillerWu
