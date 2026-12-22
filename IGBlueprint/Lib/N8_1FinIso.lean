import IGBlueprint.Lib.MathlibAll

/-!
# Node 8.1: small motions of the line

`exists_iso`: finitely many points whose motions tend to zero are moved by increasing
homeomorphisms of the line that tend to the identity.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N8_1Fin

/-- The tent of width `δ` about `s`. -/
def tent (δ s x : ℝ) : ℝ := max 0 (1 - |x - s| / δ)

theorem tent_nonneg (δ s x : ℝ) : 0 ≤ tent δ s x := le_max_left _ _

theorem tent_self (δ s : ℝ) : tent δ s s = 1 := by simp [tent]

theorem tent_le {δ : ℝ} (hδ : 0 < δ) (s x : ℝ) : tent δ s x ≤ 1 :=
  max_le zero_le_one (by linarith [div_nonneg (abs_nonneg (x - s)) hδ.le])

theorem tent_far {δ s x : ℝ} (hδ : 0 < δ) (h : δ ≤ |x - s|) : tent δ s x = 0 :=
  max_eq_left (by linarith [(one_le_div hδ).2 h])

theorem tent_lip {δ : ℝ} (hδ : 0 < δ) (s x y : ℝ) : |tent δ s x - tent δ s y| ≤ |x - y| / δ := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero]
  refine max_le (by positivity) ?_
  rw [show (1 - |x - s| / δ - (1 - |y - s| / δ)) = (|y - s| - |x - s|) / δ by ring, abs_div,
    abs_of_pos hδ]
  refine div_le_div_of_nonneg_right ?_ hδ.le
  refine (abs_abs_sub_abs_le (y - s) (x - s)).trans ?_
  rw [show y - s - (x - s) = y - x by ring, abs_sub_comm]

theorem continuous_tent {δ : ℝ} (s : ℝ) : Continuous (tent δ s) := by
  unfold tent
  fun_prop

/-- **Small motions of finitely many points extend to increasing homeomorphisms.** -/
theorem exists_iso {ι : Type*} [Finite ι] {p : ι → ℝ} {q : ℕ → ι → ℝ}
    (hq : ∀ i, Tendsto (fun n => q n i) atTop (𝓝 (p i)))
    (he : ∀ i j, p i = p j → ∀ᶠ n in atTop, q n i = q n j) :
    ∃ T : ℕ → ℝ ≃o ℝ, (∀ x, Tendsto (fun n => T n x) atTop (𝓝 x)) ∧
      ∀ᶠ n in atTop, ∀ i, T n (p i) = q n i := by
  classical
  have := Fintype.ofFinite ι
  -- a gap between the points
  obtain ⟨δ, hδ, hgap⟩ : ∃ δ > 0, ∀ i j, p i ≠ p j → δ ≤ |p i - p j| := by
    have h : ∀ x : ι × ι, ∃ δ > 0, p x.1 ≠ p x.2 → δ ≤ |p x.1 - p x.2| := fun x => by
      by_cases hx : p x.1 = p x.2
      · exact ⟨1, one_pos, fun h => absurd hx h⟩
      · exact ⟨_, abs_pos.2 (sub_ne_zero.2 hx), fun _ => le_rfl⟩
    choose d hd hd' using h
    rcases isEmpty_or_nonempty (ι × ι) with h0 | h0
    · exact ⟨1, one_pos, fun i j => (h0.false (i, j)).elim⟩
    · obtain ⟨x, hx⟩ := Finite.exists_min d
      exact ⟨d x, hd x, fun i j hij => (hx (i, j)).trans (hd' (i, j) hij)⟩
  set S : Finset ℝ := Finset.univ.image p with hS
  have hr : ∀ x : S, ∃ i, p i = x := fun x => by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 x.2
    exact ⟨i, hi⟩
  choose r hr using hr
  set e : ℕ → S → ℝ := fun n s => q n (r s) - s with he'
  have hsum : Tendsto (fun n => ∑ s, |e n s|) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ s : S, |(0 : ℝ)| by simp]
    refine tendsto_finsetSum _ fun s _ => ?_
    have := (hq (r s)).sub_const (s : ℝ)
    rw [hr, sub_self] at this
    exact this.abs
  set D : ℕ → ℝ → ℝ := fun n x => ∑ s : S, e n s * tent δ s x with hD
  have hDle : ∀ n x, |D n x| ≤ ∑ s, |e n s| := fun n x => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
    rw [abs_mul, abs_of_nonneg (tent_nonneg _ _ _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (tent_le hδ _ _)
  have hDlip : ∀ n x y, |D n x - D n y| ≤ (∑ s, |e n s|) * (|x - y| / δ) := fun n x y => by
    rw [hD]
    simp only
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (tent_lip hδ _ _ _) (abs_nonneg _)
  have hDc : ∀ n, Continuous (D n) := fun n =>
    continuous_finsetSum _ fun s _ => continuous_const.mul (continuous_tent _)
  have hiso : ∀ n, ∑ s, |e n s| < δ → ∃ T : ℝ ≃o ℝ, ∀ x, T x = x + D n x := by
    intro n hn
    have hmono : StrictMono fun x => x + D n x := by
      intro x y hxy
      have h1 := hDlip n x y
      have h2 : (∑ s, |e n s|) * (|x - y| / δ) < |x - y| := by
        have h3 : 0 < |x - y| := abs_pos.2 (sub_ne_zero.2 hxy.ne)
        rw [mul_div_assoc', div_lt_iff₀ hδ, mul_comm]
        exact mul_lt_mul_of_pos_left hn h3
      rw [abs_of_neg (sub_neg.2 hxy)] at h1 h2
      have := (abs_le.1 h1).2
      show x + D n x < y + D n y
      linarith
    have hc : Continuous fun x => x + D n x := continuous_id.add (hDc n)
    have hsurj : Function.Surjective fun x => x + D n x := by
      refine hc.surjective ?_ ?_
      · exact tendsto_atTop_add_right_of_le _ (-∑ s, |e n s|) tendsto_id
          fun x => (abs_le.1 (hDle n x)).1
      · exact tendsto_atBot_add_right_of_ge _ (∑ s, |e n s|) tendsto_id
          fun x => (abs_le.1 (hDle n x)).2
    exact ⟨hmono.orderIsoOfSurjective _ hsurj, fun x => rfl⟩
  have hev : ∀ᶠ n in atTop, ∑ s, |e n s| < δ := hsum.eventually (gt_mem_nhds hδ)
  choose T hT using hiso
  refine ⟨fun n => if h : ∑ s, |e n s| < δ then T n h else OrderIso.refl ℝ, fun x => ?_, ?_⟩
  · have h1 : Tendsto (fun n => D n x) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => hDle n x) hsum
    have h2 : Tendsto (fun n => x + D n x) atTop (𝓝 x) := by simpa using h1.const_add x
    refine h2.congr' ?_
    filter_upwards [hev] with n hn
    rw [dite_eq_left hn, hT]
  · have h1 : ∀ᶠ n in atTop, ∀ i, q n (r ⟨p i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩) =
        q n i := by
      rw [eventually_all]
      exact fun i => he _ _ (hr _)
    filter_upwards [hev, h1] with n hn h1 i
    rw [dite_eq_left hn, hT]
    set s₀ : S := ⟨p i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    have h2 : D n (p i) = e n s₀ := by
      rw [hD]
      simp only
      rw [Finset.sum_eq_single s₀, tent_self, mul_one]
      · intro s _ hs
        rw [tent_far hδ, mul_zero]
        rw [← hr s]
        refine hgap _ _ fun h => hs (Subtype.ext ?_)
        rw [← hr s, ← h]
      · exact fun h => absurd (Finset.mem_univ _) h
    rw [h2, he']
    simp only
    rw [h1 i]
    ring

end IGBlueprint.Lib.N8_1Fin
