import IGBlueprint.Lib.N29_2B

/-!
# Node 29.2, item 2: comparison of two angles from 29.1's betweenness

* `Below.up_subset`, `above_of_below`: the mirror nesting. If `f` lies weakly below `g`, then
  `g` lies weakly above `f`.
* `upSet_translate`: a vertical translation of a line translates its upper side.
* `above_translate`: `Above` is invariant under a common vertical translation.
* `comparable_of_between`: the deck order. For vertical translates `F i = F 0 + i c I`
  (`c > 0`) of a proper line, and a proper line `g` lying between some `F i` and `F (i + 1)`,
  the translates increase and `g` is comparable with `F 0`. This is "the selected lines are
  ordered by Proposition angleorder and deck order" in the printed proof of 29.2.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N29_1

variable {f g : ℝ → ℂ}

/-- **Mirror nesting of upper sides.** -/
theorem Below.up_subset (hf : ProperLine f) (hg : ProperLine g)
    (h : range f ⊆ closure (downSet g)) : upSet g ⊆ upSet f := by
  obtain ⟨hU, hD, hdisj, hcov, -, -, ⟨Y₁, hY₁⟩, -⟩ := hf.sides
  obtain ⟨-, -, hdisj', -, hUc', -, ⟨Y₂, hY₂⟩, -⟩ := hg.sides
  have hmiss : upSet g ⊆ upSet f ∪ downSet f := by
    rw [hcov]
    intro z hz hzf
    exact Set.disjoint_left.1 hg.disjoint_closure_down hz (h hzf)
  rcases hUc'.subset_or_subset hU hD hdisj hmiss with hsub | hsub
  · exact hsub
  · exfalso
    set y := max Y₁ Y₂
    have h1 := hY₁ y (le_max_left _ _)
    have h2 := hY₂ y (le_max_right _ _)
    exact Set.disjoint_left.1 hdisj h1 (hsub h2)

theorem above_of_below (hf : ProperLine f) (hg : ProperLine g)
    (h : range f ⊆ closure (downSet g)) : Above f g := fun _ hz =>
  closure_mono (Below.up_subset hf hg h) (hg.subset_closure_sides hz).1

/-! ### Vertical translation -/

/-- Translation by `c I`. -/
def vshift (c : ℝ) : ℂ ≃ₜ ℂ := Homeomorph.addRight ((c : ℂ) * Complex.I)

theorem vshift_apply (c : ℝ) (z : ℂ) : vshift c z = z + (c : ℂ) * Complex.I := rfl

theorem range_vshift (c : ℝ) (f : ℝ → ℂ) :
    range (fun t => f t + (c : ℂ) * Complex.I) = vshift c '' range f := by
  rw [← range_comp]
  rfl

theorem compl_range_vshift (c : ℝ) (f : ℝ → ℂ) :
    (range (fun t => f t + (c : ℂ) * Complex.I))ᶜ = vshift c '' (range f)ᶜ := by
  rw [range_vshift, ← (vshift c).image_compl]

theorem cc_vshift (c : ℝ) (s : Set ℂ) (x : ℂ) :
    connectedComponentIn (vshift c '' s) (vshift c x) = vshift c '' connectedComponentIn s x := by
  by_cases hx : x ∈ s
  · exact ((vshift c).image_connectedComponentIn hx).symm
  · have hx' : vshift c x ∉ vshift c '' s := fun h =>
      hx ((vshift c).injective.mem_set_image.1 h)
    rw [connectedComponentIn_eq_empty hx, connectedComponentIn_eq_empty hx', image_empty]

theorem upSet_translate (c : ℝ) (f : ℝ → ℂ) :
    upSet (fun t => f t + (c : ℂ) * Complex.I) = vshift c '' upSet f := by
  ext z
  have hyz : ∀ y : ℝ, (y : ℂ) * Complex.I = vshift c (((y - c : ℝ) : ℂ) * Complex.I) := by
    intro y
    rw [vshift_apply]
    push_cast
    ring
  have hmem : ∀ y : ℝ, z ∈ connectedComponentIn
      (range (fun t => f t + (c : ℂ) * Complex.I))ᶜ ((y : ℂ) * Complex.I) ↔
      (vshift c).symm z ∈ connectedComponentIn (range f)ᶜ (((y - c : ℝ) : ℂ) * Complex.I) := by
    intro y
    rw [compl_range_vshift, hyz, cc_vshift]
    exact ⟨fun ⟨w, hw, hwz⟩ => by rw [← hwz, Homeomorph.symm_apply_apply]; exact hw,
      fun h => ⟨_, h, (vshift c).apply_symm_apply z⟩⟩
  have htend : Tendsto (fun y : ℝ => y - c) atTop atTop := tendsto_atTop_add_const_right _ _
    tendsto_id
  have htend' : Tendsto (fun y : ℝ => y + c) atTop atTop := tendsto_atTop_add_const_right _ _
    tendsto_id
  constructor
  · intro hz
    refine ⟨(vshift c).symm z, ?_, (vshift c).apply_symm_apply z⟩
    show ∀ᶠ y : ℝ in atTop, _
    have := (htend'.eventually hz)
    filter_upwards [this] with y hy
    rw [hmem] at hy
    simpa using hy
  · rintro ⟨w, hw, rfl⟩
    show ∀ᶠ y : ℝ in atTop, _
    filter_upwards [htend.eventually hw] with y hy
    rw [hmem, (vshift c).symm_apply_apply]
    exact hy

theorem above_translate (c : ℝ) {f g : ℝ → ℂ} (h : Above f g) :
    Above (fun t => f t + (c : ℂ) * Complex.I) (fun t => g t + (c : ℂ) * Complex.I) := by
  unfold Above at h ⊢
  rw [upSet_translate, range_vshift, ← (vshift c).image_closure]
  exact image_mono h

/-! ### The deck order and the comparison -/

/-- **Deck order and comparison.** -/
theorem comparable_of_between {F : ℤ → ℝ → ℂ} (hF : ∀ i, ProperLine (F i)) {c : ℝ}
    (htr : ∀ i t, F i t = F 0 t + ((c * i : ℝ) : ℂ) * Complex.I) (hg : ProperLine g)
    (hb : ∃ i, range g ⊆ closure (upSet (F i)) ∩ closure (downSet (F (i + 1)))) :
    (∀ i, Above (F i) (F (i + 1))) ∧ (Above (F 0) g ∨ Above g (F 0)) := by
  obtain ⟨i₀, hi₀⟩ := hb
  have h1 : Above (F i₀) g := fun _ hz => (hi₀ hz).1
  have h2 : Above g (F (i₀ + 1)) := above_of_below hg (hF _) fun _ hz => (hi₀ hz).2
  have hstep₀ : Above (F i₀) (F (i₀ + 1)) := Above.trans (hF _) hg h1 h2
  have hFeq : ∀ i, F i = fun t => F i₀ t + ((c * (i - i₀) : ℝ) : ℂ) * Complex.I := by
    intro i
    funext t
    rw [htr i, htr i₀]
    push_cast
    ring
  have hstep : ∀ i, Above (F i) (F (i + 1)) := by
    intro i
    have := above_translate (c * (i - i₀)) hstep₀
    rw [hFeq i, hFeq (i + 1)]
    convert this using 2
    rw [htr (i₀ + 1), htr i₀]
    push_cast
    ring
  refine ⟨hstep, ?_⟩
  -- monotone chains
  have hup : ∀ n : ℕ, ∀ i, Above (F i) (F (i + n)) := by
    intro n
    induction n with
    | zero =>
      intro i
      simp only [Nat.cast_zero, add_zero]
      exact (hF i).subset_closure_sides.trans inter_subset_left
    | succ n ih =>
      intro i
      have := Above.trans (hF i) (hF (i + n)) (ih i) (hstep (i + n))
      simpa [add_assoc] using this
  have hle : ∀ i j, i ≤ j → Above (F i) (F j) := by
    intro i j hij
    obtain ⟨n, hn⟩ : ∃ n : ℕ, j = i + n := ⟨(j - i).toNat, by omega⟩
    rw [hn]
    exact hup n i
  rcases le_or_gt 0 i₀ with h | h
  · left
    exact Above.trans (hF 0) (hF i₀) (hle 0 i₀ h) h1
  · right
    exact Above.trans hg (hF (i₀ + 1)) h2 (hle (i₀ + 1) 0 (by omega))

/-- A proper line differs from each of its nonzero vertical translates. -/
theorem range_ne_translate (hf : ProperLine f) {c : ℝ} (hc : c ≠ 0) :
    range f ≠ range (fun t => f t + (c : ℂ) * Complex.I) := by
  intro heq
  set x := (f 0).re
  obtain ⟨H, hH⟩ := hf.exists_im_bound x x
  -- every translate `f 0 + n c I` lies on the line
  have hmem : ∀ n : ℕ, f 0 + ((n * c : ℝ) : ℂ) * Complex.I ∈ range f := by
    intro n
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      have : f 0 + ((n * c : ℝ) : ℂ) * Complex.I + (c : ℂ) * Complex.I ∈
          range (fun t => f t + (c : ℂ) * Complex.I) := by
        obtain ⟨t, ht⟩ := ih
        exact ⟨t, by show f t + _ = _; rw [ht]⟩
      rw [← heq] at this
      convert this using 1
      push_cast
      ring
  obtain ⟨n, hn⟩ := exists_nat_gt ((H + |(f 0).im|) / |c|)
  obtain ⟨t, ht⟩ := hmem n
  have hre : (f t).re ∈ Icc x x := by
    rw [ht]
    simp [x]
  have h1 := hH t hre
  rw [ht] at h1
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, add_zero, mul_one] at h1
  have hcpos : 0 < |c| := abs_pos.2 hc
  have h2 : H + |(f 0).im| < n * |c| := (div_lt_iff₀ hcpos).1 hn
  have h3 : |(n : ℝ) * c| = n * |c| := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
  have h4 : |(n : ℝ) * c| ≤ |(f 0).im + n * c| + |(f 0).im| := by
    have := abs_sub_abs_le_abs_sub ((n : ℝ) * c) (-(f 0).im)
    rw [abs_neg, sub_neg_eq_add, add_comm] at this
    linarith
  linarith

/-- With the deck order, consecutive translates are strictly ordered. -/
theorem lt_succ_of_translates {F : ℤ → ℝ → ℂ} (hF : ∀ i, ProperLine (F i)) {c : ℝ} (hc : c ≠ 0)
    (htr : ∀ i t, F i t = F 0 t + ((c * i : ℝ) : ℂ) * Complex.I)
    (hstep : ∀ i, Above (F i) (F (i + 1))) (i : ℤ) : Lt (F i) (F (i + 1)) := by
  refine ⟨hstep i, ?_⟩
  have : F (i + 1) = fun t => F i t + (c : ℂ) * Complex.I := by
    funext t
    rw [htr (i + 1), htr i]
    push_cast
    ring
  rw [this]
  exact range_ne_translate (hF i) hc

end IGBlueprint.Lib.N29_1
