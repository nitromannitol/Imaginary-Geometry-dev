import IGBlueprint.Lib.N29_4FinMeas

/-! # Node 29.4: measurability of marks and edges -/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped NNReal Classical

namespace IGBlueprint.Lib.N29_4Fin

open InteractingSLE
local notation "QH" => QuantumZipper.H

variable {Ω : Type*} [MeasurableSpace Ω] {X : Ω → HalfPath} {G : Set Ω} {t : ℝ≥0}

theorem le_extent_iff {a : HalfPath} (ha : a.valid) (s : Side) (t : ℝ≥0) {r : ℝ} (hr : 0 < r) :
    r ≤ a.extent s t ↔ ∃ u ∈ Icc 0 t, a.η u ∈ {z : ℂ | z.im = 0 ∧ r ≤ s.sign * z.re} := by
  have hσ := sign_or s
  have hbd := N29_3M.bddAbove_S ha.1 hσ t
  constructor
  · intro h
    have hK : IsCompact (N29_3M.S a.η s.sign t) := by
      have hcl : IsClosed (N29_3M.S a.η s.sign t) :=
        (isClosed_le continuous_const continuous_id).inter
          ((N29_3.isCompact_image ha.1 t).isClosed.preimage
            (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))
      obtain ⟨B, hB⟩ := hbd
      exact isCompact_Icc.of_isClosed_subset hcl fun x hx => ⟨hx.1, hB hx⟩
    obtain ⟨-, u, hu, he⟩ := hK.sSup_mem ⟨0, N29_3M.zero_mem_S ha.2.1 t⟩
    refine ⟨u, hu, ?_⟩
    rw [he]
    refine ⟨Complex.ofReal_im _, ?_⟩
    rw [Complex.ofReal_re, N29_3M.sign_mul_sign_mul hσ]
    exact h
  · rintro ⟨u, hu, h1, h2⟩
    refine h2.trans (le_csSup hbd ⟨hr.le.trans h2, u, hu, ?_⟩)
    rw [N29_3M.sign_mul_sign_mul hσ]
    exact Complex.ext (by simp) (by simp [h1])

section
variable (hG : MeasurableSet G) (hv : ∀ ω ∈ G, (X ω).valid)
  (hm : ∀ s ≤ t, Measurable fun ω => (X ω).η s)
include hG hv hm

theorem measurable_extent (s : Side) : Measurable fun ω => if ω ∈ G then (X ω).extent s t else 0 := by
  refine measurable_of_Ici fun r => ?_
  rcases le_or_gt r 0 with hr | hr
  · convert MeasurableSet.univ using 1
    ext ω
    simp only [mem_preimage, mem_Ici, mem_univ, iff_true]
    split_ifs with h
    · exact hr.trans (extent_nonneg (hv ω h) s t)
    · exact hr
  · have hQ : IsClosed {z : ℂ | z.im = 0 ∧ r ≤ s.sign * z.re} :=
      (isClosed_eq Complex.continuous_im continuous_const).inter
        (isClosed_le continuous_const (continuous_const.mul Complex.continuous_re))
    convert measurableSet_hit hG hv hm hQ using 1
    ext ω
    simp only [mem_preimage, mem_Ici, mem_ofPred_eq]
    by_cases h : ω ∈ G
    · simp only [h, if_true, true_and]
      exact le_extent_iff (hv ω h) s t hr
    · simp only [h, if_false, false_and, iff_false, not_le]; exact hr

theorem measurable_Bv (s : Side) (y : ℝ) :
    Measurable fun ω => if ω ∈ G ∧ (X ω).extent s t < s.sign * y then Bv (X ω) t y else 0 := by
  have hE : MeasurableSet {ω | ω ∈ G ∧ (X ω).extent s t < s.sign * y} := by
    have h1 := hG.inter (measurableSet_lt (measurable_extent hG hv hm s) (measurable_const (a := s.sign * y)))
    convert h1 using 1
    ext ω
    by_cases h : ω ∈ G <;> simp [h]
  set p : ℕ → ℂ := fun k => (y : ℂ) + ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) * Complex.I with hp
  have hpi : ∀ k, p k ∈ QH := fun k => by
    show 0 < (p k).im
    simp only [hp, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      Complex.I_re, mul_one, mul_zero, zero_add, add_zero]
    positivity
  have hpt : Tendsto p atTop (𝓝[QH] (y : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hpi⟩
    have h1 : Tendsto (fun k : ℕ => ((1 / ((k : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 := (tendsto_const_nhds (x := (y : ℂ))).add (h1.mul_const Complex.I)
    rw [Complex.ofReal_zero, zero_mul, add_zero] at h2
    exact h2
  refine measurable_of_tendsto_metrizable (f := fun (k : ℕ) ω =>
    if ω ∈ G ∧ (X ω).extent s t < s.sign * y then
      ((if ω ∈ G ∧ p k ∈ QH \ Kf (X ω) t then Gf (X ω) t (p k) else 0) : ℂ).re else 0) (fun k => ?_) ?_
  · exact Measurable.ite hE (Complex.continuous_re.measurable.comp (measurable_Gf hG hv hm (p k)))
      measurable_const
  · rw [tendsto_pi_nhds]
    intro ω
    by_cases hω : ω ∈ G ∧ (X ω).extent s t < s.sign * y
    · simp only [hω, and_self, if_true, true_and]
      have ha := hv ω hω.1
      obtain ⟨ρ, hρ, hd⟩ := free ha hω.2
      have h1 := (N29_3R.tendsto_bv (hull ha t) (mapOut ha t) hρ hd).comp hpt
      have h2 := (Complex.continuous_re.tendsto _).comp h1
      refine h2.congr' ?_
      have h3 := (tendsto_nhdsWithin_iff.1 hpt).1.eventually (ball_mem_nhds _ hρ)
      filter_upwards [h3] with k hk
      have : p k ∈ QH \ Kf (X ω) t := ⟨hpi k, disjoint_left.1 hd hk⟩
      simp only [Function.comp_apply, this, if_true]
    · simp only [hω, if_false]; exact tendsto_const_nhds

theorem measurable_edge (s : Side) : Measurable fun ω => if ω ∈ G then (X ω).edge s t else 0 := by
  set e : Ω → ℝ := fun ω => if ω ∈ G then (X ω).extent s t else 0 with he
  have hem := measurable_extent hG hv hm s
  set idx : ℕ → Ω → ℕ := fun k ω => ⌊(2 : ℝ) ^ k * e ω⌋₊ + 1 with hidx
  have him : ∀ k, Measurable (idx k) := fun k => ((hem.const_mul _).nat_floor).add_const 1
  refine measurable_of_tendsto_metrizable (f := fun (k : ℕ) ω =>
    (fun (ω : Ω) (j : ℕ) => if ω ∈ G ∧ (X ω).extent s t < s.sign * (s.sign * ((j : ℝ) / 2 ^ k)) then
      Bv (X ω) t (s.sign * ((j : ℝ) / 2 ^ k)) else 0) ω (idx k ω)) (fun k => ?_) ?_
  · exact Ito.measurable_comp_index (F := fun (ω : Ω) (j : ℕ) =>
      if ω ∈ G ∧ (X ω).extent s t < s.sign * (s.sign * ((j : ℝ) / 2 ^ k)) then
      Bv (X ω) t (s.sign * ((j : ℝ) / 2 ^ k)) else 0)
      (fun j => measurable_Bv hG hv hm s (s.sign * ((j : ℝ) / 2 ^ k))) (him k)
  · rw [tendsto_pi_nhds]
    intro ω
    by_cases hω : ω ∈ G
    · have ha := hv ω hω
      have he0 : e ω = (X ω).extent s t := by simp only [he, hω, if_true]
      have hen := extent_nonneg ha s t
      have hlt : ∀ k, (X ω).extent s t < (idx k ω : ℝ) / 2 ^ k := fun k => by
        rw [lt_div_iff₀ (by positivity), ← he0]
        simp only [hidx]; push_cast
        linarith [Nat.lt_floor_add_one ((2 : ℝ) ^ k * e ω)]
      have hle : ∀ k, (idx k ω : ℝ) / 2 ^ k ≤ (X ω).extent s t + (1 / 2) ^ k := fun k => by
        rw [div_le_iff₀ (by positivity), ← he0]
        simp only [hidx]; push_cast
        have h1 := Nat.floor_le (show 0 ≤ (2 : ℝ) ^ k * e ω by rw [he0]; positivity)
        have h2 : ((1 : ℝ) / 2) ^ k * 2 ^ k = 1 := by rw [← mul_pow]; norm_num
        nlinarith
      have ht : Tendsto (fun k => (idx k ω : ℝ) / 2 ^ k) atTop (𝓝[>] ((X ω).extent s t)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hlt⟩
        have h1 : Tendsto (fun k : ℕ => (X ω).extent s t + (1 / 2 : ℝ) ^ k) atTop
            (𝓝 ((X ω).extent s t + 0)) :=
          tendsto_const_nhds.add (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
        rw [add_zero] at h1
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun k => (hlt k).le) hle
      simp only [hω, true_and, if_true, N29_3M.sign_mul_sign_mul (sign_or s), hlt]
      exact (tendsto_edge ha).comp ht
    · simp only [hω, false_and, if_false]; exact tendsto_const_nhds

/-- **Marks are measurable.** -/
theorem measurable_mark (s : Side) {x : ℝ} (hx : 0 ≤ s.sign * x) :
    Measurable fun ω => if ω ∈ G then (X ω).mark s x t else 0 := by
  have hxa : |x| = s.sign * x := by rw [← abs_of_nonneg hx, abs_mul, abs_sign, one_mul]
  have hE : MeasurableSet {ω | |x| ≤ if ω ∈ G then (X ω).extent s t else 0} :=
    measurableSet_le measurable_const (measurable_extent hG hv hm s)
  have e : (fun ω => if ω ∈ G then (X ω).mark s x t else 0) = fun ω =>
      if |x| ≤ (if ω ∈ G then (X ω).extent s t else 0) then (if ω ∈ G then (X ω).edge s t else 0)
      else (if ω ∈ G ∧ (X ω).extent s t < s.sign * x then Bv (X ω) t x else 0) := by
    funext ω
    by_cases hω : ω ∈ G
    · simp only [hω, if_true, true_and]
      unfold HalfPath.mark
      split_ifs with h1 h2 h2
      · rfl
      · exact surv_eq (hv ω hω) h2
      · exact absurd (not_le.1 h1) (by rw [hxa]; exact h2)
    · simp [hω]
  rw [e]
  exact Measurable.ite hE (measurable_edge hG hv hm s) (measurable_Bv hG hv hm s x)

end

end IGBlueprint.Lib.N29_4Fin
