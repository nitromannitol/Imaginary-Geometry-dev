import IGBlueprint.Lib.N8_3FinCap

/-!
# Node 8.3: the collapse of two far groups

`cap_static`: see the header of `N8_3FinCap`. The word `u` and its collapsed word `two q Y p tL tR`
are compared outside the balls of radius `h K` about `p` and `-q`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_3Fin

open IGBlueprint IGBlueprint.Lib.N8_1Fin IGBlueprint.Lib.N6_3Fin

/-- The marks of `u` form a right group in `[p, p + A]` of total `tR`, a left group in
`[-q - A, -q]` of total `tL`, and marks at distance at least `Y` on the left, which bring the left
cumulative to `-2`. -/
structure Groups (u : Word) (q Y p A tL tR : ℝ) : Prop where
  marks : ∀ x ∈ u.marks, x = 0 ∨ (p ≤ x ∧ x ≤ p + A) ∨ (-q - A ≤ x ∧ x ≤ -q) ∨ x ≤ -Y
  right0 : ∀ r, 0 ≤ r → r < p → u.cum .right r = 0
  right1 : ∀ r, p + A ≤ r → u.cum .right r = tR
  left0 : ∀ r, 0 ≤ r → r < q → u.cum .left r = 0
  left1 : ∀ r, q + A ≤ r → r < Y → u.cum .left r = tL
  left2 : ∀ r, Y ≤ r → u.cum .left r = -2

theorem valid_boxOf {S : Finset ℝ} {δ : ℝ} (hδ : 0 < δ) (h0 : ∀ a ∈ S, δ < |a|)
    (hS : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 2 * δ < |a - b|) : (boxOf S δ).valid := by
  refine ⟨fun i => ⟨hδ, h0 _ (S.equivFin.symm i).2⟩, fun i j hij => ?_⟩
  have := hS _ (S.equivFin.symm i).2 _ (S.equivFin.symm j).2 fun h =>
    hij (S.equivFin.symm.injective (Subtype.ext h))
  show δ + δ < |((S.equivFin.symm i : S) : ℝ) - (S.equivFin.symm j : S)|
  linarith

/-- The marks near a centre are within `A` of it. -/
theorem confined_of {S : Finset ℝ} {δ θ : ℝ} {u : Word}
    (h : ∀ x ∈ u.marks, ∀ a ∈ S, |x - a| ≤ δ → |x - a| ≤ θ * δ) : (boxOf S δ).confined u θ :=
  fun x hx i => h x hx _ (S.equivFin.symm i).2

theorem limited_two {q Y p tL tR B : ℝ} (hL : |tL| ≤ B) (hR : |tR| ≤ B) (h2 : |-2 - tL| ≤ B) :
    (two q Y p tL tR).limited 3 B := by
  refine ⟨le_rfl, fun s m hm => ?_⟩
  cases s
  · have hm' : m ∈ ([(-q, tL), (-Y, -2 - tL)] : List (ℝ × ℝ)) := hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm'
    rcases hm' with rfl | rfl
    · exact hL
    · exact h2
  · have hm' : m ∈ ([(p, tR)] : List (ℝ × ℝ)) := hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm'
    subst hm'
    exact hR

theorem comparison_two {u : Word} (hu : u.ready) {q Y p A tL tR ρ θ : ℝ}
    (hG : Groups u q Y p A tL tR) (hρ : 0 < ρ) (hp : ρ < p) (hq : ρ < q) (hY : 2 * q ≤ Y)
    (hA0 : 0 ≤ A) (hA : A ≤ θ * ρ) (hθ : θ ≤ 1 / 4) :
    (boxOf {-q, p} ρ).comparison (two q Y p tL tR) u θ := by
  have hq0 : 0 < q := hρ.trans hq
  have hp0 : 0 < p := hρ.trans hp
  have hY0 : 0 < Y := by linarith
  have hθ0 : 0 ≤ θ := by
    by_contra h
    push Not at h
    nlinarith
  have hAρ : A < ρ := by nlinarith
  have hr := ready_two (tL := tL) (tR := tR) hq0 (show q ≤ Y by linarith) hp0
  refine ⟨valid_boxOf hρ ?_ ?_, hθ0, hθ, hr, hu, confined_of ?_, confined_of ?_, ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, abs_neg,
      abs_of_pos hq0, abs_of_pos hp0]
    exact ⟨hq, hp⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro a (rfl | rfl) b (rfl | rfl) hab
    · exact absurd rfl hab
    · rw [abs_of_neg (by linarith)]
      linarith
    · rw [abs_of_pos (by linarith)]
      linarith
    · exact absurd rfl hab
  · intro x hx a ha hxa
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    have hz : 0 ≤ θ * ρ := by positivity
    rw [abs_le] at hxa
    rcases marks_two hx with rfl | rfl | rfl | rfl <;> rcases ha with rfl | rfl
    · linarith [hxa.1, hxa.2]
    · linarith [hxa.1, hxa.2]
    · simpa using hz
    · linarith [hxa.1, hxa.2]
    · linarith [hxa.1, hxa.2]
    · linarith [hxa.1, hxa.2]
    · linarith [hxa.1, hxa.2]
    · simpa using hz
  · intro x hx a ha hxa
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rw [abs_le] at hxa ⊢
    rcases hG.marks x hx with rfl | h | h | h <;> rcases ha with rfl | rfl <;>
      constructor <;> linarith [hxa.1, hxa.2]
  · intro s
    cases s
    · rw [cum_two_left hq0 hY0, ite_eq_right (not_le.2 hq0), ite_eq_right (not_le.2 hY0),
        hG.left0 0 le_rfl hq0, add_zero]
    · rw [cum_two_right hp0, ite_eq_right (not_le.2 hp0), hG.right0 0 le_rfl hp0]
  · intro s x hx hxb
    rw [realPt_mem_boxOf] at hxb
    simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left,
      not_or, not_le] at hxb
    cases s
    · have hx0 : x < 0 := by simpa [Side.ray, Side.sign] using hx
      rw [abs_of_neg hx0, cum_two_left hq0 hY0]
      have h1 := hxb.1
      rw [sub_neg_eq_add, lt_abs] at h1
      rcases h1 with h1 | h1
      · rw [ite_eq_right (by linarith), ite_eq_right (by linarith),
          hG.left0 _ (by linarith) (by linarith), add_zero]
      · rw [ite_eq_left (by linarith)]
        by_cases h2 : Y ≤ -x
        · rw [ite_eq_left h2, hG.left2 _ h2]
          ring
        · rw [ite_eq_right h2, hG.left1 _ (by linarith) (not_le.1 h2), add_zero]
    · have hx0 : 0 < x := by simpa [Side.ray, Side.sign] using hx
      rw [abs_of_pos hx0, cum_two_right hp0]
      have h1 := hxb.2
      rw [lt_abs] at h1
      rcases h1 with h1 | h1
      · rw [ite_eq_left (by linarith), hG.right1 _ (by linarith)]
      · rw [ite_eq_right (by linarith), hG.right0 _ hx0.le (by linarith)]

/-- **Far groups are not approached.** -/
theorem cap_static {k tL tR : ℝ} (hk : ordinary k) (hL : -2 < tL) (hR : -2 < tR) (N : ℕ) (B : ℝ)
    {A Δ : ℝ} (hA0 : 0 ≤ A) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (u : Word) (q Y p : ℝ), u.ready → u.limited N B →
      Groups u q Y p A tL tR → K ≤ q → K ≤ p → 2 * q ≤ Y →
      chordal k u {c | ∃ z ∈ c.finiteTrace, 0 ≤ z.im ∧ (‖z - (p : ℂ)‖ ≤ Δ ∨ ‖z - ((-q : ℝ) : ℂ)‖ ≤ Δ)}
        ≤ ε := by
  obtain ⟨ε', hε', hεε⟩ : ∃ ε' : ℝ, 0 < ε' ∧ ENNReal.ofReal ε' * 3 ≤ ε := by
    obtain ⟨x, hx0, hx⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1
      (show (0 : ℝ≥0∞) < ε / 3 from ENNReal.div_pos hε.ne' (by norm_num))
    refine ⟨x, by exact_mod_cast hx0, ?_⟩
    rw [ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)).1 hx.le
  obtain ⟨h₁, h10, h11, hc1⟩ := cap_right tL hk hR hε'
  obtain ⟨h₂, h20, h21, hc2⟩ := cap_left tR hk hL hε'
  set B' : ℝ := max (max |tL| |tR|) (max |-2 - tL| (max B 1)) with hB'
  have hB'0 : 0 < B' := lt_of_lt_of_le one_pos
    ((le_max_right B 1).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hBB' : B ≤ B' := (le_max_left B 1).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨C, hC0, hC⟩ := tv_step hk.1 (max N 3) B' hB'0
  set h := min h₁ h₂ with hh
  have hh0 : 0 < h := lt_min h10 h20
  set K : ℝ := (4 * A + |Δ| + A * C / ε' + 1) / h with hK
  have hKh : h * K = 4 * A + |Δ| + A * C / ε' + 1 := mul_div_cancel₀ _ hh0.ne'
  have hAC : 0 ≤ A * C / ε' := by positivity
  have hK0 : 0 < K := by positivity
  have hρ : 0 < h * K := mul_pos hh0 hK0
  refine ⟨K, hK0, fun u q Y p hu hlim hG hq hp hY => ?_⟩
  have hq0 := hK0.trans_le hq
  have hp0 := hK0.trans_le hp
  have hh1 : h < 1 / 16 := (min_le_left _ _).trans_lt h11
  have hρK : h * K < K := by nlinarith
  set v := two q Y p tL tR with hv
  have hvr : v.ready := ready_two hq0 (by linarith) hp0
  have hcmp := comparison_two (θ := A / (h * K)) hu hG hρ (hρK.trans_le hp) (hρK.trans_le hq) hY hA0
    (by rw [div_mul_cancel₀ _ hρ.ne']) (by
      rw [div_le_div_iff₀ hρ (by norm_num), hKh]
      nlinarith [abs_nonneg Δ])
  set U := (boxOf {-q, p} (h * K)).union with hU
  have hMm : MeasurableSet (Miss U) := measurableSet_miss (isClosed_box _ _)
  have hvl : v.limited (max N 3) B' := by
    have h1 := limited_two (q := q) (Y := Y) (p := p) (tL := tL) (tR := tR) (B := B')
      ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _))
      ((le_max_left _ _).trans (le_max_right _ _))
    exact ⟨h1.1.trans (le_max_right _ _), h1.2⟩
  have hul : u.limited (max N 3) B' :=
    ⟨hlim.1.trans (le_max_left _ _), fun s m hm => (hlim.2 s m hm).trans hBB'⟩
  have h1 := hC _ v u _ hcmp hvl hul (Miss U) hMm subset_rfl
  have hPu : IsProbabilityMeasure (chordal k u) := StageLaw.isProbabilityMeasure_chordal hk.1 hu.1
  have hPv : IsProbabilityMeasure (chordal k v) := StageLaw.isProbabilityMeasure_chordal hk.1 hvr.1
  have h2 : chordal k u (Miss U)ᶜ ≤ chordal k v (Miss U)ᶜ + ENNReal.ofReal (C * (A / (h * K))) := by
    rw [prob_compl_eq_one_sub hMm, prob_compl_eq_one_sub hMm, tsub_le_iff_right]
    calc (1 : ℝ≥0∞) = (1 - chordal k v (Miss U)) + chordal k v (Miss U) :=
          (tsub_add_cancel_of_le prob_le_one).symm
      _ ≤ (1 - chordal k v (Miss U)) + (chordal k u (Miss U) +
            ENNReal.ofReal (C * (A / (h * K)))) := by gcongr
      _ = _ := by ring
  have h3 : chordal k v (Miss U)ᶜ ≤ ENNReal.ofReal ε' + ENNReal.ofReal ε' := by
    refine (measure_mono (t := Near p (h₁ * p) ∪ Near (-q) (h₂ * q)) fun c hc => ?_).trans
      ((measure_union_le _ _).trans (add_le_add (hc1 q Y p hq0 (by linarith) hp0)
        (hc2 q Y p hq0 hY hp0)))
    obtain ⟨x, hx, hxU⟩ := Set.not_disjoint_iff.1 hc
    rw [hU, mem_boxOf] at hxU
    obtain ⟨-, hxp, b, hb, hxb⟩ := hxU
    induction x using OnePoint.rec with
    | infty => exact absurd rfl hxp
    | coe z =>
      have hz : ‖z - (b : ℂ)‖ ≤ h * K := hxb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl
      · refine .inr ⟨z, hx, hz.trans ?_⟩
        exact mul_le_mul (min_le_right _ _) hq hK0.le h20.le
      · refine .inl ⟨z, hx, hz.trans ?_⟩
        exact mul_le_mul (min_le_left _ _) hp hK0.le h10.le
  have h4 : ENNReal.ofReal (C * (A / (h * K))) ≤ ENNReal.ofReal ε' := by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_div_assoc', div_le_iff₀ hρ, hKh]
    have : ε' * (A * C / ε') = A * C := mul_div_cancel₀ _ hε'.ne'
    nlinarith [abs_nonneg Δ, mul_nonneg hε'.le hA0]
  refine (measure_mono (t := (Miss U)ᶜ) fun c hc => ?_).trans (h2.trans ((add_le_add h3 h4).trans ?_))
  · obtain ⟨z, hz, hz0, hzd⟩ := hc
    refine Set.not_disjoint_iff.2 ⟨pt z, hz, ?_⟩
    rw [hU, mem_boxOf]
    refine ⟨N4_5.pt_mem_closure_half hz0, OnePoint.coe_ne_infty z, ?_⟩
    have hΔ : Δ ≤ h * K := by
      rw [hKh]
      linarith [le_abs_self Δ]
    rcases hzd with h5 | h5
    · exact ⟨p, by simp, h5.trans hΔ⟩
    · exact ⟨-q, by simp, h5.trans hΔ⟩
  · calc ENNReal.ofReal ε' + ENNReal.ofReal ε' + ENNReal.ofReal ε' = ENNReal.ofReal ε' * 3 := by ring
      _ ≤ ε := hεε

end IGBlueprint.Lib.N8_3Fin
