import IGBlueprint.Lib.N15_4FinTail
import IGBlueprint.Lib.N5_4FinSample

/-!
# Node 15.4: the positive event for the holder

**`holder_pos`**: let the boundary data `b₀` be constant, equal to `β - λ` with `0 < β < 2λ`, on
`|y| ≤ r₀`, with far data of cumulatives `> -2`. If the chord with adjacent weights
`-β/λ`, `β/λ - 2` visits the compact set `J ⊂ (0,r)`, `r < r₀`, before leaving the closed disk of
radius `r` with positive probability, then so does the chord of `b₀` from `0`, having no point of
`[-X, 0]` after the visit.

First the adjacent word gets the far data (`N5_4Fin.land_reweight`), which gives a legal word;
`land_avoid_pos` applies to it; then the data are changed over `r₀ ≤ |y| ≤ R` (`pos_of_change`),
which the event avoids.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_4Fin

open IGBlueprint IGBlueprint.Lib.N5_2 IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N5_4Fin

/-- Two marks on each side. -/
def twoStep (R l r sl sr : ℝ) : Word := ⟨[(0, l), (-R, sl)], [(0, r), (R, sr)]⟩

section Two

variable {R l r sl sr : ℝ}

theorem twoStep_ordered (hR : 0 < R) : (twoStep R l r sl sr).ordered := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show Antitone (fun i : Fin 2 => ([(0, l), (-R, sl)].get i : ℝ × ℝ).1)
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [hR.le]
  · show ∀ i : Fin 2, ([(0, l), (-R, sl)].get i : ℝ × ℝ).1 ≤ 0
    intro i
    fin_cases i <;> simp [hR.le]
  · show Monotone (fun i : Fin 2 => ([(0, r), (R, sr)].get i : ℝ × ℝ).1)
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [hR.le]
  · show ∀ i : Fin 2, 0 ≤ ([(0, r), (R, sr)].get i : ℝ × ℝ).1
    intro i
    fin_cases i <;> simp [hR.le]

theorem twoStep_cum_left (hR : 0 < R) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (twoStep R l r sl sr).cum .left ρ = l + if R ≤ ρ then sl else 0 := by
  show (∑ i : Fin 2, if |([(0, l), (-R, sl)].get i : ℝ × ℝ).1| ≤ ρ
    then ([(0, l), (-R, sl)].get i : ℝ × ℝ).2 else 0) = _
  rw [Fin.sum_univ_two]
  simp [hρ, abs_of_pos hR]

theorem twoStep_cum_right (hR : 0 < R) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (twoStep R l r sl sr).cum .right ρ = r + if R ≤ ρ then sr else 0 := by
  show (∑ i : Fin 2, if |([(0, r), (R, sr)].get i : ℝ × ℝ).1| ≤ ρ
    then ([(0, r), (R, sr)].get i : ℝ × ℝ).2 else 0) = _
  rw [Fin.sum_univ_two]
  simp [hρ, abs_of_pos hR]

theorem twoStep_legal (hR : 0 < R) (h1 : -2 < l) (h2 : -2 < r) (h3 : -2 < l + sl)
    (h4 : -2 < r + sr) : (twoStep R l r sl sr).legal := by
  refine ⟨twoStep_ordered hR, fun s ρ hρ => ?_⟩
  cases s
  · rw [twoStep_cum_left hR hρ]
    split_ifs
    · exact h3
    · rwa [add_zero]
  · rw [twoStep_cum_right hR hρ]
    split_ifs
    · exact h4
    · rwa [add_zero]

theorem twoStep_minL (hl : l ≤ 0) (h1 : -2 < l) (h3 : -2 < l + sl) :
    -2 < ∑ i, min ((twoStep R l r sl sr).ρL i) 0 := by
  show -2 < ∑ i : Fin 2, min (([(0, l), (-R, sl)].get i : ℝ × ℝ).2) 0
  rw [Fin.sum_univ_two]
  show -2 < min l 0 + min sl 0
  rw [min_eq_left hl]
  rcases le_total sl 0 with h | h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h, add_zero]

theorem twoStep_minR (hr : r ≤ 0) (h1 : -2 < r) (h3 : -2 < r + sr) :
    -2 < ∑ i, min ((twoStep R l r sl sr).ρR i) 0 := by
  show -2 < ∑ i : Fin 2, min (([(0, r), (R, sr)].get i : ℝ × ℝ).2) 0
  rw [Fin.sum_univ_two]
  show -2 < min r 0 + min sr 0
  rw [min_eq_left hr]
  rcases le_total sr 0 with h | h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h, add_zero]

end Two

/-- The adjacent chord as the chord of a word with idle far marks. -/
theorem adjLaw_eq {k R l r : ℝ} (hk : 0 < k) (hR : 0 < R) :
    adjLaw k l r = chordal k (twoStep R l r 0 0) := by
  have ho : (Word.adjacent l r).ordered := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j _; rw [Subsingleton.elim (α := Fin 1) i j]
    · intro i; rw [Subsingleton.elim (α := Fin 1) i 0]; exact le_rfl
    · intro i j _; rw [Subsingleton.elim (α := Fin 1) i j]
    · intro i; rw [Subsingleton.elim (α := Fin 1) i 0]; exact le_rfl
  refine N14_1.chordal_eq_of_cum hk ho (twoStep_ordered hR) fun s ρ hρ => ?_
  cases s
  · rw [twoStep_cum_left hR hρ]
    show (∑ i : Fin 1, if |([(0, l)].get i : ℝ × ℝ).1| ≤ ρ
      then ([(0, l)].get i : ℝ × ℝ).2 else 0) = _
    rw [Fin.sum_univ_one]
    simp [hρ]
  · rw [twoStep_cum_right hR hρ]
    show (∑ i : Fin 1, if |([(0, r)].get i : ℝ × ℝ).1| ≤ ρ
      then ([(0, r)].get i : ℝ × ℝ).2 else 0) = _
    rw [Fin.sum_univ_one]
    simp [hρ]

/-- Constant data near the root: the value is `β - λ` up to `R`. -/
def flat (b₀ : Steps) (a R : ℝ) : Steps := patch b₀ ⟨fun _ => a, ∅⟩ 0 R

theorem flat_valid {b₀ : Steps} (hb : b₀.valid) (a R : ℝ) : (flat b₀ a R).valid :=
  patch_valid hb (fun _ _ => Eventually.of_forall fun _ => rfl) _ _

theorem flat_in {b₀ : Steps} {a R y : ℝ} (h : |y| ≤ R) : (flat b₀ a R).value y = a :=
  ite_eq_left ⟨abs_nonneg y, h⟩

theorem flat_out {b₀ : Steps} {a R y : ℝ} (h : R < |y|) : (flat b₀ a R).value y = b₀.value y :=
  ite_eq_right fun h' => absurd h'.2 (not_le.2 h)

/-- One-sided cumulatives from one-sided values. -/
theorem cum_right_of {k : ℝ} (hk : 0 < k) {b : Steps} (hb : b.valid) {ρ c : ℝ} (hρ : 0 ≤ ρ)
    (h : ∀ᶠ z in 𝓝[>] ρ, b.value z = lam k * (1 + c)) : (b.word k 0 0).cum .right ρ = c := by
  have h1 := cum_right_lim hk hb 0 0 hρ
  rw [add_zero, zero_mul, add_zero, limR_eq h] at h1
  have := mul_left_cancel₀ (N4_3.lam_pos hk).ne' h1
  linarith

theorem cum_left_of {k : ℝ} (hk : 0 < k) {b : Steps} (hb : b.valid) {ρ c : ℝ} (hρ : 0 ≤ ρ)
    (h : ∀ᶠ z in 𝓝[<] (-ρ), b.value z = -lam k * (1 + c)) : (b.word k 0 0).cum .left ρ = c := by
  have h1 := cum_left_lim hk hb 0 0 hρ
  rw [add_zero, zero_mul, add_zero, limL_eq h] at h1
  have := mul_left_cancel₀ (neg_ne_zero.2 (N4_3.lam_pos hk).ne') h1
  linarith

/-- **The positive event for the holder.** -/
theorem holder_pos {k : ℝ} (hk : flowing k) {b₀ : Steps} (hb : b₀.valid) {β r r₀ : ℝ}
    (hβ : β ∈ Ioo 0 (2 * lam k)) (hr : 0 < r) (hr₀ : r < r₀)
    (hc : ∀ y, |y| ≤ r₀ → b₀.value y = β - lam k) {M cL cR : ℝ} (hcL : -2 < cL) (hcR : -2 < cR)
    (hML : ∀ y, y < -M → b₀.value y = -lam k * (1 + cL))
    (hMR : ∀ y, M < y → b₀.value y = lam k * (1 + cR)) {J : Set ℝ} (hJ : IsCompact J)
    (hJr : J ⊆ Ioo 0 r) (X : ℝ)
    (h : 0 < adjLaw k (-β / lam k) (β / lam k - 2) (Land J (Metric.closedBall 0 r))) :
    0 < chordal k (b₀.word k 0 0)
      {c | N4_5I.Good c ∧ Past J (Metric.closedBall 0 r) (Icc (-X) 0) c} := by
  have hk0 := hk.1
  have hlam := N4_3.lam_pos hk0
  set l := -β / lam k with hl
  set ρ' := β / lam k - 2 with hρ'
  have e1 : lam k * (β / lam k) = β := by field_simp
  have hl1 : lam k * (1 + l) = lam k - β := by
    rw [hl, neg_div]; linear_combination -e1
  have hr1 : lam k * (1 + ρ') = β - lam k := by
    rw [hρ']; linear_combination e1
  have hq0 : 0 < β / lam k := div_pos hβ.1 hlam
  have hq2 : β / lam k < 2 := by rw [div_lt_iff₀ hlam]; exact hβ.2
  have l1 : -2 < l := by rw [hl, neg_div]; linarith
  have l2 : l ≤ 0 := by rw [hl, neg_div]; linarith
  have r1 : -2 < ρ' := by rw [hρ']; linarith
  have r2 : ρ' ≤ 0 := by rw [hρ']; linarith
  set R := max (5 * r + 1) (max r₀ (max M X)) with hRdef
  have hR1 : 5 * r + 1 ≤ R := le_max_left _ _
  have hR2 : r₀ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hR3 : M ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hR0 : 0 < R := by linarith
  have hJne : J.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty] at hn
    refine h.ne' (measure_mono_null (t := ∅) ?_ measure_empty)
    rintro c ⟨t, ht, -⟩
    rw [hn, image_empty] at ht
    exact ht
  have hJ0 : (0 : ℝ) ∉ J := fun h0 => lt_irrefl _ (hJr h0).1
  -- the far data
  set v := twoStep R l ρ' (cL - l) (cR - ρ') with hv
  have hvl : v.legal := twoStep_legal hR0 l1 r1 (by linarith) (by linarith)
  have hv0 : (twoStep R l ρ' 0 0).legal :=
    twoStep_legal hR0 l1 r1 (by linarith) (by linarith)
  have rdy : ∀ {u : Word}, u.legal → u.ready := fun hu =>
    N5_2Fin.ready_of_cum hu.1 fun s => hu.2 s 0 le_rfl
  have hBall : IsCompact (Metric.closedBall (0 : ℂ) r) := isCompact_closedBall 0 r
  rw [adjLaw_eq hk0 hR0] at h
  have h2 : 0 < chordal k v (Land J (Metric.closedBall 0 r)) := by
    refine land_reweight (w := twoStep R l ρ' 0 0) ⟨hk0, hk.2.le⟩ (rdy hv0) (rdy hvl) rfl rfl
      (fun i => ?_) (fun i => ?_) hr (fun i hi => ?_) (fun i hi => ?_) hJ hJne hJ0 hBall
      Subset.rfl h
    · change Fin 2 at i
      fin_cases i <;> rfl
    · change Fin 2 at i
      fin_cases i <;> rfl
    · change Fin 2 at i
      fin_cases i
      · exact absurd rfl hi
      · show -R ≤ _
        linarith
    · change Fin 2 at i
      fin_cases i
      · exact absurd rfl hi
      · show _ ≤ R
        exact hR1
  -- the strong Markov property
  set Z : Set ℝ := Icc (-X) 0 ∪ band r₀ R with hZ
  have hZc : IsCompact Z := isCompact_Icc.union (isCompact_band _ _)
  have hJZ : Disjoint J Z := by
    rw [disjoint_left]
    rintro y hy (hy' | hy')
    · exact absurd (hJr hy).1 (not_lt.2 hy'.2)
    · have := hy'.1
      rw [abs_of_pos (hJr hy).1] at this
      linarith [(hJr hy).2]
  have h3 := land_avoid_pos hk hvl (twoStep_minL l2 l1 (by linarith))
    (twoStep_minR r2 r1 (by linarith)) hJ hJ0 hBall hZc hJZ h2
  -- the chord of the flattened data
  have hfv := flat_valid hb (β - lam k) R
  have h4 : chordal k v = chordal k ((flat b₀ (β - lam k) R).word k 0 0) := by
    refine N14_1.chordal_eq_of_cum hk0 hvl.1 (word_ordered _ _ _ _) fun s ρ hρ => ?_
    symm
    cases s
    · rw [twoStep_cum_left hR0 hρ]
      refine cum_left_of hk0 hfv hρ ?_
      split_ifs with hRρ
      · filter_upwards [self_mem_nhdsWithin] with z hz
        have hz' : z < -ρ := hz
        rw [flat_out (by rw [abs_of_neg (by linarith)]; linarith), hML z (by linarith)]
        ring
      · push Not at hRρ
        filter_upwards [Ioo_mem_nhdsLT (show -R < -ρ by linarith)] with z hz
        rw [flat_in (abs_le.2 ⟨hz.1.le, by linarith [hz.2]⟩)]
        linear_combination hl1
    · rw [twoStep_cum_right hR0 hρ]
      refine cum_right_of hk0 hfv hρ ?_
      split_ifs with hRρ
      · filter_upwards [self_mem_nhdsWithin] with z hz
        have hz' : ρ < z := hz
        rw [flat_out (by rw [abs_of_pos (by linarith)]; linarith), hMR z (by linarith)]
        ring
      · push Not at hRρ
        filter_upwards [Ioo_mem_nhdsGT hRρ] with z hz
        rw [flat_in (abs_le.2 ⟨by linarith [hz.1], hz.2.le⟩)]
        linear_combination -hr1
  rw [h4] at h3
  -- the change over the band
  refine (pos_of_change hk0 hb hfv (hr.trans hr₀) hR2 (fun y hy => ?_) (fun s => ?_)
    (fun c hc => ?_) h3).trans_le (measure_mono fun c hc => ?_)
  · by_cases h1 : |y| < r₀
    · rw [hc y h1.le, flat_in (h1.le.trans hR2)]
    · refine (flat_out (not_le.1 fun h' => hy ⟨not_lt.1 h1, h'⟩)).symm
  · have hr₀0 : 0 < r₀ := hr.trans hr₀
    cases s
    · rw [cum_left_of hk0 hb le_rfl (c := l) (by
        rw [neg_zero]
        filter_upwards [Ioo_mem_nhdsLT (show -r₀ < 0 by linarith)] with z hz
        rw [hc z (abs_le.2 ⟨hz.1.le, by linarith [hz.2]⟩)]
        linear_combination hl1)]
      exact l1
    · rw [cum_right_of hk0 hb le_rfl (c := ρ') (by
        filter_upwards [Ioo_mem_nhdsGT hr₀0] with z hz
        rw [hc z (abs_le.2 ⟨by linarith [hz.1], hz.2.le⟩)]
        linear_combination -hr1)]
      exact r1
  · obtain ⟨-, T, hT, -, hF, hav⟩ := hc
    rw [disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ hq
    rcases le_total t T with htT | htT
    · obtain ⟨y, hy, hye⟩ := hq
      obtain ⟨z, hz, hze⟩ := hF t ⟨ht.1, htT⟩
      have e : z = (y : ℂ) := OnePoint.coe_injective (hze.trans hye.symm)
      rw [e, mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs] at hz
      linarith [hy.1]
    · exact hav t ⟨htT, ht.2⟩ (image_mono subset_union_right hq)
  · obtain ⟨hg, T, hT, h1, h2, h3⟩ := hc
    exact ⟨hg, T, hT, h1, h2, fun t ht hq => h3 t ht (image_mono subset_union_left hq)⟩

end IGBlueprint.Lib.N15_4Fin
