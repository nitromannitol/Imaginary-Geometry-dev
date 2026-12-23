import IGBlueprint.Lib.N77_2FinCor
import IGBlueprint.Lib.N29_5Root

/-!
# Order of lifts (78.1): the index of a proper line about two points

`Ind f w₁ w₂ n`: the argument of `(f t - w₁) / (f t - w₂)` turns `n` times along the whole line `f`. It is 1 for `w₁` above and `w₂` below the line (`ind_up_down`),
and 0 for two points on one side (`ind_same`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_OlfFin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin

variable {f g : ℝ → ℂ} {w w₁ w₂ w₃ : ℂ} {m n : ℤ}

/-- The quotient of the two differences turns `n` times. -/
def Ind (f : ℝ → ℂ) (w₁ w₂ : ℂ) (n : ℤ) : Prop :=
  ∃ l : ℝ → ℂ, Continuous l ∧ (∀ t, Complex.exp (l t) = (f t - w₁) / (f t - w₂)) ∧
    ∃ a : ℂ, Tendsto l atBot (𝓝 a) ∧ Tendsto l atTop (𝓝 (a + n * (2 * π * Complex.I)))

theorem Ind.add (h : Ind f w₁ w₂ m) (h' : Ind f w₂ w₃ n) (h2 : w₂ ∉ range f) : Ind f w₁ w₃ (m + n) := by
  obtain ⟨l, a1, a2, a, a3, a4⟩ := h
  obtain ⟨l', b1, b2, b, b3, b4⟩ := h'
  refine ⟨fun t => l t + l' t, a1.add b1, fun t => ?_, a + b, a3.add b3, ?_⟩
  · have : f t - w₂ ≠ 0 := sub_ne_zero.2 fun e => h2 ⟨t, e⟩
    rw [Complex.exp_add, a2, b2, div_mul_div_cancel₀ this]
  · convert a4.add b4 using 2; push_cast; ring

theorem Ind.neg (h : Ind f w₁ w₂ m) : Ind f w₂ w₁ (-m) := by
  obtain ⟨l, a1, a2, a, a3, a4⟩ := h
  refine ⟨fun t => -l t, a1.neg, fun t => ?_, -a, a3.neg, ?_⟩
  · rw [Complex.exp_neg, a2, inv_div]
  · convert a4.neg using 2; push_cast; ring

/-- Two continuous logarithms differ by a constant. -/
theorem log_const {l l' : ℝ → ℂ} (h : Continuous l) (h' : Continuous l') (he : ∀ t, Complex.exp (l t) = Complex.exp (l' t)) (s t : ℝ) :
    l s - l' s = l t - l' t := by
  have hc : Continuous fun t => l t - l' t := h.sub h'
  have hl : IsLocallyConstant fun t => l t - l' t := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun a => ?_
    have h2 : ∀ᶠ b in 𝓝 a, ‖(l b - l' b) - (l a - l' a)‖ < 1 := by
      exact (Metric.tendsto_nhds.1 (hc.tendsto a) 1 one_pos).mono fun b hb => by rwa [← dist_eq_norm]
    refine h2.mono fun b hb => ?_
    obtain ⟨i, hi⟩ := Complex.exp_eq_exp_iff_exists_int.1 (he a)
    obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.1 (he b)
    have e : (l b - l' b) - (l a - l' a) = ((j - i : ℤ) : ℂ) * (2 * π * Complex.I) := by rw [hi, hj]; push_cast; ring
    rw [e, norm_mul, Complex.norm_intCast] at hb
    have e2 : ‖(2 * π * Complex.I : ℂ)‖ = 2 * π := by simp [abs_of_pos Real.pi_pos]
    rw [e2] at hb
    have h0 : j - i = 0 := by
      by_contra hne
      have : (1:ℝ) ≤ |((j - i : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      nlinarith [Real.pi_gt_three]
    rw [h0] at e
    have : (l b - l' b) - (l a - l' a) = 0 := by rw [e]; simp
    exact sub_eq_zero.1 this
  exact hl.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ _) (mem_univ _)

theorem Ind.unique (h : Ind f w₁ w₂ m) (h' : Ind f w₁ w₂ n) : m = n := by
  obtain ⟨l, a1, a2, a, a3, a4⟩ := h
  obtain ⟨l', b1, b2, b, b3, b4⟩ := h'
  have hc : (fun t => l t - l' t) = fun _ => l 0 - l' 0 := funext fun t => log_const a1 b1 (fun t => (a2 t).trans (b2 t).symm) t 0
  have h1 := a3.sub b3
  have h2 := a4.sub b4
  rw [hc] at h1 h2
  have e := (tendsto_nhds_unique tendsto_const_nhds h1).symm.trans (tendsto_nhds_unique tendsto_const_nhds h2)
  have e2 : ((m : ℂ) - n) * (2 * π * Complex.I) = 0 := by linear_combination -e
  have e3 := (mul_eq_zero.1 e2).resolve_right Complex.two_pi_I_ne_zero
  exact_mod_cast sub_eq_zero.1 e3

/-- The quotient tends to 1 at both ends. -/
theorem quot_tendsto {F : Filter ℝ} (h : Tendsto (fun t => ‖f t‖) F atTop) (w₁ w₂ : ℂ) : Tendsto (fun t => (f t - w₁) / (f t - w₂)) F (𝓝 1) := by
  have h1 : Tendsto (fun t => f t - w₂) F (Bornology.cobounded ℂ) := by
    refine tendsto_norm_atTop_iff_cobounded.1 (tendsto_atTop_mono (fun t => ?_) (tendsto_atTop_add_const_right F (-‖w₂‖) h))
    have := norm_sub_norm_le (f t) w₂; linarith
  have h2 : Tendsto (fun t => 1 + (w₂ - w₁) * (f t - w₂)⁻¹) F (𝓝 (1 + (w₂ - w₁) * 0)) :=
    ((tendsto_inv₀_cobounded.comp h1).const_mul _).const_add _
  rw [mul_zero, add_zero] at h2
  refine h2.congr' ?_
  filter_upwards [h1.eventually (Bornology.eventually_ne_cobounded (0:ℂ))] with t ht
  field_simp; ring

/-- **Comparison.** If the two quotients are close for all times, the indices are equal. -/
theorem Ind.close (hf : ProperLine f) (hg : ProperLine g) {v₁ v₂ : ℂ} (h1 : w₁ ∉ range f) (h2 : w₂ ∉ range f) (h1' : v₁ ∉ range g) (h2' : v₂ ∉ range g)
    (hq : ∀ t, ‖((g t - v₁) / (g t - v₂)) / ((f t - w₁) / (f t - w₂)) - 1‖ < 1) (h : Ind f w₁ w₂ n) : Ind g v₁ v₂ n := by
  obtain ⟨l, a1, a2, a, a3, a4⟩ := h
  set q : ℝ → ℂ := fun t => ((g t - v₁) / (g t - v₂)) / ((f t - w₁) / (f t - w₂)) with hqd
  have ne : ∀ {k : ℝ → ℂ} {v : ℂ}, v ∉ range k → ∀ t, k t - v ≠ 0 := fun hv t => sub_ne_zero.2 fun e => hv ⟨t, e⟩
  have hR : ∀ t, (f t - w₁) / (f t - w₂) ≠ 0 := fun t => div_ne_zero (ne h1 t) (ne h2 t)
  have hR' : ∀ t, (g t - v₁) / (g t - v₂) ≠ 0 := fun t => div_ne_zero (ne h1' t) (ne h2' t)
  have hs : ∀ t, q t ∈ Complex.slitPlane := fun t => by
    have := Complex.mem_slitPlane_of_norm_lt_one (hq t); rwa [add_sub_cancel] at this
  have hqc : Continuous q := by
    have c1 := hf.cont; have c2 := hg.cont
    exact ((c2.sub continuous_const).div (c2.sub continuous_const) (ne h2')).div ((c1.sub continuous_const).div (c1.sub continuous_const) (ne h2)) hR
  have hl : ∀ {F : Filter ℝ}, Tendsto (fun t => ‖f t‖) F atTop → Tendsto (fun t => ‖g t‖) F atTop → Tendsto (fun t => Complex.log (q t)) F (𝓝 0) := fun k1 k2 => by
    have k3 := (quot_tendsto k2 v₁ v₂).div (quot_tendsto k1 w₁ w₂) one_ne_zero
    rw [div_one] at k3
    have k4 := (continuousAt_clog Complex.one_mem_slitPlane).tendsto.comp k3
    rwa [Complex.log_one] at k4
  refine ⟨fun t => l t + Complex.log (q t), a1.add (hqc.clog hs), fun t => ?_, a, ?_, ?_⟩
  · rw [Complex.exp_add, a2, Complex.exp_log (Complex.slitPlane_ne_zero (hs t))]
    exact mul_div_cancel₀ _ (hR t)
  · simpa using a3.add (hl hf.tendsto_norm_atBot hg.tendsto_norm_atBot)
  · simpa using a4.add (hl hf.tendsto_norm_atTop hg.tendsto_norm_atTop)

theorem isClosed_range (hf : ProperLine f) : IsClosed (range f) := by
  have h := hf.sides.2.2.2.1
  rw [← isOpen_compl_iff, ← h]; exact hf.sides.1.union hf.sides.2.1

theorem ind_self (hw : w ∉ range f) : Ind f w w 0 :=
  ⟨fun _ => 0, continuous_const, fun t => by rw [Complex.exp_zero, div_self (sub_ne_zero.2 fun e => hw ⟨t, e⟩)], 0, tendsto_const_nhds, by simp⟩

/-- Near a point off the line the index does not change. -/
theorem ind_near (hf : ProperLine f) (hw : w ∉ range f) : ∀ᶠ v in 𝓝 w, Ind f v w 0 := by
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 (isClosed_range hf).isOpen_compl w hw
  filter_upwards [ball_mem_nhds w (half_pos hr)] with v hv
  have hv' : v ∉ range f := hb (ball_subset_ball (by linarith) hv)
  refine Ind.close hf hf hw hw hv' hw (fun t => ?_) (ind_self hw)
  have h0 : f t - w ≠ 0 := sub_ne_zero.2 fun e => hw ⟨t, e⟩
  have h1 : r ≤ ‖f t - w‖ := by
    by_contra h2
    exact hb (mem_ball_iff_norm.2 (not_le.1 h2)) ⟨t, rfl⟩
  have e : (f t - v) / (f t - w) / ((f t - w) / (f t - w)) - 1 = (w - v) / (f t - w) := by
    rw [div_self h0, div_one]; field_simp; ring
  rw [e, norm_div, div_lt_one (norm_pos_iff.2 h0), norm_sub_rev]
  have := mem_ball_iff_norm.1 hv; linarith

theorem ind_conn (hf : ProperLine f) {S : Set ℂ} (hS : IsPreconnected S) (ho : IsOpen S) (hd : ∀ z ∈ S, z ∉ range f) (h1 : w₁ ∈ S) (h2 : w₂ ∈ S) :
    Ind f w₁ w₂ 0 := by
  have o1 : IsOpen {z | z ∈ S ∧ Ind f z w₂ 0} := isOpen_iff_mem_nhds.2 fun z hz => by
    filter_upwards [ho.mem_nhds hz.1, ind_near hf (hd z hz.1)] with v h3 h4
    exact ⟨h3, by simpa using h4.add hz.2 (hd z hz.1)⟩
  have o2 : IsOpen {z | z ∈ S ∧ ¬ Ind f z w₂ 0} := isOpen_iff_mem_nhds.2 fun z hz => by
    filter_upwards [ho.mem_nhds hz.1, ind_near hf (hd z hz.1)] with v h3 h4
    exact ⟨h3, fun h5 => hz.2 (by simpa using h4.neg.add h5 (hd v h3))⟩
  have := hS.subset_left_of_subset_union o1 o2 (disjoint_left.2 fun z a b => b.2 a.2) (fun z hz => by
    by_cases h : Ind f z w₂ 0
    · exact Or.inl ⟨hz, h⟩
    · exact Or.inr ⟨hz, h⟩) ⟨w₂, h2, h2, ind_self (hd _ h2)⟩
  exact (this h1).2

theorem not_range_up (hf : ProperLine f) (h : w ∈ upSet f) : w ∉ range f := by
  rintro ⟨t, rfl⟩; exact (range_notMem_sides hf t).1 h
theorem not_range_down (hf : ProperLine f) (h : w ∈ downSet f) : w ∉ range f := by
  rintro ⟨t, rfl⟩; exact (range_notMem_sides hf t).2 h

theorem ind_up (hf : ProperLine f) (h1 : w₁ ∈ upSet f) (h2 : w₂ ∈ upSet f) : Ind f w₁ w₂ 0 :=
  ind_conn hf hf.sides.2.2.2.2.1 hf.sides.1 (fun _ h => not_range_up hf h) h1 h2
theorem ind_down (hf : ProperLine f) (h1 : w₁ ∈ downSet f) (h2 : w₂ ∈ downSet f) : Ind f w₁ w₂ 0 :=
  ind_conn hf hf.sides.2.2.2.2.2.1 hf.sides.2.1 (fun _ h => not_range_down hf h) h1 h2

/-- The index for one high and one low point. -/
theorem ind_axis (hf : ProperLine f) {Y : ℝ} (hY : ∀ t, (f t).re = 0 → |(f t).im| < Y) : Ind f (Y * Complex.I) (-(Y * Complex.I)) 1 := by
  set A : ℝ → ℂ := fun t => Complex.I * (f t - Y * Complex.I) with hA
  set B : ℝ → ℂ := fun t => -Complex.I * (f t + Y * Complex.I) with hB
  have hY0 : ∀ t, (f t).re = 0 → -Y < (f t).im ∧ (f t).im < Y := fun t h => abs_lt.1 (hY t h)
  have eA : ∀ t, (A t).re = Y - (f t).im ∧ (A t).im = (f t).re := fun t => by simp [hA]
  have eB : ∀ t, (B t).re = Y + (f t).im ∧ (B t).im = -(f t).re := fun t => by simp [hB]; ring
  have sA : ∀ t, A t ∈ Complex.slitPlane := fun t => Complex.mem_slitPlane_iff.2 (by
    rw [(eA t).1, (eA t).2]
    by_cases h : (f t).re = 0
    · exact Or.inl (by linarith [hY0 t h])
    · exact Or.inr h)
  have sB : ∀ t, B t ∈ Complex.slitPlane := fun t => Complex.mem_slitPlane_iff.2 (by
    rw [(eB t).1, (eB t).2]
    by_cases h : (f t).re = 0
    · exact Or.inl (by linarith [hY0 t h])
    · exact Or.inr (neg_ne_zero.2 h))
  have cA : Continuous A := continuous_const.mul (hf.cont.sub continuous_const)
  have cB : Continuous B := continuous_const.mul (hf.cont.add continuous_const)
  set l : ℝ → ℂ := fun t => Complex.log (A t) - Complex.log (B t) + π * Complex.I with hl
  have hlc : Continuous l := ((cA.clog sA).sub (cB.clog sB)).add continuous_const
  have hle : ∀ t, Complex.exp (l t) = (f t - Y * Complex.I) / (f t - -(Y * Complex.I)) := fun t => by
    have h1 := Complex.slitPlane_ne_zero (sB t)
    have h2 : f t + Y * Complex.I ≠ 0 := fun e => h1 (by simp [hB, e])
    rw [hl]
    simp only
    rw [Complex.exp_add, Complex.exp_sub, Complex.exp_log (Complex.slitPlane_ne_zero (sA t)), Complex.exp_log h1, Complex.exp_pi_mul_I, sub_neg_eq_add]
    simp only [hA, hB]
    have := Complex.I_ne_zero
    field_simp
  -- the imaginary part at the ends
  have key : ∀ {F : Filter ℝ} (c : ℤ), Tendsto (fun t => ‖f t‖) F atTop → (∀ᶠ t in F, |(l t).im - c * (2 * π)| < π) → Tendsto l F (𝓝 (c * (2 * π * Complex.I))) := by
    intro F c h1 h2
    have h3 := (continuousAt_clog Complex.one_mem_slitPlane).tendsto.comp (quot_tendsto h1 (Y * Complex.I) (-(Y * Complex.I)))
    rw [Complex.log_one] at h3
    have h4 := h3.add_const ((c:ℂ) * (2 * π * Complex.I))
    rw [zero_add] at h4
    refine h4.congr' ?_
    have h5 : ∀ᶠ t in F, ‖Complex.log ((f t - Y * Complex.I) / (f t - -(Y * Complex.I)))‖ < 1 := by
      have := h3.norm; rw [norm_zero] at this
      exact this.eventually (gt_mem_nhds one_pos)
    filter_upwards [h2, h5] with t h6 h7
    have h8 : Complex.exp (Complex.log ((f t - Y * Complex.I) / (f t - -(Y * Complex.I)))) = Complex.exp (l t) := by
      rw [Complex.exp_log (by rw [← hle]; exact Complex.exp_ne_zero _), hle]
    obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.1 h8
    have h9 := (Complex.abs_im_le_norm _).trans_lt h7
    show Complex.log _ + _ = _
    rw [hj] at h9 ⊢
    have h10 : (l t + j * (2 * π * Complex.I)).im = (l t).im + j * (2 * π) := by simp
    rw [h10] at h9
    have h11 : j + c = 0 := by
      by_contra hne
      have h12 : (1:ℝ) ≤ |((j + c : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      have h13 : |((j + c : ℤ) : ℝ) * (2 * π)| < 1 + π := by
        have e : ((j + c : ℤ) : ℝ) * (2 * π) = ((l t).im + j * (2 * π)) - ((l t).im - c * (2 * π)) := by push_cast; ring
        rw [e]; exact (abs_sub _ _).trans_lt (add_lt_add h9 h6)
      rw [abs_mul, abs_of_pos Real.two_pi_pos] at h13
      nlinarith [Real.pi_gt_three]
    have h14 : (j : ℂ) + c = 0 := by exact_mod_cast h11
    linear_combination (2 * π * Complex.I) * h14
  have hre : ∀ t, (l t).im = (A t).arg - (B t).arg + π := fun t => by simp [hl, Complex.log_im]
  refine ⟨l, hlc, hle, 0, ?_, ?_⟩
  · have := key 0 hf.tendsto_norm_atBot (by
      filter_upwards [hf.lo.eventually (eventually_lt_atBot 0)] with t ht
      have ht : (f t).re < 0 := ht
      have a1 := Complex.arg_neg_iff.2 (show (A t).im < 0 by rw [(eA t).2]; exact ht)
      have a2 := Complex.neg_pi_lt_arg (A t)
      have b1 : 0 < (B t).arg := lt_of_le_of_ne (Complex.arg_nonneg_iff.2 (by rw [(eB t).2]; linarith)) fun e => by
        have := (Complex.arg_eq_zero_iff.1 e.symm).2
        rw [(eB t).2] at this; linarith
      have b2 := Complex.arg_le_pi (B t)
      have b3 : (B t).arg ≠ π := fun e => by
        have := (Complex.arg_eq_pi_iff.1 e).2
        rw [(eB t).2] at this; linarith
      have b4 := lt_of_le_of_ne b2 b3
      rw [hre, abs_lt]; push_cast; constructor <;> linarith)
    simpa using this
  · have := key 1 hf.tendsto_norm_atTop (by
      filter_upwards [hf.hi.eventually (eventually_gt_atTop 0)] with t ht
      have ht : 0 < (f t).re := ht
      have a1 := Complex.arg_neg_iff.2 (show (B t).im < 0 by rw [(eB t).2]; linarith)
      have a2 := Complex.neg_pi_lt_arg (B t)
      have b1 : 0 < (A t).arg := lt_of_le_of_ne (Complex.arg_nonneg_iff.2 (by rw [(eA t).2]; exact ht.le)) fun e => by
        have := (Complex.arg_eq_zero_iff.1 e.symm).2
        rw [(eA t).2] at this; linarith
      have b2 := Complex.arg_le_pi (A t)
      have b3 : (A t).arg ≠ π := fun e => by
        have := (Complex.arg_eq_pi_iff.1 e).2
        rw [(eA t).2] at this; linarith
      have b4 := lt_of_le_of_ne b2 b3
      rw [hre, abs_lt]; push_cast; constructor <;> linarith)
    simpa using this

/-- **A point above and a point below the line.** -/
theorem ind_up_down (hf : ProperLine f) (h1 : w₁ ∈ upSet f) (h2 : w₂ ∈ downSet f) : Ind f w₁ w₂ 1 := by
  obtain ⟨H, hH⟩ := hf.exists_im_bound 0 0
  obtain ⟨-, -, -, -, -, -, ⟨Y₁, hY₁⟩, ⟨Y₂, hY₂⟩⟩ := hf.sides
  set Y := max H (max Y₁ (-Y₂)) with hY
  have a1 : (Y : ℂ) * Complex.I ∈ upSet f := hY₁ Y ((le_max_left _ _).trans (le_max_right _ _))
  have a2 : -((Y : ℂ) * Complex.I) ∈ downSet f := by
    have := hY₂ (-Y) (by have : -Y₂ ≤ Y := (le_max_right _ _).trans (le_max_right _ _); linarith)
    rwa [Complex.ofReal_neg, neg_mul] at this
  have a3 := ind_axis hf (Y := Y) fun t ht => (hH t (by rw [ht]; exact ⟨le_rfl, le_rfl⟩)).trans_le (le_max_left _ _)
  have := ((ind_up hf h1 a1).add a3 (not_range_up hf a1)).add (ind_down hf a2 h2) (not_range_down hf a2)
  simpa using this

/-- Index 1 only for a point above and a point below. -/
theorem up_down_of_ind (hf : ProperLine f) (h1 : w₁ ∉ range f) (h2 : w₂ ∉ range f) (h : Ind f w₁ w₂ 1) : w₁ ∈ upSet f ∧ w₂ ∈ downSet f := by
  have hc := hf.sides.2.2.2.1
  have c1 : w₁ ∈ upSet f ∪ downSet f := by rw [hc]; exact h1
  have c2 : w₂ ∈ upSet f ∪ downSet f := by rw [hc]; exact h2
  rcases c1 with c1 | c1 <;> rcases c2 with c2 | c2
  · exact absurd (h.unique (ind_up hf c1 c2)) one_ne_zero
  · exact ⟨c1, c2⟩
  · have := h.unique (ind_up_down hf c2 c1).neg; omega
  · exact absurd (h.unique (ind_down hf c1 c2)) one_ne_zero

end IGBlueprint.Lib.N78_OlfFin
