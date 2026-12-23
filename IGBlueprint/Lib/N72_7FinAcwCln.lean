import IGBlueprint.Lib.N72_7FinAcwWrd

/-!
# Node 72.7, `WordStep`: the word is clean

`kh_pt`: a point of the diameter in the outward coordinate of the chord. `mark_in`, `far_in`: the marks and the far point lie outside of the image of the half disc.
`beta_eq`: the value `beta`. `clean_far`: the word of the chord to `y` is `Clean`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Acn

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_7Fin.Abf (mu mu_real mu_sE)

variable {p : ConeProfile} {y ρ e : ℝ} {b : CircleWord}

/-! ### The sines -/

theorem sin_mark (A V F : ℝ) : Real.sin (A - V) * Real.sin (A - F) - Real.sin V * Real.sin F = Real.sin A * Real.sin (A - V - F) := by
  rw [show A - V - F = A - (V + F) by ring]
  simp only [Real.sin_sub, Real.sin_add, Real.cos_add]
  linear_combination (Real.sin V * Real.sin F) * Real.sin_sq_add_cos_sq A

theorem sin_far (A E F : ℝ) : Real.sin (E - A) * Real.sin (A + F) - Real.sin F * Real.sin E = Real.sin A * Real.sin (E - A - F) := by
  rw [show E - A - F = E - (A + F) by ring]
  simp only [Real.sin_sub, Real.sin_add, Real.cos_add]
  linear_combination (Real.sin E * Real.sin F) * Real.sin_sq_add_cos_sq A

/-! ### The diameter -/

theorem mu_sign {s : ℝ} (hs : |s| < 1/2) : (0 < s → 0 < (mu s).re) ∧ (s < 0 → (mu s).re < 0) := by
  obtain ⟨h1, h2⟩ := mu_real hs
  have h3 := (mu_sE (z := (s : ℂ)) (by simp)).1
  have e : mu s = ((mu s).re : ℂ) := Complex.ext rfl (by simp [h1])
  rw [N72_5Fin.sE_eq, e] at h3
  have h4 : (mu s).re / (1 + (mu s).re ^ 2) = s := by exact_mod_cast h3
  have h5 : 0 < 1 + (mu s).re ^ 2 := by positivity
  rw [div_eq_iff h5.ne'] at h4
  exact ⟨fun h => by rw [h4]; exact mul_pos h h5, fun h => by rw [h4]; exact mul_neg_of_neg_of_pos h h5⟩

/-- A point of the diameter. -/
theorem kh_pt (h0 : 0 < ρ) (h1 : ρ < 1) (h : Far p y ρ e b) {s u : ℝ} (hs : |s| < 1/2) (hu : kh ρ (tp y b.w) (realPt s) = realPt u) :
    0 < Real.sin ((y - b.w) / 2 + ρ * (mu s).re / 2) ∧
      u = Real.sin (ρ * (mu s).re / 2) * Real.sin ((y - b.w) / 2) / Real.sin ((y - b.w) / 2 + ρ * (mu s).re / 2) := by
  obtain ⟨m1, m2⟩ := mu_real hs
  obtain ⟨m3, m4⟩ := abs_lt.1 m2
  set m := (mu s).re
  have hp := Real.pi_gt_three
  have g1 := h.wd.gap
  have g2 := h.wd.tip
  have a1 : ρ * m < ρ := by nlinarith
  have a2 : -ρ < ρ * m := by nlinarith
  have s1 := (h.sins h0).1
  have s2 : 0 < Real.sin ((y - b.w) / 2 + ρ * m / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have c1 : 0 < Real.cos (ρ * m / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  refine ⟨s2, ?_⟩
  have e : mu s = ((m : ℝ) : ℂ) := Complex.ext rfl (by simp [m1])
  have e1 : kh ρ (tp y b.w) (realPt s) = pt (Complex.tan (ρ * mu s / 2) / (1 - (tp y b.w : ℝ) * Complex.tan (ρ * mu s / 2))) := rfl
  rw [e1, e, show (ρ : ℂ) * ((m : ℝ) : ℂ) / 2 = ((ρ * m / 2 : ℝ) : ℂ) by push_cast; ring] at hu
  have h2 := OnePoint.coe_injective hu
  have h3 : Real.tan (ρ * m / 2) / (1 - tp y b.w * Real.tan (ρ * m / 2)) = u := by exact_mod_cast h2
  rw [← h3]
  have s3 : Real.sin ((b.w - y) / 2) = -Real.sin ((y - b.w) / 2) := by rw [← Real.sin_neg]; congr 1; ring
  have s4 : Real.sin ((b.w - y) / 2 - ρ * m / 2) = -Real.sin ((y - b.w) / 2 + ρ * m / 2) := by rw [← Real.sin_neg]; congr 1; ring
  unfold tp
  rw [gt_sin (by rw [s3]; exact (neg_neg_of_pos s1).ne) c1.ne', s3, s4, Real.tan_eq_sin_div_cos]
  field_simp

/-! ### The value -/

theorem beta_eq (hK : 0 < p.K) : beta p = lam p.K * (p.K / 2 - 3 - p.c) ∧ π * chi (dual p.K) = (p.K / 2 - 2) * lam p.K := by
  have h1 := N17_1Fin.lam_shift hK
  have h2 : π * chi (dual p.K) = (crit p.K + 2) * lam p.K := N17_1Fin.chi_crit hK
  have h1 : lam (dual p.K) - π / 2 * chi (dual p.K) = lam p.K := h1
  unfold crit at h2
  refine ⟨?_, by rw [h2]; ring⟩
  unfold beta
  linear_combination -h1 + h2

/-- The outward value and the marks of a word with one mark `a` on the left. -/
theorem out_word {K a q u : ℝ} {R : Marks} (ha : a < 0) (hR : ∀ m ∈ R, 0 < m.1) (hu : (0 < u ∧ -u⁻¹ < a) ∨ (u < 0 ∧ ∀ m ∈ R, m.1 < -u⁻¹)) :
    u ∉ ((Word.mk [(a, q)] R).outerSteps K).changes ∧ ((Word.mk [(a, q)] R).outerSteps K).value u =
      if u < 0 then -(lam K * (1 + (R.map Prod.snd).sum)) + π * chi (dual K) else lam K * (1 + q) - π * chi (dual K) := by
  have hu0 : u ≠ 0 := by rcases hu with h | h; exacts [h.1.ne', h.1.ne]
  constructor
  · intro h
    simp only [Word.outerSteps, Steps.exchangeBanks, Word.wallData, Word.breaks, Finset.mem_insert, Finset.mem_image, List.mem_toFinset, List.mem_map,
      List.mem_append, List.mem_singleton] at h
    rcases h with h | ⟨x, h, hx⟩
    · exact hu0 h
    have hx' : -u⁻¹ = x := by rw [← hx, inv_neg, inv_inv, neg_neg]
    rcases h with h | ⟨m, h | h, rfl⟩
    · rw [h, inv_zero, neg_zero] at hx; exact hu0 hx.symm
    · rw [h] at hx'
      rcases hu with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact h2.ne hx'
      · have := inv_lt_zero.2 h1
        have h3 : -u⁻¹ = a := hx'
        linarith
    · rcases hu with ⟨h1, h2⟩ | ⟨-, h2⟩
      · have := hR m h
        linarith
      · exact (h2 m h).ne hx'.symm
  · show -(Word.mk [(a, q)] R).heights K (-u⁻¹) + (if u < 0 then -(-π * chi (dual K)) else -π * chi (dual K)) = _
    rw [N7_1H.heights_eq]
    rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h3 : -u⁻¹ < 0 := neg_neg_of_pos (inv_pos.2 h1)
      rw [ite_eq_left h3, ite_eq_right (not_lt.2 h1.le), ite_eq_right (not_lt.2 h1.le)]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [ite_eq_left h2]
      show -(-lam K * (1 + q)) + _ = _
      ring
    · have h3 : ¬ -u⁻¹ < 0 := not_lt.2 (neg_nonneg.2 (inv_lt_zero.2 h1).le)
      rw [ite_eq_right h3, ite_eq_left h1, ite_eq_left h1]
      have h4 : (R.map fun m => if m.1 ≤ -u⁻¹ then m.2 else 0) = R.map Prod.snd := List.map_congr_left fun m hm => ite_eq_left (h2 m hm).le
      show -(lam K * (1 + (R.map fun m => if m.1 ≤ -u⁻¹ then m.2 else 0).sum)) + _ = _
      rw [h4]; ring

/-- **The word of the chord to `y` is clean.** -/
theorem clean_far (hK : 4 < p.K) (h0 : 0 < ρ) (h1 : ρ < 1) (h : Far p y ρ e b) : Clean p (wf p.K y e b) ρ (tp y b.w) := by
  refine ⟨far_gt h0 h1 h, fun s hs s0 u hu => ?_⟩
  have hs' : |s| < 1/2 := abs_lt.2 ⟨by linarith [hs.1], hs.2⟩
  obtain ⟨k1, k2⟩ := kh_pt h0 h1 h hs' hu
  obtain ⟨m3, m4⟩ := abs_lt.1 (mu_real hs').2
  obtain ⟨g1, g2⟩ := mu_sign hs'
  obtain ⟨s1, s2, s3⟩ := h.sins h0
  set m := (mu s).re
  have hp := Real.pi_gt_three
  have a1 : ρ * m < ρ := by nlinarith
  have a2 : -ρ < ρ * m := by nlinarith
  obtain ⟨b1, b2⟩ := beta_eq (p := p) (by linarith)
  have hR : ∀ m ∈ List.ofFn (fun i : b.Idx => (qv y b.w (b.v i), b.ρ i)), 0 < m.1 := fun m hm => by
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hm
    obtain ⟨q1, q2, q3⟩ := mark_sin h0 h i
    exact div_pos q1 (mul_pos s1 q3)
  have hS : ((List.ofFn (fun i : b.Idx => (qv y b.w (b.v i), b.ρ i))).map Prod.snd).sum = p.c := by
    rw [List.map_ofFn, List.sum_ofFn, ← h.wd.tot]; rfl
  have hu' : (0 < u ∧ -u⁻¹ < -(Real.sin (e / 2) / (Real.sin ((y - b.w) / 2) * Real.sin ((b.w + e - y) / 2)))) ∨
      (u < 0 ∧ ∀ m ∈ List.ofFn (fun i : b.Idx => (qv y b.w (b.v i), b.ρ i)), m.1 < -u⁻¹) := by
    rcases lt_or_gt_of_ne s0 with hn | hn
    · right
      have f1 : 0 < Real.sin (-(ρ * m / 2)) := Real.sin_pos_of_pos_of_lt_pi (by nlinarith [g2 hn]) (by linarith)
      have f2 : Real.sin (ρ * m / 2) = -Real.sin (-(ρ * m / 2)) := by rw [Real.sin_neg, neg_neg]
      have f3 : u < 0 := by rw [k2, f2]; exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos f1) s1) k1
      refine ⟨f3, fun x hx => ?_⟩
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx
      obtain ⟨q1, q2, q3⟩ := mark_sin h0 h i
      have f4 : -u⁻¹ = Real.sin ((y - b.w) / 2 + ρ * m / 2) / (Real.sin (-(ρ * m / 2)) * Real.sin ((y - b.w) / 2)) := by
        rw [k2, f2]; field_simp
      show qv y b.w (b.v i) < _
      rw [f4]
      unfold qv
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have t := sin_mark ((y - b.w) / 2) ((b.v i - b.w) / 2) (-(ρ * m / 2))
      have t2 : 0 < Real.sin ((y - b.w) / 2 - (b.v i - b.w) / 2 - -(ρ * m / 2)) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [h.wd.hi i]) (by linarith [h.wd.lo i, h.wd.tip])
      rw [show (y - b.w) / 2 - (b.v i - b.w) / 2 = (y - b.v i) / 2 by ring, show (y - b.w) / 2 - -(ρ * m / 2) = (y - b.w) / 2 + ρ * m / 2 by ring] at t
      rw [show (y - b.w) / 2 - (b.v i - b.w) / 2 = (y - b.v i) / 2 by ring] at t2
      have t3 := mul_pos s1 t2
      rw [← t] at t3
      nlinarith [mul_pos s1 t3]
    · left
      have f1 : 0 < Real.sin (ρ * m / 2) := Real.sin_pos_of_pos_of_lt_pi (by nlinarith [g1 hn]) (by linarith)
      have f3 : 0 < u := by rw [k2]; positivity
      refine ⟨f3, neg_lt_neg ?_⟩
      have f4 : u⁻¹ = Real.sin ((y - b.w) / 2 + ρ * m / 2) / (Real.sin (ρ * m / 2) * Real.sin ((y - b.w) / 2)) := by rw [k2, inv_div]
      rw [f4, div_lt_div_iff₀ (by positivity) (by positivity)]
      have t := sin_far ((y - b.w) / 2) (e / 2) (ρ * m / 2)
      have t2 : 0 < Real.sin (e / 2 - (y - b.w) / 2 - ρ * m / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith [h.lo]) (by linarith [h.hi, h.wd.gap])
      have t3 := mul_pos s1 t2
      rw [← t, show e / 2 - (y - b.w) / 2 = (b.w + e - y) / 2 by ring] at t3
      nlinarith [mul_pos s1 t3]
  rw [wf_eq h0 h]
  obtain ⟨r1, r2⟩ := out_word (K := p.K) (q := p.K - 6 - p.c) (neg_neg_of_pos (by positivity)) hR hu'
  refine ⟨r1, r2.trans ?_⟩
  rw [hS, b1, b2]
  split_ifs <;> ring

end IGBlueprint.Lib.N72_7Fin.Acn
