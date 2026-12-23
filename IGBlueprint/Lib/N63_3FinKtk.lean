import IGBlueprint.Lib.N63_3FinKon

/-!
# Node 63.3: every contact of a copy which is not against the wall is on a ray

`Hos.con`: at a real point of a copy, which is not a genuine contact against the wall, the copy goes on along one plane ray of the list.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit width_pos nearEnd nearEnd_mem avoid_le)
open IGBlueprint.Lib.N59_2Fin (hf)
open IGBlueprint.Lib.N62_8Fin (Sample)

variable {S : Set Sample} {d : Host} {u : ℂ} {s : Side} {j : ℕ}

theorem opp_sign (e : Side) : e.opp.sign = -e.sign := by cases e <;> simp [Side.opp, Side.sign]

theorem side_of {x : ℝ} (hx : x ≠ 0) : ∃ e : Side, 0 < e.sign*x := by
  rcases lt_or_gt_of_ne hx with h | h
  · exact ⟨.left, by simp only [Side.sign]; linarith⟩
  · exact ⟨.right, by simp only [Side.sign]; linarith⟩

theorem side_uni {x : ℝ} {e q : Side} (h : 0 < e.sign*x) (h' : 0 < q.sign*x) : e = q := by
  cases e <;> cases q <;> simp only [Side.sign] at h h' <;> first | rfl | (exfalso; linarith)

theorem lft_nonneg (a : Arrival) (j : ℕ) (x : ℝ) : 0 ≤ lft a j x := by
  unfold lft
  split_ifs with h
  · have : 1 ≤ a.turns - j := by omega
    have : (1 : ℝ) ≤ ((a.turns - j : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  · rw [sub_zero]; exact Nat.cast_nonneg _

theorem lft_last (a : Arrival) (x : ℝ) : lft a a.turns x = 0 := by
  unfold lft; rw [ite_eq_right fun h => lt_irrefl _ h.1, Nat.sub_self]; simp

theorem lft_first {a : Arrival} {x : ℝ} (h : ¬ a.width < a.chosen.sign*x) : lft a j x = ((a.turns - j : ℕ) : ℝ) := by
  unfold lft; rw [ite_eq_right fun h' => h h'.2, sub_zero]

theorem avoid_nonpos {k : ℝ} (hk : flowing k) : avoid k ≤ 0 := by have := avoid_le hk 0; simpa using this

namespace Hos

variable (h : Hos S d u s)
include h

omit h in
theorem valid : (arr d u s).b.valid := N47_2Fin.outerSteps_valid _ _

/-- The points of a copy at its inner times. -/
theorem run_ne {X : Stage} (H : Str (dual d.K) S (nwrd (arr d u s) j) (nlyr (arr d u s) j) (nrun (arr d u s) j) X) (hj : j ≤ (arr d u s).turns)
    {r x : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hx : (nrun (arr d u s) j).run r = realPt x) : x ≠ 0 ∧ Oki (arr d u s) j x ∧
      ∀ e : Side, x ≠ e.sign*(arr d u s).width := by
  have hm : realPt x ∈ (nrun (arr d u s) j).trace := ⟨r, ⟨hr.1.le, hr.2.le⟩, hx⟩
  have h2 : ∀ e : Side, x ≠ e.sign*(arr d u s).width := fun e he => h.skp.far j hj e (he ▸ hm)
  refine ⟨fun h0 => ?_, fun _ he => h2 (arr d u s).chosen ?_, h2⟩
  · have h5 : (nrun (arr d u s) j).run 0 = pt 0 := by have := H.good.start; rwa [H.path] at this
    have h6 := H.good.inj ⟨le_rfl, one_pos⟩ ⟨hr.1.le, hr.2⟩ (by rw [H.path, h5, hx, h0]; simp [realPt])
    linarith [hr.1]
  · rw [← he, ← mul_assoc, sgn_mul, one_mul]

/-- **A genuine contact.** -/
theorem con_out {X : Stage} (H : Str (dual d.K) S (nwrd (arr d u s) j) (nlyr (arr d u s) j) (nrun (arr d u s) j) X) (hj : j ≤ (arr d u s).turns)
    {r x : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hx : (nrun (arr d u s) j).run r = realPt x) (hag : ¬ Agn (arr d u s) (j + 1 + r)) {t : Side}
    (ht : t.sign*(arr d u s).port t < t.sign*vv (arr d u s) j x) :
    Onr d s (nrun (arr d u s) j) (d.outC ∘ nmap (arr d u s) j) r x := by
  have S0 := h.slit
  obtain ⟨x0, hO, -⟩ := h.run_ne H hj hr hx
  have hl := lam_pos h.ctx.hK
  have hP := per_pos h.ctx.hK
  have hnot := out_not t ht
  -- the point of the line
  obtain ⟨p, hp, hpv⟩ : ∃ p : ℝ, (arr d u s).stem.hydroChart (realPt (vv (arr d u s) j x)) = realPt p ∧ p = (hf (arr d u s).stem (vv (arr d u s) j x)).re :=
    ⟨_, by rw [S0.f_real, (S0.out_real hnot).2]; rfl, rfl⟩
  have hp0 : p ≠ 0 := fun h0 => h.skp.old j hj ⟨realPt x, ⟨r, ⟨hr.1.le, hr.2.le⟩, hx⟩, by rw [nmap_vv hO, hp, h0]⟩
  obtain ⟨e, he⟩ := side_of hp0
  obtain ⟨q, hq⟩ := side_of x0
  have hval := gen_val h.ctx.hK s d.g S0 t e ht hp he
  have hW := wgt h.flow valid S0 q hO hq hval
  -- before the last copy the points are on the near side
  have hfw : j < (arr d u s).turns → q = (arr d u s).chosen := fun hj' => by
    refine side_uni hq (lt_of_le_of_ne (not_lt.1 fun h1 => hnot (mem_ports S0 (Ioo_subset_Icc_self (vv_in S0 hj' h1)))) ?_)
    exact (mul_ne_zero (sign_ne _) x0).symm
  have hqe : q = e.opp := by
    by_contra hne
    have hqe : q = e := by cases q <;> cases e <;> simp [Side.opp] at hne ⊢
    subst hqe
    rcases hj.lt_or_eq with hj' | hj'
    · have hqc := hfw hj'
      have hax : (arr d u s).chosen.sign*(arr d u s).x < 0 := by
        refine lt_of_le_of_ne (not_lt.1 fun h1 => ?_) (mul_ne_zero (sign_ne _) h.skp.xz)
        have := (h.lan.idx h1).2; omega
      by_cases hfar : (arr d u s).width < (arr d u s).chosen.sign*x
      · have h1 := vv_past S0 hj' hfar
        rw [← hqc] at h1 hax
        rw [hpv] at he
        have h2 := S0.re_out (v := vv (arr d u s) j x)
        cases q <;> simp only [Side.sign, Side.opp] at h1 hax he
        · have := h2.2 (by linarith); linarith
        · have := h2.1 (by linarith); linarith
      · have h1 := str_miss H q hr hx hW
        have h2 := avoid_nonpos h.flow
        have h3 : (1 : ℝ) ≤ (((arr d u s).turns - j : ℕ) : ℝ) := by
          have : 1 ≤ (arr d u s).turns - j := by omega
          exact_mod_cast this
        rw [lft_first hfar, ← hqc] at h1
        have h4 : (0 : ℝ) ≤ (q.sign*(q.sign*(lam (dual d.K) - 3*period (dual d.K)/4) - s.sign*(period (dual d.K)/4)) +
            q.sign*q.sign*(((arr d u s).turns - j : ℕ) : ℝ)*period (dual d.K))/lam (dual d.K) - 1 := by
          rw [sub_nonneg, le_div_iff₀ hl]
          have h5 := mul_le_mul_of_nonneg_right h3 hP.le
          cases q <;> cases s <;> simp only [Side.sign] <;> linarith
        exact absurd (h4.trans_lt h1) (not_lt.2 h2)
    · subst hj'
      refine hag (.inr ⟨r, hr, rfl, x, p, hx, by rw [nmap_vv hO, hp], ?_⟩)
      have h1 := mul_pos hq he
      have h2 := sgn_mul q
      have h3 : q.sign*x*(q.sign*p) = x*p := by linear_combination (x*p)*h2
      rwa [h3] at h1
  -- the wall
  obtain ⟨ρ, δ, hN⟩ := h.gen_nwl hO ht hp he
  rw [← hqe] at hN
  refine h.thr_fin H hj hN hW ?_ hr hx
  have h5 : (0 : ℝ) ≤ q.sign*(arr d u s).chosen.sign*lft (arr d u s) j x*period (dual d.K) := by
    rcases hj.lt_or_eq with hj' | hj'
    · rw [hfw hj', sgn_mul, one_mul]; exact mul_nonneg (lft_nonneg _ _ _) hP.le
    · subst hj'; rw [lft_last]; simp
  have h6 : q.sign*(e.sign*(lam (dual d.K) - 3*period (dual d.K)/4) - s.sign*(period (dual d.K)/4)) > -lam (dual d.K) := by
    rw [hqe, opp_sign]
    cases e <;> cases s <;> simp only [Side.sign] <;> linarith
  have h7 : (-1 : ℝ) < (q.sign*(e.sign*(lam (dual d.K) - 3*period (dual d.K)/4) - s.sign*(period (dual d.K)/4)) +
      q.sign*(arr d u s).chosen.sign*lft (arr d u s) j x*period (dual d.K))/lam (dual d.K) := by
    rw [lt_div_iff₀ hl]; linarith
  show (-2 : ℝ) < (_ + q.sign*(arr d u s).chosen.sign*lft (arr d u s) j x*period (dual d.K))/lam (dual d.K) - 1
  linarith

/-- **A contact with a bank of the stem.** -/
theorem con_bnk {X : Stage} (H : Str (dual d.K) S (nwrd (arr d u s) j) (nlyr (arr d u s) j) (nrun (arr d u s) j) X) (hj : j ≤ (arr d u s).turns)
    {r x : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hx : (nrun (arr d u s) j).run r = realPt x)
    (hin : vv (arr d u s) j x ∈ Icc ((arr d u s).port .left) ((arr d u s).port .right)) :
    Onr d s (nrun (arr d u s) j) (d.outC ∘ nmap (arr d u s) j) r x := by
  have S0 := h.slit
  obtain ⟨x0, hO, hfar⟩ := h.run_ne H hj hr hx
  have hl := lam_pos h.ctx.hK
  have hP := per_pos h.ctx.hK
  have hw := width_pos S0
  have hs := sgn_mul (arr d u s).chosen
  have hcx : (arr d u s).chosen.sign*x ≠ 0 := mul_ne_zero (sign_ne _) x0
  have h1 := ports_mem S0 hin
  -- the point is on the far side of the start
  have h2 : (arr d u s).chosen.sign*x < 0 ∧ (arr d u s).chosen.sign*(vv (arr d u s) j x - (arr d u s).port (arr d u s).chosen) ∈ Ioo (-(arr d u s).width) 0 := by
    rcases hj.lt_or_eq with hj' | hj'
    · have h3 : (arr d u s).chosen.sign*x < 0 := by
        by_contra h3
        have h3 : 0 < (arr d u s).chosen.sign*x := lt_of_le_of_ne (not_lt.1 h3) hcx.symm
        rcases lt_or_gt_of_ne (hO hj') with h4 | h4
        · have := vv_near (j := j) S0 (fun _ => h4) h3
          linarith [h1.2]
        · exact out_not _ (vv_past S0 hj' h4) hin
      exact ⟨h3, vv_in S0 hj' h3⟩
    · subst hj'
      have h3 := vv_off (arr d u s) (arr d u s).turns x
      rw [ite_eq_right (lt_irrefl _)] at h3
      rw [h3] at h1 ⊢
      refine ⟨lt_of_le_of_ne h1.2 hcx, lt_of_le_of_ne h1.1 fun h4 => hfar (arr d u s).chosen.opp ?_, lt_of_le_of_ne h1.2 hcx⟩
      rw [opp_sign]; linear_combination -(arr d u s).chosen.sign*h4 - x*hs
  obtain ⟨h3, h4⟩ := h2
  have hq : 0 < (arr d u s).chosen.opp.sign*x := by rw [opp_sign]; linarith
  have hlf : lft (arr d u s) j x = (((arr d u s).turns - j : ℕ) : ℝ) := lft_first (by linarith)
  have hcc : ∀ L : ℝ, (arr d u s).chosen.opp.sign*((arr d u s).chosen.sign*(L - (((arr d u s).turns - j : ℕ) : ℝ)*period (dual d.K))) +
      (arr d u s).chosen.opp.sign*(arr d u s).chosen.sign*(((arr d u s).turns - j : ℕ) : ℝ)*period (dual d.K) = -L := fun L => by
    rw [opp_sign]; linear_combination -L*hs
  rcases lt_trichotomy ((arr d u s).chosen.sign*(vv (arr d u s) j x - (arr d u s).port (arr d u s).chosen)) (nearEnd (arr d u s)) with h5 | h5 | h5
  · -- the far bank
    have hval := (bnk_val S0 hj (v := vv (arr d u s) j x)).2 ⟨h4.1, h5⟩
    have hW := wgt h.flow valid S0 (arr d u s).chosen.opp hO hq hval
    rw [hlf, show (arr d u s).k = dual d.K from rfl, hcc] at hW
    have hv : vv (arr d u s) j x ∈ uIoo (arr d u s).seam ((arr d u s).port (arr d u s).chosen.opp) := by
      have h6 := port_far (arr d u s)
      have h7 := h4.1
      unfold nearEnd at h5
      rw [h6]
      cases hc : (arr d u s).chosen <;> rw [hc] at h5 h7 <;> simp only [Side.sign] at h5 h7 ⊢
      · rw [uIoo_of_lt (by linarith)]; constructor <;> linarith
      · rw [uIoo_of_gt (by linarith)]; constructor <;> linarith
    obtain ⟨l, ρ, δ, hN⟩ := h.bnk_nwl hO hv
    refine h.thr_fin H hj hN hW ?_ hr hx
    have h8 : (0 : ℝ) < (j+1)*period (dual d.K) := by positivity
    have h9 : (-1 : ℝ) < -(lam (dual d.K) - (j+1)*period (dual d.K))/lam (dual d.K) := by rw [lt_div_iff₀ hl]; linarith
    linarith
  · -- the seam
    exfalso
    refine h.skp.seam j hj x hO ?_ ⟨r, ⟨hr.1.le, hr.2.le⟩, hx⟩
    unfold nearEnd at h5
    linarith [mul_left_cancel₀ (sign_ne _) h5]
  · -- the near bank
    exfalso
    have hval := (bnk_val S0 hj (v := vv (arr d u s) j x)).1 ⟨h5, h4.2⟩
    have hW := wgt h.flow valid S0 (arr d u s).chosen.opp hO hq hval
    rw [hlf, show (arr d u s).k = dual d.K from rfl, hcc] at hW
    have h6 := str_miss H _ hr hx hW
    have h7 := avoid_le h.flow j
    have h8 : -(-lam (dual d.K) - j*period (dual d.K))/lam (dual d.K) - 1 = j*period (dual d.K)/lam (dual d.K) := by field_simp; ring
    rw [h8] at h6
    exact absurd h6 (not_lt.2 h7)

/-- **A contact which is not against the wall is on a ray.** -/
theorem con {X : Stage} (H : Str (dual d.K) S (nwrd (arr d u s) j) (nlyr (arr d u s) j) (nrun (arr d u s) j) X) (hj : j ≤ (arr d u s).turns)
    {r x : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hx : (nrun (arr d u s) j).run r = realPt x) (hag : ¬ Agn (arr d u s) (j + 1 + r)) :
    Onr d s (nrun (arr d u s) j) (d.outC ∘ nmap (arr d u s) j) r x := by
  by_cases hin : vv (arr d u s) j x ∈ Icc ((arr d u s).port .left) ((arr d u s).port .right)
  · exact h.con_bnk H hj hr hx hin
  · obtain ⟨t, ht⟩ := out_side hin
    exact h.con_out H hj hr hx hag ht

end Hos

end IGBlueprint.Lib.N63_3Fin
