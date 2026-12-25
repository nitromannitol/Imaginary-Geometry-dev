import Mathlib

/-!
# Passages across a ring have one branch of the argument

`finite_branches`: a continuous path `exp ∘ u` goes infinitely often from the circle of radius `r₁`
round `c` to the circle of radius `r₂`, and `Im u` is bounded while the path is in the disc of radius `r`,
a disc which does not contain `0`. Then infinitely many of these passages, taken from the inner circle to
the outer one, have the same branch of the logarithm.
-/

set_option autoImplicit false
noncomputable section

open Set Complex
open scoped Real

namespace IGBlueprint.PrintedIV.R4A

/-- The branch of the logarithm on a disc round `c` which does not contain `0`. -/
def logBranch (c w : ℂ) : ℂ := Complex.log c + Complex.log (w / c)

lemma branch_slit {c w : ℂ} {r : ℝ} (hrc : r < ‖c‖) (hw : ‖w - c‖ ≤ r) : w / c ∈ slitPlane := by
  have hc : 0 < ‖c‖ := lt_of_le_of_lt ((norm_nonneg _).trans hw) hrc
  have hc0 : c ≠ 0 := norm_pos_iff.1 hc
  have h1 : ‖w / c - 1‖ < 1 := by
    rw [div_sub_one hc0, norm_div]
    exact (div_lt_one hc).2 (hw.trans_lt hrc)
  have h2 := (abs_re_le_norm (w / c - 1)).trans_lt h1
  rw [sub_re, one_re] at h2
  exact mem_slitPlane_iff.2 (Or.inl (by linarith [(abs_lt.1 h2).1]))

lemma exp_logBranch {c w : ℂ} {r : ℝ} (hrc : r < ‖c‖) (hw : ‖w - c‖ ≤ r) :
    exp (logBranch c w) = w := by
  have hc0 : c ≠ 0 := norm_pos_iff.1 (lt_of_le_of_lt ((norm_nonneg _).trans hw) hrc)
  have hne : w / c ≠ 0 := slitPlane_ne_zero (branch_slit hrc hw)
  rw [logBranch, exp_add, exp_log hc0, exp_log hne, mul_div_cancel₀ w hc0]

lemma abs_logBranch_im (c w : ℂ) : |(logBranch c w).im| ≤ 2 * π := by
  rw [logBranch, add_im, log_im, log_im, abs_le]
  constructor <;> linarith [neg_pi_lt_arg c, neg_pi_lt_arg (w / c), arg_le_pi c, arg_le_pi (w / c)]

theorem finite_branches (u : ℝ → ℂ) (hu : Continuous u) (c : ℂ) (r r₁ r₂ : ℝ) (hrc : r < ‖c‖)
    (h12 : r₁ < r₂) (h2r : r₂ ≤ r) (M : ℝ)
    (hM : ∀ t : ℝ, 0 ≤ t → ‖exp (u t) - c‖ ≤ r → |(u t).im| ≤ M)
    (s t : ℕ → ℝ) (hst : ∀ n, 0 ≤ s n ∧ s n < t n ∧ t n < s (n + 1))
    (hs : ∀ n, ‖exp (u (s n)) - c‖ ≤ r₁) (ht : ∀ n, r₂ ≤ ‖exp (u (t n)) - c‖) :
    ∃ (j : ℤ) (σ τ : ℕ → ℝ), (∀ n, 0 ≤ σ n ∧ σ n < τ n ∧ τ n < σ (n + 1)) ∧
      ∀ n, ‖exp (u (σ n)) - c‖ = r₁ ∧ ‖exp (u (τ n)) - c‖ = r₂ ∧
        (∀ q ∈ Ioo (σ n) (τ n), r₁ < ‖exp (u q) - c‖ ∧ ‖exp (u q) - c‖ < r₂) ∧
        ∀ q ∈ Icc (σ n) (τ n), u q = logBranch c (exp (u q)) + (j : ℂ) * (2 * π * I) := by
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun q => ‖exp (u q) - c‖ := ⟨_, rfl⟩
  have hfq : ∀ q, ‖exp (u q) - c‖ = f q := fun q => by rw [hf]
  have hfc : Continuous f := by
    rw [hf]
    exact ((continuous_exp.comp hu).sub continuous_const).norm
  simp only [hfq] at hM hs ht ⊢
  -- one passage, from the last visit of the inner circle to the first visit of the outer one
  have one : ∀ n, ∃ σ τ : ℝ, s n ≤ σ ∧ σ < τ ∧ τ ≤ t n ∧ f σ = r₁ ∧ f τ = r₂ ∧
      ∀ q ∈ Ioo σ τ, r₁ < f q ∧ f q < r₂ := by
    intro n
    obtain ⟨A, hA⟩ : ∃ A : Set ℝ, A = Icc (s n) (t n) ∩ {q | r₂ ≤ f q} := ⟨_, rfl⟩
    have hAc : IsClosed A := by
      rw [hA]; exact isClosed_Icc.inter (isClosed_le continuous_const hfc)
    have hAn : A.Nonempty := by
      rw [hA]; exact ⟨t n, ⟨(hst n).2.1.le, le_rfl⟩, ht n⟩
    have hAb : BddBelow A := by
      rw [hA]; exact ⟨s n, fun q hq => hq.1.1⟩
    obtain ⟨τ, hτd⟩ : ∃ τ, τ = sInf A := ⟨_, rfl⟩
    have hτ : τ ∈ A := by rw [hτd]; exact hAc.csInf_mem hAn hAb
    have hτle : ∀ q ∈ A, τ ≤ q := fun q hq => by rw [hτd]; exact csInf_le hAb hq
    have hτ' : τ ∈ Icc (s n) (t n) ∩ {q | r₂ ≤ f q} := by rw [← hA]; exact hτ
    have hτ2 : r₂ ≤ f τ := hτ'.2
    obtain ⟨B, hB⟩ : ∃ B : Set ℝ, B = Icc (s n) τ ∩ {q | f q ≤ r₁} := ⟨_, rfl⟩
    have hBc : IsClosed B := by
      rw [hB]; exact isClosed_Icc.inter (isClosed_le hfc continuous_const)
    have hBn : B.Nonempty := by
      rw [hB]; exact ⟨s n, ⟨le_rfl, hτ'.1.1⟩, hs n⟩
    have hBb : BddAbove B := by
      rw [hB]; exact ⟨τ, fun q hq => hq.1.2⟩
    obtain ⟨σ, hσd⟩ : ∃ σ, σ = sSup B := ⟨_, rfl⟩
    have hσ : σ ∈ B := by rw [hσd]; exact hBc.csSup_mem hBn hBb
    have hσge : ∀ q ∈ B, q ≤ σ := fun q hq => by rw [hσd]; exact le_csSup hBb hq
    have hσ' : σ ∈ Icc (s n) τ ∩ {q | f q ≤ r₁} := by rw [← hB]; exact hσ
    have hσ2 : f σ ≤ r₁ := hσ'.2
    have hστ : σ ≤ τ := hσ'.1.2
    have hσf : f σ = r₁ := by
      obtain ⟨q, hq, hqf⟩ := intermediate_value_Icc hστ hfc.continuousOn
        (show r₁ ∈ Icc (f σ) (f τ) from ⟨hσ2, h12.le.trans hτ2⟩)
      have hqB : q ∈ B := by
        rw [hB]; exact ⟨⟨hσ'.1.1.trans hq.1, hq.2⟩, hqf.le⟩
      have e : q = σ := le_antisymm (hσge q hqB) hq.1
      rw [← e]; exact hqf
    have hτf : f τ = r₂ := by
      obtain ⟨q, hq, hqf⟩ := intermediate_value_Icc hστ hfc.continuousOn
        (show r₂ ∈ Icc (f σ) (f τ) from ⟨by rw [hσf]; exact h12.le, hτ2⟩)
      have hqA : q ∈ A := by
        rw [hA]; exact ⟨⟨hσ'.1.1.trans hq.1, hq.2.trans hτ'.1.2⟩, hqf.ge⟩
      have e : q = τ := le_antisymm hq.2 (hτle q hqA)
      rw [← e]; exact hqf
    refine ⟨σ, τ, hσ'.1.1, ?_, hτ'.1.2, hσf, hτf, fun q hq => ⟨?_, ?_⟩⟩
    · refine lt_of_le_of_ne hστ fun e => ?_
      rw [e, hτf] at hσf
      linarith
    · by_contra h
      have hqB : q ∈ B := by
        rw [hB]; exact ⟨⟨hσ'.1.1.trans hq.1.le, hq.2.le⟩, not_lt.1 h⟩
      exact absurd (hσge q hqB) (not_le.2 hq.1)
    · by_contra h
      have hqA : q ∈ A := by
        rw [hA]; exact ⟨⟨hσ'.1.1.trans hq.1.le, hq.2.le.trans hτ'.1.2⟩, not_lt.1 h⟩
      exact absurd (hτle q hqA) (not_le.2 hq.2)
  choose σ τ h1 h2 h3 h4 h5 h6 using one
  have hsm : Monotone s :=
    (strictMono_nat_of_lt_succ fun n => (hst n).2.1.trans (hst n).2.2).monotone
  have hfr : ∀ n, ∀ q ∈ Icc (σ n) (τ n), f q ≤ r := by
    intro n q hq
    rcases eq_or_lt_of_le hq.1 with e | hl
    · rw [← e, h4]; linarith
    rcases eq_or_lt_of_le hq.2 with e | hr
    · rw [e, h5]; exact h2r
    exact (h6 n q ⟨hl, hr⟩).2.le.trans h2r
  have hfr' : ∀ n, ∀ q ∈ Icc (σ n) (τ n), ‖exp (u q) - c‖ ≤ r := fun n q hq => by
    rw [hfq]; exact hfr n q hq
  -- on one passage the branch does not change
  have turn : ∀ n, ∃ j : ℤ, ∀ q ∈ Icc (σ n) (τ n),
      u q = logBranch c (exp (u q)) + (j : ℂ) * (2 * π * I) := by
    intro n
    obtain ⟨d, hdd⟩ : ∃ d : ℝ → ℂ, d = fun q => u q - logBranch c (exp (u q)) := ⟨_, rfl⟩
    have hd : ∀ q ∈ Icc (σ n) (τ n), ∃ m : ℤ, d q = (m : ℂ) * (2 * π * I) := by
      intro q hq
      apply exp_eq_one_iff.1
      rw [hdd]
      show exp (u q - logBranch c (exp (u q))) = 1
      rw [exp_sub, exp_logBranch hrc (hfr' n q hq), div_self (exp_ne_zero _)]
    have hdc : ContinuousOn d (Icc (σ n) (τ n)) := by
      rw [hdd]
      refine hu.continuousOn.sub (continuousOn_const.add (ContinuousOn.clog ?_ ?_))
      · exact ((continuous_exp.comp hu).div_const c).continuousOn
      · exact fun q hq => branch_slit hrc (hfr' n q hq)
    obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun q => (d q).im / (2 * π) := ⟨_, rfl⟩
    have hgc : ContinuousOn g (Icc (σ n) (τ n)) := by
      rw [hg]
      exact (continuous_im.comp_continuousOn hdc).div_const _
    have hgm : ∀ q, ∀ m : ℤ, d q = (m : ℂ) * (2 * π * I) → g q = m := by
      intro q m hm
      have e : (d q).im = (m : ℝ) * (2 * π) := by rw [hm]; simp
      rw [hg]
      show (d q).im / (2 * π) = m
      rw [e]
      exact mul_div_cancel_right₀ _ Real.two_pi_pos.ne'
    have hσI : σ n ∈ Icc (σ n) (τ n) := ⟨le_rfl, (h2 n).le⟩
    obtain ⟨j, hj⟩ := hd (σ n) hσI
    refine ⟨j, fun q hq => ?_⟩
    obtain ⟨m, hm⟩ := hd q hq
    have hmj : m = j := by
      by_contra hne
      have hq' : g q = m := hgm q m hm
      have hσ' : g (σ n) = j := hgm _ j hj
      obtain ⟨v, hv, hvI⟩ : ∃ v ∈ uIcc (g (σ n)) (g q), ∀ i : ℤ, v ≠ i := by
        rcases lt_or_gt_of_ne hne with h | h
        · refine ⟨(j : ℝ) - 1 / 2, ?_, fun i hi => ?_⟩
          · have : (m : ℝ) + 1 ≤ j := by exact_mod_cast h
            rw [hσ', hq', mem_uIcc]
            right; constructor <;> linarith
          · have : 2 * j - 1 = 2 * i := by
              exact_mod_cast (show 2 * (j : ℝ) - 1 = 2 * i by linarith)
            omega
        · refine ⟨(j : ℝ) + 1 / 2, ?_, fun i hi => ?_⟩
          · have : (j : ℝ) + 1 ≤ m := by exact_mod_cast h
            rw [hσ', hq', mem_uIcc]
            left; constructor <;> linarith
          · have : 2 * j + 1 = 2 * i := by
              exact_mod_cast (show 2 * (j : ℝ) + 1 = 2 * i by linarith)
            omega
      have hsub : uIcc (σ n) q ⊆ Icc (σ n) (τ n) := uIcc_subset_Icc hσI hq
      obtain ⟨y, hy, hyv⟩ := intermediate_value_uIcc (hgc.mono hsub) hv
      obtain ⟨i, hi⟩ := hd y (hsub hy)
      exact hvI i (hyv.symm.trans (hgm y i hi))
    rw [hmj, hdd] at hm
    have e : u q - logBranch c (exp (u q)) = (j : ℂ) * (2 * π * I) := hm
    linear_combination e
  choose J hJ using turn
  obtain ⟨K, hK⟩ : ∃ K : ℤ, K = ⌈M / (2 * π)⌉ + 1 := ⟨_, rfl⟩
  have hb : ∀ n, J n ∈ Finset.Icc (-K) K := by
    intro n
    have hσI : σ n ∈ Icc (σ n) (τ n) := ⟨le_rfl, (h2 n).le⟩
    have e : (u (σ n)).im = (logBranch c (exp (u (σ n)))).im + (J n : ℝ) * (2 * π) := by
      conv_lhs => rw [hJ n (σ n) hσI]
      rw [add_im]
      congr 1
      simp
    have h0 : 0 ≤ σ n := (hst n).1.trans (h1 n)
    have hMn := abs_le.1 (hM (σ n) h0 (hfr n _ hσI))
    have hL := abs_le.1 (abs_logBranch_im c (exp (u (σ n))))
    have hπ := Real.two_pi_pos
    have hMd : M / (2 * π) * (2 * π) = M := div_mul_cancel₀ M hπ.ne'
    have A1 : (J n : ℝ) ≤ M / (2 * π) + 1 := by
      refine le_of_mul_le_mul_right ?_ hπ
      rw [add_mul, hMd]
      linarith [hMn.2, hL.1]
    have A2 : -(J n : ℝ) ≤ M / (2 * π) + 1 := by
      refine le_of_mul_le_mul_right ?_ hπ
      rw [add_mul, hMd, neg_mul]
      linarith [hMn.1, hL.2]
    have hc' := Int.le_ceil (M / (2 * π))
    have B1 : (J n : ℝ) ≤ (K : ℝ) := by rw [hK]; push_cast; linarith
    have B2 : ((-K : ℤ) : ℝ) ≤ (J n : ℝ) := by rw [hK]; push_cast; linarith
    exact Finset.mem_Icc.2 ⟨(Int.cast_le (R := ℝ)).1 B2, (Int.cast_le (R := ℝ)).1 B1⟩
  have hinf : ∃ j : ℤ, {n | J n = j}.Infinite := by
    by_contra h
    simp only [not_exists, Set.not_infinite] at h
    refine Set.infinite_univ (α := ℕ) ?_
    refine ((Finset.Icc (-K) K).finite_toSet.biUnion fun j _ => h j).subset fun n _ => ?_
    exact Set.mem_biUnion (Finset.mem_coe.2 (hb n)) (show n ∈ {m | J m = J n} from rfl)
  obtain ⟨j, hj⟩ := hinf
  obtain ⟨φ, hφ, hφm⟩ : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, J (φ n) = j :=
    ⟨Nat.nth (fun n => J n = j), Nat.nth_strictMono hj, fun n => Nat.nth_mem_of_infinite hj n⟩
  refine ⟨j, fun n => σ (φ n), fun n => τ (φ n),
    fun n => ⟨(hst _).1.trans (h1 _), h2 _, ?_⟩,
    fun n => ⟨h4 _, h5 _, h6 _, fun q hq => ?_⟩⟩
  · exact (h3 _).trans_lt ((hst _).2.2.trans_le
      ((hsm (Nat.succ_le_of_lt (hφ (Nat.lt_succ_self n)))).trans (h1 _)))
  · have := hJ (φ n) q hq
    rwa [hφm n] at this

end IGBlueprint.PrintedIV.R4A
