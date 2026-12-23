import IGBlueprint.Lib.N49_3FinTop
import IGBlueprint.Lib.N29_5FinLog

/-!
# Node 63.5: a logarithm of `exp v - exp α` on a compact set

`hasLog_unb`: `z - a` has a continuous logarithm on a compact set if `a` is in an unbounded connected set off it. `hasLog_entire`: an entire function
with simple zeros has a continuous logarithm on a compact set if each linear factor has one. `hasLog_exp`: the case `exp v - exp α`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology

namespace IGBlueprint.Lib.N63_5Fin

open IGBlueprint IGBlueprint.Lib
open QuantumZipper.CA.Topo

theorem hasLog_unb {Q W : Set ℂ} (hQ : IsCompact Q) (hW : IsPreconnected W) (hb : ¬ IsBounded W) (hd : Disjoint W Q) {a : ℂ} (ha : a ∈ W) :
    HasLogOn (fun z => z - a) Q := by
  obtain ⟨R, hR⟩ := hQ.isBounded.subset_ball 0
  set b : ℂ := ((|R| + 1 : ℝ) : ℂ) with hbdef
  have hbn : ‖b‖ = |R| + 1 := by rw [hbdef, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hbR : R < ‖b‖ := by rw [hbn]; have := le_abs_self R; linarith
  have h1 : W ⊆ connectedComponentIn Qᶜ b := subset_connectedComponentIn_compl_of_unbounded hR hW hb hd hbR
  have hbQ : b ∉ Q := fun h => absurd (mem_ball_zero_iff.1 (hR h)) (not_lt.2 hbR.le)
  have h2 : b ∈ connectedComponentIn Qᶜ a := by
    rw [← connectedComponentIn_eq (h1 ha)]; exact mem_connectedComponentIn hbQ
  obtain ⟨L, hL, hL'⟩ := hasLogOn_of_not_separates hQ h2
  obtain ⟨M, hM, hM'⟩ := N49_3Fin.log_far (Q := Q) (b := b) fun z hz => (mem_ball_zero_iff.1 (hR hz)).trans hbR
  refine ⟨fun z => L z + M z, hL.add hM, fun z hz => ?_⟩
  have h3 : z - b ≠ 0 := sub_ne_zero.2 fun h => hbQ (h ▸ hz)
  rw [Complex.exp_add, hL' z hz, hM' z hz, div_mul_cancel₀ _ h3]

theorem hasLog_entire {Q : Set ℂ} {R : ℝ} (hQ : Q ⊆ ball 0 R) (Z : Finset ℂ) : ∀ f : ℂ → ℂ, Differentiable ℂ f → (∀ z, f z = 0 → deriv f z ≠ 0) →
    (∀ a ∈ ball (0:ℂ) R, f a = 0 → a ∈ Z ∧ HasLogOn (fun z => z - a) Q) → HasLogOn f Q := by
  rcases Q.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
  · exact fun f _ _ _ => ⟨fun _ => 0, continuousOn_empty _, fun z hz => absurd hz (notMem_empty z)⟩
  have hne : (ball (0:ℂ) R).Nonempty := ⟨q, hQ hq⟩
  induction Z using Finset.induction_on with
  | empty =>
    intro f hf _ h
    obtain ⟨L, hL, e⟩ := N29_5Fin.exists_log_convex (convex_ball (0:ℂ) R) isOpen_ball hne hf.continuous.continuousOn
      fun a ha h0 => absurd (h a ha h0).1 (Finset.notMem_empty a)
    exact ⟨L, hL.mono hQ, fun z hz => e z (hQ hz)⟩
  | insert a Z ha ih =>
    intro f hf hs h
    by_cases h0 : f a = 0
    · by_cases haR : a ∈ ball (0:ℂ) R
      · -- divide by the factor
        have hg : Differentiable ℂ (dslope f a) := by
          rw [← differentiableOn_univ] at hf ⊢
          exact (Complex.differentiableOn_dslope univ_mem).2 hf
        have hfg : ∀ z, f z = (z - a) * dslope f a z := fun z => by
          have := sub_smul_dslope f a z
          rw [h0, sub_zero, smul_eq_mul] at this; exact this.symm
        have hga : dslope f a a ≠ 0 := by rw [dslope_same]; exact hs a h0
        obtain ⟨M, hM, hM'⟩ := (h a haR h0).2
        obtain ⟨L, hL, hL'⟩ := ih (dslope f a) hg (fun z hz => by
          have hza : z ≠ a := fun e => hga (e ▸ hz)
          have h1 : f z = 0 := by rw [hfg, hz, mul_zero]
          have h2 : deriv f z = (z - a) * deriv (dslope f a) z := by
            have h3 : HasDerivAt f (1 * dslope f a z + (z - a) * deriv (dslope f a) z) z := by
              have := ((hasDerivAt_id z).sub_const a).mul (hg z).hasDerivAt
              refine this.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
              exact hfg w
            rw [h3.deriv, hz]; ring
          intro h4
          exact hs z h1 (by rw [h2, h4, mul_zero])) (fun z hzR hz => by
          have hza : z ≠ a := fun e => hga (e ▸ hz)
          have h1 := h z hzR (by rw [hfg, hz, mul_zero])
          exact ⟨(Finset.mem_insert.1 h1.1).resolve_left hza, h1.2⟩)
        refine ⟨fun z => M z + L z, hM.add hL, fun z hz => ?_⟩
        rw [Complex.exp_add, hM' z hz, hL' z hz, ← hfg]
      · exact ih f hf hs fun z hzR hz => ⟨(Finset.mem_insert.1 (h z hzR hz).1).resolve_left fun e => haR (e ▸ hzR), (h z hzR hz).2⟩
    · exact ih f hf hs fun z hzR hz => ⟨(Finset.mem_insert.1 (h z hzR hz).1).resolve_left fun e => h0 (e ▸ hz), (h z hzR hz).2⟩

/-- **The logarithm of `exp v - exp α`.** -/
theorem hasLog_exp {Q : Set ℂ} (hQ : IsCompact Q) {α : ℂ} (h : ∀ n : ℤ, ∃ W, IsPreconnected W ∧ ¬ IsBounded W ∧ Disjoint W Q ∧ α + n * (2 * Real.pi * Complex.I) ∈ W) :
    HasLogOn (fun v => Complex.exp v - Complex.exp α) Q := by
  obtain ⟨R, hR⟩ := hQ.isBounded.subset_ball 0
  have hfin : (ball (0:ℂ) R ∩ {a | Complex.exp a = Complex.exp α}).Finite := by
    obtain ⟨N, hN⟩ := exists_nat_ge (R + ‖α‖)
    refine ((finite_Icc (-(N:ℤ)) N).image fun n : ℤ => α + n * (2 * Real.pi * Complex.I)).subset ?_
    rintro a ⟨ha, e⟩
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
    refine ⟨n, ?_, hn.symm⟩
    have h1 : ‖(n : ℂ) * (2 * Real.pi * Complex.I)‖ ≤ N := by
      have : (n : ℂ) * (2 * Real.pi * Complex.I) = a - α := by rw [hn]; ring
      rw [this]
      exact (norm_sub_le _ _).trans ((add_le_add_left (mem_ball_zero_iff.1 ha).le _).trans hN)
    have h2 : |(n:ℝ)| ≤ N := by
      have h3 : ‖(n : ℂ) * (2 * Real.pi * Complex.I)‖ = |(n:ℝ)| * (2 * Real.pi) := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_intCast, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
        simp
      rw [h3] at h1
      nlinarith [abs_nonneg (n:ℝ), Real.pi_gt_three]
    rw [abs_le] at h2
    exact ⟨by exact_mod_cast h2.1, by exact_mod_cast h2.2⟩
  refine hasLog_entire hR hfin.toFinset _ (Complex.differentiable_exp.sub_const _) (fun z _ => ?_) fun a haR ha => ?_
  · rw [deriv_sub_const, Complex.deriv_exp]; exact Complex.exp_ne_zero _
  · have e : Complex.exp a = Complex.exp α := sub_eq_zero.1 ha
    refine ⟨hfin.mem_toFinset.2 ⟨haR, e⟩, ?_⟩
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
    obtain ⟨W, w1, w2, w3, w4⟩ := h n
    exact hasLog_unb hQ w1 w2 w3 (hn ▸ w4)

end IGBlueprint.Lib.N63_5Fin
