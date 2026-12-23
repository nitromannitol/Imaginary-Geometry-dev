import IGBlueprint.Lib.N44_2FinIdn

/-!
# Node 66.3: a mean in the frame of a half path, from its boundary values

`mean_shift`: a harmonic mean of logarithmic growth on the part which a half path has not swallowed is the force mean, if beyond the edges its
boundary values are the heights of the word and between the edges they are the values at the driver up to one constant `c`. The constant is the mass
`c / π` of the difference of the two edges. The proof is the one of 44.2 (`Frame.mean_id`) with one more term.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N66_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin IGBlueprint.Lib.N29_8Fin
open IGBlueprint.Lib.N43_5Fin (word Grows word_harm word_growth word_growth_inf vanish chartBound_add chartBound_smul chartBound_bdd ivt)
open IGBlueprint.Lib.N44_2Fin (Sp Sv sp_lim sp_harm sp_bdd sp_inner sp_outer)
open SupercriticalConformalCovariance (IsConformalBijection)

variable {X : HalfPath} {t : ℝ≥0} {K : ℝ} {v : Word} {S V : Set ℂ} {F : ℂ → ℂ} {α : ℂ → ℝ} {M : HField} {W c : ℝ}

/-- The difference of the arguments at the two edges. -/
def Df (L R : ℝ) (y : ℂ) : ℝ := (y - R).arg - (y - L).arg

theorem df_harm (L R : ℝ) : Harmonic H (Df L R) := (N11_1Rep.harm_arg R).sub (N11_1Rep.harm_arg L)

theorem df_bdd (L R : ℝ) (y : ℂ) : |Df L R y| ≤ 2 * π := by
  unfold Df
  have h1 := Complex.abs_arg_le_pi (y - R)
  have h2 := Complex.abs_arg_le_pi (y - L)
  exact (abs_sub _ _).trans (by linarith)

theorem df_lim {L R y : ℝ} (h1 : y ≠ L) (h2 : y ≠ R) :
    Tendsto (Df L R) (𝓝[H] (y : ℂ)) (𝓝 ((if y < R then π else 0) - if y < L then π else 0)) := (arg_lim h2).sub (arg_lim h1)

/-- **The mean from its boundary values.** -/
theorem mean_shift (ha : X.valid) (hv : v.legal) (hS : IsOpen (H \ S)) (hV : IsComp (H \ S) V) (hF : IsConformalBijection F H V)
    (hα : Lift H F α) (hM : HarmonicDist M (H \ S)) (hg : Grows S M) (hW : W ∈ Icc (X.edge .left t) (X.edge .right t))
    {E₁ E₂ : Set ℝ} (f1 : E₁.Finite) (f2 : E₂.Finite)
    (k1 : ∀ (d : Side) (y : ℝ), y ∉ E₁ → d.sign * X.edge d t < d.sign * y → ∃ x : ℝ, X.extent d t < d.sign * x ∧ y = Bv X t x ∧
      Tendsto (word F α (chi K) M) (𝓝[H] (y : ℂ)) (𝓝 (v.heights K x)))
    (k2 : ∀ y ∈ Ioo (X.edge .left t) (X.edge .right t), y ∉ E₂ →
      Tendsto (word F α (chi K) M) (𝓝[H] (y : ℂ)) (𝓝 ((if y < W then -lam K else lam K) + c))) :
    ∀ y ∈ H, word F α (chi K) M y = Sp X K v (bR K v) t W y + c / π * Df (X.edge .left t) (X.edge .right t) y := by
  set L := X.edge .left t with hL
  set R := X.edge .right t with hR
  set E : Set ℝ := E₁ ∪ E₂ ∪ (range (VV X v t) ∪ {L, R, W}) with hE
  have hEf : E.Finite := (f1.union f2).union ((finite_range _).union (toFinite _))
  have hVs : V ⊆ H \ S := SphereTopology.isComp_subset hV
  set Q : ℂ → ℝ := fun y => Sp X K v (bR K v) t W y + c / π * Df L R y with hQ
  have hQh : Harmonic H Q := sp_harm.add (InteractingSLE.Impl.harmonicOnNhd_const_mul (c / π) (df_harm L R))
  have hD : Harmonic H fun y => word F α (chi K) M y - Q y := (word_harm hS sdiff_subset hM hVs hF hα).sub hQh
  obtain ⟨C₀, hC₀⟩ := sp_bdd (X := X) (q := K) (w := v) (b := bR K v) (t := t) (W := W)
  have hC : ∀ y, |Q y| ≤ C₀ + |c / π| * (2 * π) := fun y => by
    refine (abs_add_le _ _).trans (add_le_add (hC₀ y) ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (df_bdd L R y) (abs_nonneg _)
  have key := vanish hD hEf ?_ ?_ ?_
  · intro y hy; exact sub_eq_zero.1 (key y hy)
  · intro y hy
    simp only [hE, mem_union, mem_insert_iff, mem_singleton_iff, not_or, mem_range, not_exists] at hy
    obtain ⟨⟨h1, h2⟩, h3, h4, h5, h6⟩ := hy
    have hs := (sp_lim (X := X) (t := t) (q := K) (b := bR K v) (w := v) h6 fun i h => h3 i h.symm).add ((df_lim h4 h5).const_mul (c / π))
    have hp : c / π * π = c := div_mul_cancel₀ _ Real.pi_ne_zero
    have goal : Tendsto (word F α (chi K) M) (𝓝[H] (y : ℂ))
        (𝓝 (Sv X K v (bR K v) t W y + c / π * ((if y < R then π else 0) - if y < L then π else 0))) := by
      have out : ∀ d : Side, d.sign * X.edge d t < d.sign * y → y ≠ X.edge d t → ((if y < R then π else 0) - if y < L then π else 0) = 0 →
          Tendsto (word F α (chi K) M) (𝓝[H] (y : ℂ)) (𝓝 (Sv X K v (bR K v) t W y + c / π * ((if y < R then π else 0) - if y < L then π else 0))) :=
        fun d hd hne h0 => by
        obtain ⟨x, a1, a2, a3⟩ := k1 d y h1 hd
        rw [h0, mul_zero, add_zero]
        rw [a2] at hne ⊢
        rw [sp_outer ha hv hW a1 hne, ← a2]; exact a3
      have hLR : L ≤ R := hW.1.trans hW.2
      rcases lt_or_gt_of_ne h4 with h | h
      · refine out .left (by show (-1:ℝ) * _ < -1 * _; linarith) h4 ?_
        rw [ite_eq_left (h.trans_le hLR), ite_eq_left h, sub_self]
      · rcases lt_or_gt_of_ne h5 with h' | h'
        · rw [sp_inner ha hv ⟨h, h'⟩, ite_eq_left h', ite_eq_right (not_lt.2 h.le), sub_zero, hp]
          exact k2 y ⟨h, h'⟩ h2
        · refine out .right (by show (1:ℝ) * _ < 1 * _; linarith) h5 ?_
          rw [ite_eq_right (not_lt.2 h'.le), ite_eq_right (not_lt.2 h.le), sub_self]
    have := goal.sub hs
    rwa [sub_self] at this
  · intro x
    refine ⟨1, one_pos, ?_⟩
    have a1 := word_growth hS hV hF hα (χ := chi K) hg x
    have a2 := chartBound_add a1 (chartBound_smul (r := 1) (chartBound_bdd (f := fun y => Q (y + x)) fun y _ => hC _) (-1))
    refine (congrArg (fun f => chartBound f 1) (funext fun y => ?_)).mp a2
    ring
  · refine ⟨1, one_pos, ?_⟩
    have a1 := word_growth_inf hS hV hF hα (χ := chi K) hg
    have a2 := chartBound_add a1 (chartBound_smul (r := 1) (chartBound_bdd (f := fun y => Q (ivt y)) fun y _ => hC _) (-1))
    refine (congrArg (fun f => chartBound f 1) (funext fun y => ?_)).mp a2
    simp only [Function.comp_apply]; ring

end IGBlueprint.Lib.N66_3Fin
